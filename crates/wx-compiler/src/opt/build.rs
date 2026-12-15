//! MIR → graph after a local write-set prepass (see `notes/opt-design.md`).
//! The main construction walks the input once. Each MIR
//! local's current value is a binding; a join's columns are the locals its
//! construct writes, known before the construct is built, so every edge
//! gives a row of fixed width and nothing is pruned afterwards.

use std::ops::Range;

use smallvec::SmallVec;

use super::fold::{invert_compare, swap_compare};
use super::inline::{Columns, Components, InlineDecision, Policy};
use super::{
	Case, Column, Effect, Function, FunctionCheckpoint, JoinId, NodeId,
	NodeKind, RegionId, RegionKind, Run, TrappingOp,
};
use crate::mir::{
	self, BinaryOp, CompareOp, ExprId, ExprKind, ExprList, FunctionId, LabelId,
	LocalIndex, MIR, UnaryOp, ValueType,
};
use crate::wasm::ScalarType;

/// Maximum nesting depth for speculative constant-argument inlining.
const MAX_SPECULATIVE_DEPTH: u32 = 8;

/// Why building an expression stopped before producing a fallthrough value.
#[derive(Clone, Copy)]
enum BuildHalt {
	/// The expression diverged (trap, break, continue, or return).
	Diverged,
	/// A speculative inline exceeded its node/effect budget; unwind to the
	/// checkpoint and emit a normal call instead.
	BudgetExceeded,
}

#[derive(Clone, Copy)]
struct SpeculationBudget {
	mark: FunctionCheckpoint,
	limit: u32,
}

/// Write-once cache of local write sets for finalized callees across a
/// module's inlining pass, so repeated or aborted speculative inlines do not
/// recompute them. Only callees whose MIR bodies are already finalized enter
/// the cache; each root caller keeps its own temporary `WriteSets` on
/// `Builder`.
pub(super) struct WriteSetCache {
	entries: Vec<Option<WriteSets>>,
}

impl WriteSetCache {
	pub(super) fn new(function_count: usize) -> Self {
		Self {
			entries: (0..function_count).map(|_| None).collect(),
		}
	}

	fn ensure(&mut self, mir: &MIR, id: FunctionId) {
		let slot = &mut self.entries[usize::from(id)];
		if slot.is_none() {
			let code = mir.function(id).code().expect("a defined function");
			*slot = Some(WriteSets::compute(
				&code.body,
				code.root,
				code.locals.len(),
				&mir.signatures,
			));
		}
	}

	fn get(&self, id: FunctionId) -> &WriteSets {
		self.entries[usize::from(id)]
			.as_ref()
			.expect("callee write sets ensured before entering frame")
	}
}

struct Inliner<'a> {
	order: &'a Components,
	columns: &'a Columns,
	policy: Policy,
	write_sets: &'a mut WriteSetCache,
	depth: u32,
	budget: Option<SpeculationBudget>,
}

struct BuilderCheckpoint {
	function: FunctionCheckpoint,
	built: usize,
	sequence: usize,
	cases: usize,
	open: usize,
	facts: usize,
}

/// The graph of a defined function, without inlining.
pub fn build(mir: &MIR, id: FunctionId) -> Function {
	build_inner(mir, id, None)
}

/// The graph of a defined function, inlining accepted and constant-specialized
/// callees on the fly as arguments fold.
pub(super) fn build_with_inlining(
	mir: &MIR,
	id: FunctionId,
	order: &Components,
	columns: &Columns,
	policy: Policy,
	write_sets: &mut WriteSetCache,
) -> Function {
	build_inner(
		mir,
		id,
		Some(Inliner {
			order,
			columns,
			policy,
			write_sets,
			depth: 0,
			budget: None,
		}),
	)
}

fn build_inner(
	mir: &MIR,
	id: FunctionId,
	inliner: Option<Inliner<'_>>,
) -> Function {
	let function = mir.function(id);
	let code = function.code().expect("a defined function");
	let params = mir.signatures.params(function.signature).len();
	let root_writes = WriteSets::compute(
		&code.body,
		code.root,
		code.locals.len(),
		&mir.signatures,
	);
	let mut builder = Builder {
		mir,
		function: Function::new(),
		frame: Frame {
			id,
			body: &code.body,
			bindings: Vec::with_capacity(code.locals.len()),
			saved: Vec::new(),
			labels: vec![None; code.label_count as usize],
			return_target: None,
		},
		root_writes,
		built: Vec::new(),
		sequence: Vec::new(),
		cases: Vec::new(),
		open: Vec::new(),
		pool: Vec::new(),
		facts: Facts::default(),
		inliner,
	};
	for (index, local) in code.locals.iter().enumerate() {
		let ty = scalar(local.ty);
		let kind = if index < params {
			NodeKind::Param(index as u32)
		} else {
			match ty {
				ScalarType::I32 | ScalarType::I64 => NodeKind::Int(0),
				ScalarType::F32 | ScalarType::F64 => NodeKind::Float(0),
				// No leaf is a vector: zero splatted.
				ScalarType::V128 => {
					let zero = builder
						.function
						.node(NodeKind::Int(0), ScalarType::I32);
					NodeKind::Splat(crate::mir::Shape::I32x4, zero)
				}
			}
		};
		let node = builder.function.node(kind, ty);
		builder.frame.bindings.push(node);
	}
	match builder.expr(code.root) {
		Ok(()) => {
			let values = builder.function.push_operands(&builder.built);
			builder.effect(Effect::Return { values });
		}
		Err(BuildHalt::Diverged) => {}
		Err(BuildHalt::BudgetExceeded) => {
			unreachable!("top-level build has no speculation budget")
		}
	}
	builder.built.clear();
	builder.function.root = builder.close_region(RegionKind::Arm, 0);
	builder.function
}

struct Frame<'a> {
	id: FunctionId,
	body: &'a mir::Body,
	/// Per MIR local, its current value.
	bindings: Vec<NodeId>,
	/// The write sets' values at the start of the constructs whose arms are
	/// being built, restored before each arm.
	saved: Vec<NodeId>,
	labels: Vec<Option<Label>>,
	/// Exit join for `Return` when building an inlined callee; `None` at
	/// top level.
	return_target: Option<JoinId>,
}

struct Builder<'a> {
	mir: &'a MIR,
	function: Function,
	frame: Frame<'a>,
	/// Local write sets for the root function being built; dropped when
	/// building finishes so the unoptimized root never enters `WriteSetCache`.
	root_writes: WriteSets,
	/// The scalars of the expressions being built.
	built: Vec<NodeId>,
	/// The statements of the regions being built, innermost last.
	sequence: Vec<super::EffectId>,
	/// The cases of the switches being built, with their arms.
	cases: Vec<(i64, Arm)>,
	/// The joins being built, innermost last; they close in that order.
	open: Vec<OpenJoin>,
	/// Row buffers of closed joins, for the next ones.
	pool: Vec<Vec<NodeId>>,
	/// Scoped path facts established by dominating branches and guards.
	facts: Facts,
	/// Optional on-the-fly inliner state.
	inliner: Option<Inliner<'a>>,
}

#[derive(Clone, Copy)]
enum Label {
	Block {
		exit: JoinId,
		writes: Run,
	},
	Loop {
		header: JoinId,
		exit: JoinId,
		writes: Run,
	},
}

struct OpenJoin {
	join: JoinId,
	rows: Vec<NodeId>,
	edges: u32,
}

impl OpenJoin {
	/// Give the join the row `values`, for one more edge. Returns its
	/// index.
	fn push_row(&mut self, values: impl IntoIterator<Item = NodeId>) -> u32 {
		self.rows.extend(values);
		self.edges += 1;
		self.edges - 1
	}
}

/// An arm of an `if` or a switch, built but not yet closed as a region.
/// Its exit is not needed until then: only the branch closing the arm reads
/// it, so a construct opens its exit join once it knows it needs one.
struct Arm {
	/// Its effects, still on the builder's sequence.
	effects: Range<usize>,
	/// Its row of the exit if it falls through: the bindings of the
	/// construct's writes, then its results.
	row: Option<SmallVec<[NodeId; 4]>>,
}

/// A row of a join: the bindings of the construct's written `locals`, then
/// the `results` built for it.
fn row<'a>(
	locals: &'a [LocalIndex],
	bindings: &'a [NodeId],
	results: &'a [NodeId],
) -> impl Iterator<Item = NodeId> + 'a {
	locals
		.iter()
		.map(|&local| bindings[usize::from(local)])
		.chain(results.iter().copied())
}

impl Arm {
	/// It ran no effect and falls through: it is only values.
	fn is_pure(&self) -> bool {
		self.effects.is_empty() && self.row.is_some()
	}

	/// The arm as a region of `function`: its effects, read from the
	/// builder's `sequence`, then a branch to `exit` with its row if it
	/// falls through. The construct takes its arms' effects off the
	/// sequence once all are closed.
	fn close(
		&self,
		function: &mut Function,
		sequence: &[super::EffectId],
		exit: &mut OpenJoin,
	) -> RegionId {
		let first = function.sequence.len();
		function
			.sequence
			.extend_from_slice(&sequence[self.effects.clone()]);
		if let Some(row) = &self.row {
			let row = exit.push_row(row.iter().copied());
			let branch = function.push_effect(Effect::Branch {
				join: exit.join,
				row,
			});
			function.sequence.push(branch);
		}
		let effects = Run::of(first, function.sequence.len());
		function.push_region(RegionKind::Arm, effects)
	}
}

impl Builder<'_> {
	fn effect(&mut self, effect: Effect) -> super::EffectId {
		let id = self.function.push_effect(effect);
		self.sequence.push(id);
		id
	}

	/// Push result `index` of `effect`.
	fn result(&mut self, effect: super::EffectId, index: u32, ty: ScalarType) {
		let node = self.function.push(NodeKind::Result { effect, index }, ty);
		self.built.push(node);
	}

	fn value(&mut self, kind: NodeKind, ty: ValueType) {
		let node = self.function.node(kind, scalar(ty));
		self.built.push(node);
	}

	/// Push `node`, substituting an exact known integer fact if one dominates
	/// the current point.
	fn push_refined(&mut self, node: NodeId) {
		let node = self.facts.simplify(&mut self.function, node);
		self.built.push(node);
	}

	/// The statements pushed since `start` as a region.
	fn close_region(&mut self, kind: RegionKind, start: usize) -> RegionId {
		let first = self.function.sequence.len();
		self.function.sequence.extend(self.sequence.drain(start..));
		self.push_region(kind, Run::of(first, self.function.sequence.len()))
	}

	fn push_region(&mut self, kind: RegionKind, effects: Run) -> RegionId {
		self.function.push_region(kind, effects)
	}

	fn pop(&mut self) -> NodeId {
		self.built.pop().expect("a built value")
	}

	fn checkpoint(&self) -> BuilderCheckpoint {
		BuilderCheckpoint {
			function: self.function.checkpoint(),
			built: self.built.len(),
			sequence: self.sequence.len(),
			cases: self.cases.len(),
			open: self.open.len(),
			facts: self.facts.mark(),
		}
	}

	fn rollback(&mut self, mark: BuilderCheckpoint) {
		self.function.rollback(mark.function);
		self.built.truncate(mark.built);
		self.sequence.truncate(mark.sequence);
		self.cases.truncate(mark.cases);
		for mut open in self.open.drain(mark.open..) {
			open.rows.clear();
			self.pool.push(open.rows);
		}
		self.facts.truncate(mark.facts);
	}

	fn current_writes(&self) -> &WriteSets {
		writes_for(&self.inliner, &self.root_writes, &self.frame)
	}

	fn check_budget(&self) -> Result<(), BuildHalt> {
		if let Some(inliner) = &self.inliner
			&& let Some(budget) = inliner.budget
			&& self.function.added_cost_since(&budget.mark) > budget.limit
		{
			return Err(BuildHalt::BudgetExceeded);
		}
		Ok(())
	}

	/// Build each of `exprs`, keeping their scalars; halts on the first
	/// divergence or budget abort.
	fn exprs(&mut self, exprs: &[ExprId]) -> Result<(), BuildHalt> {
		for &expr in exprs {
			self.expr(expr)?;
		}
		Ok(())
	}

	fn list(&mut self, list: ExprList) -> Result<(), BuildHalt> {
		let body = self.frame.body;
		self.exprs(body.list(list))
	}

	/// Build `statements`, keeping only the last one's scalars.
	fn statements(&mut self, statements: ExprList) -> Result<(), BuildHalt> {
		let statements = self.frame.body.list(statements);
		for (index, &statement) in statements.iter().enumerate() {
			let base = self.built.len();
			self.expr(statement)?;
			if index + 1 < statements.len() {
				self.built.truncate(base);
			}
		}
		Ok(())
	}

	/// Build `expr`, pushing its scalars onto `built`.
	fn expr(&mut self, expr: ExprId) -> Result<(), BuildHalt> {
		self.check_budget()?;
		let ty = self.frame.body.ty(expr);
		match self.frame.body.kind(expr) {
			ExprKind::Noop => Ok(()),
			ExprKind::Unreachable => {
				self.effect(Effect::Unreachable);
				Err(BuildHalt::Diverged)
			}
			ExprKind::Int { value } => {
				// One value per bit pattern, so an `I32`'s numbers equal.
				let value = match scalar(ty) {
					ScalarType::I32 => i64::from(value as i32),
					_ => value,
				};
				self.value(NodeKind::Int(value), ty);
				Ok(())
			}
			ExprKind::Float { value } => {
				let bits = match scalar(ty) {
					ScalarType::F32 => u64::from((value as f32).to_bits()),
					_ => value.to_bits(),
				};
				self.value(NodeKind::Float(bits), ty);
				Ok(())
			}

			ExprKind::LocalGet { local } => {
				self.push_refined(self.frame.bindings[usize::from(local)]);
				Ok(())
			}
			ExprKind::LocalSet { local, value } => {
				self.expr(value)?;
				self.frame.bindings[usize::from(local)] = self.pop();
				Ok(())
			}
			ExprKind::Values { values } => self.list(values),
			ExprKind::SetLocals { targets, value } => {
				let base = self.built.len();
				self.expr(value)?;
				let targets = self.frame.body.targets(targets);
				for (&target, &value) in targets.iter().zip(&self.built[base..])
				{
					if let Some(local) = target {
						self.frame.bindings[usize::from(local)] = value;
					}
				}
				self.built.truncate(base);
				Ok(())
			}
			ExprKind::Global { id } => {
				let effect = self.effect(Effect::GlobalGet(id));
				self.result(effect, 0, scalar(ty));
				Ok(())
			}
			ExprKind::GlobalSet { id, value } => {
				self.expr(value)?;
				let value = self.pop();
				self.effect(Effect::GlobalSet(id, value));
				Ok(())
			}

			ExprKind::Unary { op, value } => {
				self.expr(value)?;
				let value = self.pop();
				if op == UnaryOp::Eqz
					&& self.facts.truthiness(&self.function, value)
						== Some(true)
				{
					self.value(NodeKind::Int(0), ty);
				} else {
					let node = self.function.fold_unary(op, value, scalar(ty));
					self.push_refined(node);
				}
				Ok(())
			}
			ExprKind::Binary { op, lhs, rhs } => {
				self.exprs(&[lhs, rhs])?;
				let rhs = self.pop();
				let lhs = self.pop();
				if op.can_trap() {
					if let Some(folded) = self.function.fold_trapping_binary(
						op,
						lhs,
						rhs,
						scalar(ty),
					) {
						self.push_refined(folded);
					} else {
						let op = TrappingOp::Binary(op, lhs, rhs);
						let effect = self.effect(Effect::Trapping(op));
						self.result(effect, 0, scalar(ty));
					}
				} else {
					let node =
						self.function.fold_binary(op, lhs, rhs, scalar(ty));
					self.push_refined(node);
				}
				Ok(())
			}
			ExprKind::Compare { op, lhs, rhs } => {
				self.exprs(&[lhs, rhs])?;
				let rhs = self.pop();
				let lhs = self.pop();
				if let Some(folded) =
					self.facts.eval_compare(&self.function, op, lhs, rhs)
				{
					self.value(NodeKind::Int(i64::from(folded)), ty);
				} else {
					let node = self.function.fold_compare(op, lhs, rhs);
					self.push_refined(node);
				}
				Ok(())
			}
			ExprKind::SimdUnary { op, value } => {
				self.expr(value)?;
				let value = self.pop();
				self.value(NodeKind::SimdUnary(op, value), ty);
				Ok(())
			}
			ExprKind::SimdBinary { op, lhs, rhs } => {
				self.exprs(&[lhs, rhs])?;
				let rhs = self.pop();
				let lhs = self.pop();
				self.value(NodeKind::SimdBinary(op, lhs, rhs), ty);
				Ok(())
			}
			ExprKind::Splat { shape, value } => {
				self.expr(value)?;
				let value = self.pop();
				self.value(NodeKind::Splat(shape, value), ty);
				Ok(())
			}
			ExprKind::ExtractLane { read, lane, vector } => {
				self.expr(vector)?;
				let vector = self.pop();
				let node = self.function.fold_extract_lane(
					read,
					lane,
					vector,
					scalar(ty),
				);
				self.push_refined(node);
				Ok(())
			}
			ExprKind::ReplaceLane {
				shape,
				lane,
				vector,
				value,
			} => {
				self.expr(vector)?;
				self.expr(value)?;
				let value = self.pop();
				let vector = self.pop();
				self.value(
					NodeKind::ReplaceLane(shape, lane, vector, value),
					ty,
				);
				Ok(())
			}
			ExprKind::VectorNew { shape, lanes } => {
				let base = self.built.len();
				self.list(lanes)?;
				let lanes: SmallVec<[NodeId; 16]> =
					self.built.drain(base..).collect();
				let node =
					self.function.fold_vector_new(shape, &lanes, scalar(ty));
				self.built.push(node);
				Ok(())
			}
			ExprKind::Convert { op, value } => {
				self.expr(value)?;
				let value = self.pop();
				if op.can_trap() {
					if let Some(folded) = self.function.fold_trapping_convert(
						op,
						value,
						scalar(ty),
					) {
						self.push_refined(folded);
					} else {
						let op = TrappingOp::Convert(op, value);
						let effect = self.effect(Effect::Trapping(op));
						self.result(effect, 0, scalar(ty));
					}
				} else {
					let node =
						self.function.fold_convert(op, value, scalar(ty));
					self.push_refined(node);
				}
				Ok(())
			}

			ExprKind::Sequence { statements } => self.statements(statements),
			ExprKind::Block { label, statements } => {
				self.block(expr, label, statements, ty)
			}
			ExprKind::Loop {
				label, entry, body, ..
			} => self.lp(expr, label, entry, body, ty),
			ExprKind::Break { label, value } => {
				let base = self.built.len();
				if let Some(value) = value {
					self.expr(value)?;
				}
				let (join, writes) = match self.frame.labels[usize::from(label)]
				{
					Some(Label::Block { exit, writes })
					| Some(Label::Loop { exit, writes, .. }) => (exit, writes),
					None => unreachable!("a break outside its label's owner"),
				};
				let row = self.add_row(join, writes, base);
				self.built.truncate(base);
				self.effect(Effect::Branch { join, row });
				Err(BuildHalt::Diverged)
			}
			ExprKind::Continue { label, value } => {
				let base = self.built.len();
				if let Some(value) = value {
					self.expr(value)?;
				}
				let Some(Label::Loop { header, writes, .. }) =
					self.frame.labels[usize::from(label)]
				else {
					unreachable!("a continue of a block's label")
				};
				let row = self.add_header_row(header, writes, base);
				self.built.truncate(base);
				self.effect(Effect::Branch { join: header, row });
				Err(BuildHalt::Diverged)
			}
			ExprKind::Return { value } => {
				let base = self.built.len();
				if let Some(value) = value {
					self.expr(value)?;
				}
				if let Some(exit) = self.frame.return_target {
					let row = self.add_row(exit, Run::EMPTY, base);
					self.built.truncate(base);
					self.effect(Effect::Branch { join: exit, row });
				} else {
					let values =
						self.function.push_operands(&self.built[base..]);
					self.built.truncate(base);
					self.effect(Effect::Return { values });
				}
				Err(BuildHalt::Diverged)
			}
			ExprKind::IfElse {
				condition,
				then,
				otherwise,
			} => self.if_else(expr, condition, then, otherwise, ty),
			ExprKind::Switch {
				selector,
				cases,
				default,
			} => self.switch(expr, selector, cases, default, ty),

			ExprKind::Call { function, args } => self.call(function, args, ty),
			ExprKind::Drop { value } => {
				let base = self.built.len();
				self.expr(value)?;
				self.built.truncate(base);
				Ok(())
			}

			ExprKind::DataEnd { memory } => {
				self.value(NodeKind::DataEnd(memory), ty);
				Ok(())
			}
			ExprKind::MemoryIndex { memory } => {
				self.value(NodeKind::MemoryIndex(memory), ty);
				Ok(())
			}
			ExprKind::MemorySize { memory } => {
				let effect = self.effect(Effect::MemorySize(memory));
				self.result(effect, 0, scalar(ty));
				Ok(())
			}
			ExprKind::MemoryGrow { memory, delta } => {
				self.expr(delta)?;
				let delta = self.pop();
				let effect = self.effect(Effect::MemoryGrow(memory, delta));
				self.result(effect, 0, scalar(ty));
				Ok(())
			}
			ExprKind::MemoryFill {
				memory,
				dst,
				value,
				len,
			} => {
				self.exprs(&[dst, value, len])?;
				let len = self.pop();
				let value = self.pop();
				let dst = self.pop();
				self.effect(Effect::MemoryFill {
					memory,
					dst,
					value,
					len,
				});
				Ok(())
			}
			ExprKind::MemoryCopy {
				dst_memory,
				src_memory,
				dst,
				src,
				len,
			} => {
				self.exprs(&[dst, src, len])?;
				let len = self.pop();
				let src = self.pop();
				let dst = self.pop();
				self.effect(Effect::MemoryCopy {
					dst_memory,
					src_memory,
					dst,
					src,
					len,
				});
				Ok(())
			}
			ExprKind::PointerLoad {
				pointer,
				offset,
				memory,
				access,
			} => {
				self.expr(pointer)?;
				let address = self.pop();
				let effect = self.effect(Effect::Load {
					address,
					offset,
					memory,
					access,
				});
				self.result(effect, 0, scalar(ty));
				Ok(())
			}
			ExprKind::PointerStore {
				pointer,
				value,
				offset,
				memory,
				access,
			} => {
				self.exprs(&[pointer, value])?;
				let value = self.pop();
				let address = self.pop();
				self.effect(Effect::Store {
					address,
					value,
					offset,
					memory,
					access,
				});
				Ok(())
			}
			ExprKind::StaticPointer { entry, offset } => {
				self.value(NodeKind::StaticPointer { entry, offset }, ty);
				Ok(())
			}
		}
	}

	fn call(
		&mut self,
		function: FunctionId,
		args: ExprList,
		ty: ValueType,
	) -> Result<(), BuildHalt> {
		let base = self.built.len();
		self.list(args)?;
		let decision = self.inliner.as_ref().map(|inliner| {
			inliner.columns.decide(
				self.mir,
				inliner.order,
				inliner.policy,
				self.frame.id,
				function,
			)
		});
		match decision {
			Some(InlineDecision::Always) => {
				let arg_nodes: SmallVec<[NodeId; 8]> =
					self.built.drain(base..).collect();
				return self.inline_call(function, &arg_nodes, ty);
			}
			Some(InlineDecision::Speculate { budget }) => {
				let depth = self.inliner.as_ref().unwrap().depth;
				let has_const_arg = self.built[base..].iter().any(|&node| {
					let node = self.function.resolve(node);
					matches!(
						self.function.kind(node),
						NodeKind::Int(_) | NodeKind::Float(_)
					)
				});
				if has_const_arg && depth < MAX_SPECULATIVE_DEPTH {
					let arg_nodes: SmallVec<[NodeId; 8]> =
						self.built.drain(base..).collect();
					let checkpoint = self.checkpoint();
					let outer_budget = self.inliner.as_ref().unwrap().budget;
					let limit = match outer_budget {
						Some(outer) => budget.min(outer.limit.saturating_sub(
							self.function.added_cost_since(&outer.mark),
						)),
						None => budget,
					};
					self.inliner.as_mut().unwrap().budget =
						Some(SpeculationBudget {
							mark: checkpoint.function,
							limit,
						});
					let attempt = self.inline_call(function, &arg_nodes, ty);
					self.inliner.as_mut().unwrap().budget = outer_budget;
					match attempt {
						Ok(()) => return Ok(()),
						Err(BuildHalt::Diverged) => {
							return Err(BuildHalt::Diverged);
						}
						Err(BuildHalt::BudgetExceeded) => {
							self.rollback(checkpoint);
							// Restore args for the fallback `Effect::Call`.
							self.built.extend_from_slice(&arg_nodes);
						}
					}
				}
			}
			Some(InlineDecision::Never) | None => {}
		}
		let args = self.function.push_operands(&self.built[base..]);
		self.built.truncate(base);
		let effect = self.effect(Effect::Call { function, args });
		let mir = self.mir;
		for (index, &result) in scalars(mir, ty).iter().enumerate() {
			self.result(effect, index as u32, scalar(result));
		}
		if ty == ValueType::Never {
			Err(BuildHalt::Diverged)
		} else {
			Ok(())
		}
	}

	fn inline_call(
		&mut self,
		callee: FunctionId,
		args: &[NodeId],
		ty: ValueType,
	) -> Result<(), BuildHalt> {
		let function = self.mir.function(callee);
		let code = function.code().expect("inlined callee has code");
		let params = self.mir.signatures.params(function.signature).len();
		debug_assert_eq!(args.len(), params);

		let result_count = scalars(self.mir, ty).len();
		let exit = self.open_join(Run::EMPTY, result_count);
		let start = self.sequence.len();
		let base = self.built.len();
		let facts_mark = self.facts.mark();

		let mut callee_bindings = Vec::with_capacity(code.locals.len());
		callee_bindings.extend_from_slice(args);
		for local in &code.locals[params..] {
			let ty = scalar(local.ty);
			let kind = match ty {
				ScalarType::I32 | ScalarType::I64 => NodeKind::Int(0),
				ScalarType::F32 | ScalarType::F64 => NodeKind::Float(0),
				ScalarType::V128 => {
					let zero =
						self.function.node(NodeKind::Int(0), ScalarType::I32);
					NodeKind::Splat(crate::mir::Shape::I32x4, zero)
				}
			};
			callee_bindings.push(self.function.node(kind, ty));
		}

		if let Some(inliner) = &mut self.inliner {
			inliner.write_sets.ensure(self.mir, callee);
		}
		let callee_frame = Frame {
			id: callee,
			body: &code.body,
			bindings: callee_bindings,
			saved: Vec::new(),
			labels: vec![None; code.label_count as usize],
			return_target: Some(exit),
		};

		let caller_frame = std::mem::replace(&mut self.frame, callee_frame);
		if let Some(inliner) = &mut self.inliner {
			inliner.depth += 1;
		}
		let result = self.expr(code.root);
		if let Some(inliner) = &mut self.inliner {
			inliner.depth -= 1;
		}
		self.frame = caller_frame;

		match result {
			Ok(()) => {
				let row = self.add_row(exit, Run::EMPTY, base);
				self.effect(Effect::Branch { join: exit, row });
			}
			Err(BuildHalt::Diverged) => {}
			Err(BuildHalt::BudgetExceeded) => {
				return Err(BuildHalt::BudgetExceeded);
			}
		}
		self.facts.truncate(facts_mark);
		self.built.truncate(base);
		let region = self.close_region(RegionKind::Block { exit }, start);
		self.effect(Effect::Region(region));
		let live = self.close_join(exit, Run::EMPTY);
		self.check_budget()?;
		if live {
			Ok(())
		} else {
			Err(BuildHalt::Diverged)
		}
	}

	fn block(
		&mut self,
		expr: ExprId,
		label: LabelId,
		statements: ExprList,
		ty: ValueType,
	) -> Result<(), BuildHalt> {
		let writes = self.current_writes().of(expr);
		let exit = self.open_join(writes, scalars(self.mir, ty).len());
		self.frame.labels[usize::from(label)] =
			Some(Label::Block { exit, writes });
		let start = self.sequence.len();
		let base = self.built.len();
		let facts_mark = self.facts.mark();
		match self.statements(statements) {
			Ok(()) => {
				let row = self.add_row(exit, writes, base);
				self.effect(Effect::Branch { join: exit, row });
			}
			Err(BuildHalt::Diverged) => {}
			Err(BuildHalt::BudgetExceeded) => {
				return Err(BuildHalt::BudgetExceeded);
			}
		}
		self.facts.truncate(facts_mark);
		self.built.truncate(base);
		let region = self.close_region(RegionKind::Block { exit }, start);
		self.effect(Effect::Region(region));
		if self.close_join(exit, writes) {
			Ok(())
		} else {
			Err(BuildHalt::Diverged)
		}
	}

	/// A loop's header has a column per local its subtree writes, its
	/// parameter locals first: the entry's values come in on its first row,
	/// the body's and each `Continue`'s on the back edges, and every other
	/// local's binding with them. Each column gets a placeholder phi before
	/// the body is built, since the body reads them before the back edges
	/// exist; once they do, a placeholder whose rows are itself or one value
	/// is that value.
	fn lp(
		&mut self,
		expr: ExprId,
		label: LabelId,
		entry: ExprId,
		body: ExprId,
		ty: ValueType,
	) -> Result<(), BuildHalt> {
		let base = self.built.len();
		self.expr(entry)?;
		let writes = self.current_writes().of(expr);
		let exit = self.open_join(writes, scalars(self.mir, ty).len());
		let header = self.open_join(writes, 0);
		self.add_header_row(header, writes, base);
		self.built.truncate(base);
		let placeholders = self.function.kinds.len();
		let Self {
			function,
			frame,
			inliner,
			root_writes,
			..
		} = self;
		let sets = writes_for(inliner, root_writes, frame);
		for (column, &local) in sets.locals[writes.range()].iter().enumerate() {
			let ty = function.ty(frame.bindings[usize::from(local)]);
			let phi = NodeKind::Phi {
				join: header,
				column: column as u32,
			};
			frame.bindings[usize::from(local)] = function.push(phi, ty);
		}
		self.frame.labels[usize::from(label)] = Some(Label::Loop {
			header,
			exit,
			writes,
		});
		let start = self.sequence.len();
		let facts_mark = self.facts.mark();
		// The body's value is the next iteration's parameters.
		match self.expr(body) {
			Ok(()) => {
				let row = self.add_header_row(header, writes, base);
				self.effect(Effect::Branch { join: header, row });
			}
			Err(BuildHalt::Diverged) => {}
			Err(BuildHalt::BudgetExceeded) => {
				return Err(BuildHalt::BudgetExceeded);
			}
		}
		self.facts.truncate(facts_mark);
		self.built.truncate(base);
		let region =
			self.close_region(RegionKind::Loop { header, exit }, start);
		self.effect(Effect::Region(region));
		self.close_header(header, placeholders);
		if self.close_join(exit, writes) {
			Ok(())
		} else {
			Err(BuildHalt::Diverged)
		}
	}

	fn if_else(
		&mut self,
		expr: ExprId,
		condition: ExprId,
		then: ExprId,
		otherwise: Option<ExprId>,
		ty: ValueType,
	) -> Result<(), BuildHalt> {
		self.expr(condition)?;
		let condition = self.pop();
		if let Some(taken) = self.facts.truthiness(&self.function, condition) {
			return if taken {
				self.expr(then)
			} else if let Some(otherwise) = otherwise {
				self.expr(otherwise)
			} else {
				Ok(())
			};
		}
		let writes = self.current_writes().of(expr);
		let saved = self.save(writes);
		let facts_mark = self.facts.mark();

		self.facts.assume_truthy(&self.function, condition);
		let then = self.build_arm(Some(then), writes)?;
		self.facts.truncate(facts_mark);

		self.restore(writes, saved);
		self.facts.assume_falsy(&self.function, condition);
		let otherwise = self.build_arm(otherwise, writes)?;
		self.facts.truncate(facts_mark);

		self.frame.saved.truncate(saved);
		if then.is_pure()
			&& otherwise.is_pure()
			&& let Some(values) =
				self.fold_boolean_if(condition, &then, &otherwise)
		{
			self.sequence.truncate(then.effects.start);
			self.bind(&values, writes);
			return Ok(());
		}
		let then_live = then.row.is_some();
		let else_live = otherwise.row.is_some();
		let exit = self.open_join(writes, scalars(self.mir, ty).len());
		let Self {
			function,
			sequence,
			open,
			..
		} = self;
		let join = open.last_mut().expect("the exit just opened");
		let start = then.effects.start;
		let then = then.close(function, sequence, join);
		let otherwise = otherwise.close(function, sequence, join);
		self.sequence.truncate(start);
		let region = self.push_region(
			RegionKind::If {
				condition,
				then,
				otherwise,
				exit,
			},
			Run::EMPTY,
		);
		self.effect(Effect::Region(region));
		let live = self.close_join(exit, writes);
		if live {
			match (then_live, else_live) {
				(false, true) => {
					self.facts.assume_falsy(&self.function, condition);
				}
				(true, false) => {
					self.facts.assume_truthy(&self.function, condition);
				}
				_ => {}
			}
		}
		if live {
			Ok(())
		} else {
			Err(BuildHalt::Diverged)
		}
	}

	/// Build `expr` (`None`: an absent `else`) as an arm, leaving its
	/// effects on the sequence for [`Self::close_arm`].
	fn build_arm(
		&mut self,
		expr: Option<ExprId>,
		writes: Run,
	) -> Result<Arm, BuildHalt> {
		let start = self.sequence.len();
		let base = self.built.len();
		let falls_through = match expr {
			Some(expr) => match self.expr(expr) {
				Ok(()) => true,
				Err(BuildHalt::Diverged) => false,
				Err(BuildHalt::BudgetExceeded) => {
					return Err(BuildHalt::BudgetExceeded);
				}
			},
			None => true,
		};
		let row = falls_through.then(|| {
			row(
				&self.current_writes().locals[writes.range()],
				&self.frame.bindings,
				&self.built[base..],
			)
			.collect()
		});
		self.built.truncate(base);
		Ok(Arm {
			effects: start..self.sequence.len(),
			row,
		})
	}

	/// The values of an `if` on `condition` whose arms ran no effect and
	/// fell through with rows `then` and `otherwise`, when each column is a
	/// boolean function of the condition: equal rows, or one row a 0/1
	/// constant and the other a boolean. Both rows are computed whichever
	/// way the condition goes, which is safe as nothing in them can trap or
	/// act. A row was built under its arm's facts, and each formula reads
	/// it only where that arm would run. `None` keeps the `if`.
	fn fold_boolean_if(
		&mut self,
		condition: NodeId,
		then: &Arm,
		otherwise: &Arm,
	) -> Option<SmallVec<[NodeId; 4]>> {
		let (Some(then), Some(otherwise)) = (&then.row, &otherwise.row) else {
			return None;
		};
		let graph = &mut self.function;
		let i32 = ScalarType::I32;
		let condition = graph.resolve(condition);
		let taken = if graph.is_bool(condition) {
			condition
		} else {
			let zero = graph.node(NodeKind::Int(0), i32);
			graph.fold_compare(CompareOp::Ne, condition, zero)
		};
		let mut values = SmallVec::new();
		for (&then, &otherwise) in then.iter().zip(otherwise.iter()) {
			let then = graph.resolve(then);
			let otherwise = graph.resolve(otherwise);
			let constant = |node| match graph.kind(node) {
				NodeKind::Int(value @ (0 | 1)) if graph.ty(node) == i32 => {
					Some(value)
				}
				_ => None,
			};
			let value = if then == otherwise {
				then
			} else {
				match (constant(then), constant(otherwise)) {
					(Some(1), Some(0)) => taken,
					(Some(0), Some(1)) => {
						graph.fold_unary(UnaryOp::Eqz, taken, i32)
					}
					// `c || e`, and `!c && e`.
					(Some(1), None) if graph.is_bool(otherwise) => {
						graph.fold_binary(BinaryOp::Or, taken, otherwise, i32)
					}
					(Some(0), None) if graph.is_bool(otherwise) => {
						let not = graph.fold_unary(UnaryOp::Eqz, taken, i32);
						graph.fold_binary(BinaryOp::And, not, otherwise, i32)
					}
					// `c && t`, and `!c || t`.
					(None, Some(0)) if graph.is_bool(then) => {
						graph.fold_binary(BinaryOp::And, taken, then, i32)
					}
					(None, Some(1)) if graph.is_bool(then) => {
						let not = graph.fold_unary(UnaryOp::Eqz, taken, i32);
						graph.fold_binary(BinaryOp::Or, not, then, i32)
					}
					_ => return None,
				}
			};
			values.push(value);
		}
		Some(values)
	}

	/// A construct's joined `values` with no join: the locals of `writes`
	/// take the first, and the rest are pushed as results.
	fn bind(&mut self, values: &[NodeId], writes: Run) {
		let (locals, results) = values.split_at(writes.len());
		let Self {
			frame,
			inliner,
			root_writes,
			built,
			..
		} = self;
		let sets = writes_for(inliner, root_writes, frame);
		for (&local, &value) in sets.locals[writes.range()].iter().zip(locals) {
			frame.bindings[usize::from(local)] = value;
		}
		built.extend_from_slice(results);
	}

	fn switch(
		&mut self,
		expr: ExprId,
		selector: ExprId,
		cases: mir::CaseList,
		default: Option<ExprId>,
		ty: ValueType,
	) -> Result<(), BuildHalt> {
		self.expr(selector)?;
		let selector = self.pop();
		let selector = self.facts.simplify(&mut self.function, selector);
		let selector_resolved = self.function.resolve(selector);
		if let NodeKind::Int(value) = self.function.kind(selector_resolved) {
			let selector_ty = self.function.ty(selector_resolved);
			let target = self
				.frame
				.body
				.cases(cases)
				.iter()
				.find(|case| {
					let case_val = match selector_ty {
						ScalarType::I32 => i64::from(case.value as i32),
						_ => case.value,
					};
					case_val == value
				})
				.map(|case| case.body)
				.or(default);
			return match target {
				Some(body) => self.expr(body),
				None => {
					self.effect(Effect::Unreachable);
					Err(BuildHalt::Diverged)
				}
			};
		}
		// Prune cases ruled out by dominating facts (`Ne(c)` or intervals).
		let selector_range = self.facts.range_of(&self.function, selector);
		let mut feasible = Cardinality::None;
		for case in self.frame.body.cases(cases) {
			if self.facts.can_equal_with_range(
				&self.function,
				selector,
				selector_range,
				case.value,
			) {
				feasible.push(*case);
			}
		}
		match feasible {
			Cardinality::None => {
				return match default {
					Some(body) => self.expr(body),
					None => {
						self.effect(Effect::Unreachable);
						Err(BuildHalt::Diverged)
					}
				};
			}
			Cardinality::One(case) if default.is_none() => {
				self.facts.assume_int(&self.function, selector, case.value);
				return self.expr(case.body);
			}
			Cardinality::One(_) | Cardinality::Many => {}
		}

		let writes = self.current_writes().of(expr);
		let saved = self.save(writes);
		let facts_mark = self.facts.mark();
		let first = self.cases.len();
		let start = self.sequence.len();
		let mut live_cases = Cardinality::None;
		for case in self.frame.body.cases(cases) {
			if !self.facts.can_equal_with_range(
				&self.function,
				selector,
				selector_range,
				case.value,
			) {
				continue;
			}
			self.restore(writes, saved);
			self.facts.assume_int(&self.function, selector, case.value);
			let arm = self.build_arm(Some(case.body), writes)?;
			self.facts.truncate(facts_mark);
			if arm.row.is_some() {
				live_cases.push(case.value);
			}
			self.cases.push((case.value, arm));
		}
		let default = match default {
			Some(default) => {
				self.restore(writes, saved);
				for case in self.frame.body.cases(cases) {
					self.facts.assume_ne(&self.function, selector, case.value);
				}
				let arm = self.build_arm(Some(default), writes)?;
				self.facts.truncate(facts_mark);
				if arm.row.is_some() {
					live_cases = Cardinality::Many;
				}
				Some(arm)
			}
			None => None,
		};
		self.frame.saved.truncate(saved);
		let exit = self.open_join(writes, scalars(self.mir, ty).len());
		let Self {
			function,
			sequence,
			open,
			cases: arms,
			..
		} = self;
		let join = open.last_mut().expect("the exit just opened");
		let case_start = function.cases.len();
		for (value, arm) in arms.drain(first..) {
			let region = arm.close(function, sequence, join);
			function.cases.push(Case { value, region });
		}
		let cases = Run::of(case_start, function.cases.len());
		let default = default.map(|arm| arm.close(function, sequence, join));
		self.sequence.truncate(start);
		let region = self.push_region(
			RegionKind::Switch {
				selector,
				cases,
				default,
				exit,
			},
			Run::EMPTY,
		);
		self.effect(Effect::Region(region));
		let live = self.close_join(exit, writes);
		if live && let Cardinality::One(case_val) = live_cases {
			self.facts.assume_int(&self.function, selector, case_val);
		}
		if live {
			Ok(())
		} else {
			Err(BuildHalt::Diverged)
		}
	}

	fn save(&mut self, writes: Run) -> usize {
		let base = self.frame.saved.len();
		let Self {
			frame,
			inliner,
			root_writes,
			..
		} = self;
		let sets = writes_for(inliner, root_writes, frame);
		frame.saved.extend(
			sets.locals[writes.range()]
				.iter()
				.map(|&local| frame.bindings[usize::from(local)]),
		);
		base
	}

	fn restore(&mut self, writes: Run, base: usize) {
		let Self {
			frame,
			inliner,
			root_writes,
			..
		} = self;
		let sets = writes_for(inliner, root_writes, frame);
		for (index, &local) in sets.locals[writes.range()].iter().enumerate() {
			frame.bindings[usize::from(local)] = frame.saved[base + index];
		}
	}

	/// A join over the locals `writes` and `results` scalars of value.
	fn open_join(&mut self, writes: Run, results: usize) -> JoinId {
		let join =
			JoinId::new(u32::try_from(self.function.joins.len()).unwrap());
		let start = self.function.columns.len();
		let Self {
			function,
			frame,
			inliner,
			root_writes,
			pool,
			open,
			..
		} = self;
		let locals =
			&writes_for(inliner, root_writes, frame).locals[writes.range()];
		function
			.columns
			.extend(locals.iter().map(|&local| Column::Local(local)));
		function
			.columns
			.extend((0..results as u32).map(Column::Result));
		function.joins.push(super::Join {
			columns: Run::of(start, function.columns.len()),
			rows: 0,
			edges: 0,
		});
		let rows = pool.pop().unwrap_or_default();
		open.push(OpenJoin {
			join,
			rows,
			edges: 0,
		});
		join
	}

	/// Give `join` a row: the bindings of `writes`, then the scalars built
	/// since `base`. Returns its index.
	fn add_row(&mut self, join: JoinId, writes: Run, base: usize) -> u32 {
		let Self {
			open,
			frame,
			inliner,
			root_writes,
			built,
			..
		} = self;
		let sets = writes_for(inliner, root_writes, frame);
		let open = open
			.iter_mut()
			.rev()
			.find(|open| open.join == join)
			.expect("a branch inside its join's construct");
		open.push_row(row(
			&sets.locals[writes.range()],
			&frame.bindings,
			&built[base..],
		))
	}

	/// Give a loop's `header` a row: the scalars built since `base` for its
	/// parameter locals, the first columns of `writes`, then the bindings of
	/// the rest. Returns its index.
	fn add_header_row(
		&mut self,
		header: JoinId,
		writes: Run,
		base: usize,
	) -> u32 {
		let Self {
			open,
			frame,
			inliner,
			root_writes,
			built,
			..
		} = self;
		let sets = writes_for(inliner, root_writes, frame);
		let open = open
			.iter_mut()
			.rev()
			.find(|open| open.join == header)
			.expect("a continue inside its loop");
		let params = built.len() - base;
		open.push_row(
			built[base..].iter().copied().chain(
				sets.locals[writes.range()][params..]
					.iter()
					.map(|&local| frame.bindings[usize::from(local)]),
			),
		)
	}

	/// Move the innermost open join's rows into the function.
	fn commit(&mut self, join: JoinId) {
		let mut open = self.open.pop().expect("an open join");
		debug_assert!(open.join == join, "joins close innermost first");
		let start = u32::try_from(self.function.rows.len()).unwrap();
		self.function.rows.extend_from_slice(&open.rows);
		let entry = &mut self.function.joins[usize::from(join)];
		entry.rows = start;
		entry.edges = open.edges;
		open.rows.clear();
		self.pool.push(open.rows);
	}

	/// Close `join`: each column is one value if every row has it, else a
	/// phi. The locals of `writes` take their columns' values, and the
	/// result columns' are pushed. False if no edge reaches it.
	fn close_join(&mut self, join: JoinId, writes: Run) -> bool {
		self.commit(join);
		let edges = self.function.edges(join);
		if edges == 0 {
			return false;
		}
		let width = self.function.width(join);
		for column in 0..width {
			let first =
				self.function.resolve(self.function.row(join, 0)[column]);
			let same = (1..edges).all(|row| {
				self.function.resolve(self.function.row(join, row)[column])
					== first
			});
			let value = if same {
				first
			} else {
				let ty = self.function.ty(first);
				let phi = NodeKind::Phi {
					join,
					column: column as u32,
				};
				self.function.push(phi, ty)
			};
			if column < writes.len() {
				let local = self.current_writes().locals
					[writes.start as usize + column];
				self.frame.bindings[usize::from(local)] = value;
			} else {
				self.built.push(value);
			}
		}
		true
	}

	/// Close a loop's header, whose placeholders are the nodes from
	/// `placeholders`, one per column: forward each whose rows are itself
	/// or one value to that value, until none changes.
	fn close_header(&mut self, header: JoinId, placeholders: usize) {
		self.commit(header);
		let edges = self.function.edges(header);
		let width = self.function.width(header);
		loop {
			let mut changed = false;
			for column in 0..width {
				let phi = NodeId::new((placeholders + column) as u32);
				if self.function.resolve(phi) != phi {
					continue;
				}
				let mut value = None;
				let trivial = (0..edges).all(|row| {
					let input = self
						.function
						.resolve(self.function.row(header, row)[column]);
					if input == phi {
						return true;
					}
					match value {
						None => {
							value = Some(input);
							true
						}
						Some(value) => value == input,
					}
				});
				if trivial && let Some(value) = value {
					self.function.node_replacements[usize::from(phi)] = value;
					changed = true;
				}
			}
			if !changed {
				break;
			}
		}
	}
}

/// Per MIR join construct (`Block`, `Loop`, `IfElse`, `Switch`), the locals
/// its subtree writes, each once; a `Loop`'s parameter locals first, in
/// order.
fn writes_for<'a>(
	inliner: &'a Option<Inliner<'_>>,
	root_writes: &'a WriteSets,
	frame: &Frame<'_>,
) -> &'a WriteSets {
	if frame.return_target.is_none() {
		root_writes
	} else {
		inliner
			.as_ref()
			.expect("inlined frame requires inliner")
			.write_sets
			.get(frame.id)
	}
}

struct WriteSets {
	locals: Vec<LocalIndex>,
	/// By `ExprId`; empty for anything but a join construct.
	of: Vec<Run>,
}

impl WriteSets {
	fn compute(
		body: &mir::Body,
		root: ExprId,
		locals: usize,
		signatures: &mir::Signatures,
	) -> Self {
		enum Step {
			Enter(ExprId),
			/// Close a join construct whose writes start at `start` in
			/// `found`.
			Leave(ExprId, usize),
		}
		let mut sets = Self {
			locals: Vec::new(),
			of: vec![Run::EMPTY; body.len()],
		};
		// Every write found inside the constructs being walked; a
		// construct's own are deduplicated in place when it closes, so its
		// parent sees each once.
		let mut found: Vec<LocalIndex> = Vec::new();
		// Per local, the construct that last recorded it, plus one.
		let mut stamps = vec![0u32; locals];
		let mut stack = vec![Step::Enter(root)];
		while let Some(step) = stack.pop() {
			match step {
				Step::Enter(expr) => {
					let mut kind = body.kind(expr);
					if matches!(
						kind,
						ExprKind::Block { .. }
							| ExprKind::Loop { .. }
							| ExprKind::IfElse { .. }
							| ExprKind::Switch { .. }
					) {
						stack.push(Step::Leave(expr, found.len()));
					}
					match kind {
						ExprKind::LocalSet { local, .. } => found.push(local),
						ExprKind::SetLocals { targets, .. } => {
							found.extend(body.targets(targets).iter().flatten())
						}
						// Its own, before its children's: its header's first
						// columns.
						ExprKind::Loop {
							signature, params, ..
						} => {
							let first = u32::from(params);
							let count =
								signatures.params(signature).len() as u32;
							found.extend(
								(first..first + count).map(LocalIndex::new),
							);
						}
						_ => {}
					}
					kind.body_ids_mut(|id| match id {
						mir::body::BodyId::Expr(child) => {
							stack.push(Step::Enter(*child))
						}
						mir::body::BodyId::List(list) => stack.extend(
							body.list(*list).iter().map(|&e| Step::Enter(e)),
						),
						mir::body::BodyId::Cases(cases) => stack.extend(
							body.cases(*cases)
								.iter()
								.map(|case| Step::Enter(case.body)),
						),
						_ => {}
					});
				}
				Step::Leave(expr, start) => {
					let stamp = u32::from(expr) + 1;
					let mut kept = start;
					for index in start..found.len() {
						let local = found[index];
						let seen = &mut stamps[usize::from(local)];
						if *seen != stamp {
							*seen = stamp;
							found[kept] = local;
							kept += 1;
						}
					}
					found.truncate(kept);
					let first = sets.locals.len();
					sets.locals.extend_from_slice(&found[start..]);
					sets.of[usize::from(expr)] =
						Run::of(first, sets.locals.len());
				}
			}
		}
		sets
	}

	fn of(&self, expr: ExprId) -> Run {
		self.of[usize::from(expr)]
	}
}

fn scalar(ty: ValueType) -> ScalarType {
	ScalarType::try_from(ty).expect("a value of one scalar")
}

/// The scalars a value of `ty` is.
fn scalars(mir: &MIR, ty: ValueType) -> &[ValueType] {
	match ty {
		ValueType::Unit | ValueType::Never => &[],
		ValueType::I32 => &[ValueType::I32],
		ValueType::I64 => &[ValueType::I64],
		ValueType::F32 => &[ValueType::F32],
		ValueType::F64 => &[ValueType::F64],
		ValueType::V128 => &[ValueType::V128],
		ValueType::Aggregate { signature } => mir.signatures.results(signature),
	}
}

/// Dominating path facts known at the current point in [`Builder`]'s structured
/// walk. Stored as a scoped stack truncated whenever leaving an arm, block, or
/// loop so facts never leak past a control-flow merge.
///
/// Tracks single-node constant facts (`Eq`, `Ne`, and signed/unsigned ordering
/// bounds against constants) as well as relational comparison implications
/// between two SSA nodes (including operand swaps and strict-to-weak
/// implications).
///
/// Future extension (dedicated BCE pass): difference constraints of the form
/// `x + k < y` with explicit unsigned overflow proofs (e.g. `buf[pos..pos+4]`
/// after `buf.len() - pos >= 4`) and loop induction-variable ranges (`0 <= i <
/// slice.len()`) are intentionally kept out of `opt::build` so wrap-around
/// reasoning stays isolated and self-contained.
#[derive(Default)]
struct Facts {
	entries: Vec<(NodeId, Fact)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
	/// `node == c` (`I32` sign-extended to `i64`).
	Eq(i64),
	/// `node != c` (`I32` sign-extended to `i64`).
	Ne(i64),
	/// `node <op> c` for an integer ordering op (`LtS..=GeU`).
	Bound(CompareOp, i64),
}

/// Whether a scan found zero, exactly one, or multiple items.
enum Cardinality<T> {
	None,
	One(T),
	Many,
}

impl<T> Cardinality<T> {
	fn push(&mut self, value: T) {
		*self = match self {
			Self::None => Self::One(value),
			Self::One(_) | Self::Many => Self::Many,
		};
	}
}

/// Non-empty signed and unsigned integer interval derived by intersecting all
/// active constant facts for one integer SSA node. Always satisfies
/// `s_lo <= s_hi` and `u_lo <= u_hi`.
#[derive(Clone, Copy)]
struct IntRange {
	ty: ScalarType,
	s_lo: i64,
	s_hi: i64,
	u_lo: u64,
	u_hi: u64,
}

impl IntRange {
	fn full(ty: ScalarType) -> Self {
		match ty {
			ScalarType::I32 => Self {
				ty,
				s_lo: i64::from(i32::MIN),
				s_hi: i64::from(i32::MAX),
				u_lo: 0,
				u_hi: u64::from(u32::MAX),
			},
			ScalarType::I64 => Self {
				ty,
				s_lo: i64::MIN,
				s_hi: i64::MAX,
				u_lo: 0,
				u_hi: u64::MAX,
			},
			ScalarType::F32 | ScalarType::F64 | ScalarType::V128 => {
				unreachable!("IntRange requires an integer scalar type")
			}
		}
	}

	fn s_min(self) -> i64 {
		match self.ty {
			ScalarType::I32 => i64::from(i32::MIN),
			ScalarType::I64 => i64::MIN,
			_ => unreachable!(),
		}
	}

	fn s_max(self) -> i64 {
		match self.ty {
			ScalarType::I32 => i64::from(i32::MAX),
			ScalarType::I64 => i64::MAX,
			_ => unreachable!(),
		}
	}

	fn u_max(self) -> u64 {
		match self.ty {
			ScalarType::I32 => u64::from(u32::MAX),
			ScalarType::I64 => u64::MAX,
			_ => unreachable!(),
		}
	}

	/// Narrow the interval with `fact`. Returns `false` if the intersection
	/// becomes empty (contradictory facts on an unreachable path).
	fn apply(&mut self, fact: Fact) -> bool {
		match fact {
			Fact::Eq(c) => {
				self.s_lo = self.s_lo.max(c);
				self.s_hi = self.s_hi.min(c);
				let u = to_unsigned(c, self.ty);
				self.u_lo = self.u_lo.max(u);
				self.u_hi = self.u_hi.min(u);
			}
			Fact::Ne(c) => {
				if self.s_lo == c {
					if self.s_lo == self.s_hi {
						return false;
					}
					self.s_lo += 1;
				}
				if self.s_hi == c {
					self.s_hi -= 1;
				}
				let u = to_unsigned(c, self.ty);
				if self.u_lo == u {
					if self.u_lo == self.u_hi {
						return false;
					}
					self.u_lo += 1;
				}
				if self.u_hi == u {
					self.u_hi -= 1;
				}
			}
			Fact::Bound(op, c) => match op {
				CompareOp::LeS => self.s_hi = self.s_hi.min(c),
				CompareOp::GeS => self.s_lo = self.s_lo.max(c),
				CompareOp::LtS => {
					if c == self.s_min() {
						return false;
					}
					self.s_hi = self.s_hi.min(c - 1);
				}
				CompareOp::GtS => {
					if c == self.s_max() {
						return false;
					}
					self.s_lo = self.s_lo.max(c + 1);
				}
				CompareOp::LeU => {
					self.u_hi = self.u_hi.min(to_unsigned(c, self.ty));
				}
				CompareOp::GeU => {
					self.u_lo = self.u_lo.max(to_unsigned(c, self.ty));
				}
				CompareOp::LtU => {
					let Some(hi) = to_unsigned(c, self.ty).checked_sub(1)
					else {
						return false;
					};
					self.u_hi = self.u_hi.min(hi);
				}
				CompareOp::GtU => {
					let u = to_unsigned(c, self.ty);
					if u == self.u_max() {
						return false;
					}
					self.u_lo = self.u_lo.max(u + 1);
				}
				_ => {}
			},
		}
		if self.s_lo > self.s_hi || self.u_lo > self.u_hi {
			return false;
		}
		// Cross-tighten when either domain stays entirely within the
		// non-negative half `[0, s_max]`.
		if self.s_lo >= 0 {
			self.u_lo = self.u_lo.max(self.s_lo as u64);
			self.u_hi = self.u_hi.min(self.s_hi as u64);
		}
		if self.u_hi <= self.s_max() as u64 {
			self.s_lo = self.s_lo.max(self.u_lo as i64);
			self.s_hi = self.s_hi.min(self.u_hi as i64);
		}
		self.s_lo <= self.s_hi && self.u_lo <= self.u_hi
	}

	fn exact(self) -> Option<i64> {
		if self.s_lo == self.s_hi {
			Some(self.s_lo)
		} else if self.u_lo == self.u_hi {
			Some(canon_int(self.u_lo as i64, self.ty))
		} else {
			None
		}
	}

	fn contains(self, c: i64) -> bool {
		let u = to_unsigned(c, self.ty);
		(self.s_lo..=self.s_hi).contains(&c)
			&& (self.u_lo..=self.u_hi).contains(&u)
	}

	fn eval_compare(self, op: CompareOp, c: i64) -> Option<bool> {
		let u = to_unsigned(c, self.ty);
		match op {
			CompareOp::Eq => {
				if self.exact() == Some(c) {
					Some(true)
				} else if !self.contains(c) {
					Some(false)
				} else {
					None
				}
			}
			CompareOp::Ne => self.eval_compare(CompareOp::Eq, c).map(|b| !b),
			CompareOp::LtS => eval_order(self.s_hi < c, self.s_lo >= c),
			CompareOp::LeS => eval_order(self.s_hi <= c, self.s_lo > c),
			CompareOp::GtS => eval_order(self.s_lo > c, self.s_hi <= c),
			CompareOp::GeS => eval_order(self.s_lo >= c, self.s_hi < c),
			CompareOp::LtU => eval_order(self.u_hi < u, self.u_lo >= u),
			CompareOp::LeU => eval_order(self.u_hi <= u, self.u_lo > u),
			CompareOp::GtU => eval_order(self.u_lo > u, self.u_hi <= u),
			CompareOp::GeU => eval_order(self.u_lo >= u, self.u_hi < u),
			CompareOp::Lt | CompareOp::Le | CompareOp::Gt | CompareOp::Ge => {
				None
			}
		}
	}
}

fn eval_order(always_true: bool, always_false: bool) -> Option<bool> {
	if always_true {
		Some(true)
	} else if always_false {
		Some(false)
	} else {
		None
	}
}

impl Facts {
	fn mark(&self) -> usize {
		self.entries.len()
	}

	fn truncate(&mut self, mark: usize) {
		self.entries.truncate(mark);
	}

	fn assume_int(&mut self, graph: &Function, node: NodeId, value: i64) {
		let node = graph.resolve(node);
		if matches!(graph.kind(node), NodeKind::Int(_)) {
			return;
		}
		let ty = graph.ty(node);
		if !ty.is_integer() {
			return;
		}
		let value = canon_int(value, ty);
		self.entries.push((node, Fact::Eq(value)));
		if value == 0 {
			self.derive_falsy(graph, node);
		} else {
			self.derive_truthy(graph, node);
		}
	}

	fn assume_ne(&mut self, graph: &Function, node: NodeId, value: i64) {
		let node = graph.resolve(node);
		if matches!(graph.kind(node), NodeKind::Int(_)) {
			return;
		}
		let ty = graph.ty(node);
		if !ty.is_integer() {
			return;
		}
		let value = canon_int(value, ty);
		if graph.is_bool(node) {
			if value == 0 {
				self.assume_int(graph, node, 1);
				return;
			}
			if value == 1 {
				self.assume_int(graph, node, 0);
				return;
			}
		}
		self.entries.push((node, Fact::Ne(value)));
		if value == 0 {
			self.derive_truthy(graph, node);
		}
	}

	fn assume_bound(
		&mut self,
		graph: &Function,
		node: NodeId,
		op: CompareOp,
		value: i64,
	) {
		let node = graph.resolve(node);
		if matches!(graph.kind(node), NodeKind::Int(_)) {
			return;
		}
		let ty = graph.ty(node);
		if !ty.is_integer() {
			return;
		}
		let value = canon_int(value, ty);
		match op {
			CompareOp::Eq => self.assume_int(graph, node, value),
			CompareOp::Ne => self.assume_ne(graph, node, value),
			CompareOp::LtS
			| CompareOp::LeS
			| CompareOp::GtS
			| CompareOp::GeS
			| CompareOp::LtU
			| CompareOp::LeU
			| CompareOp::GtU
			| CompareOp::GeU => {
				self.entries.push((node, Fact::Bound(op, value)));
			}
			CompareOp::Lt | CompareOp::Le | CompareOp::Gt | CompareOp::Ge => {}
		}
	}

	fn assume_truthy(&mut self, graph: &Function, node: NodeId) {
		self.assume_ne(graph, node, 0);
	}

	fn assume_falsy(&mut self, graph: &Function, node: NodeId) {
		self.assume_int(graph, node, 0);
	}

	fn derive_truthy(&mut self, graph: &Function, node: NodeId) {
		match graph.kind(node) {
			NodeKind::Unary(UnaryOp::Eqz, inner) => {
				self.assume_int(graph, inner, 0);
			}
			// A true `and` of booleans: both are true.
			NodeKind::Binary(BinaryOp::And, lhs, rhs)
				if graph.is_bool(node) =>
			{
				self.assume_truthy(graph, lhs);
				self.assume_truthy(graph, rhs);
			}
			NodeKind::Compare(op, lhs, rhs) => {
				let lhs = graph.resolve(lhs);
				let rhs = graph.resolve(rhs);
				if let NodeKind::Int(c) = graph.kind(rhs) {
					self.assume_bound(graph, lhs, op, c);
				} else if let NodeKind::Int(c) = graph.kind(lhs) {
					self.assume_bound(graph, rhs, swap_compare(op), c);
				}
			}
			_ => {}
		}
	}

	fn derive_falsy(&mut self, graph: &Function, node: NodeId) {
		match graph.kind(node) {
			NodeKind::Unary(UnaryOp::Eqz, inner) => {
				self.assume_truthy(graph, inner);
			}
			// A false `or` of booleans: both are false.
			NodeKind::Binary(BinaryOp::Or, lhs, rhs) if graph.is_bool(node) => {
				self.assume_falsy(graph, lhs);
				self.assume_falsy(graph, rhs);
			}
			NodeKind::Compare(op, lhs, rhs) => {
				let lhs = graph.resolve(lhs);
				let rhs = graph.resolve(rhs);
				if let Some(inv) = invert_compare(op, graph.ty(lhs)) {
					if let NodeKind::Int(c) = graph.kind(rhs) {
						self.assume_bound(graph, lhs, inv, c);
					} else if let NodeKind::Int(c) = graph.kind(lhs) {
						self.assume_bound(graph, rhs, swap_compare(inv), c);
					}
				}
			}
			_ => {}
		}
	}

	/// Intersect all active constant facts for an integer `node`. Returns
	/// `None` if no facts apply or if the active facts are contradictory.
	fn range_of(&self, graph: &Function, node: NodeId) -> Option<IntRange> {
		if self.entries.is_empty() {
			return None;
		}
		let node = graph.resolve(node);
		let ty = graph.ty(node);
		if !ty.is_integer() {
			return None;
		}
		let mut range = IntRange::full(ty);
		let mut seen = false;
		for &(entry, fact) in &self.entries {
			if entry == node {
				seen = true;
				if !range.apply(fact) {
					return None;
				}
			}
		}
		seen.then_some(range)
	}

	/// Single-scan query for `var <op> c`: intersects `var`'s constant bounds
	/// while checking direct `Ne(c)` exclusions in the same pass.
	fn eval_const_compare(
		&self,
		graph: &Function,
		var: NodeId,
		op: CompareOp,
		c: i64,
	) -> Option<bool> {
		let ty = graph.ty(var);
		if !ty.is_integer() {
			return None;
		}
		let c = canon_int(c, ty);
		let check_eq = matches!(op, CompareOp::Eq | CompareOp::Ne);
		let mut range = IntRange::full(ty);
		let mut seen = false;
		for &(entry, fact) in &self.entries {
			if entry != var {
				continue;
			}
			if check_eq && fact == Fact::Ne(c) {
				return Some(op == CompareOp::Ne);
			}
			seen = true;
			if !range.apply(fact) {
				return None;
			}
		}
		seen.then(|| range.eval_compare(op, c)).flatten()
	}

	fn exact_int(&self, graph: &Function, node: NodeId) -> Option<i64> {
		let node = graph.resolve(node);
		if let NodeKind::Int(v) = graph.kind(node) {
			return Some(v);
		}
		if self.entries.is_empty() {
			return None;
		}
		if let Some(range) = self.range_of(graph, node)
			&& let Some(v) = range.exact()
		{
			return Some(v);
		}
		if let NodeKind::Compare(op, lhs, rhs) = graph.kind(node)
			&& let Some(b) = self.eval_compare(graph, op, lhs, rhs)
		{
			return Some(i64::from(b));
		}
		None
	}

	fn simplify(&self, graph: &mut Function, node: NodeId) -> NodeId {
		if self.entries.is_empty() {
			return node;
		}
		if let Some(v) = self.exact_int(graph, node) {
			return graph.node(NodeKind::Int(v), graph.ty(node));
		}
		node
	}

	fn truthiness(&self, graph: &Function, node: NodeId) -> Option<bool> {
		let node = graph.resolve(node);
		if let NodeKind::Int(v) = graph.kind(node) {
			return Some(v != 0);
		}
		if self.entries.is_empty() {
			return None;
		}
		if let Some(result) =
			self.eval_const_compare(graph, node, CompareOp::Ne, 0)
		{
			return Some(result);
		}
		if let NodeKind::Compare(op, lhs, rhs) = graph.kind(node) {
			return self.eval_compare(graph, op, lhs, rhs);
		}
		None
	}

	fn can_equal_with_range(
		&self,
		graph: &Function,
		node: NodeId,
		range: Option<IntRange>,
		value: i64,
	) -> bool {
		if self.entries.is_empty() {
			return true;
		}
		let node = graph.resolve(node);
		let ty = graph.ty(node);
		if !ty.is_integer() {
			return true;
		}
		let value = canon_int(value, ty);
		if let Some(range) = range
			&& !range.contains(value)
		{
			return false;
		}
		!self
			.entries
			.iter()
			.rev()
			.any(|&(entry, fact)| entry == node && fact == Fact::Ne(value))
	}

	fn eval_compare(
		&self,
		graph: &Function,
		op: CompareOp,
		lhs: NodeId,
		rhs: NodeId,
	) -> Option<bool> {
		if self.entries.is_empty() {
			return None;
		}
		let lhs = graph.resolve(lhs);
		let rhs = graph.resolve(rhs);

		// 1. Single-node constant range / `Ne` query (`x <op> c` or `c <op> x`).
		let const_query = match (graph.kind(lhs), graph.kind(rhs)) {
			(_, NodeKind::Int(c)) => Some((lhs, op, c)),
			(NodeKind::Int(c), _) => Some((rhs, swap_compare(op), c)),
			_ => None,
		};
		if let Some((var, q_op, c)) = const_query
			&& let Some(result) = self.eval_const_compare(graph, var, q_op, c)
		{
			return Some(result);
		}

		// 2. Relational implications from recorded `Compare` facts (handles
		// exact matches, inverses, operand swaps, and strict-to-weak ordering).
		let operand_ty = graph.ty(lhs);
		for &(entry, fact) in self.entries.iter().rev() {
			let Fact::Eq(v) = fact else { continue };
			let NodeKind::Compare(f_op, f_lhs, f_rhs) = graph.kind(entry)
			else {
				continue;
			};
			let effective = if v != 0 {
				f_op
			} else {
				let Some(inv) = invert_compare(f_op, graph.ty(f_lhs)) else {
					continue;
				};
				inv
			};
			let f_lhs = graph.resolve(f_lhs);
			let f_rhs = graph.resolve(f_rhs);
			let rel = if f_lhs == lhs && f_rhs == rhs {
				effective
			} else if f_lhs == rhs && f_rhs == lhs {
				swap_compare(effective)
			} else {
				continue;
			};
			if let Some(result) = implies_compare(rel, op, operand_ty) {
				return Some(result);
			}
		}

		None
	}
}

fn canon_int(value: i64, ty: ScalarType) -> i64 {
	match ty {
		ScalarType::I32 => i64::from(value as i32),
		ScalarType::I64 => value,
		_ => value,
	}
}

fn to_unsigned(value: i64, ty: ScalarType) -> u64 {
	match ty {
		ScalarType::I32 => u64::from(value as u32),
		ScalarType::I64 => value as u64,
		_ => unreachable!("to_unsigned requires an integer scalar type"),
	}
}

/// Given that `a <known> b` holds, determine whether `a <query> b` is provably
/// `true` or `false`. Signed and unsigned integer orders are kept disjoint,
/// and ordered float implications only trigger when `known` is true (which
/// already rules out NaN).
fn implies_compare(
	known: CompareOp,
	query: CompareOp,
	operand_ty: ScalarType,
) -> Option<bool> {
	if known == query {
		return Some(true);
	}
	if invert_compare(known, operand_ty) == Some(query) {
		return Some(false);
	}
	match (known, query) {
		(CompareOp::LtS, CompareOp::LeS | CompareOp::Ne)
		| (CompareOp::GtS, CompareOp::GeS | CompareOp::Ne)
		| (CompareOp::LtU, CompareOp::LeU | CompareOp::Ne)
		| (CompareOp::GtU, CompareOp::GeU | CompareOp::Ne)
		| (CompareOp::Lt, CompareOp::Le | CompareOp::Ne)
		| (CompareOp::Gt, CompareOp::Ge | CompareOp::Ne)
		| (
			CompareOp::Eq,
			CompareOp::LeS
			| CompareOp::GeS
			| CompareOp::LeU
			| CompareOp::GeU
			| CompareOp::Le
			| CompareOp::Ge,
		) => Some(true),

		(CompareOp::LtS, CompareOp::Eq | CompareOp::GtS | CompareOp::GeS)
		| (CompareOp::GtS, CompareOp::Eq | CompareOp::LtS | CompareOp::LeS)
		| (CompareOp::LtU, CompareOp::Eq | CompareOp::GtU | CompareOp::GeU)
		| (CompareOp::GtU, CompareOp::Eq | CompareOp::LtU | CompareOp::LeU)
		| (CompareOp::Lt, CompareOp::Eq | CompareOp::Gt | CompareOp::Ge)
		| (CompareOp::Gt, CompareOp::Eq | CompareOp::Lt | CompareOp::Le)
		| (CompareOp::Le, CompareOp::Gt)
		| (CompareOp::Ge, CompareOp::Lt)
		| (
			CompareOp::Eq,
			CompareOp::Ne
			| CompareOp::LtS
			| CompareOp::GtS
			| CompareOp::LtU
			| CompareOp::GtU
			| CompareOp::Lt
			| CompareOp::Gt,
		) => Some(false),

		_ => None,
	}
}

#[cfg(test)]
mod tests {
	use crate::backend;
	use crate::opt::{Effect, RegionKind};
	use crate::testing::DiagnosticView;
	use crate::vfs;

	fn emit_and_graph(
		source: &str,
		export: &str,
	) -> (Vec<u8>, super::Function) {
		let mut strings = crate::symbols::Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let root = builder
			.load_package(
				vfs::AbsolutePath::new("/main.wx"),
				&vfs::VirtualFileSource::from_relative(
					std::collections::HashMap::from([(
						"main.wx".to_string(),
						source.to_string(),
					)]),
				),
			)
			.unwrap();
		let unit = builder.build(root);
		let mut sema = crate::tir::check(&unit, &mut strings);
		let mir = crate::tir::lower(&mut sema, &strings).ok();
		DiagnosticView::new("tir", sema.diagnostics(), &unit.files)
			.assert_no_errors();
		let mut mir = mir.expect("the source lowers");
		let id = mir
			.exports
			.iter()
			.find_map(|entry| match entry.item {
				crate::mir::Item::Function(id)
					if strings.resolve(entry.name) == Some(export) =>
				{
					Some(id)
				}
				_ => None,
			})
			.expect("export exists");
		let bytes = backend::emit(
			&mut mir,
			&strings,
			Some(crate::opt::inline::Policy::DEFAULT),
		)
		.expect("backend emits")
		.encode();
		let graph = super::build(&mir, id);
		(bytes, graph)
	}

	fn count_effects(
		graph: &super::Function,
		pred: impl Fn(&Effect) -> bool,
	) -> usize {
		graph.effects.iter().filter(|e| pred(e)).count()
	}

	fn count_ifs(graph: &super::Function) -> usize {
		graph
			.regions
			.iter()
			.filter(|r| matches!(r.kind, RegionKind::If { .. }))
			.count()
	}

	/// `source` compiled without optimization, the reference, and with it.
	fn reference_and_optimized(source: &str) -> (Vec<u8>, Vec<u8>) {
		let lower = || {
			let mut strings = crate::symbols::Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let root = builder
				.load_package(
					vfs::AbsolutePath::new("/main.wx"),
					&vfs::VirtualFileSource::from_relative(
						std::collections::HashMap::from([(
							"main.wx".to_string(),
							source.to_string(),
						)]),
					),
				)
				.unwrap();
			let unit = builder.build(root);
			let mut sema = crate::tir::check(&unit, &mut strings);
			let mir = crate::tir::lower(&mut sema, &strings).expect("lowers");
			(mir, strings)
		};
		let (mir, strings) = lower();
		let reference =
			crate::codegen::Builder::build_linearized(&mir, &strings)
				.unwrap()
				.encode();
		let (mut mir, strings) = lower();
		let optimized = backend::emit(
			&mut mir,
			&strings,
			Some(crate::opt::inline::Policy::DEFAULT),
		)
		.unwrap()
		.encode();
		(reference, optimized)
	}

	/// Every `if` of 0/1 values on comparisons, written out or as `&&`, `||`
	/// and `!`, is a formula of the comparisons and leaves no `if`; and each
	/// function gives the unoptimized build's results.
	#[test]
	fn boolean_ifs_fold_to_formulas_of_their_conditions() {
		let source = r#"
			// `if c { 1 } else { 0 }` is `c`, and the reverse `!c`.
			func is(a: i32, b: i32, c: i32, d: i32) -> Bool {
				if (a < b) { True } else { False }
			}
			func not(a: i32, b: i32, c: i32, d: i32) -> Bool {
				if (a < b) { False } else { True }
			}
			// `c || e` and `c && t`.
			func or(a: i32, b: i32, c: i32, d: i32) -> Bool { a < b || c < d }
			func and(a: i32, b: i32, c: i32, d: i32) -> Bool { a < b && c < d }
			// `!c && e`, and `!c || t`.
			func and_not(a: i32, b: i32, c: i32, d: i32) -> Bool {
				if (a < b) { False } else { c < d }
			}
			func or_not(a: i32, b: i32, c: i32, d: i32) -> Bool {
				if (a < b) { c < d } else { True }
			}
			// Folded `if`s are booleans again, so chains fold whole.
			func chain(a: i32, b: i32, c: i32, d: i32) -> Bool {
				a < b && c < d && a != d
			}
			func negated(a: i32, b: i32, c: i32, d: i32) -> Bool {
				!(a < b || c == d)
			}
			func mixed(a: i32, b: i32, c: i32, d: i32) -> Bool {
				(a < b || c < d) && !(a == c && b == d)
			}
			export {
				is as "is", not as "not", or as "or", and as "and",
				and_not as "and_not", or_not as "or_not", chain as "chain",
				negated as "negated", mixed as "mixed",
			}
		"#;
		let names = [
			"is", "not", "or", "and", "and_not", "or_not", "chain", "negated",
			"mixed",
		];
		for name in names {
			let (_, graph) = emit_and_graph(source, name);
			assert_eq!(count_ifs(&graph), 0, "`{name}` keeps an `if`");
		}
		let (reference, optimized) = reference_and_optimized(source);
		let engine = wasmtime::Engine::default();
		let mut store = wasmtime::Store::new(&engine, ());
		let mut instantiate = |bytes: &[u8]| {
			let module = wasmtime::Module::new(&engine, bytes).unwrap();
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap()
		};
		let (reference, optimized) =
			(instantiate(&reference), instantiate(&optimized));
		let values = [-1, 0, 1, 2];
		for name in names {
			let run = |store: &mut wasmtime::Store<()>,
			           instance: wasmtime::Instance,
			           args| {
				instance
					.get_typed_func::<(i32, i32, i32, i32), i32>(
						&mut *store,
						name,
					)
					.unwrap()
					.call(&mut *store, args)
					.unwrap()
			};
			for a in values {
				for b in values {
					for c in values {
						for d in values {
							let args = (a, b, c, d);
							assert_eq!(
								run(&mut store, optimized, args),
								run(&mut store, reference, args),
								"{name}{args:?}"
							);
						}
					}
				}
			}
		}
	}

	/// An arm that can trap runs only where its condition holds, so its
	/// `if` stays; the division is not computed for the other way.
	#[test]
	fn a_boolean_if_whose_arm_can_trap_stays_an_if() {
		let source = r#"
			func guarded(a: i32, b: i32) -> Bool { b != 0 && a / b == 2 }
			export { guarded as "guarded" }
		"#;
		let (bytes, graph) = emit_and_graph(source, "guarded");
		assert_eq!(count_ifs(&graph), 1);
		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let guarded = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "guarded")
			.unwrap();
		assert_eq!(guarded.call(&mut store, (4, 0)).unwrap(), 0);
		assert_eq!(guarded.call(&mut store, (4, 2)).unwrap(), 1);
		assert_eq!(guarded.call(&mut store, (4, 1)).unwrap(), 0);
	}

	/// What a true `&&` says about both its sides holds in its arm: there
	/// the index is known in bounds, and its check is gone.
	#[test]
	fn a_true_and_proves_both_sides_in_its_arm() {
		let source = r#"
			#[memory_limits{ min_pages = 1 }]
			memory heap: u32;
			func get(at: u32, len: u32, i: u32) -> u8 {
				local bytes: heap::&[u8] = ptr::slice_from_parts(
					intrinsics::transmute::<From = u32, Into = heap::&u8>(at),
					len,
				);
				if (i > 2 && i < bytes.len()) { bytes[i] } else { 0 }
			}
			// A false `||` makes both sides false: `i >= len` is not.
			func get_else(at: u32, len: u32, i: u32) -> u8 {
				local bytes: heap::&[u8] = ptr::slice_from_parts(
					intrinsics::transmute::<From = u32, Into = heap::&u8>(at),
					len,
				);
				if (i <= 2 || i >= bytes.len()) { 0 } else { bytes[i] }
			}
			export { heap as "heap", get as "get", get_else as "get_else" }
		"#;
		for name in ["get", "get_else"] {
			let (bytes, graph) = emit_and_graph(source, name);
			assert_eq!(
				count_effects(&graph, |e| matches!(e, Effect::Unreachable)),
				0,
				"`{name}` keeps its bounds check"
			);
			let engine = wasmtime::Engine::default();
			let module = wasmtime::Module::new(&engine, &bytes).unwrap();
			let mut store = wasmtime::Store::new(&engine, ());
			let instance =
				wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
			instance
				.get_memory(&mut store, "heap")
				.unwrap()
				.data_mut(&mut store)[16..24]
				.copy_from_slice(&[10, 11, 12, 13, 14, 15, 16, 17]);
			let get = instance
				.get_typed_func::<(u32, u32, u32), u32>(&mut store, name)
				.unwrap();
			for (i, expected) in [(0, 0), (2, 0), (3, 13), (7, 17), (8, 0)] {
				assert_eq!(
					get.call(&mut store, (16, 8, i)).unwrap(),
					expected,
					"{name}({i})"
				);
			}
		}
	}

	#[test]
	fn dominating_return_guard_eliminates_redundant_unwrap_traps() {
		let (bytes, graph) = emit_and_graph(
			r#"
				struct Res(status: i32, value: i32);

				func check_and_unwrap(status: i32, value: i32) -> i32 {
					local r = Res{ status, value };
					if (r.status != 0) { return -1 };
					if (r.status != 0) { core::intrinsics::trap() };
					if (r.status == 0) { r.value + r.status } else { 999 }
				}
				export { check_and_unwrap as "check_and_unwrap" }
			"#,
			"check_and_unwrap",
		);
		assert_eq!(count_ifs(&graph), 1);
		assert_eq!(
			count_effects(&graph, |e| matches!(e, Effect::Unreachable)),
			0
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "check_and_unwrap")
			.unwrap();
		assert_eq!(f.call(&mut store, (0, 42)).unwrap(), 42);
		assert_eq!(f.call(&mut store, (3, 42)).unwrap(), -1);
	}

	#[test]
	fn exact_int_facts_substitute_while_nonzero_does_not_fabricate_one() {
		let (bytes, graph) = emit_and_graph(
			r#"
				func f(x: i32, y: i32) -> i32 {
					if (x != 5) { return 0 };
					if (y == 0) { return 0 };
					// `x` is proven 5; `y` is only proven non-zero (must keep value!).
					if (y == 0) { return -99 };
					x + y
				}
				export { f as "f" }
			"#,
			"f",
		);
		// The second `y == 0` guard must fold away, leaving only 2 `if`s.
		assert_eq!(count_ifs(&graph), 2);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "f")
			.unwrap();
		assert_eq!(f.call(&mut store, (5, 10)).unwrap(), 15);
		assert_eq!(f.call(&mut store, (5, 0)).unwrap(), 0);
		assert_eq!(f.call(&mut store, (4, 10)).unwrap(), 0);
	}

	#[test]
	fn inverted_compare_folds_for_integers_but_preserves_float_nan() {
		let (int_bytes, int_graph) = emit_and_graph(
			r#"
				func int_guard(a: i32, b: i32) -> i32 {
					if (a < b) { return -1 };
					if (a >= b) { 1 } else { 0 }
				}
				export { int_guard as "int_guard" }
			"#,
			"int_guard",
		);
		assert_eq!(count_ifs(&int_graph), 1);

		let (float_bytes, float_graph) = emit_and_graph(
			r#"
				func float_guard(a: f32, b: f32) -> i32 {
					if (a < b) { return -1 };
					if (a >= b) { 1 } else { 0 }
				}
				export { float_guard as "float_guard" }
			"#,
			"float_guard",
		);
		// Must keep the second test for floats: when `a` is NaN, both
		// `a < b` and `a >= b` are false, so the function must return 0.
		// Its `if (a >= b) { 1 } else { 0 }` is that comparison itself, no
		// longer an `if`; the first `if` (which returns) stays.
		assert_eq!(count_ifs(&float_graph), 1);

		let engine = wasmtime::Engine::default();
		let m_int = wasmtime::Module::new(&engine, &int_bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let inst_int =
			wasmtime::Instance::new(&mut store, &m_int, &[]).unwrap();
		let fi = inst_int
			.get_typed_func::<(i32, i32), i32>(&mut store, "int_guard")
			.unwrap();
		assert_eq!(fi.call(&mut store, (2, 5)).unwrap(), -1);
		assert_eq!(fi.call(&mut store, (5, 5)).unwrap(), 1);

		let m_flt = wasmtime::Module::new(&engine, &float_bytes).unwrap();
		let inst_flt =
			wasmtime::Instance::new(&mut store, &m_flt, &[]).unwrap();
		let ff = inst_flt
			.get_typed_func::<(f32, f32), i32>(&mut store, "float_guard")
			.unwrap();
		assert_eq!(ff.call(&mut store, (f32::NAN, 1.0)).unwrap(), 0);
		assert_eq!(ff.call(&mut store, (2.0, 1.0)).unwrap(), 1);
		assert_eq!(ff.call(&mut store, (0.5, 1.0)).unwrap(), -1);
	}

	#[test]
	fn switch_case_propagates_selector_value_inside_and_after_sole_live_arm() {
		let (bytes, graph) = emit_and_graph(
			r#"
				func dispatch(tag: i32) -> i32 {
					match (tag) {
						1 => {},
						_ => return -1,
					};
					if (tag == 1) { tag + 41 } else { 0 }
				}
				export { dispatch as "dispatch" }
			"#,
			"dispatch",
		);
		// After the match, only case 1 fell through, so `tag == 1` folds away.
		assert_eq!(count_ifs(&graph), 0);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<i32, i32>(&mut store, "dispatch")
			.unwrap();
		assert_eq!(f.call(&mut store, 1).unwrap(), 42);
		assert_eq!(f.call(&mut store, 2).unwrap(), -1);
	}

	#[test]
	fn facts_do_not_leak_out_of_blocks_or_across_loop_iterations() {
		let (bytes, _) = emit_and_graph(
			r#"
				func block_and_loop(c: Bool, d: Bool) -> i32 {
					block :done {
						if (c) { break :done };
						if (d) { return -1 };
					};
					// If `c` was true, `d` may STILL be true here!
					local after_block: i32 = if (d) { 10 } else { 0 };

					local mut i: i32 = 0;
					local mut sum: i32 = 0;
					if (i == 0) {
						loop {
							if (i == 3) { break };
							// Must NOT assume `i == 0` on iterations 1 and 2!
							if (i != 0) { sum += i };
							i += 1;
						};
					};
					after_block + sum
				}
				export { block_and_loop as "block_and_loop" }
			"#,
			"block_and_loop",
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<(i32, i32), i32>(&mut store, "block_and_loop")
			.unwrap();
		// c=true, d=true: breaks out of :done, after_block=10, loop sum = 1 + 2 = 3.
		assert_eq!(f.call(&mut store, (1, 1)).unwrap(), 13);
		// c=false, d=true: early return -1.
		assert_eq!(f.call(&mut store, (0, 1)).unwrap(), -1);
		// c=false, d=false: after_block=0, loop sum = 3.
		assert_eq!(f.call(&mut store, (0, 0)).unwrap(), 3);
	}

	#[test]
	fn constant_intervals_and_ne_tighten_chained_bounds() {
		let (bytes, graph) = emit_and_graph(
			r#"
				func bounded(x: i32) -> i32 {
					if (x < 0) { return -1 };
					if (x >= 10) { return -2 };
					// Proven `x in [0, 9]`.
					if (x < 0) { return 100 };
					if (x == 42) { return 101 };
					if (x > 9) { return 102 };
					if (x < 10) { x + 1 } else { 999 }
				}
				export { bounded as "bounded" }
			"#,
			"bounded",
		);
		// Only the first two guards remain; all four checks after them fold.
		assert_eq!(count_ifs(&graph), 2);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<i32, i32>(&mut store, "bounded")
			.unwrap();
		assert_eq!(f.call(&mut store, -5).unwrap(), -1);
		assert_eq!(f.call(&mut store, 10).unwrap(), -2);
		assert_eq!(f.call(&mut store, 0).unwrap(), 1);
		assert_eq!(f.call(&mut store, 9).unwrap(), 10);
	}

	#[test]
	fn signed_and_unsigned_intervals_never_conflate_negative_values() {
		let (bytes, graph) = emit_and_graph(
			r#"
				func signed_vs_unsigned(x: i32) -> i32 {
					if (x >= 10) { return -1 };
					// `x < 10` signed includes negative numbers, whose unsigned
					// bit patterns are >= 2^31. This unsigned check must NOT fold!
					local u: u32 = intrinsics::transmute(x);
					if (u < 10) { 1 } else { 2 }
				}
				export { signed_vs_unsigned as "signed_vs_unsigned" }
			"#,
			"signed_vs_unsigned",
		);
		assert_eq!(count_ifs(&graph), 2);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<i32, i32>(&mut store, "signed_vs_unsigned")
			.unwrap();
		assert_eq!(f.call(&mut store, 5).unwrap(), 1);
		assert_eq!(f.call(&mut store, -1).unwrap(), 2);
		assert_eq!(f.call(&mut store, 10).unwrap(), -1);
	}

	#[test]
	fn relational_swapped_and_implied_bounds_fold_redundant_checks() {
		let (bytes, graph) = emit_and_graph(
			r#"
				func check_index(pos: u32, len: u32) -> i32 {
					// Swapped operand order relative to `pos >= len`.
					if (len <= pos) { return -1 };
					// Now `pos < len` (unsigned) is proven, implying:
					if (pos >= len) { core::intrinsics::trap() };
					if (pos == len) { return -2 };
					if (pos <= len && pos != len) { 1 } else { 0 }
				}
				export { check_index as "check_index" }
			"#,
			"check_index",
		);
		assert_eq!(count_ifs(&graph), 1);
		assert_eq!(
			count_effects(&graph, |e| matches!(e, Effect::Unreachable)),
			0
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<(u32, u32), i32>(&mut store, "check_index")
			.unwrap();
		assert_eq!(f.call(&mut store, (2, 5)).unwrap(), 1);
		assert_eq!(f.call(&mut store, (5, 5)).unwrap(), -1);
		assert_eq!(f.call(&mut store, (6, 5)).unwrap(), -1);
	}

	#[test]
	fn switch_prunes_cases_excluded_by_ne_and_folds_to_default() {
		let (bytes, graph) = emit_and_graph(
			r#"
				func after_guard(x: i32) -> i32 {
					if (x == 0) { return 10 };
					if (x == 1) { return 20 };
					// Both cases 0 and 1 are ruled out -> switch folds to `_`.
					match (x) {
						0 => 999,
						1 => 888,
						_ => if (x == 0) { -1 } else { 42 },
					}
				}
				export { after_guard as "after_guard" }
			"#,
			"after_guard",
		);
		assert_eq!(count_ifs(&graph), 2);
		assert!(
			!graph
				.regions
				.iter()
				.any(|r| matches!(r.kind, RegionKind::Switch { .. })),
			"switch whose cases are all excluded by Ne facts should fold to default"
		);

		let engine = wasmtime::Engine::default();
		let module = wasmtime::Module::new(&engine, &bytes).unwrap();
		let mut store = wasmtime::Store::new(&engine, ());
		let instance =
			wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
		let f = instance
			.get_typed_func::<i32, i32>(&mut store, "after_guard")
			.unwrap();
		assert_eq!(f.call(&mut store, 0).unwrap(), 10);
		assert_eq!(f.call(&mut store, 1).unwrap(), 20);
		assert_eq!(f.call(&mut store, 7).unwrap(), 42);
	}
}
