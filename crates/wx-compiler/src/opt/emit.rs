//! Graph-to-MIR construction with explicit value locals, structured control
//! and simultaneous incoming-row assignments. Effects retain graph order.

use super::{
	Effect, EffectId, Function, JoinId, Location, NodeId, NodeKind, Placement,
	RegionId, RegionKind, TrappingOp, ValuePlacement,
};
use crate::mir::{
	self, ExprId, ExprKind, FunctionId, LabelId, LocalIndex, MIR, ValueType,
};
use crate::wasm::ScalarType;

/// Emit a fresh body; the caller decides when to replace the original code.
/// May intern multi-result types in the module's signature table.
pub fn emit(
	mir: &mut MIR,
	id: FunctionId,
	placement: &Placement<'_>,
) -> mir::Code {
	let graph = placement.function();
	let params = mir.signatures.params(mir.function(id).signature);
	let mut emitter = Emitter {
		graph,
		placement,
		body: mir::Body::default(),
		locals: params
			.iter()
			.map(|&ty| mir::Local {
				ty,
				mutability: mir::Mutability::Immutable,
			})
			.collect(),
		value_locals: vec![None; graph.kinds.len()],
		effect_result_offsets: vec![0; graph.effects.len() + 1],
		effect_results: Vec::new(),
		join_targets: vec![None; graph.joins.len()],
		phi_targets: vec![None; graph.columns.len()],
		region_labels: vec![None; graph.regions.len()],
		label_count: 0,
		region_bodies: vec![None; graph.regions.len()],
		on_stack: vec![false; graph.regions.len()],
		pending_computations: Vec::new(),
		computation_inputs: Vec::new(),
	};
	// Branch targets name their owners. Labels are allocated only when an
	// emitted transfer needs one (or when a loop itself is emitted).
	for (index, region) in graph.regions.iter().enumerate() {
		let exit = match region.kind {
			RegionKind::Block { exit }
			| RegionKind::Loop { exit, .. }
			| RegionKind::If { exit, .. }
			| RegionKind::Switch { exit, .. } => exit,
			RegionKind::Arm => continue,
		};
		let owner = RegionId::new(index as u32);
		emitter.join_targets[usize::from(exit)] = Some(JoinTarget::Exit(owner));
		if let RegionKind::Loop { header, .. } = region.kind {
			emitter.join_targets[usize::from(header)] =
				Some(JoinTarget::LoopHeader(owner));
		}
	}
	for index in 0..graph.kinds.len() {
		let node = NodeId::new(index as u32);
		if graph.resolve(node) != node {
			continue;
		}
		let stored = matches!(
			placement.value(node),
			Some(ValuePlacement::Stored(_) | ValuePlacement::Fixed(_))
		);
		if let NodeKind::Phi { join, column } = graph.kind(node) {
			let on_stack =
				matches!(placement.value(node), Some(ValuePlacement::Stack(_)));
			if stored || on_stack {
				let slot = graph.joins[usize::from(join)].columns.start
					as usize
					+ column as usize;
				assert!(emitter.phi_targets[slot].replace(node).is_none());
			}
			if on_stack {
				let Some(JoinTarget::Exit(owner)) =
					emitter.join_targets[usize::from(join)]
				else {
					unreachable!("a value on the stack is a construct's exit")
				};
				emitter.on_stack[usize::from(owner)] = true;
			}
			// A loop's parameters: their locals are allocated together.
			if matches!(
				emitter.join_targets[usize::from(join)],
				Some(JoinTarget::LoopHeader(_))
			) {
				continue;
			}
		}
		if stored {
			emitter.value_locals[index] = Some(emitter.push_local(node));
		}
		if let NodeKind::Result { effect, .. } = graph.kind(node) {
			emitter.effect_result_offsets[usize::from(effect) + 1] += 1;
		}
	}
	// Each loop's demanded header columns, in order, are its parameters,
	// set into consecutive locals.
	for region in &graph.regions {
		let RegionKind::Loop { header, .. } = region.kind else {
			continue;
		};
		let columns = graph.joins[usize::from(header)].columns;
		for slot in columns.range() {
			if let Some(phi) = emitter.phi_targets[slot] {
				emitter.value_locals[usize::from(phi)] =
					Some(emitter.push_local(phi));
			}
		}
	}
	for index in 1..emitter.effect_result_offsets.len() {
		emitter.effect_result_offsets[index] +=
			emitter.effect_result_offsets[index - 1];
	}
	// Keep even unused outputs: they carry result types and must be dropped.
	let mut results =
		vec![None; *emitter.effect_result_offsets.last().unwrap()];
	for (node, kind) in graph.kinds.iter().enumerate() {
		if let NodeKind::Result { effect, index } = *kind {
			let start = emitter.effect_result_offsets[usize::from(effect)];
			let end = emitter.effect_result_offsets[usize::from(effect) + 1];
			let slot = start + index as usize;
			assert!(slot < end, "effect output outside its result run");
			assert!(
				results[slot].replace(NodeId::new(node as u32)).is_none(),
				"duplicate effect output"
			);
		}
	}
	emitter.effect_results = results
		.into_iter()
		.map(|node| node.expect("missing effect output"))
		.collect();

	// Build child bodies before owners using an explicit work stack. Region
	// nesting does not consume the Rust call stack, and no MIR input is walked.
	// Arms can naturally finish at their if/switch join. Other nested regions
	// choose their own fallthrough; they must not skip their parent's work.
	enum RegionStage {
		VisitChildren,
		EmitBody,
	}
	struct RegionTask {
		region: RegionId,
		fallthrough: Option<JoinId>,
		stage: RegionStage,
	}
	let mut pending_regions = vec![RegionTask {
		region: graph.root,
		fallthrough: None,
		stage: RegionStage::VisitChildren,
	}];
	while let Some(RegionTask {
		region: id,
		fallthrough,
		stage,
	}) = pending_regions.pop()
	{
		if matches!(stage, RegionStage::EmitBody) {
			let body = emitter.region(mir, id, fallthrough);
			emitter.region_bodies[usize::from(id)] = Some(body);
			continue;
		}
		pending_regions.push(RegionTask {
			region: id,
			fallthrough,
			stage: RegionStage::EmitBody,
		});
		let region = &graph.regions[usize::from(id)];
		match region.kind {
			RegionKind::If {
				then,
				otherwise,
				exit,
				..
			} => pending_regions.extend([
				RegionTask {
					region: otherwise,
					fallthrough: Some(exit),
					stage: RegionStage::VisitChildren,
				},
				RegionTask {
					region: then,
					fallthrough: Some(exit),
					stage: RegionStage::VisitChildren,
				},
			]),
			RegionKind::Switch {
				cases,
				default,
				exit,
				..
			} => {
				pending_regions.extend(default.map(|id| RegionTask {
					region: id,
					fallthrough: Some(exit),
					stage: RegionStage::VisitChildren,
				}));
				pending_regions.extend(graph.cases[cases.range()].iter().map(
					|case| RegionTask {
						region: case.region,
						fallthrough: Some(exit),
						stage: RegionStage::VisitChildren,
					},
				));
			}
			_ => {}
		}
		// Reversed, so siblings are built in order: a construct whose value
		// is left on the stack before the one reading it.
		for &effect in graph.sequence[region.effects.range()].iter().rev() {
			if let Effect::Region(child) = graph.effects[usize::from(effect)] {
				pending_regions.push(RegionTask {
					region: child,
					fallthrough: None,
					stage: RegionStage::VisitChildren,
				});
			}
		}
	}
	mir::Code {
		locals: emitter.locals,
		label_count: emitter.label_count,
		root: emitter.region_bodies[usize::from(graph.root)].unwrap(),
		body: emitter.body,
	}
}

/// Test harness: optimize all defined bodies, including unreached ones.
/// Production scheduling belongs to `optimize_reachable`.
#[cfg(test)]
pub(crate) fn emit_for_tests(mir: &mut MIR) {
	for index in 0..mir.functions.len() {
		let id = FunctionId::new(index as u32);
		if mir.function(id).code().is_none() {
			continue;
		}
		crate::opt::optimize_function(mir, id);
	}
}

#[derive(Clone, Copy)]
enum JoinTarget {
	Exit(RegionId),
	LoopHeader(RegionId),
}

/// Iterative expression construction; the input stack holds completed children.
enum ComputationTask {
	Read(NodeId),
	Finish(NodeId),
}

struct Emitter<'a> {
	graph: &'a Function,
	placement: &'a Placement<'a>,
	body: mir::Body,
	locals: Vec<mir::Local>,
	value_locals: Vec<Option<LocalIndex>>,
	/// Effect ID to a run in `effect_results`, with a trailing end offset.
	effect_result_offsets: Vec<usize>,
	effect_results: Vec<NodeId>,
	/// Per join: the owning region and the control transfer it requires.
	join_targets: Vec<Option<JoinTarget>>,
	/// Required canonical phi per stored join column; dead columns stay empty.
	phi_targets: Vec<Option<NodeId>>,
	/// Allocated only for retained transfers, plus every loop's required label.
	region_labels: Vec<Option<LabelId>>,
	label_count: u32,
	region_bodies: Vec<Option<ExprId>>,
	/// Per region, whether it is a construct whose exit value is left on
	/// the stack: it is built where that value is read, not as a statement.
	on_stack: Vec<bool>,
	/// Reused across expressions, empty between computations.
	pending_computations: Vec<ComputationTask>,
	computation_inputs: Vec<ExprId>,
}

impl Emitter<'_> {
	fn push_local(&mut self, node: NodeId) -> LocalIndex {
		let local = LocalIndex::new(self.locals.len() as u32);
		self.locals.push(mir::Local {
			ty: value_type(self.graph.ty(node)),
			mutability: mir::Mutability::Mutable,
		});
		local
	}

	/// The type of `join`'s demanded columns as one value: what its
	/// construct gives at its exit, or what its loop takes as parameters.
	fn join_type(&self, mir: &mut MIR, join: JoinId) -> ValueType {
		let columns = self.graph.joins[usize::from(join)].columns;
		let types: Vec<_> = self.phi_targets[columns.range()]
			.iter()
			.flatten()
			.map(|&phi| value_type(self.graph.ty(phi)))
			.collect();
		mir.signatures.value_of(&types)
	}

	/// Row `row` of `join`: the values of its demanded columns, as one
	/// value, which its edge carries; none without one.
	fn join_values(
		&mut self,
		mir: &mut MIR,
		join: JoinId,
		row: u32,
	) -> Option<ExprId> {
		let columns = self.graph.joins[usize::from(join)].columns;
		let mut values = Vec::new();
		for (column, slot) in columns.range().enumerate() {
			if self.phi_targets[slot].is_some() {
				values.push(self.read(self.graph.row(join, row)[column]));
			}
		}
		match *values {
			[] => None,
			[value] => Some(value),
			_ => {
				let ty = self.join_type(mir, join);
				let values = self.body.push_list(values);
				Some(self.body.push(ExprKind::Values { values }, ty))
			}
		}
	}

	fn ensure_label(&mut self, owner: RegionId) -> LabelId {
		*self.region_labels[usize::from(owner)].get_or_insert_with(|| {
			let label = LabelId::new(self.label_count);
			self.label_count += 1;
			label
		})
	}

	fn sequence(&mut self, statements: &[ExprId]) -> ExprId {
		match statements {
			[] => self.body.push(ExprKind::Noop, ValueType::Unit),
			[only] => *only,
			_ => {
				let ty = self.body.ty(*statements.last().unwrap());
				let statements =
					self.body.push_list(statements.iter().copied());
				self.body.push(ExprKind::Sequence { statements }, ty)
			}
		}
	}

	fn region(
		&mut self,
		mir: &mut MIR,
		id: RegionId,
		fallthrough: Option<JoinId>,
	) -> ExprId {
		let region = &self.graph.regions[usize::from(id)];
		let kind = region.kind;
		let fallthrough = match kind {
			RegionKind::Block { exit } => Some(exit),
			RegionKind::Arm => fallthrough,
			// Loop backedges stay explicit. A loop's end never exits it.
			_ => None,
		};
		let (inner, exit) = match kind {
			RegionKind::If {
				condition,
				then,
				otherwise,
				exit,
			} => {
				let condition = self.read(condition);
				let then = self.region_bodies[usize::from(then)].unwrap();
				let otherwise =
					self.region_bodies[usize::from(otherwise)].unwrap();
				let ty = if [then, otherwise]
					.iter()
					.any(|&arm| self.body.ty(arm) != ValueType::Never)
				{
					self.join_type(mir, exit)
				} else {
					ValueType::Never
				};
				let inner = self.body.push(
					ExprKind::IfElse {
						condition,
						then,
						otherwise: Some(otherwise),
					},
					ty,
				);
				(inner, Some(exit))
			}
			RegionKind::Switch {
				selector,
				cases,
				default,
				exit,
			} => {
				let selector = self.read(selector);
				let falls_through = self.graph.cases[cases.range()]
					.iter()
					.map(|case| case.region)
					.chain(default)
					.any(|arm| {
						self.body
							.ty(self.region_bodies[usize::from(arm)].unwrap())
							!= ValueType::Never
					});
				let ty = if falls_through {
					self.join_type(mir, exit)
				} else {
					ValueType::Never
				};
				let cases = self.body.push_cases(
					self.graph.cases[cases.range()].iter().map(|case| {
						mir::Case {
							value: case.value,
							body: self.region_bodies[usize::from(case.region)]
								.unwrap(),
						}
					}),
				);
				let inner = self.body.push(
					ExprKind::Switch {
						selector,
						cases,
						default: default.map(|id| {
							self.region_bodies[usize::from(id)].unwrap()
						}),
					},
					ty,
				);
				(inner, Some(exit))
			}
			_ => {
				let mut statements = Vec::new();
				let sequence = &self.graph.sequence[region.effects.range()];
				let placement = self.placement;
				for position in 0..=sequence.len() {
					let gap = Location {
						region: id,
						position: position as u32,
					};
					for &node in placement.computations_at(gap) {
						let value = self.computation(node);
						let local =
							self.value_locals[usize::from(node)].unwrap();
						statements.push(self.body.push(
							ExprKind::LocalSet { local, value },
							ValueType::Unit,
						));
					}
					if let Some(&effect) = sequence.get(position) {
						if let Effect::Region(child) =
							self.graph.effects[usize::from(effect)]
							&& self.on_stack[usize::from(child)]
						{
							continue;
						}
						// Only the final transfer may become fallthrough. Its row
						// assignments are still emitted after this gap's computations.
						let effect_fallthrough =
							if position + 1 == sequence.len() {
								fallthrough
							} else {
								None
							};
						statements.push(self.effect(
							mir,
							effect,
							effect_fallthrough,
						));
					}
				}
				let falls_through = sequence.last().is_some_and(|&effect| {
					match self.graph.effects[usize::from(effect)] {
						Effect::Branch { join, .. } => {
							Some(join) == fallthrough
						}
						_ => false,
					}
				});
				// Keep non-returning calls non-returning even though their
				// result signature alone cannot express that in Wasm.
				if !falls_through
					&& statements.last().is_none_or(|&statement| {
						self.body.ty(statement) != ValueType::Never
					}) {
					statements.push(
						self.body.push(ExprKind::Unreachable, ValueType::Never),
					);
				}
				let inner = self.sequence(&statements);
				let exit = match kind {
					RegionKind::Block { exit }
					| RegionKind::Loop { exit, .. } => Some(exit),
					RegionKind::Arm => None,
					_ => unreachable!(),
				};
				(inner, exit)
			}
		};
		let Some(exit) = exit else { return inner };
		let ty = if self.graph.edges(exit) == 0 {
			ValueType::Never
		} else {
			self.join_type(mir, exit)
		};
		if let RegionKind::Loop { header, .. } = kind {
			let label = self.ensure_label(id);
			let entry = self.join_values(mir, header, 0).unwrap_or_else(|| {
				self.body.push(ExprKind::Noop, ValueType::Unit)
			});
			let params = mir.signatures.scalars(&self.body.ty(entry)).to_vec();
			let signature = mir.signatures.intern(&params, &[]);
			let columns = self.graph.joins[usize::from(header)].columns;
			let params = self.phi_targets[columns.range()]
				.iter()
				.flatten()
				.next()
				.map_or(LocalIndex::new(0), |&phi| {
					self.value_locals[usize::from(phi)].unwrap()
				});
			self.body.push(
				ExprKind::Loop {
					label,
					signature,
					params,
					entry,
					body: inner,
				},
				ty,
			)
		} else if let Some(label) = self.region_labels[usize::from(id)] {
			// Every possible branch from a descendant has already been emitted.
			// An owner without a label needs no wrapper.
			let statements = self.body.push_list([inner]);
			self.body.push(ExprKind::Block { label, statements }, ty)
		} else {
			inner
		}
	}

	/// Every read owns a fresh MIR node: the output arena is a tree.
	fn read(&mut self, node: NodeId) -> ExprId {
		let node = self.graph.resolve(node);
		let kind = match self
			.placement
			.value(node)
			.expect("a read requires a value")
		{
			ValuePlacement::Fixed(_) | ValuePlacement::Stored(_) => {
				ExprKind::LocalGet {
					local: self.value_locals[usize::from(node)].unwrap(),
				}
			}
			ValuePlacement::Nested(_) => return self.computation(node),
			ValuePlacement::Stack(_) => {
				let NodeKind::Phi { join, .. } = self.graph.kind(node) else {
					unreachable!("a value on the stack is a phi")
				};
				let Some(JoinTarget::Exit(owner)) =
					self.join_targets[usize::from(join)]
				else {
					unreachable!("a value on the stack is a construct's exit")
				};
				return self.region_bodies[usize::from(owner)].unwrap();
			}
			ValuePlacement::Direct => match self.graph.kind(node) {
				NodeKind::Int(value) => ExprKind::Int { value },
				NodeKind::Float(bits) => ExprKind::Float {
					value: match self.graph.ty(node) {
						ScalarType::F32 => f32::from_bits(bits as u32) as f64,
						ScalarType::F64 => f64::from_bits(bits),
						_ => unreachable!("a float leaf has a float type"),
					},
				},
				NodeKind::Param(index) => ExprKind::LocalGet {
					local: LocalIndex::new(index),
				},
				NodeKind::DataEnd(memory) => ExprKind::DataEnd { memory },
				NodeKind::MemoryIndex(memory) => {
					ExprKind::MemoryIndex { memory }
				}
				NodeKind::StaticPointer { entry, offset } => {
					ExprKind::StaticPointer { entry, offset }
				}
				_ => unreachable!("only pure leaves are direct"),
			},
		};
		self.body.push(kind, value_type(self.graph.ty(node)))
	}

	fn computation(&mut self, root: NodeId) -> ExprId {
		debug_assert!(self.pending_computations.is_empty());
		debug_assert!(self.computation_inputs.is_empty());
		self.pending_computations.push(ComputationTask::Read(root));
		while let Some(task) = self.pending_computations.pop() {
			let node = match task {
				ComputationTask::Read(node) => {
					let node = self.graph.resolve(node);
					if node != root
						&& !matches!(
							self.placement.value(node),
							Some(ValuePlacement::Nested(_))
						) {
						let value = self.read(node);
						self.computation_inputs.push(value);
						continue;
					}
					self.pending_computations
						.push(ComputationTask::Finish(node));
					match self.graph.kind(node) {
						NodeKind::Unary(_, input)
						| NodeKind::Convert(_, input)
						| NodeKind::SimdUnary(_, input)
						| NodeKind::Splat(_, input)
						| NodeKind::ExtractLane(_, _, input) => {
							self.pending_computations
								.push(ComputationTask::Read(input));
						}
						NodeKind::Binary(_, lhs, rhs)
						| NodeKind::Compare(_, lhs, rhs)
						| NodeKind::SimdBinary(_, lhs, rhs)
						| NodeKind::ReplaceLane(_, _, lhs, rhs) => {
							self.pending_computations
								.push(ComputationTask::Read(rhs));
							self.pending_computations
								.push(ComputationTask::Read(lhs));
						}
						NodeKind::VectorNew(_, lanes) => {
							for &lane in
								self.graph.operands[lanes.range()].iter().rev()
							{
								self.pending_computations
									.push(ComputationTask::Read(lane));
							}
						}
						_ => {
							unreachable!("only pure computations can be nested")
						}
					}
					continue;
				}
				ComputationTask::Finish(node) => node,
			};
			let kind = match self.graph.kind(node) {
				NodeKind::Unary(op, _) => ExprKind::Unary {
					op,
					value: self.computation_inputs.pop().unwrap(),
				},
				NodeKind::Convert(op, _) => ExprKind::Convert {
					op,
					value: self.computation_inputs.pop().unwrap(),
				},
				NodeKind::Binary(op, ..) => {
					let rhs = self.computation_inputs.pop().unwrap();
					let lhs = self.computation_inputs.pop().unwrap();
					ExprKind::Binary { op, lhs, rhs }
				}
				NodeKind::Compare(op, ..) => {
					let rhs = self.computation_inputs.pop().unwrap();
					let lhs = self.computation_inputs.pop().unwrap();
					ExprKind::Compare { op, lhs, rhs }
				}
				NodeKind::SimdUnary(op, _) => ExprKind::SimdUnary {
					op,
					value: self.computation_inputs.pop().unwrap(),
				},
				NodeKind::SimdBinary(op, ..) => {
					let rhs = self.computation_inputs.pop().unwrap();
					let lhs = self.computation_inputs.pop().unwrap();
					ExprKind::SimdBinary { op, lhs, rhs }
				}
				NodeKind::Splat(shape, _) => ExprKind::Splat {
					shape,
					value: self.computation_inputs.pop().unwrap(),
				},
				NodeKind::ExtractLane(read, lane, _) => ExprKind::ExtractLane {
					read,
					lane,
					vector: self.computation_inputs.pop().unwrap(),
				},
				NodeKind::ReplaceLane(shape, lane, ..) => {
					let value = self.computation_inputs.pop().unwrap();
					let vector = self.computation_inputs.pop().unwrap();
					ExprKind::ReplaceLane {
						shape,
						lane,
						vector,
						value,
					}
				}
				NodeKind::VectorNew(shape, lanes) => {
					let start = self.computation_inputs.len() - lanes.len();
					let lanes = self
						.body
						.push_list(self.computation_inputs.drain(start..));
					ExprKind::VectorNew { shape, lanes }
				}
				_ => {
					unreachable!("only pure computations are constructed here")
				}
			};
			let value = self.body.push(kind, value_type(self.graph.ty(node)));
			self.computation_inputs.push(value);
		}
		let value = self.computation_inputs.pop().unwrap();
		debug_assert!(self.computation_inputs.is_empty());
		value
	}

	fn values(&mut self, run: super::Run) -> mir::ExprList {
		let mut values = Vec::with_capacity(run.len());
		for &node in &self.graph.operands[run.range()] {
			values.push(self.read(node));
		}
		self.body.push_list(values)
	}

	/// Only multiple results need a temporary type list for interning.
	fn result_type(&self, mir: &mut MIR, nodes: &[NodeId]) -> ValueType {
		let scalar =
			|&node| value_type(self.graph.ty(self.graph.resolve(node)));
		match nodes {
			[] => ValueType::Unit,
			[node] => scalar(node),
			_ => {
				let types: Vec<_> = nodes.iter().map(scalar).collect();
				mir.signatures.value_of(&types)
			}
		}
	}

	fn effect(
		&mut self,
		mir: &mut MIR,
		effect: EffectId,
		fallthrough: Option<JoinId>,
	) -> ExprId {
		let outputs = self.effect_result_offsets[usize::from(effect)]
			..self.effect_result_offsets[usize::from(effect) + 1];
		let kind = match self.graph.effects[usize::from(effect)] {
			Effect::Call { function, args } => {
				assert!(
					mir.signatures
						.results(mir.function(function).signature)
						.iter()
						.copied()
						.eq(self.effect_results[outputs.clone()]
							.iter()
							.map(|&node| value_type(self.graph.ty(node)))),
					"graph call outputs must match the callee signature"
				);
				ExprKind::Call {
					function,
					args: self.values(args),
				}
			}
			Effect::Load {
				address,
				offset,
				memory,
				access,
			} => ExprKind::PointerLoad {
				pointer: self.read(address),
				offset,
				memory,
				access,
			},
			Effect::Store {
				address,
				value,
				offset,
				memory,
				access,
			} => ExprKind::PointerStore {
				pointer: self.read(address),
				value: self.read(value),
				offset,
				memory,
				access,
			},
			Effect::Trapping(TrappingOp::Binary(op, lhs, rhs)) => {
				ExprKind::Binary {
					op,
					lhs: self.read(lhs),
					rhs: self.read(rhs),
				}
			}
			Effect::Trapping(TrappingOp::Convert(op, input)) => {
				ExprKind::Convert {
					op,
					value: self.read(input),
				}
			}
			Effect::GlobalGet(id) => ExprKind::Global { id },
			Effect::GlobalSet(id, value) => ExprKind::GlobalSet {
				id,
				value: self.read(value),
			},
			Effect::MemorySize(memory) => ExprKind::MemorySize { memory },
			Effect::MemoryGrow(memory, input) => ExprKind::MemoryGrow {
				memory,
				delta: self.read(input),
			},
			Effect::MemoryFill {
				memory,
				dst,
				value,
				len,
			} => ExprKind::MemoryFill {
				memory,
				dst: self.read(dst),
				value: self.read(value),
				len: self.read(len),
			},
			Effect::MemoryCopy {
				dst_memory,
				src_memory,
				dst,
				src,
				len,
			} => ExprKind::MemoryCopy {
				dst_memory,
				src_memory,
				dst: self.read(dst),
				src: self.read(src),
				len: self.read(len),
			},
			Effect::Return { values } => {
				let value = if values.is_empty() {
					None
				} else {
					let ty = self
						.result_type(mir, &self.graph.operands[values.range()]);
					let values = self.values(values);
					Some(self.body.push(ExprKind::Values { values }, ty))
				};
				return self
					.body
					.push(ExprKind::Return { value }, ValueType::Never);
			}
			Effect::Unreachable => {
				return self.body.push(ExprKind::Unreachable, ValueType::Never);
			}
			Effect::Region(region) => {
				let body = self.region_bodies[usize::from(region)].unwrap();
				let exit = match self.graph.regions[usize::from(region)].kind {
					RegionKind::Block { exit }
					| RegionKind::Loop { exit, .. }
					| RegionKind::If { exit, .. }
					| RegionKind::Switch { exit, .. } => exit,
					RegionKind::Arm => {
						unreachable!("an arm is not a statement")
					}
				};
				let ty = self.body.ty(body);
				if ty == ValueType::Unit || ty == ValueType::Never {
					return body;
				}
				// Its exit's values arrive on the stack; its demanded columns'
				// locals take them once, after it.
				let columns = self.graph.joins[usize::from(exit)].columns;
				let targets = self.body.push_targets(
					self.phi_targets[columns.range()]
						.iter()
						.flatten()
						.map(|&phi| self.value_locals[usize::from(phi)]),
				);
				return self.body.push(
					ExprKind::SetLocals {
						targets,
						value: body,
					},
					ValueType::Unit,
				);
			}
			Effect::Branch { join, row } => {
				let value = self.join_values(mir, join, row);
				let target = self.join_targets[usize::from(join)].unwrap();
				if let JoinTarget::Exit(_) = target
					&& Some(join) == fallthrough
				{
					return value.unwrap_or_else(|| {
						self.body.push(ExprKind::Noop, ValueType::Unit)
					});
				}
				let transfer = match target {
					JoinTarget::LoopHeader(owner) => ExprKind::Continue {
						label: self.ensure_label(owner),
						value,
					},
					JoinTarget::Exit(owner) => ExprKind::Break {
						label: self.ensure_label(owner),
						value,
					},
				};
				return self.body.push(transfer, ValueType::Never);
			}
		};
		let ty = self.result_type(mir, &self.effect_results[outputs.clone()]);
		let value = self.body.push(kind, ty);
		if outputs.is_empty() {
			return value;
		}
		let targets = self.body.push_targets(
			self.effect_results[outputs]
				.iter()
				.map(|&node| self.value_locals[usize::from(node)]),
		);
		self.body
			.push(ExprKind::SetLocals { targets, value }, ValueType::Unit)
	}
}

fn value_type(ty: ScalarType) -> ValueType {
	match ty {
		ScalarType::I32 => ValueType::I32,
		ScalarType::I64 => ValueType::I64,
		ScalarType::F32 => ValueType::F32,
		ScalarType::F64 => ValueType::F64,
		ScalarType::V128 => ValueType::V128,
	}
}
