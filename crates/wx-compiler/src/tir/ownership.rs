//! Ownership, borrowing, unified places, and structured TIR dataflow.
//!
//! Borrowing metadata is kept out of [`TypeInterner`](super::types::TypeInterner):
//! a [`TypeIndex`] describes pure value shape and representation, while this
//! module tracks binding modes, unified places (stack and linear memory),
//! loans, reborrow edges, and `&mut` copy-out write-back targets per [`Body`].

use codespan_reporting::diagnostic::Diagnostic;
use smallvec::SmallVec;

use super::body::{
	Body, ElementOrder, ExprIdx, ExprKind, LocalIdx, ParamIdx, PatIdx,
	PatternKind, PlaceIdx, PlaceKind, ScopeIdx, TargetIdx,
};
use super::clauses::AssumptionEnvIdx;
use super::decls::{FieldOwner, FunctionIdx};
use super::signatures::Semantics;
use super::types::{Type, TypeIndex};
use crate::ast::BinaryOp;
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::index::index_newtype;
use crate::symbols::StringInterner;
use crate::vfs::FileId;

index_newtype!(LoanId);

/// How a borrow accesses its origin.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum BorrowMode {
	/// Shared borrow (`&` / `.&`): read-only, freezes the origin.
	Shared,
	/// Exclusive borrow (`&mut` / `.&mut`): writable, locks the origin.
	Exclusive,
}

impl BorrowMode {
	pub fn as_str(self) -> &'static str {
		match self {
			Self::Shared => "&",
			Self::Exclusive => "&mut",
		}
	}
}

impl From<crate::ast::BorrowMode> for BorrowMode {
	fn from(mode: crate::ast::BorrowMode) -> Self {
		match mode {
			crate::ast::BorrowMode::Shared => Self::Shared,
			crate::ast::BorrowMode::Exclusive => Self::Exclusive,
		}
	}
}

/// How a binding (parameter or local) holds its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum BindingMode {
	#[default]
	Owned,
	Borrowed(BorrowMode),
}

impl BindingMode {
	/// Prefix written before a parameter name or type (`""`, `"&"`, or `"&mut "`).
	pub fn prefix(self) -> &'static str {
		match self {
			Self::Owned => "",
			Self::Borrowed(BorrowMode::Shared) => "&",
			Self::Borrowed(BorrowMode::Exclusive) => "&mut ",
		}
	}

	pub fn from_ast(
		borrow: Option<crate::ast::Spanned<crate::ast::BorrowMode>>,
	) -> Self {
		match borrow {
			None => Self::Owned,
			Some(borrow) => Self::Borrowed(borrow.inner.into()),
		}
	}

	pub fn label(self) -> &'static str {
		match self {
			Self::Owned => "owned",
			Self::Borrowed(BorrowMode::Shared) => "`&`",
			Self::Borrowed(BorrowMode::Exclusive) => "`&mut`",
		}
	}

	pub fn borrow_mode(self) -> Option<BorrowMode> {
		match self {
			Self::Owned => None,
			Self::Borrowed(mode) => Some(mode),
		}
	}

	pub fn is_owned(self) -> bool {
		matches!(self, Self::Owned)
	}

	/// How an argument to a parameter of this mode is used.
	fn argument_use(self) -> UseKind {
		match self {
			Self::Owned => UseKind::Move,
			Self::Borrowed(mode) => UseKind::BorrowedArgument(mode),
		}
	}
}

/// One borrow created in a body.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct Loan {
	pub mode: BorrowMode,
	/// The place in `Body::places` being borrowed.
	pub origin: PlaceIdx,
	/// Parent loan if this loan reborrows another borrowed binding.
	pub parent: Option<LoanId>,
	/// Expression that created this loan (`&x`, `x.&mut`, or a method call).
	pub site: ExprIdx,
	/// `true` for `.&` / `.&mut` (address borrow `M::*T`), `false` for `&` / `&mut`.
	pub is_address: bool,
}

/// A contiguous run of [`LoanSlot`]s in [`BorrowGraph::compound_slots`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct SlotRange {
	start: u32,
	len: u32,
}

impl SlotRange {
	pub fn len(self) -> usize {
		self.len as usize
	}

	pub fn is_empty(self) -> bool {
		self.len == 0
	}
}

/// What loan(s) an expression or local holds.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum LoanSlot {
	/// Owns its value; carries no borrow.
	#[default]
	Owned,
	/// Holds a single borrow (the common case, inline with no extra storage).
	Loan(LoanId),
	/// A tuple (or compound value) holding per-element loan slots.
	Compound(SlotRange),
	/// Unknown, after a reported borrow mismatch: like the error type, it
	/// holds no loans and is accepted everywhere, so the mismatch is
	/// reported once.
	Error,
}

/// Copy-out write-back target for an `&mut` argument or method receiver.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct WriteBack {
	pub call: ExprIdx,
	pub param: ParamIdx,
	pub target: PlaceIdx,
}

/// Per-body borrowing and ownership metadata, kept separate from [`TypeInterner`].
#[derive(Default)]
pub struct BorrowGraph {
	loans: Vec<Loan>,
	compound_slots: Vec<LoanSlot>,
	local_modes: Vec<BindingMode>,
	local_slots: Vec<LoanSlot>,
	write_backs: Vec<WriteBack>,
}

impl BorrowGraph {
	pub fn new(local_count: usize) -> Self {
		Self {
			loans: Vec::new(),
			compound_slots: Vec::new(),
			local_modes: vec![BindingMode::Owned; local_count],
			local_slots: vec![LoanSlot::Owned; local_count],
			write_backs: Vec::new(),
		}
	}

	pub fn push_loan(&mut self, loan: Loan) -> LoanId {
		let id = LoanId::new(
			u32::try_from(self.loans.len()).expect("loans exceeded u32"),
		);
		self.loans.push(loan);
		id
	}

	pub fn loan(&self, id: LoanId) -> &Loan {
		&self.loans[usize::from(id)]
	}

	pub fn push_compound_slots(&mut self, slots: &[LoanSlot]) -> LoanSlot {
		let start = u32::try_from(self.compound_slots.len())
			.expect("compound loan slots exceeded u32");
		self.compound_slots.extend_from_slice(slots);
		let len = u32::try_from(slots.len())
			.expect("compound loan slots exceeded u32");
		LoanSlot::Compound(SlotRange { start, len })
	}

	pub fn compound_slots(&self, range: SlotRange) -> &[LoanSlot] {
		&self.compound_slots
			[range.start as usize..(range.start + range.len) as usize]
	}

	pub fn set_local_mode(&mut self, local: LocalIdx, mode: BindingMode) {
		self.local_modes[usize::from(local)] = mode;
	}

	pub fn local_mode(&self, local: LocalIdx) -> BindingMode {
		self.local_modes[usize::from(local)]
	}

	pub fn set_local_slot(&mut self, local: LocalIdx, slot: LoanSlot) {
		self.local_slots[usize::from(local)] = slot;
	}

	pub fn local_slot(&self, local: LocalIdx) -> LoanSlot {
		self.local_slots[usize::from(local)]
	}

	pub fn push_write_back(&mut self, write_back: WriteBack) {
		self.write_backs.push(write_back);
	}

	pub fn write_backs(&self) -> &[WriteBack] {
		&self.write_backs
	}

	/// The caller's target place to write back to for `(call, param)`,
	/// if that parameter is a copy-out `&mut` borrow.
	pub fn write_back_target(
		&self,
		call: ExprIdx,
		param: ParamIdx,
	) -> Option<PlaceIdx> {
		self.write_backs
			.iter()
			.find(|wb| wb.call == call && wb.param == param)
			.map(|wb| wb.target)
	}

	/// Iterates `loan` and each of its reborrow ancestors in the borrow graph.
	pub fn loan_chain(
		&self,
		loan: LoanId,
	) -> impl Iterator<Item = LoanId> + '_ {
		std::iter::successors(Some(loan), |&id| self.loan(id).parent)
	}

	/// Calls `visit` for every [`LoanId`] contained in `slot` (recursing into
	/// compound tuple slots).
	pub fn for_each_loan(&self, slot: LoanSlot, mut visit: impl FnMut(LoanId)) {
		self.visit_loans_inner(slot, &mut visit);
	}

	fn visit_loans_inner(
		&self,
		slot: LoanSlot,
		visit: &mut impl FnMut(LoanId),
	) {
		match slot {
			LoanSlot::Owned | LoanSlot::Error => {}
			LoanSlot::Loan(id) => visit(id),
			LoanSlot::Compound(range) => {
				for &child in self.compound_slots(range) {
					self.visit_loans_inner(child, visit);
				}
			}
		}
	}
}

/// Compact bitset indexed by [`LocalIdx`]. Inline for up to 128 locals.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct LocalBitSet {
	words: SmallVec<[u64; 2]>,
}

impl LocalBitSet {
	pub fn empty(local_count: usize) -> Self {
		let word_count = local_count.div_ceil(64);
		Self {
			words: SmallVec::from_elem(0, word_count),
		}
	}

	pub fn insert(&mut self, local: LocalIdx) -> bool {
		let idx = usize::from(local);
		let word = &mut self.words[idx / 64];
		let mask = 1u64 << (idx % 64);
		let changed = (*word & mask) == 0;
		*word |= mask;
		changed
	}

	pub fn remove(&mut self, local: LocalIdx) -> bool {
		let idx = usize::from(local);
		let word = &mut self.words[idx / 64];
		let mask = 1u64 << (idx % 64);
		let changed = (*word & mask) != 0;
		*word &= !mask;
		changed
	}

	pub fn contains(&self, local: LocalIdx) -> bool {
		let idx = usize::from(local);
		(self.words[idx / 64] & (1u64 << (idx % 64))) != 0
	}

	pub fn clear(&mut self) {
		for word in &mut self.words {
			*word = 0;
		}
	}

	/// Inserts every local in `other` into `self`. Returns `true` if `self` changed.
	pub fn union_with(&mut self, other: &Self) -> bool {
		let mut changed = false;
		for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
			let next = *dst | src;
			if next != *dst {
				*dst = next;
				changed = true;
			}
		}
		changed
	}

	pub fn iter(&self) -> impl Iterator<Item = LocalIdx> + '_ {
		self.words
			.iter()
			.enumerate()
			.flat_map(|(w_idx, &word)| WordIter {
				word,
				base: (w_idx * 64) as u32,
			})
	}
}

struct WordIter {
	word: u64,
	base: u32,
}

impl Iterator for WordIter {
	type Item = LocalIdx;

	fn next(&mut self) -> Option<LocalIdx> {
		if self.word == 0 {
			return None;
		}
		let bit = self.word.trailing_zeros();
		self.word &= self.word - 1;
		Some(LocalIdx::new(self.base + bit))
	}
}

/// Backward liveness over a [`Body`]'s structured control flow.
///
/// `live_after[expr]` holds the set of locals that may be read on some path
/// after `expr` finishes evaluating. Used by the ownership pass to know when
/// loans held by a local end.
pub struct Liveness {
	live_after: Vec<LocalBitSet>,
	#[cfg(test)]
	live_at_entry: LocalBitSet,
}

impl Liveness {
	pub fn compute(body: &Body) -> Self {
		let local_count = body.locals().len();
		let expr_count = body.kinds().len();
		let target_count = body.targets().len();

		let mut target_for_construct = vec![None; expr_count];
		for (idx, target) in body.targets().iter().enumerate() {
			let t = TargetIdx::new(idx as u32);
			let construct = usize::from(target.construct);
			target_for_construct[construct] = Some(t);
		}

		let mut state = LivenessBuilder {
			body,
			target_for_construct,
			break_live: vec![LocalBitSet::empty(local_count); target_count],
			continue_live: vec![LocalBitSet::empty(local_count); target_count],
			live_after: vec![LocalBitSet::empty(local_count); expr_count],
		};

		let mut live = LocalBitSet::empty(local_count);
		if expr_count > 0 {
			state.walk_expr(body.root(), &mut live);
		}

		Self {
			live_after: state.live_after,
			#[cfg(test)]
			live_at_entry: live,
		}
	}

	/// Locals live immediately after `expr` evaluates.
	pub fn live_after(&self, expr: ExprIdx) -> &LocalBitSet {
		&self.live_after[usize::from(expr)]
	}

	/// Locals live at entry to the body (parameters read on some path).
	#[cfg(test)]
	pub fn live_at_entry(&self) -> &LocalBitSet {
		&self.live_at_entry
	}
}

struct LivenessBuilder<'a> {
	body: &'a Body,
	target_for_construct: Vec<Option<TargetIdx>>,
	break_live: Vec<LocalBitSet>,
	continue_live: Vec<LocalBitSet>,
	live_after: Vec<LocalBitSet>,
}

impl LivenessBuilder<'_> {
	/// Walks `expr` backwards, transforming `live` from `live_after(expr)` to
	/// `live_before(expr)` and recording `live_after[expr]`.
	fn walk_expr(&mut self, expr: ExprIdx, live: &mut LocalBitSet) {
		self.live_after[usize::from(expr)] = live.clone();

		match self.body.kind(expr) {
			ExprKind::Error
			| ExprKind::Int(_)
			| ExprKind::Float(_)
			| ExprKind::Char(_)
			| ExprKind::String(_)
			| ExprKind::Const { .. }
			| ExprKind::AbstractConst { .. }
			| ExprKind::ConstParam { .. }
			| ExprKind::NextDiscriminant(_)
			| ExprKind::Global(_)
			| ExprKind::Memory(_)
			| ExprKind::Function { .. } => {}

			ExprKind::Local(local) => {
				live.insert(local);
			}

			ExprKind::Array { elements } => {
				for &elem in self.body.args(elements).iter().rev() {
					self.walk_expr(elem, live);
				}
			}

			ExprKind::ArrayRepeat { value, count } => {
				if let Some(count) = count {
					self.walk_expr(count, live);
				}
				self.walk_expr(value, live);
			}

			ExprKind::Static { value } => {
				self.walk_expr(value, live);
			}

			ExprKind::MaterializeSingleton { expr: inner, .. } => {
				self.walk_expr(inner, live);
			}

			ExprKind::PrimitiveUnary { operand, .. } => {
				self.walk_expr(operand, live);
			}

			ExprKind::PrimitiveBinary { op, lhs, rhs } => {
				if matches!(op, BinaryOp::And | BinaryOp::Or) {
					// Short-circuit: `rhs` may be skipped, so everything live
					// after the expression is also live directly after `lhs`.
					let mut rhs_live = live.clone();
					self.walk_expr(rhs, &mut rhs_live);
					live.union_with(&rhs_live);
					self.walk_expr(lhs, live);
				} else {
					self.walk_expr(rhs, live);
					self.walk_expr(lhs, live);
				}
			}

			ExprKind::Call { args, .. }
			| ExprKind::AbstractCall { args, .. } => {
				self.walk_expr(args, live);
			}

			ExprKind::MethodCall { receiver, args, .. }
			| ExprKind::AbstractMethodCall { receiver, args, .. } => {
				self.walk_expr(args, live);
				self.walk_expr(receiver, live);
			}

			ExprKind::CallRef { callee, args } => {
				self.walk_expr(args, live);
				self.walk_expr(callee, live);
			}

			ExprKind::Tuple { elements, .. } => {
				// Elements are stored in evaluation order.
				for &elem in self.body.args(elements).iter().rev() {
					self.walk_expr(elem, live);
				}
			}

			ExprKind::StructConstructor { fields, .. } => {
				self.walk_expr(fields, live);
			}

			ExprKind::FieldAccess { object, .. } => {
				self.walk_expr(object, live);
			}

			ExprKind::Load(place)
			| ExprKind::AddressOf { place, .. }
			| ExprKind::Borrow { place, .. } => {
				self.walk_place(place, live);
			}

			ExprKind::Block {
				statements, result, ..
			} => {
				if let Some(target) =
					self.target_for_construct[usize::from(expr)]
				{
					self.break_live[usize::from(target)] = live.clone();
				}
				if let Some(result) = result {
					self.walk_expr(result, live);
				}
				for &stmt in self.body.args(statements).iter().rev() {
					self.walk_expr(stmt, live);
				}
			}

			ExprKind::LocalDeclaration { pattern, value } => {
				self.kill_pattern_bindings(pattern, live);
				self.walk_expr(value, live);
			}

			ExprKind::Match { scrutinee, arms } => {
				let after = live.clone();
				live.clear();
				for arm in self.body.arms(arms) {
					let mut arm_live = after.clone();
					self.walk_expr(arm.body, &mut arm_live);
					self.kill_pattern_bindings(arm.pattern, &mut arm_live);
					live.union_with(&arm_live);
				}
				self.walk_expr(scrutinee, live);
			}

			ExprKind::IfElse {
				condition,
				then_block,
				else_block,
			} => {
				let after = live.clone();
				let mut then_live = after.clone();
				self.walk_expr(then_block, &mut then_live);
				let mut else_live = after;
				if let Some(else_block) = else_block {
					self.walk_expr(else_block, &mut else_live);
				}
				*live = then_live;
				live.union_with(&else_live);
				self.walk_expr(condition, live);
			}

			ExprKind::Loop { scope, entry, body } => {
				let target = self.target_for_construct[usize::from(expr)]
					.expect("every loop has a jump target");
				self.break_live[usize::from(target)] = live.clone();
				self.continue_live[usize::from(target)].clear();

				// Fixed-point iteration: grow `continue_live[target]` until
				// back-edges no longer introduce new live locals.
				let body_entry = loop {
					let mut iter_live =
						self.continue_live[usize::from(target)].clone();
					self.walk_expr(body, &mut iter_live);
					let entry_live = iter_live.clone();
					// Loop parameters are rebound on each `continue`, so they
					// are killed before `continue`'s value is evaluated.
					for param in self.body.scope_locals(scope) {
						iter_live.remove(param);
					}
					if !self.continue_live[usize::from(target)]
						.union_with(&iter_live)
					{
						break entry_live;
					}
				};

				*live = body_entry;
				for param in self.body.scope_locals(scope) {
					live.remove(param);
				}
				if let Some(entry) = entry {
					self.walk_expr(entry, live);
				}
			}

			ExprKind::Break { target, value } => {
				*live = self.break_live[usize::from(target)].clone();
				if let Some(value) = value {
					self.walk_expr(value, live);
				}
			}

			ExprKind::Continue { target, value } => {
				*live = self.continue_live[usize::from(target)].clone();
				if let Some(value) = value {
					self.walk_expr(value, live);
				}
			}

			ExprKind::Return { value } => {
				live.clear();
				if let Some(value) = value {
					self.walk_expr(value, live);
				}
			}

			ExprKind::Drop { value } => {
				self.walk_expr(value, live);
			}

			ExprKind::Assign { target, value } => {
				// Whole-local overwrite kills prior liveness of that local;
				// field assignment (`s.x = v`) still reads/mutates `s`.
				match self.body.kind(target) {
					ExprKind::Local(local) => {
						live.remove(local);
					}
					_ => {
						self.walk_expr(target, live);
					}
				}
				self.walk_expr(value, live);
			}

			ExprKind::Store { place, value } => {
				self.walk_expr(value, live);
				self.walk_place(place, live);
			}

			ExprKind::PrimitiveCompoundAssign { target, value, .. }
			| ExprKind::ConcreteCompoundAssign { target, value, .. }
			| ExprKind::AbstractCompoundAssign { target, value, .. } => {
				self.walk_expr(value, live);
				self.walk_expr(target, live);
			}

			ExprKind::PrimitiveCompoundStore { place, value, .. }
			| ExprKind::ConcreteCompoundStore { place, value, .. }
			| ExprKind::AbstractCompoundStore { place, value, .. } => {
				self.walk_expr(value, live);
				self.walk_place(place, live);
			}
		}
	}

	fn walk_place(&mut self, place: PlaceIdx, live: &mut LocalBitSet) {
		match self.body.place(place).kind {
			PlaceKind::Local(local) => {
				live.insert(local);
			}
			PlaceKind::Temp(expr) | PlaceKind::Static(expr) => {
				self.walk_expr(expr, live);
			}
			PlaceKind::Deref { pointer, .. } => {
				self.walk_expr(pointer, live);
			}
			PlaceKind::Field { object, .. } => {
				self.walk_place(object, live);
			}
			PlaceKind::Element { object, index } => {
				self.walk_expr(index, live);
				self.walk_place(object, live);
			}
		}
	}

	fn kill_pattern_bindings(&self, pat: PatIdx, live: &mut LocalBitSet) {
		match self.body.pattern(pat) {
			PatternKind::Bind(local) => {
				live.remove(local);
			}
			PatternKind::Tuple(range) | PatternKind::Or(range) => {
				for &child in self.body.patterns(range) {
					self.kill_pattern_bindings(child, live);
				}
			}
			PatternKind::Fields { fields, .. } => {
				self.kill_pattern_bindings(fields, live);
			}
			PatternKind::Wildcard
			| PatternKind::Int(_)
			| PatternKind::Char(_)
			| PatternKind::Constant { .. }
			| PatternKind::AbstractConstant { .. }
			| PatternKind::Error => {}
		}
	}
}

/// Runs move and borrow checking on a checked function [`Body`], emitting
/// diagnostics into `sema.diagnostics` and returning the populated
/// [`BorrowGraph`] (local modes, loans, and `&mut` write-back targets).
pub(super) fn check_body_ownership(
	sema: &mut Semantics,
	strings: &StringInterner,
	body: &Body,
	function: FunctionIdx,
	file_id: FileId,
	env: AssumptionEnvIdx,
) -> BorrowGraph {
	let local_count = body.locals().len();
	let expr_count = body.kinds().len();
	let target_count = body.targets().len();

	let liveness = Liveness::compute(body);
	let mut graph = BorrowGraph::new(local_count);

	// Initialize parameter binding modes from `FunctionSignature::param_mode`.
	for (idx, &local_opt) in body.params().iter().enumerate() {
		let mode = sema.functions[usize::from(function)].param_mode(idx);
		if let Some(local) = local_opt {
			graph.set_local_mode(local, mode);
		}
	}

	let mut target_for_construct = vec![None; expr_count];
	for (idx, target) in body.targets().iter().enumerate() {
		let t = TargetIdx::new(idx as u32);
		target_for_construct[usize::from(target.construct)] = Some(t);
	}

	let mut local_scopes = vec![None; local_count];
	for scope in (0..body.scope_count()).map(|at| ScopeIdx::new(at as u32)) {
		for local in body.scope_locals(scope) {
			local_scopes[usize::from(local)] = Some(scope);
		}
	}

	let mut checker = OwnershipChecker {
		sema,
		strings,
		body,
		file_id,
		env,
		liveness: &liveness,
		graph: &mut graph,
		target_for_construct,
		break_states: vec![None; target_count],
		continue_states: vec![None; target_count],
		break_joins: vec![None; target_count],
		continue_joins: vec![None; target_count],
		local_scopes,
		temp_loans: SmallVec::new(),
	};

	if expr_count > 0 {
		let mut state = FlowState::entry(local_count);
		for local in body.params().iter().flatten() {
			state.initialized.insert(*local);
		}
		let root = body.root();
		let root_slot = checker.check_expr(root, &mut state, UseKind::Move);
		// Returning a borrow from the function tail is disallowed in v1.
		checker.check_no_escape(root_slot, body.span(root), Escape::Return);
	}

	graph
}

/// How an expression's value is consumed by its immediate parent.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UseKind {
	/// Normal value use (moves non-`Copy` owned locals, and a value holding
	/// a `&mut` borrow).
	Move,
	/// An argument to a borrowed parameter: a name holding a shared borrow
	/// passes it on and keeps it, as a shared borrow copies; a name holding
	/// a `&mut` borrow passes bare only to a `&mut` parameter, and only if
	/// declared `&mut` (the type checker then writes the argument as a borrow
	/// of the name). Any other value is used as by `Move`.
	BorrowedArgument(BorrowMode),
	/// Read-only / non-moving context (e.g. operand of `&x`, `&mut x`, or `.&`).
	Place,
}

#[derive(Clone)]
struct FlowState {
	reachable: bool,
	/// Locals currently initialized and not moved.
	initialized: LocalBitSet,
	/// Owned locals that have been moved on at least one path.
	moved: LocalBitSet,
	/// Where each local was moved (for diagnostic labels).
	moved_at: Vec<Option<ExprIdx>>,
}

impl FlowState {
	fn entry(local_count: usize) -> Self {
		Self {
			reachable: true,
			initialized: LocalBitSet::empty(local_count),
			moved: LocalBitSet::empty(local_count),
			moved_at: vec![None; local_count],
		}
	}

	fn unreachable(local_count: usize) -> Self {
		Self {
			reachable: false,
			initialized: LocalBitSet::empty(local_count),
			moved: LocalBitSet::empty(local_count),
			moved_at: vec![None; local_count],
		}
	}

	/// Joins `other` into `self`. Returns `true` if `self` changed.
	fn join_from(&mut self, other: &Self) -> bool {
		if !other.reachable {
			return false;
		}
		if !self.reachable {
			*self = other.clone();
			return true;
		}
		let mut changed = false;
		if self.moved.union_with(&other.moved) {
			changed = true;
		}
		if self.initialized.union_with(&other.initialized) {
			changed = true;
		}
		for (dst, &src) in self.moved_at.iter_mut().zip(other.moved_at.iter()) {
			if dst.is_none() && src.is_some() {
				*dst = src;
			}
		}
		changed
	}
}

/// Where a value goes that may not hold a borrow: v1 has no origins in
/// types, so a borrow cannot be returned or stored.
#[derive(Clone, Copy)]
enum Escape {
	Return,
	ArrayElement,
	ArrayRepeat,
	Static,
	StructField,
	FunctionReference,
	Assign,
	Store,
	/// A tuple holding borrows, passed to an owned parameter.
	OwnedArgument,
}

impl Escape {
	fn message(self) -> &'static str {
		match self {
			Self::Return => "cannot return a borrowed value",
			Self::ArrayElement => {
				"cannot store a borrowed value in an array literal"
			}
			Self::ArrayRepeat => {
				"cannot store a borrowed value in an array repeat"
			}
			Self::Static => "cannot store a borrowed value in static storage",
			Self::StructField => {
				"cannot store a borrowed value in a struct field"
			}
			Self::FunctionReference => {
				"cannot pass a borrowed value through a function reference"
			}
			Self::Assign => "cannot assign a borrowed value",
			Self::Store => "cannot store a borrowed value in linear memory",
			Self::OwnedArgument => {
				"cannot pass a tuple containing borrows as an owned value"
			}
		}
	}
}

/// An access to a local that an active loan of it may forbid.
#[derive(Clone, Copy)]
enum Access {
	/// Reading a `Copy` value, or a part of a value in place.
	Read,
	/// Passing on a value that holds borrows.
	Use,
	Move,
	Borrow(BorrowMode),
	/// Assigning the whole local.
	Assign,
	/// Assigning a part of the local.
	Mutate,
	/// Storing through a pointer the local holds.
	WriteThrough,
}

impl Access {
	/// Whether a loan of the local in `mode` forbids this access: an
	/// exclusive loan forbids every access, a shared one all but reading.
	fn conflicts_with(self, mode: BorrowMode) -> bool {
		match self {
			Self::Read | Self::Use | Self::Borrow(BorrowMode::Shared) => {
				mode == BorrowMode::Exclusive
			}
			Self::Move
			| Self::Borrow(BorrowMode::Exclusive)
			| Self::Assign
			| Self::Mutate
			| Self::WriteThrough => true,
		}
	}

	/// The access, as `cannot {verb} `x`` reads it.
	fn verb(self) -> &'static str {
		match self {
			Self::Read => "read",
			Self::Use => "use",
			Self::Move => "move",
			Self::Borrow(BorrowMode::Shared) => "borrow",
			Self::Borrow(BorrowMode::Exclusive) => "mutably borrow",
			Self::Assign => "assign to",
			Self::Mutate => "mutate",
			Self::WriteThrough => "write through",
		}
	}
}

/// The borrows the paths of a construct agree on so far: the first
/// reachable path's slot, and the expression that gave it.
#[derive(Clone, Copy)]
struct Joined {
	slot: LoanSlot,
	at: ExprIdx,
}

/// Where paths join, each giving the construct's value.
#[derive(Clone, Copy)]
enum JoinSite {
	IfBranches,
	MatchArms,
	/// A `block`'s or loop's `break` values, and a `block`'s result.
	Breaks,
	/// A loop's first state, its body's results and `continue` values.
	LoopState,
}

impl JoinSite {
	fn message(self) -> &'static str {
		match self {
			Self::IfBranches => "`if` branches give different borrows",
			Self::MatchArms => "`match` arms give different borrows",
			Self::Breaks => "`break` values give different borrows",
			Self::LoopState => {
				"the loop's next state gives different borrows than its first"
			}
		}
	}
}

/// A construct whose locals end with it, by its scope and every scope inside
/// it: a `block`, a loop, or a `match` arm.
#[derive(Clone, Copy)]
enum Region {
	Block(ScopeIdx),
	Loop(ScopeIdx),
	MatchArm(ScopeIdx),
}

impl Region {
	fn construct(self) -> &'static str {
		match self {
			Self::Block(_) => "block",
			Self::Loop(_) => "loop",
			Self::MatchArm(_) => "`match` arm",
		}
	}
}

struct OwnershipChecker<'a> {
	sema: &'a mut Semantics,
	strings: &'a StringInterner,
	body: &'a Body,
	file_id: FileId,
	env: AssumptionEnvIdx,
	liveness: &'a Liveness,
	graph: &'a mut BorrowGraph,
	target_for_construct: Vec<Option<TargetIdx>>,
	break_states: Vec<Option<FlowState>>,
	continue_states: Vec<Option<FlowState>>,
	/// Per target, the borrows its `break` values agree on.
	break_joins: Vec<Option<Joined>>,
	/// Per loop, the borrows its states agree on, seeded with the first.
	continue_joins: Vec<Option<Joined>>,
	/// The scope declaring each local.
	local_scopes: Vec<Option<ScopeIdx>>,
	/// In-flight loans created by sub-expressions of the current call/tuple.
	temp_loans: SmallVec<[LoanId; 4]>,
}

impl OwnershipChecker<'_> {
	fn is_copy(&mut self, ty: TypeIndex) -> bool {
		let resolved = self.body.resolve_ty(&mut self.sema.types, ty);
		if resolved == TypeIndex::ERROR {
			return true;
		}
		let Some(copy_trait) = self.sema.decls.intrinsics.copy else {
			return true;
		};
		matches!(
			self.sema.find_trait_impl_query(
				self.strings,
				self.env,
				resolved,
				copy_trait,
			),
			Ok(Some(_))
		)
	}

	/// What a `&mut` binding of `ty` gives back (`StackValue::CopyOut`), in
	/// this body's environment: `ty` itself when the binding is the borrowed
	/// value, `()` when it is a pointer to it, and a projection while `ty`
	/// may be either. `None` when it cannot be told (already reported).
	fn copy_out(&mut self, ty: TypeIndex) -> Option<TypeIndex> {
		let resolved = self.body.resolve_ty(&mut self.sema.types, ty);
		if resolved == TypeIndex::ERROR {
			return None;
		}
		self.sema
			.stack_value_copy_out(self.strings, self.env, resolved)
			.ok()
			.filter(|&copy_out| copy_out != TypeIndex::ERROR)
	}

	fn span_of(&self, span: TextSpan) -> SourceSpan {
		SourceSpan::new(self.file_id, span)
	}

	fn local_name(&self, local: LocalIdx) -> &str {
		self.strings
			.resolve(self.body.local(local).name.inner)
			.unwrap_or("_")
	}

	/// `loan_id`, or the loan it reborrows, if it lends `target` in a mode
	/// that forbids `access`.
	fn check_loan_conflict(
		&self,
		loan_id: LoanId,
		target: LocalIdx,
		access: Access,
	) -> Option<LoanId> {
		for ancestor in self.graph.loan_chain(loan_id) {
			let loan = self.graph.loan(ancestor);
			if self.body.place_root_local(loan.origin) == Some(target)
				&& access.conflicts_with(loan.mode)
			{
				return Some(ancestor);
			}
		}
		None
	}

	/// Reports `access` to `target` at `at_expr` if an active loan forbids
	/// it. The loans `ignore_holding_local` holds are its own value's, not
	/// a conflict when it is the local accessed.
	fn check_access(
		&mut self,
		at_expr: ExprIdx,
		at_span: TextSpan,
		state: &FlowState,
		target: LocalIdx,
		access: Access,
		ignore_holding_local: Option<LocalIdx>,
	) {
		if let Some(conflict) = self.find_conflicting_loan(
			at_expr,
			state,
			target,
			access,
			ignore_holding_local,
		) {
			self.report_borrow_conflict(at_span, access, target, conflict);
		}
	}

	/// An active loan forbidding `access` to `target` at `at_expr`: an
	/// in-flight one, or one a live local holds.
	fn find_conflicting_loan(
		&self,
		at_expr: ExprIdx,
		state: &FlowState,
		target: LocalIdx,
		access: Access,
		ignore_holding_local: Option<LocalIdx>,
	) -> Option<LoanId> {
		// 1. In-flight temporary loans (e.g. sibling call arguments).
		for &loan_id in &self.temp_loans {
			if let Some(conflict) =
				self.check_loan_conflict(loan_id, target, access)
			{
				return Some(conflict);
			}
		}

		// 2. Loans held by any live, initialized local.
		let live = self.liveness.live_after(at_expr);
		for local in live.iter() {
			if Some(local) == ignore_holding_local
				|| !state.initialized.contains(local)
			{
				continue;
			}
			let mut found = None;
			let slot = self.graph.local_slot(local);
			self.graph.for_each_loan(slot, |loan_id| {
				if found.is_none() {
					found = self.check_loan_conflict(loan_id, target, access);
				}
			});
			if found.is_some() {
				return found;
			}
		}

		None
	}

	fn check_not_moved(
		&mut self,
		local: LocalIdx,
		at_expr: ExprIdx,
		state: &FlowState,
	) -> bool {
		if !state.moved.contains(local) {
			return true;
		}
		let name = self.local_name(local).to_owned();
		let site = self.span_of(self.body.span(at_expr));
		let mut diag = Diagnostic::error()
			.with_code(DiagnosticCode::UseAfterMove.code())
			.with_message(format!("use of moved value `{name}`"))
			.with_label(
				site.primary_label()
					.with_message("value used here after move"),
			);
		if let Some(moved_expr) = state.moved_at[usize::from(local)] {
			let moved_site = self.span_of(self.body.span(moved_expr));
			diag = diag.with_label(
				moved_site
					.secondary_label()
					.with_message("value moved here"),
			);
		}
		self.sema.diagnostics.push(diag);
		false
	}

	fn report_borrow_conflict(
		&mut self,
		at_span: TextSpan,
		access: Access,
		target: LocalIdx,
		loan_id: LoanId,
	) {
		let action = access.verb();
		let name = self.local_name(target).to_owned();
		let loan = *self.graph.loan(loan_id);
		let kind_str = match loan.mode {
			BorrowMode::Shared => "shared",
			BorrowMode::Exclusive => "exclusive",
		};
		let site = self.span_of(at_span);
		let loan_site = self.span_of(self.body.span(loan.site));
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::BorrowConflict.code())
				.with_message(format!(
					"cannot {action} `{name}` while it has an active \
					 {kind_str} borrow"
				))
				.with_label(
					site.primary_label()
						.with_message(format!("{action} occurs here")),
				)
				.with_label(
					loan_site.secondary_label().with_message(format!(
						"{kind_str} borrow created here"
					)),
				),
		);
	}

	fn check_no_escape(
		&mut self,
		slot: LoanSlot,
		at_span: TextSpan,
		escape: Escape,
	) {
		let mut escaped = None;
		self.graph.for_each_loan(slot, |loan_id| {
			if escaped.is_none() {
				let loan = self.graph.loan(loan_id);
				// In v1, shared address-of (`.&`) is allowed to escape until
				// v2 adds return origins for sub-pointers (`subslice`, `first`).
				if !(loan.is_address && loan.mode == BorrowMode::Shared) {
					escaped = Some(loan_id);
				}
			}
		});
		if let Some(loan_id) = escaped {
			let loan_site =
				self.span_of(self.body.span(self.graph.loan(loan_id).site));
			let site = self.span_of(at_span);
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::BorrowEscape.code())
					.with_message(escape.message())
					.with_label(
						site.primary_label()
							.with_message("borrowed value escapes here"),
					)
					.with_label(
						loan_site
							.secondary_label()
							.with_message("borrow created here"),
					),
			);
		}
	}

	fn is_place_writable(&mut self, place: PlaceIdx) -> bool {
		let mut at = place;
		loop {
			let data = *self.body.place(at);
			match data.kind {
				PlaceKind::Static(_) => return false,
				PlaceKind::Temp(_) => return true,
				PlaceKind::Local(local) => {
					// Reported: what it holds is unknown.
					if self.graph.local_slot(local) == LoanSlot::Error {
						return true;
					}
					let mode = self.graph.local_mode(local);
					match mode {
						BindingMode::Borrowed(BorrowMode::Shared) => {
							return false;
						}
						// What a name may mutate is said where it is
						// declared: holding a `&mut` borrow is not enough.
						BindingMode::Borrowed(BorrowMode::Exclusive) => {
							return self.body.local(local).mode == mode;
						}
						BindingMode::Owned => {
							let root_ty = self.body.shallow_resolve_ty(
								&self.sema.types,
								self.body.local(local).ty,
							);
							let is_owned_ptr = matches!(
								self.sema.types.resolve(root_ty),
								Type::Pointer { .. }
							);
							return is_owned_ptr
								|| self.body.local(local).mut_span.is_some();
						}
					}
				}
				PlaceKind::Deref { pointer, .. } => {
					if let Some(root) = self.body.expr_root_local(pointer)
						&& self.graph.local_mode(root)
							== BindingMode::Borrowed(BorrowMode::Shared)
					{
						return false;
					}
					return true;
				}
				PlaceKind::Field { object, field, .. } => {
					let object_ty = self.body.shallow_resolve_ty(
						&self.sema.types,
						self.body.place(object).ty,
					);
					let owner = match *self.sema.types.resolve(object_ty) {
						Type::Struct { struct_index, .. } => {
							Some(FieldOwner::Struct(struct_index))
						}
						Type::Enum { enum_index, .. } => {
							Some(FieldOwner::Enum(enum_index))
						}
						_ => None,
					};
					if let Some(owner) = owner {
						let fields = owner.fields(&self.sema.decls);
						if self
							.sema
							.decls
							.fields
							.mut_span(fields, field)
							.is_none()
						{
							return false;
						}
					}
					at = object;
				}
				PlaceKind::Element { object, .. } => {
					at = object;
				}
			}
		}
	}

	fn create_borrow(
		&mut self,
		site_expr: ExprIdx,
		origin: PlaceIdx,
		mode: BorrowMode,
		is_address: bool,
		state: &FlowState,
	) -> LoanId {
		let mut parent_loan = None;

		if let Some(root) = self.body.place_root_local(origin) {
			self.check_not_moved(root, site_expr, state);
			let root_mode = self.graph.local_mode(root);

			// If borrowing a binding that itself holds a loan, chain as a
			// reborrow in the borrow graph.
			if let LoanSlot::Loan(existing) = self.graph.local_slot(root) {
				parent_loan = Some(existing);
			}

			// Cannot take `&mut` from a `&` binding.
			if mode == BorrowMode::Exclusive
				&& root_mode == BindingMode::Borrowed(BorrowMode::Shared)
			{
				let name = self.local_name(root).to_owned();
				let site = self.span_of(self.body.span(site_expr));
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::CannotMutateImmutable.code())
						.with_message(format!(
							"cannot mutably borrow `{name}` through a \
							 shared borrow"
						))
						.with_label(site.primary_label()),
				);
			} else if mode == BorrowMode::Exclusive
				&& !self.is_place_writable(origin)
			{
				let name = self.local_name(root).to_owned();
				let site = self.span_of(self.body.span(site_expr));
				let declared = self.span_of(self.body.local(root).name.span);
				let hint = match root_mode {
					BindingMode::Borrowed(BorrowMode::Exclusive) => {
						format!("declare it `&mut {name}`")
					}
					_ => format!("declare it `mut {name}`"),
				};
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::CannotMutateImmutable.code())
						.with_message(format!(
							"cannot take exclusive borrow `&mut` of \
							 immutable `{name}`"
						))
						.with_label(site.primary_label())
						.with_label(
							declared.secondary_label().with_message(hint),
						),
				);
			}

			self.check_access(
				site_expr,
				self.body.span(site_expr),
				state,
				root,
				Access::Borrow(mode),
				None,
			);
		} else if mode == BorrowMode::Exclusive
			&& !self.is_place_writable(origin)
		{
			let site = self.span_of(self.body.span(site_expr));
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::CannotMutateImmutable.code())
					.with_message(
						"cannot take exclusive borrow `&mut` of static data",
					)
					.with_label(site.primary_label()),
			);
		}

		let loan = self.graph.push_loan(Loan {
			mode,
			origin,
			parent: parent_loan,
			site: site_expr,
			is_address,
		});
		self.check_in_flight(site_expr, loan);
		loan
	}

	fn check_expr(
		&mut self,
		expr: ExprIdx,
		state: &mut FlowState,
		use_kind: UseKind,
	) -> LoanSlot {
		match self.body.kind(expr) {
			ExprKind::Error
			| ExprKind::Int(_)
			| ExprKind::Float(_)
			| ExprKind::Char(_)
			| ExprKind::String(_)
			| ExprKind::Const { .. }
			| ExprKind::AbstractConst { .. }
			| ExprKind::ConstParam { .. }
			| ExprKind::NextDiscriminant(_)
			| ExprKind::Global(_)
			| ExprKind::Memory(_)
			| ExprKind::Function { .. } => LoanSlot::Owned,

			ExprKind::Local(local) => {
				self.check_local_use(expr, local, state, use_kind)
			}

			ExprKind::Borrow { mode, place } => {
				self.check_place_exprs(place, state);
				let loan = self.create_borrow(expr, place, mode, false, state);
				LoanSlot::Loan(loan)
			}

			ExprKind::AddressOf { place, mode } => {
				self.check_place_exprs(place, state);
				let loan = self.create_borrow(expr, place, mode, true, state);
				LoanSlot::Loan(loan)
			}

			ExprKind::FieldAccess { object, .. } => {
				self.check_expr(object, state, UseKind::Place);
				let ty = self.body.ty(expr);
				if use_kind != UseKind::Place
					&& !self.is_copy(ty)
					&& let Some(root) = self.body.expr_root_local(expr)
				{
					let name = self.local_name(root).to_owned();
					let site = self.span_of(self.body.span(expr));
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::UseAfterMove.code())
							.with_message(format!(
								"cannot move out of a field of `{name}`"
							))
							.with_label(site.primary_label().with_message(
								"partial move of non-`Copy` field",
							))
							.with_note(
								"borrow the field with `&` / `&mut`, or \
								 destructure the value",
							),
					);
				}
				LoanSlot::Owned
			}

			ExprKind::Load(place) => {
				self.check_place_exprs(place, state);
				let ty = self.body.ty(expr);
				if use_kind != UseKind::Place && !self.is_copy(ty) {
					let site = self.span_of(self.body.span(expr));
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::UseAfterMove.code())
							.with_message(
								"cannot move a non-`Copy` value out of \
								 linear memory",
							)
							.with_label(
								site.primary_label().with_message(
									"move out of memory occurs here",
								),
							)
							.with_note(
								"borrow it with `&` / `&mut` or `.&` / \
								 `.&mut` instead",
							),
					);
				}
				LoanSlot::Owned
			}

			ExprKind::Array { elements } => {
				for &elem in self.body.args(elements) {
					let slot = self.check_expr(elem, state, UseKind::Move);
					self.check_no_escape(
						slot,
						self.body.span(elem),
						Escape::ArrayElement,
					);
				}
				LoanSlot::Owned
			}

			ExprKind::ArrayRepeat { value, count } => {
				let slot = self.check_expr(value, state, UseKind::Move);
				self.check_no_escape(
					slot,
					self.body.span(value),
					Escape::ArrayRepeat,
				);
				if let Some(count) = count {
					self.check_expr(count, state, UseKind::Move);
				}
				LoanSlot::Owned
			}

			ExprKind::Static { value } => {
				let slot = self.check_expr(value, state, UseKind::Move);
				self.check_no_escape(
					slot,
					self.body.span(value),
					Escape::Static,
				);
				LoanSlot::Owned
			}

			ExprKind::MaterializeSingleton { expr: inner, .. } => {
				self.check_expr(inner, state, UseKind::Move)
			}

			ExprKind::PrimitiveUnary { operand, .. } => {
				self.check_expr(operand, state, UseKind::Move);
				LoanSlot::Owned
			}

			ExprKind::PrimitiveBinary { op, lhs, rhs } => {
				self.check_expr(lhs, state, UseKind::Move);
				if matches!(op, BinaryOp::And | BinaryOp::Or) {
					let mut rhs_state = state.clone();
					self.check_expr(rhs, &mut rhs_state, UseKind::Move);
					state.join_from(&rhs_state);
				} else {
					self.check_expr(rhs, state, UseKind::Move);
				}
				LoanSlot::Owned
			}

			ExprKind::Tuple { elements, order } => {
				// Elements are checked in written (evaluation) order; their
				// slots are kept in declared order, the tuple type's.
				let elems = self.body.args(elements);
				let mut slots: SmallVec<[LoanSlot; 4]> =
					SmallVec::from_elem(LoanSlot::Owned, elems.len());
				let temp_mark = self.temp_loans.len();
				for (at, &elem) in elems.iter().enumerate() {
					let slot = self.check_expr(elem, state, UseKind::Move);
					self.graph
						.for_each_loan(slot, |id| self.temp_loans.push(id));
					slots[usize::from(self.body.declared_index(order, at))] =
						slot;
				}
				self.temp_loans.truncate(temp_mark);
				if slots.iter().all(|slot| matches!(slot, LoanSlot::Owned)) {
					LoanSlot::Owned
				} else {
					self.graph.push_compound_slots(&slots)
				}
			}

			ExprKind::StructConstructor { fields, .. } => {
				let slot = self.check_expr(fields, state, UseKind::Move);
				self.check_no_escape(
					slot,
					self.body.span(fields),
					Escape::StructField,
				);
				LoanSlot::Owned
			}

			ExprKind::Call { function, args, .. }
			| ExprKind::AbstractCall {
				method: function,
				args,
				..
			} => {
				self.check_call(expr, function, None, args, state);
				LoanSlot::Owned
			}

			ExprKind::MethodCall {
				function,
				receiver,
				args,
				..
			}
			| ExprKind::AbstractMethodCall {
				method: function,
				receiver,
				args,
				..
			} => {
				self.check_call(expr, function, Some(receiver), args, state);
				LoanSlot::Owned
			}

			ExprKind::CallRef { callee, args } => {
				self.check_expr(callee, state, UseKind::Move);
				let slot = self.check_expr(args, state, UseKind::Move);
				self.check_no_escape(
					slot,
					self.body.span(args),
					Escape::FunctionReference,
				);
				LoanSlot::Owned
			}

			ExprKind::Block {
				scope,
				statements,
				result,
			} => {
				let target = self.target_for_construct[usize::from(expr)];
				if let Some(target) = target {
					self.break_states[usize::from(target)] = None;
					self.break_joins[usize::from(target)] = None;
				}
				for &stmt in self.body.args(statements) {
					self.check_expr(stmt, state, UseKind::Move);
				}
				let result_slot = match result {
					Some(res) => self.check_expr(res, state, use_kind),
					None => LoanSlot::Owned,
				};
				// The block's value comes from its `break`s and its result,
				// which must agree on their borrows.
				let mut joined = target.and_then(|target| {
					self.break_joins[usize::from(target)].take()
				});
				if state.reachable {
					let at = result.map_or(expr, |res| self.value_expr(res));
					self.join_borrows(
						&mut joined,
						result_slot,
						at,
						JoinSite::Breaks,
					);
				}
				if let Some(target) = target
					&& let Some(break_state) =
						self.break_states[usize::from(target)].take()
				{
					state.join_from(&break_state);
				}
				if expr == self.body.root() {
					// The function's result: `return`'s rule, which allows
					// no borrow at all, checks it.
					return joined
						.map_or(LoanSlot::Owned, |joined| joined.slot);
				}
				self.leave_region(joined, Region::Block(scope))
			}

			ExprKind::LocalDeclaration { pattern, value } => {
				let slot = self.check_expr(value, state, UseKind::Move);
				self.bind_pattern(pattern, slot, value, state);
				LoanSlot::Owned
			}

			ExprKind::Match { scrutinee, arms } => {
				// Only a pattern binding a name takes the subject; one that
				// binds nothing (`_`, a constant) reads it. An arm's scope
				// holds the names its pattern binds.
				let binds = self
					.body
					.arms(arms)
					.iter()
					.any(|arm| self.body.scope_locals(arm.scope).len() > 0);
				let scr_use =
					if binds { UseKind::Move } else { UseKind::Place };
				let scr_slot = self.check_expr(scrutinee, state, scr_use);
				let base = state.clone();
				let mut joined_state =
					FlowState::unreachable(self.body.locals().len());
				let mut joined = None;
				for arm in self.body.arms(arms) {
					let mut arm_state = base.clone();
					self.bind_pattern(
						arm.pattern,
						scr_slot,
						scrutinee,
						&mut arm_state,
					);
					let slot =
						self.check_expr(arm.body, &mut arm_state, use_kind);
					if arm_state.reachable {
						let at = self.value_expr(arm.body);
						let arm_joined = Some(Joined { slot, at });
						let slot = self.leave_region(
							arm_joined,
							Region::MatchArm(arm.scope),
						);
						self.join_borrows(
							&mut joined,
							slot,
							at,
							JoinSite::MatchArms,
						);
					}
					joined_state.join_from(&arm_state);
				}
				*state = joined_state;
				joined.map_or(LoanSlot::Owned, |joined| joined.slot)
			}

			ExprKind::IfElse {
				condition,
				then_block,
				else_block,
			} => {
				self.check_expr(condition, state, UseKind::Move);
				let mut joined = None;
				let mut then_state = state.clone();
				let then_slot =
					self.check_expr(then_block, &mut then_state, use_kind);
				if then_state.reachable {
					let at = self.value_expr(then_block);
					self.join_borrows(
						&mut joined,
						then_slot,
						at,
						JoinSite::IfBranches,
					);
				}
				let mut else_state = state.clone();
				// Without `else`, the missing branch gives `()`: owned.
				let (else_slot, else_at) = match else_block {
					Some(else_block) => (
						self.check_expr(else_block, &mut else_state, use_kind),
						self.value_expr(else_block),
					),
					None => (LoanSlot::Owned, expr),
				};
				if else_state.reachable {
					self.join_borrows(
						&mut joined,
						else_slot,
						else_at,
						JoinSite::IfBranches,
					);
				}
				*state = then_state;
				state.join_from(&else_state);
				joined.map_or(LoanSlot::Owned, |joined| joined.slot)
			}

			ExprKind::Loop { scope, entry, body } => {
				let entry_slot = match entry {
					Some(entry) => self.check_expr(entry, state, UseKind::Move),
					None => LoanSlot::Owned,
				};
				// Each parameter holds its part of the first state: a loop
				// carries a borrow exactly as a `local` does.
				let entry_slot =
					self.check_loop_state_borrows(scope, entry_slot);
				let params = self.body.scope_locals(scope);
				let param_count = params.len();
				for (at, param) in params.enumerate() {
					let slot = self.state_element(entry_slot, at, param_count);
					self.bind_local(param, slot, entry.unwrap_or(expr), state);
				}
				let first_state = Joined {
					slot: entry_slot,
					at: entry.unwrap_or(expr),
				};
				let target = self.target_for_construct[usize::from(expr)]
					.expect("every loop has a jump target");

				// The loop's first state is also the state every iteration
				// starts from: a back edge must give it back (as it must
				// give back the first state's borrows), so one pass suffices.
				self.break_states[usize::from(target)] = None;
				self.continue_states[usize::from(target)] = None;
				self.break_joins[usize::from(target)] = None;
				self.continue_joins[usize::from(target)] = Some(first_state);
				let entry_state = state.clone();
				self.check_loop_body(body, state, target);
				let mut repeat = std::mem::replace(
					state,
					FlowState::unreachable(self.body.locals().len()),
				);
				if let Some(continued) =
					self.continue_states[usize::from(target)].take()
				{
					repeat.join_from(&continued);
				}
				self.check_repeat_state(&entry_state, &repeat, scope, target);
				self.continue_joins[usize::from(target)] = None;

				*state = self.break_states[usize::from(target)]
					.take()
					.unwrap_or_else(|| {
						FlowState::unreachable(self.body.locals().len())
					});
				let joined = self.break_joins[usize::from(target)].take();
				self.leave_region(joined, Region::Loop(scope))
			}

			ExprKind::Break { target, value } => {
				let slot = match value {
					Some(value) => self.check_expr(value, state, UseKind::Move),
					None => LoanSlot::Owned,
				};
				if state.reachable {
					let mut joined =
						self.break_joins[usize::from(target)].take();
					let at = value.map_or(expr, |value| self.value_expr(value));
					self.join_borrows(&mut joined, slot, at, JoinSite::Breaks);
					self.break_joins[usize::from(target)] = joined;
				}
				let slot = &mut self.break_states[usize::from(target)];
				match slot {
					Some(existing) => {
						existing.join_from(state);
					}
					None => *slot = Some(state.clone()),
				}
				state.reachable = false;
				LoanSlot::Owned
			}

			ExprKind::Continue { target, value } => {
				let slot = match value {
					Some(value) => self.check_expr(value, state, UseKind::Move),
					None => LoanSlot::Owned,
				};
				if state.reachable {
					let at = value.map_or(expr, |value| self.value_expr(value));
					self.join_next_state(target, slot, at);
				}
				let slot = &mut self.continue_states[usize::from(target)];
				match slot {
					Some(existing) => {
						existing.join_from(state);
					}
					None => *slot = Some(state.clone()),
				}
				state.reachable = false;
				LoanSlot::Owned
			}

			ExprKind::Return { value } => {
				if let Some(value) = value {
					let slot = self.check_expr(value, state, UseKind::Move);
					self.check_no_escape(
						slot,
						self.body.span(value),
						Escape::Return,
					);
				}
				state.reachable = false;
				LoanSlot::Owned
			}

			ExprKind::Drop { value } => {
				self.check_expr(value, state, UseKind::Move);
				LoanSlot::Owned
			}

			ExprKind::Assign { target, value } => {
				let val_slot = self.check_expr(value, state, UseKind::Move);
				self.check_no_escape(
					val_slot,
					self.body.span(value),
					Escape::Assign,
				);
				self.check_assign_target(expr, target, state);
				LoanSlot::Owned
			}

			ExprKind::Store { place, value } => {
				let val_slot = self.check_expr(value, state, UseKind::Move);
				self.check_no_escape(
					val_slot,
					self.body.span(value),
					Escape::Store,
				);
				self.check_place_exprs(place, state);
				self.check_mem_store_target(expr, place, state);
				LoanSlot::Owned
			}

			ExprKind::PrimitiveCompoundAssign { target, value, .. }
			| ExprKind::ConcreteCompoundAssign { target, value, .. }
			| ExprKind::AbstractCompoundAssign { target, value, .. } => {
				self.check_expr(value, state, UseKind::Move);
				self.check_assign_target(expr, target, state);
				LoanSlot::Owned
			}

			ExprKind::PrimitiveCompoundStore { place, value, .. }
			| ExprKind::ConcreteCompoundStore { place, value, .. }
			| ExprKind::AbstractCompoundStore { place, value, .. } => {
				self.check_expr(value, state, UseKind::Move);
				self.check_place_exprs(place, state);
				self.check_mem_store_target(expr, place, state);
				LoanSlot::Owned
			}
		}
	}

	fn check_local_use(
		&mut self,
		expr: ExprIdx,
		local: LocalIdx,
		state: &mut FlowState,
		use_kind: UseKind,
	) -> LoanSlot {
		let slot = self.graph.local_slot(local);
		let mode = self.graph.local_mode(local);
		let is_copy = self.is_copy(self.body.local(local).ty);

		if !self.check_not_moved(local, expr, state) {
			// Reported: what it held is unknown, as after a mismatch.
			return LoanSlot::Error;
		}

		if use_kind == UseKind::Place {
			// Place use (e.g. `s.field` read): only check against active `&mut` loans.
			self.check_access(
				expr,
				self.body.span(expr),
				state,
				local,
				Access::Read,
				Some(local),
			);
			return slot;
		}

		// If `local` holds a borrow (or compound tuple of borrows), using it
		// passes its loan slot along (e.g. `local args = (&a, &mut b); call(args)`).
		if !matches!(slot, LoanSlot::Owned) {
			self.check_access(
				expr,
				self.body.span(expr),
				state,
				local,
				Access::Use,
				Some(local),
			);
			match use_kind {
				// A name passes bare only the mode it is declared with: a
				// `&mut` borrow lends through a name declared `&mut`, which
				// the type checker writes as a borrow of it, and to a `&`
				// parameter only as `&name`.
				UseKind::BorrowedArgument(expected)
					if self.holds_exclusive(slot) =>
				{
					let name = self.local_name(local).to_owned();
					let site = self.span_of(self.body.span(expr));
					let diagnostic = match expected {
						BorrowMode::Exclusive => Diagnostic::error()
							.with_message(format!(
								"`{name}` holds a `&mut` borrow but is not \
								 declared `&mut`, so it cannot lend it"
							))
							.with_label(site.primary_label())
							.with_label(
								self.span_of(self.body.local(local).name.span)
									.secondary_label()
									.with_message(format!(
										"declare it `&mut {name}`"
									)),
							),
						BorrowMode::Shared => Diagnostic::error()
							.with_message(format!(
								"mismatched argument mode: parameter expects \
								 {}, found {}",
								BindingMode::Borrowed(BorrowMode::Shared)
									.label(),
								BindingMode::Borrowed(BorrowMode::Exclusive)
									.label(),
							))
							.with_label(
								site.primary_label()
									.with_message("pass with `&` here"),
							),
					};
					self.sema.diagnostics.push(
						diagnostic.with_code(
							DiagnosticCode::BorrowModeMismatch.code(),
						),
					);
					return LoanSlot::Error;
				}
				UseKind::BorrowedArgument(_) => {
					let mut passed = SmallVec::<[LoanId; 4]>::new();
					self.graph.for_each_loan(slot, |id| passed.push(id));
					for loan in passed {
						self.check_in_flight(expr, loan);
					}
				}
				// Read here; whoever the borrow goes on to moves it
				// (`hand_over`).
				UseKind::Move | UseKind::Place => {}
			}
			return slot;
		}

		// Plain value use: either Copy (read) or Move.
		if is_copy {
			self.check_access(
				expr,
				self.body.span(expr),
				state,
				local,
				Access::Read,
				Some(local),
			);
			return LoanSlot::Owned;
		}

		// Non-Copy value in Move position.
		if !mode.is_owned() {
			let name = self.local_name(local).to_owned();
			let site = self.span_of(self.body.span(expr));
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::UseAfterMove.code())
					.with_message(format!(
						"cannot move out of borrowed binding `{name}`"
					))
					.with_label(
						site.primary_label()
							.with_message("move of borrowed value here"),
					),
			);
			return LoanSlot::Owned;
		}

		self.check_access(
			expr,
			self.body.span(expr),
			state,
			local,
			Access::Move,
			Some(local),
		);

		state.moved.insert(local);
		state.moved_at[usize::from(local)] = Some(expr);
		LoanSlot::Owned
	}

	fn check_assign_target(
		&mut self,
		assign_expr: ExprIdx,
		target: ExprIdx,
		state: &mut FlowState,
	) {
		if let Some(root) = self.body.expr_root_local(target) {
			self.check_writable_binding(target, root);
		}
		match self.body.kind(target) {
			ExprKind::Local(local) => {
				if self.graph.local_mode(local)
					== BindingMode::Borrowed(BorrowMode::Shared)
				{
					let name = self.local_name(local).to_owned();
					let site = self.span_of(self.body.span(target));
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::CannotMutateImmutable.code(),
							)
							.with_message(format!(
								"cannot assign to shared borrow `{name}`"
							))
							.with_label(site.primary_label()),
					);
				}
				self.check_access(
					assign_expr,
					self.body.span(target),
					state,
					local,
					Access::Assign,
					None,
				);
				// Reassignment restores a previously moved local.
				state.moved.remove(local);
				state.moved_at[usize::from(local)] = None;
			}
			_ => {
				if let Some(root) = self.body.expr_root_local(target) {
					self.check_not_moved(root, target, state);
					if self.graph.local_mode(root)
						== BindingMode::Borrowed(BorrowMode::Shared)
					{
						let name = self.local_name(root).to_owned();
						let site = self.span_of(self.body.span(target));
						self.sema.diagnostics.push(
							Diagnostic::error()
								.with_code(
									DiagnosticCode::CannotMutateImmutable
										.code(),
								)
								.with_message(format!(
									"cannot mutate `{name}` through a shared \
									 borrow"
								))
								.with_label(site.primary_label()),
						);
					}
					self.check_access(
						assign_expr,
						self.body.span(target),
						state,
						root,
						Access::Mutate,
						None,
					);
				}
			}
		}
	}

	/// An assignment writes its root local, which must say so where it is
	/// declared: an owned one `mut`, one holding a `&mut` borrow `&mut`.
	/// A shared borrow is reported by the caller, as never writable.
	fn check_writable_binding(&mut self, target: ExprIdx, local: LocalIdx) {
		let data = *self.body.local(local);
		let held = self.graph.local_mode(local);
		if data.mut_span.is_some()
			|| held == BindingMode::Borrowed(BorrowMode::Shared)
		{
			return;
		}
		let name = self.local_name(local).to_owned();
		let mut root = target;
		while let ExprKind::FieldAccess { object, .. } = self.body.kind(root) {
			root = object;
		}
		let site = self.span_of(self.body.span(root));
		let declared = self.span_of(data.name.span);
		if data.mode == BindingMode::Borrowed(BorrowMode::Exclusive) {
			self.check_assignable_borrow(&name, data.ty, site, declared);
			return;
		}
		let hint = match held {
			BindingMode::Borrowed(BorrowMode::Exclusive) => {
				format!("declare it `&mut {name}`")
			}
			_ => format!("declare it `mut {name}`"),
		};
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::CannotMutateImmutable.code())
				.with_message(format!(
					"cannot assign to immutable local `{name}`"
				))
				.with_label(site.primary_label())
				.with_label(declared.secondary_label().with_message(hint)),
		);
	}

	/// A `&mut` binding is assigned only where it is the borrowed value, its
	/// type giving itself back (`CopyOut == Self`). A pointer's borrows what
	/// it points to, so assigning it would point the borrow elsewhere; a type
	/// parameter may be a pointer unless a bound says it is not.
	fn check_assignable_borrow(
		&mut self,
		name: &str,
		ty: TypeIndex,
		site: SourceSpan,
		declared: SourceSpan,
	) {
		let Some(copy_out) = self.copy_out(ty) else {
			return;
		};
		let ty = self.body.resolve_ty(&mut self.sema.types, ty);
		if copy_out == ty {
			return;
		}
		let diagnostic =
			if copy_out == TypeIndex::UNIT {
				Diagnostic::error()
					.with_message(format!(
						"cannot assign to `{name}`: a `&mut` pointer borrows the \
					 memory it points to"
					))
					.with_label(site.primary_label().with_message(format!(
						"write through it with `{name}.*`"
					)))
			} else {
				let ty = self
					.sema
					.type_formatter_in(self.strings, self.env)
					.display_type(ty);
				Diagnostic::error()
					.with_message(format!(
						"cannot assign to `{name}`: `{ty}` may be a pointer, \
					 which a `&mut` binding borrows through"
					))
					.with_label(site.primary_label())
					.with_label(
						declared
							.secondary_label()
							.with_message(format!("declared `{ty}` here")),
					)
					.with_notes(vec![format!(
						"bound it `{ty}: StackValue::{{ CopyOut == {ty} }}` to \
					 assign the value"
					)])
			};
		self.sema.diagnostics.push(
			diagnostic.with_code(DiagnosticCode::CannotMutateImmutable.code()),
		);
	}

	fn check_mem_store_target(
		&mut self,
		store_expr: ExprIdx,
		place: PlaceIdx,
		state: &FlowState,
	) {
		if let Some(root) = self.body.place_root_local(place) {
			self.check_not_moved(root, store_expr, state);
			if self.graph.local_mode(root)
				== BindingMode::Borrowed(BorrowMode::Shared)
			{
				let name = self.local_name(root).to_owned();
				let site = self.span_of(self.body.span(store_expr));
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::CannotMutateImmutable.code())
						.with_message(format!(
							"cannot write through shared borrow `{name}`"
						))
						.with_label(site.primary_label()),
				);
			}
			self.check_access(
				store_expr,
				self.body.span(store_expr),
				state,
				root,
				Access::WriteThrough,
				None,
			);
		}
	}

	/// Checks sub-expressions (like array indices, deref pointers, or
	/// temporaries) inside a [`PlaceIdx`] without moving the place itself.
	fn check_place_exprs(&mut self, place: PlaceIdx, state: &mut FlowState) {
		match self.body.place(place).kind {
			PlaceKind::Local(_) => {}
			PlaceKind::Temp(expr) | PlaceKind::Static(expr) => {
				self.check_expr(expr, state, UseKind::Move);
			}
			PlaceKind::Deref { pointer, .. } => {
				self.check_expr(pointer, state, UseKind::Place);
			}
			PlaceKind::Field { object, .. } => {
				self.check_place_exprs(object, state);
			}
			PlaceKind::Element { object, index } => {
				self.check_place_exprs(object, state);
				self.check_expr(index, state, UseKind::Move);
			}
		}
	}

	fn check_call(
		&mut self,
		call_expr: ExprIdx,
		callee: FunctionIdx,
		receiver: Option<ExprIdx>,
		args: ExprIdx,
		state: &mut FlowState,
	) {
		let param_count =
			self.sema.functions[usize::from(callee)].param_types().len();
		let temp_mark = self.temp_loans.len();
		let mut param_offset = 0usize;

		if let Some(receiver) = receiver {
			let mode = self.sema.functions[usize::from(callee)].param_mode(0);
			let slot = self.check_expr(receiver, state, mode.argument_use());
			self.graph
				.for_each_loan(slot, |id| self.temp_loans.push(id));
			self.verify_arg_mode(
				call_expr,
				ParamIdx::new(0),
				mode,
				slot,
				self.body.span(receiver),
			);
			param_offset = 1;
		}

		let remaining = param_count.saturating_sub(param_offset);
		if remaining == 0 {
			self.check_expr(args, state, UseKind::Move);
		} else if remaining == 1 {
			let param_idx = param_offset;
			let mode =
				self.sema.functions[usize::from(callee)].param_mode(param_idx);
			let slot = self.check_expr(args, state, mode.argument_use());
			self.graph
				.for_each_loan(slot, |id| self.temp_loans.push(id));
			self.verify_arg_mode(
				call_expr,
				ParamIdx::new(param_idx as u32),
				mode,
				slot,
				self.body.span(args),
			);
		} else {
			match self.body.kind(args) {
				ExprKind::Tuple { elements, order } => {
					let elems = self.body.args(elements);
					for (at, &elem) in elems.iter().enumerate() {
						let declared = match order {
							ElementOrder::InOrder => param_offset + at,
							ElementOrder::Permuted { .. } => {
								usize::from(self.body.declared_index(order, at))
									+ param_offset
							}
						};
						let mode = self.sema.functions[usize::from(callee)]
							.param_mode(declared);
						let slot =
							self.check_expr(elem, state, mode.argument_use());
						self.graph
							.for_each_loan(slot, |id| self.temp_loans.push(id));
						self.verify_arg_mode(
							call_expr,
							ParamIdx::new(declared as u32),
							mode,
							slot,
							self.body.span(elem),
						);
					}
				}
				_ => {
					// Single tuple value passed for multiple params, e.g.
					// `local args = (&a, &mut b, c); call(args)`.
					let slot = self.check_expr(args, state, UseKind::Move);
					self.hand_over(slot, args, state);
					self.graph
						.for_each_loan(slot, |id| self.temp_loans.push(id));
					for i in 0..remaining {
						let param_idx = param_offset + i;
						let mode = self.sema.functions[usize::from(callee)]
							.param_mode(param_idx);
						let elem_slot = match slot {
							LoanSlot::Compound(range) => {
								let slots = self.graph.compound_slots(range);
								slots.get(i).copied().unwrap_or(LoanSlot::Owned)
							}
							other => other,
						};
						self.verify_arg_mode(
							call_expr,
							ParamIdx::new(param_idx as u32),
							mode,
							elem_slot,
							self.body.span(args),
						);
					}
				}
			}
		}

		self.temp_loans.truncate(temp_mark);
	}

	fn verify_arg_mode(
		&mut self,
		call_expr: ExprIdx,
		param: ParamIdx,
		expected: BindingMode,
		given: LoanSlot,
		arg_span: TextSpan,
	) {
		match (expected, given) {
			(_, LoanSlot::Error) | (BindingMode::Owned, LoanSlot::Owned) => {}
			(BindingMode::Borrowed(exp_mode), LoanSlot::Loan(loan_id)) => {
				let loan = *self.graph.loan(loan_id);
				if loan.mode != exp_mode {
					let site = self.span_of(arg_span);
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::BorrowModeMismatch.code(),
							)
							.with_message(format!(
								"mismatched borrow mode: expected {}, \
								 found {}",
								expected.label(),
								BindingMode::Borrowed(loan.mode).label(),
							))
							.with_label(site.primary_label()),
					);
				} else if exp_mode == BorrowMode::Exclusive {
					// Where the callee's instance gives the value back
					// (`CopyOut`), lowering writes it here.
					self.graph.push_write_back(WriteBack {
						call: call_expr,
						param,
						target: loan.origin,
					});
				}
			}
			(BindingMode::Owned, LoanSlot::Loan(loan_id)) => {
				let found =
					BindingMode::Borrowed(self.graph.loan(loan_id).mode);
				let site = self.span_of(arg_span);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::BorrowModeMismatch.code())
						.with_message(format!(
							"mismatched argument mode: parameter expects \
							 an owned value, found {}",
							found.label(),
						))
						.with_label(site.primary_label()),
				);
			}
			(BindingMode::Borrowed(_), LoanSlot::Owned) => {
				let site = self.span_of(arg_span);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::BorrowModeMismatch.code())
						.with_message(format!(
							"mismatched argument mode: parameter expects \
							 {}, found an owned value",
							expected.label(),
						))
						.with_label(site.primary_label().with_message(
							format!(
								"pass with `{}` here",
								expected.borrow_mode().unwrap().as_str()
							),
						)),
				);
			}
			(_, LoanSlot::Compound(_)) => {
				// Compound tuple passed as a single parameter: check no escape
				// if owned.
				if expected.is_owned() {
					self.check_no_escape(
						given,
						arg_span,
						Escape::OwnedArgument,
					);
				}
			}
		}
	}

	/// Initializes `local` with a value holding `slot`'s loans.
	fn bind_local(
		&mut self,
		local: LocalIdx,
		slot: LoanSlot,
		at: ExprIdx,
		state: &mut FlowState,
	) {
		let slot = self.check_declared_mode(local, slot);
		self.hand_over(slot, at, state);
		state.initialized.insert(local);
		state.moved.remove(local);
		state.moved_at[usize::from(local)] = None;
		self.graph.set_local_slot(local, slot);
		if let LoanSlot::Loan(loan_id) = slot {
			self.check_named_place(loan_id);
			let mode = self.graph.loan(loan_id).mode;
			self.graph
				.set_local_mode(local, BindingMode::Borrowed(mode));
			if let Some(mut_span) = self.body.local(local).mut_span {
				let site = self.span_of(mut_span);
				let hint = match mode {
					BorrowMode::Exclusive => "write `&mut` in place of `mut`",
					BorrowMode::Shared => "remove `mut` here",
				};
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::CannotMutateImmutable.code())
						.with_message("a borrowed binding cannot be `mut`")
						.with_label(site.primary_label().with_message(hint)),
				);
			}
		}
	}

	/// A mode written on a local (`local &mut q`) is what it expects, held
	/// to what its value gives as a parameter's is to its argument: the
	/// value's borrow is the binding's, the mode only checks it. Returns
	/// what the binding holds: the value's slot, or an error slot when the
	/// modes differ, so the value is not taken and later uses of the
	/// binding are not reported again.
	fn check_declared_mode(
		&mut self,
		local: LocalIdx,
		slot: LoanSlot,
	) -> LoanSlot {
		let BindingMode::Borrowed(expected) = self.body.local(local).mode
		else {
			return slot;
		};
		let matches = match slot {
			LoanSlot::Error => true,
			LoanSlot::Loan(loan) => self.graph.loan(loan).mode == expected,
			LoanSlot::Owned | LoanSlot::Compound(_) => false,
		};
		if matches {
			return slot;
		}
		let name = self.local_name(local).to_owned();
		let site = self.span_of(self.body.local(local).name.span);
		let expected = BindingMode::Borrowed(expected).label();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::BorrowModeMismatch.code())
				.with_message(format!(
					"mismatched binding mode: `{name}` expects {expected}, \
					 its value gives {}",
					self.describe_slot(slot)
				))
				.with_label(
					site.primary_label()
						.with_message(format!("declared {expected} here")),
				),
		);
		LoanSlot::Error
	}

	/// A local `&mut` binding is another name for the place it borrows, so
	/// the place must be one a name can stand for: a local's, not one in
	/// linear memory, whose address is computed.
	fn check_named_place(&mut self, loan_id: LoanId) {
		let loan = *self.graph.loan(loan_id);
		if loan.mode != BorrowMode::Exclusive
			|| loan.is_address
			|| self.body.place_memory(loan.origin).is_none()
		{
			return;
		}
		let site = self.span_of(self.body.span(loan.site));
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::BorrowModeMismatch.code())
				.with_message(
					"a `&mut` binding cannot borrow a place in linear memory",
				)
				.with_label(
					site.primary_label()
						.with_message("this borrows a place in memory"),
				)
				.with_note(
					"pass `&mut` to the call directly, or take the place's \
					 address with `.&mut`",
				),
		);
	}

	/// A loop state is a value each iteration gives anew, so it cannot hold
	/// a `&mut` borrow, which names a place. Gives the first state's slot.
	fn check_loop_state_borrows(
		&mut self,
		scope: ScopeIdx,
		entry_slot: LoanSlot,
	) -> LoanSlot {
		let params: SmallVec<[LocalIdx; 4]> =
			self.body.scope_locals(scope).collect();
		let mut rejected = false;
		for (at, &param) in params.iter().enumerate() {
			let slot = self.state_element(entry_slot, at, params.len());
			let mut value_borrow = false;
			self.graph.for_each_loan(slot, |id| {
				let loan = self.graph.loan(id);
				value_borrow |=
					loan.mode == BorrowMode::Exclusive && !loan.is_address;
			});
			if !value_borrow {
				continue;
			}
			rejected = true;
			let name = self.local_name(param).to_owned();
			let site = self.span_of(self.body.local(param).name.span);
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::BorrowEscape.code())
					.with_message("a loop state cannot hold a `&mut` borrow")
					.with_label(site.primary_label().with_message(format!(
						"`{name}` would hold a `&mut` borrow"
					)))
					.with_note(
						"borrow it before the loop and use that binding inside",
					),
			);
		}
		if rejected {
			LoanSlot::Error
		} else {
			entry_slot
		}
	}

	/// A `&mut` borrow has one holder: `slot` going on, to a binding or to
	/// a call that takes a tuple of borrows whole, moves each of its `&mut`
	/// borrows from the locals holding it. A read (`r + 1`) does not.
	fn hand_over(
		&mut self,
		slot: LoanSlot,
		at: ExprIdx,
		state: &mut FlowState,
	) {
		let mut exclusive = SmallVec::<[LoanId; 4]>::new();
		self.graph.for_each_loan(slot, |id| {
			if self.graph.loan(id).mode == BorrowMode::Exclusive {
				exclusive.push(id);
			}
		});
		if exclusive.is_empty() {
			return;
		}
		for holder in state.initialized.iter().collect::<SmallVec<[_; 8]>>() {
			if state.moved.contains(holder) {
				continue;
			}
			let mut holds = false;
			self.graph
				.for_each_loan(self.graph.local_slot(holder), |id| {
					holds |= exclusive.contains(&id);
				});
			if holds {
				state.moved.insert(holder);
				state.moved_at[usize::from(holder)] = Some(at);
			}
		}
	}

	/// Whether `slot` holds a `&mut` borrow (a value borrow or an address).
	fn holds_exclusive(&self, slot: LoanSlot) -> bool {
		let mut exclusive = false;
		self.graph.for_each_loan(slot, |id| {
			exclusive |= self.graph.loan(id).mode == BorrowMode::Exclusive;
		});
		exclusive
	}

	/// A loan joining the ones in flight in one call or tuple, by a new
	/// borrow or by a binding lending its own, must not be one of them or
	/// reborrow one, if either is `&mut`: the callee would get two names
	/// for one place.
	fn check_in_flight(&mut self, at_expr: ExprIdx, loan_id: LoanId) {
		let mode = self.graph.loan(loan_id).mode;
		let Some(in_flight) = self.graph.loan_chain(loan_id).find(|id| {
			self.temp_loans.contains(id)
				&& (mode == BorrowMode::Exclusive
					|| self.graph.loan(*id).mode == BorrowMode::Exclusive)
		}) else {
			return;
		};
		let origin = self.graph.loan(in_flight).origin;
		let Some(target) = self.body.place_root_local(origin) else {
			return;
		};
		self.report_borrow_conflict(
			self.body.span(at_expr),
			Access::Borrow(mode),
			target,
			in_flight,
		);
	}

	/// The part of a loop state holding `slot` that parameter `at` of
	/// `count` takes.
	fn state_element(
		&self,
		slot: LoanSlot,
		at: usize,
		count: usize,
	) -> LoanSlot {
		if count == 1 {
			return slot;
		}
		match slot {
			LoanSlot::Compound(range) => self
				.graph
				.compound_slots(range)
				.get(at)
				.copied()
				.unwrap_or(LoanSlot::Owned),
			other => other,
		}
	}

	/// Checks a loop's body, whose result is the loop's next state.
	fn check_loop_body(
		&mut self,
		body: ExprIdx,
		state: &mut FlowState,
		target: TargetIdx,
	) {
		let slot = self.check_expr(body, state, UseKind::Move);
		if state.reachable {
			let at = self.value_expr(body);
			self.join_next_state(target, slot, at);
		}
	}

	/// Checks that a loop's back edges, joined in `repeat`, give back what
	/// its first state holds: a value declared outside the loop and held
	/// on entry is not moved when the next iteration starts.
	fn check_repeat_state(
		&mut self,
		entry: &FlowState,
		repeat: &FlowState,
		scope: ScopeIdx,
		target: TargetIdx,
	) {
		if !entry.reachable || !repeat.reachable {
			return;
		}
		for local in repeat.moved.iter() {
			if !entry.initialized.contains(local)
				|| entry.moved.contains(local)
				|| self.declared_in(local, Region::Loop(scope))
			{
				continue;
			}
			let name = self.local_name(local).to_owned();
			let loop_site = self.span_of(self.body.target_keyword_span(target));
			let mut diag = Diagnostic::error()
				.with_code(DiagnosticCode::UseAfterMove.code())
				.with_message(format!(
					"`{name}` is moved in the loop and not reassigned before \
					 the next iteration"
				));
			if let Some(moved_at) = repeat.moved_at[usize::from(local)] {
				let site = self.span_of(self.body.span(moved_at));
				diag = diag.with_label(
					site.primary_label()
						.with_message(format!("`{name}` is moved here")),
				);
			}
			self.sema.diagnostics.push(
				diag.with_label(
					loop_site
						.secondary_label()
						.with_message("the next iteration starts here"),
				)
				.with_note(format!(
					"assign `{name}` a new value before the iteration \
					 ends, or declare it inside the loop"
				)),
			);
		}
	}

	/// Joins a next state of the loop `target` with its first state.
	fn join_next_state(
		&mut self,
		target: TargetIdx,
		slot: LoanSlot,
		at: ExprIdx,
	) {
		let mut joined = self.continue_joins[usize::from(target)].take();
		self.join_borrows(&mut joined, slot, at, JoinSite::LoopState);
		self.continue_joins[usize::from(target)] = joined;
	}

	/// The expression that gives `expr`'s value: a block's result, through
	/// nested blocks. Diagnostics point there, not at the whole block.
	fn value_expr(&self, expr: ExprIdx) -> ExprIdx {
		match self.body.kind(expr) {
			ExprKind::Block {
				result: Some(result),
				..
			} => self.value_expr(result),
			_ => expr,
		}
	}

	/// Joins one path's value into what the paths of a construct agree on
	/// so far. Like the paths' types, their borrows must be equal: the same
	/// places, borrowed the same way. The first path's slot stands for all.
	fn join_borrows(
		&mut self,
		joined: &mut Option<Joined>,
		slot: LoanSlot,
		at: ExprIdx,
		site: JoinSite,
	) {
		let Some(first) = *joined else {
			*joined = Some(Joined { slot, at });
			return;
		};
		let Some((expected, found)) = self.borrow_difference(first.slot, slot)
		else {
			return;
		};
		*joined = Some(Joined {
			slot: LoanSlot::Error,
			at: first.at,
		});
		let (found, expected) =
			(self.describe_slot(found), self.describe_slot(expected));
		let found = if found == expected {
			"this borrows a different place".to_owned()
		} else {
			format!("this gives {found}")
		};
		let site_span = self.span_of(self.body.span(at));
		let first_span = self.span_of(self.body.span(first.at));
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::BorrowModeMismatch.code())
				.with_message(site.message())
				.with_label(site_span.primary_label().with_message(found))
				.with_label(
					first_span
						.secondary_label()
						.with_message(format!("this gives {expected}")),
				)
				.with_note(
					"every path must give the same borrow: the same place, \
					 borrowed the same way",
				),
		);
	}

	/// The first parts at which two values' borrows differ, `None` when
	/// they hold the same ones: equal modes of equal places, element by
	/// element.
	fn borrow_difference(
		&self,
		a: LoanSlot,
		b: LoanSlot,
	) -> Option<(LoanSlot, LoanSlot)> {
		match (a, b) {
			(LoanSlot::Error, _)
			| (_, LoanSlot::Error)
			| (LoanSlot::Owned, LoanSlot::Owned) => None,
			(LoanSlot::Loan(a_id), LoanSlot::Loan(b_id)) => {
				let (a_loan, b_loan) =
					(self.graph.loan(a_id), self.graph.loan(b_id));
				let same = a_loan.mode == b_loan.mode
					&& a_loan.is_address == b_loan.is_address
					&& self.same_place(a_loan.origin, b_loan.origin);
				(!same).then_some((a, b))
			}
			(LoanSlot::Compound(a_range), LoanSlot::Compound(b_range))
				if a_range.len() == b_range.len() =>
			{
				self.graph
					.compound_slots(a_range)
					.iter()
					.zip(self.graph.compound_slots(b_range))
					.find_map(|(&a, &b)| self.borrow_difference(a, b))
			}
			(LoanSlot::Compound(range), LoanSlot::Owned) => self
				.graph
				.compound_slots(range)
				.iter()
				.find_map(|&a| self.borrow_difference(a, LoanSlot::Owned)),
			(LoanSlot::Owned, LoanSlot::Compound(range)) => self
				.graph
				.compound_slots(range)
				.iter()
				.find_map(|&b| self.borrow_difference(LoanSlot::Owned, b)),
			_ => Some((a, b)),
		}
	}

	/// Whether two places are the same static path: the same binding and
	/// the same field and deref steps. A runtime index or a temporary is
	/// never the same place as another.
	fn same_place(&self, a: PlaceIdx, b: PlaceIdx) -> bool {
		if a == b {
			return true;
		}
		match (self.body.place(a).kind, self.body.place(b).kind) {
			(PlaceKind::Local(a), PlaceKind::Local(b)) => a == b,
			(
				PlaceKind::Field {
					object: a,
					field: a_field,
					..
				},
				PlaceKind::Field {
					object: b,
					field: b_field,
					..
				},
			) => a_field == b_field && self.same_place(a, b),
			(
				PlaceKind::Deref { pointer: a, .. },
				PlaceKind::Deref { pointer: b, .. },
			) => self.same_path(a, b),
			_ => false,
		}
	}

	/// Whether two pointer expressions read the same static path.
	fn same_path(&self, a: ExprIdx, b: ExprIdx) -> bool {
		match (self.body.kind(a), self.body.kind(b)) {
			(ExprKind::Local(a), ExprKind::Local(b)) => a == b,
			(
				ExprKind::FieldAccess {
					object: a,
					field: a_field,
					..
				},
				ExprKind::FieldAccess {
					object: b,
					field: b_field,
					..
				},
			) => a_field == b_field && self.same_path(a, b),
			(ExprKind::Load(a), ExprKind::Load(b)) => self.same_place(a, b),
			_ => false,
		}
	}

	/// What a path gives, for a label on the span where it is written.
	fn describe_slot(&self, slot: LoanSlot) -> &'static str {
		match slot {
			LoanSlot::Owned => "an owned value",
			LoanSlot::Loan(loan_id) => match self.graph.loan(loan_id).mode {
				BorrowMode::Shared => "a shared borrow",
				BorrowMode::Exclusive => "an exclusive borrow",
			},
			LoanSlot::Compound(_) => "a tuple holding borrows",
			LoanSlot::Error => "an unknown borrow",
		}
	}

	/// The value leaving a construct that declares `region`'s locals. A
	/// borrow of one of them cannot leave with it: they end there. Gives
	/// the slot the construct's value holds; an escape is reported and the
	/// value keeps its borrows, as a mistyped value keeps its type.
	fn leave_region(
		&mut self,
		joined: Option<Joined>,
		region: Region,
	) -> LoanSlot {
		let Some(Joined { slot, at }) = joined else {
			return LoanSlot::Owned;
		};
		let mut escaped = None;
		self.graph.for_each_loan(slot, |loan_id| {
			let loan = self.graph.loan(loan_id);
			// As for `return`, v1 lets a shared address (`.&`) escape.
			if escaped.is_none()
				&& !(loan.is_address && loan.mode == BorrowMode::Shared)
				&& let Some(root) = self.body.place_root_local(loan.origin)
				&& self.declared_in(root, region)
			{
				escaped = Some((loan_id, root));
			}
		});
		let Some((loan_id, root)) = escaped else {
			return slot;
		};
		let construct = region.construct();
		let name = self.local_name(root).to_owned();
		let loan_site =
			self.span_of(self.body.span(self.graph.loan(loan_id).site));
		let leave_site = self.span_of(self.body.span(at));
		let declared = self.span_of(self.body.local(root).name.span);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::BorrowEscape.code())
				.with_message(format!(
					"a borrow of `{name}` cannot leave the {construct} \
					 that declares it"
				))
				.with_label(
					loan_site
						.primary_label()
						.with_message(format!("`{name}` is borrowed here")),
				)
				.with_label(leave_site.secondary_label().with_message(format!(
					"the borrow leaves the {construct} here"
				)))
				.with_label(declared.secondary_label().with_message(format!(
					"`{name}` is declared here and ends with the \
						 {construct}"
				))),
		);
		slot
	}

	fn declared_in(&self, local: LocalIdx, region: Region) -> bool {
		match region {
			Region::Block(scope)
			| Region::Loop(scope)
			| Region::MatchArm(scope) => std::iter::successors(
				self.local_scopes[usize::from(local)],
				|&at| self.body.scope(at).parent,
			)
			.any(|at| at == scope),
		}
	}

	fn bind_pattern(
		&mut self,
		pat: PatIdx,
		slot: LoanSlot,
		at: ExprIdx,
		state: &mut FlowState,
	) {
		match self.body.pattern(pat) {
			PatternKind::Bind(local) => self.bind_local(local, slot, at, state),
			PatternKind::Tuple(range) => {
				let children = self.body.patterns(range);
				for (i, &child) in children.iter().enumerate() {
					let child_slot = match slot {
						LoanSlot::Compound(slot_range) => self
							.graph
							.compound_slots(slot_range)
							.get(i)
							.copied()
							.unwrap_or(LoanSlot::Owned),
						other => other,
					};
					self.bind_pattern(child, child_slot, at, state);
				}
			}
			PatternKind::Fields { fields, .. } => {
				self.bind_pattern(fields, slot, at, state);
			}
			PatternKind::Or(range) => {
				for &child in self.body.patterns(range) {
					self.bind_pattern(child, slot, at, state);
				}
			}
			PatternKind::Wildcard
			| PatternKind::Int(_)
			| PatternKind::Char(_)
			| PatternKind::Constant { .. }
			| PatternKind::AbstractConstant { .. }
			| PatternKind::Error => {}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::diagnostics::Diagnostics;
	use crate::symbols::{Keyword, StringInterner};
	use crate::tir;
	use crate::tir::body::{Body, BodyOwner};
	use crate::tir::decls::FunctionIdx;
	use crate::tir::signatures::tests::source_graph;

	fn with_body(
		source: &str,
		name: &str,
		f: impl FnOnce(&Body, &StringInterner),
	) {
		let mut strings = Keyword::create_interner();
		let compilation = source_graph(source, &mut strings);
		let sema = tir::check(&compilation, &mut strings);
		assert!(
			!compilation.collect_diagnostics().has_errors()
				&& !sema.diagnostics.has_errors(),
			"unexpected errors in test source: {:?}",
			sema.diagnostics
				.iter()
				.map(|d| (&d.code, &d.message))
				.collect::<Vec<_>>()
		);
		let file = sema.decls.namespaces.file_id(
			sema.decls
				.namespaces
				.package_scope(sema.decls.root_package)
				.into(),
		);
		let func_idx = (0..sema.decls.functions.len())
			.map(|i| FunctionIdx::new(i as u32))
			.find(|&function| {
				let decl = &sema.decls.functions[usize::from(function)];
				sema.decls.file_id(decl.loc) == file
					&& strings.resolve(sema.decls.name(function).inner)
						== Some(name)
			})
			.unwrap_or_else(|| panic!("no function `{name}`"));
		let body = sema
			.owner_body(BodyOwner::Function(func_idx))
			.expect("function has body");
		f(body, &strings);
	}

	fn local_by_name(
		body: &Body,
		strings: &StringInterner,
		name: &str,
	) -> LocalIdx {
		let sym = strings.get(name).expect("local name interned");
		body.locals()
			.iter()
			.enumerate()
			.find_map(|(i, l)| {
				(l.name.inner == sym).then_some(LocalIdx::new(i as u32))
			})
			.expect("local found")
	}

	#[test]
	fn unified_place_tracks_stack_fields_and_memory_derefs() {
		let src = r#"
			memory mem: u32;
			struct Inner(x: u32);
			struct Outer(inner: Inner);
			func f(p: mem::*Outer, o: Outer) -> u32 {
				local a = &o.inner.x;
				local b = &p.inner.x;
				a + b
			}
		"#;
		with_body(src, "f", |body, strings| {
			let p = local_by_name(body, strings, "p");
			let o = local_by_name(body, strings, "o");

			// Find the `Borrow` nodes for `&o.inner.x` and `&p.inner.x`.
			let borrows: Vec<PlaceIdx> = body
				.kinds()
				.iter()
				.filter_map(|k| match *k {
					ExprKind::Borrow { place, .. } => Some(place),
					_ => None,
				})
				.collect();
			assert_eq!(borrows.len(), 2);

			// `&o.inner.x`: stack root `o`, `memory == None`.
			let stack_place = borrows[0];
			assert_eq!(body.place_root_local(stack_place), Some(o));
			assert!(body.place_memory(stack_place).is_none());
			assert!(matches!(
				body.place(stack_place).kind,
				PlaceKind::Field { .. }
			));

			// `&p.inner.x`: memory root `p`, `memory.is_some()`.
			let mem_place = borrows[1];
			assert_eq!(body.place_root_local(mem_place), Some(p));
			assert!(body.place_memory(mem_place).is_some());
			assert!(matches!(
				body.place(mem_place).kind,
				PlaceKind::Field { .. }
			));
		});
	}

	#[test]
	fn liveness_ends_after_last_use_and_handles_branches() {
		let src = r#"
			func f(c: Bool, x: u32, y: u32) -> u32 {
				local a = x;
				local r = if (c) { a } else { y };
				r
			}
		"#;
		with_body(src, "f", |body, strings| {
			let c = local_by_name(body, strings, "c");
			let x = local_by_name(body, strings, "x");
			let y = local_by_name(body, strings, "y");
			let a = local_by_name(body, strings, "a");
			let liveness = Liveness::compute(body);

			// At entry, all three params are live.
			assert!(liveness.live_at_entry().contains(c));
			assert!(liveness.live_at_entry().contains(x));
			assert!(liveness.live_at_entry().contains(y));

			// Find the `IfElse` node: after it, `a`, `x`, `y` are all dead.
			let if_expr = body
				.kinds()
				.iter()
				.enumerate()
				.find_map(|(i, k)| {
					matches!(k, ExprKind::IfElse { .. })
						.then_some(ExprIdx::new(i as u32))
				})
				.unwrap();
			assert!(!liveness.live_after(if_expr).contains(a));
			assert!(!liveness.live_after(if_expr).contains(x));
			assert!(!liveness.live_after(if_expr).contains(y));
		});
	}

	#[test]
	fn liveness_propagates_across_loop_back_edges_and_breaks() {
		let src = r#"
			func f(n: u32, after_val: u32) -> u32 {
				local mut i: u32 = 0;
				local res = loop {
					if (i == n) {
						break after_val;
					}
					i += 1;
				};
				res
			}
		"#;
		with_body(src, "f", |body, strings| {
			let n = local_by_name(body, strings, "n");
			let after_val = local_by_name(body, strings, "after_val");
			let i_local = local_by_name(body, strings, "i");
			let liveness = Liveness::compute(body);

			// Find `i += 1` inside the loop body: after it, the loop repeats,
			// so `i`, `n`, and `after_val` must all still be live!
			let add_assign = body
				.kinds()
				.iter()
				.enumerate()
				.find_map(|(idx, k)| {
					matches!(k, ExprKind::PrimitiveCompoundAssign { .. })
						.then_some(ExprIdx::new(idx as u32))
				})
				.unwrap();
			assert!(liveness.live_after(add_assign).contains(i_local));
			assert!(liveness.live_after(add_assign).contains(n));
			assert!(liveness.live_after(add_assign).contains(after_val));
		});
	}

	#[test]
	fn borrow_graph_tracks_reborrow_chains_and_compound_slots() {
		let mut graph = BorrowGraph::new(3);
		let b = LocalIdx::new(1);
		let c = LocalIdx::new(2);
		let place_a = PlaceIdx::new(0);
		let place_b = PlaceIdx::new(1);

		let loan_ab = graph.push_loan(Loan {
			mode: BorrowMode::Exclusive,
			origin: place_a,
			parent: None,
			site: ExprIdx::new(0),
			is_address: false,
		});
		let loan_bc = graph.push_loan(Loan {
			mode: BorrowMode::Exclusive,
			origin: place_b,
			parent: Some(loan_ab),
			site: ExprIdx::new(1),
			is_address: false,
		});

		graph.set_local_mode(b, BindingMode::Borrowed(BorrowMode::Exclusive));
		graph.set_local_slot(b, LoanSlot::Loan(loan_ab));
		graph.set_local_mode(c, BindingMode::Borrowed(BorrowMode::Exclusive));
		graph.set_local_slot(c, LoanSlot::Loan(loan_bc));

		let chain: Vec<_> = graph.loan_chain(loan_bc).collect();
		assert_eq!(chain, vec![loan_bc, loan_ab]);

		let tuple_slot = graph.push_compound_slots(&[
			LoanSlot::Loan(loan_ab),
			LoanSlot::Owned,
			LoanSlot::Loan(loan_bc),
		]);
		let mut collected = Vec::new();
		graph.for_each_loan(tuple_slot, |id| collected.push(id));
		assert_eq!(collected, vec![loan_ab, loan_bc]);
	}

	fn check_codes(source: &str) -> Vec<String> {
		let mut strings = Keyword::create_interner();
		let compilation = source_graph(source, &mut strings);
		assert!(
			!compilation.collect_diagnostics().has_errors(),
			"unexpected parse errors"
		);
		let sema = tir::check(&compilation, &mut strings);
		sema.diagnostics
			.iter()
			.filter(|d| {
				d.severity == codespan_reporting::diagnostic::Severity::Error
			})
			.filter_map(|d| d.code.clone())
			.collect()
	}

	#[test]
	fn move_checking_rejects_use_after_move_and_allows_copy_and_reassign() {
		// Non-Copy struct moved twice -> E2129.
		let codes = check_codes(
			r#"
			struct Token(id: u32);
			func consume(t: Token) {}
			func bad(t: Token) {
				consume(t);
				consume(t);
			}
			"#,
		);
		assert_eq!(codes, vec!["E2129"]);

		// Copy struct used twice -> OK.
		let codes = check_codes(
			r#"
			struct CopyToken(id: u32);
			impl CopyToken: Copy;
			func consume(t: CopyToken) {}
			func ok(t: CopyToken) {
				consume(t);
				consume(t);
			}
			"#,
		);
		assert!(codes.is_empty(), "unexpected errors: {codes:?}");

		// Conditional move on one branch then use -> E2129.
		let codes = check_codes(
			r#"
			struct Token(id: u32);
			func consume(t: Token) {}
			func bad(c: Bool, t: Token) {
				if (c) { consume(t); };
				consume(t);
			}
			"#,
		);
		assert_eq!(codes, vec!["E2129"]);

		// Move inside a loop body -> E2129 on next iteration.
		let codes = check_codes(
			r#"
			struct Token(id: u32);
			func consume(t: Token) {}
			func bad(c: Bool, t: Token) {
				loop {
					consume(t);
					if (c) { break };
				};
			}
			"#,
		);
		assert_eq!(codes, vec!["E2129"]);

		// Reassignment restores a moved local -> OK.
		let codes = check_codes(
			r#"
			struct Token(id: u32);
			func consume(t: Token) {}
			func ok(mut t: Token) {
				consume(t);
				t = Token{ id = 1 };
				consume(t);
			}
			"#,
		);
		assert!(codes.is_empty(), "unexpected errors: {codes:?}");
	}

	/// A `&mut` binding is assigned only where it is the borrowed value
	/// (`CopyOut == Self`): a pointer borrows what it points to, and a type
	/// parameter may be one.
	#[test]
	fn a_mut_binding_is_assigned_only_where_it_gives_itself_back() {
		let helpers = "
			memory heap: u32;
			struct Pair(mut a: u32, mut b: u32);
			func keep<T: StackValue>(&mut x: T) {}
		";
		let accepted = [
			"func f(&mut x: u32) { x = 1; x += 2; }",
			"func f(&mut s: Pair) { s.a = 1; s = Pair{ a = 2, b = 3 }; }",
			"func f(&mut p: heap::*u32) { p.* = 1; }",
			"func f<T: StackValue::{ CopyOut == T }>(&mut x: T, v: T) { x = v; }",
			// Passing it on needs no bound: the callee gives back
			// `T::CopyOut` either way.
			"func f<T: StackValue>(&mut x: T) { keep(x); keep(&mut x); }",
		];
		for source in accepted {
			let codes = check_codes(&format!("{helpers}{source}"));
			assert!(codes.is_empty(), "{source}: {codes:?}");
		}

		let rejected = [
			"func f(&mut p: heap::*u32, q: heap::*u32) { p = q; }",
			"func f<T: StackValue>(&mut x: T, v: T) { x = v; }",
		];
		for source in rejected {
			let codes = check_codes(&format!("{helpers}{source}"));
			assert_eq!(codes, vec!["E2001"], "{source}");
		}
	}

	#[test]
	fn a_match_moves_its_subject_only_if_a_pattern_binds() {
		let helpers = "
			struct Token(id: u32);
			func consume(t: Token) -> u32 { local Token(id) = t; id }
			func inc(&mut x: u32) { x += 1; }
		";
		// Patterns that bind nothing read the subject.
		let accepted = [
			"func f() -> u32 {
				local k = Token(3);
				local n: u32 = match (k) { _ => 1 };
				n + consume(k)
			}",
			"func f(k: Token, c: u32) -> u32 {
				local n: u32 = match (c) { 0 => 1, _ => 2 };
				n + consume(k)
			}",
		];
		for source in accepted {
			let codes = check_codes(&format!("{helpers}{source}"));
			assert!(codes.is_empty(), "{source}: {codes:?}");
		}

		let rejected = [
			// A pattern that binds a name takes the subject.
			(
				"func f() -> u32 {
					local k = Token(3);
					local n: u32 = match (k) { Token(id) => id };
					n + consume(k)
				}",
				vec!["E2129"],
			),
			// Reading is still an access: a live `&mut` forbids it.
			(
				"func f() -> u32 {
					local mut a: u32 = 1;
					local &mut r = &mut a;
					local n: u32 = match (a) { _ => 1 };
					inc(r);
					n
				}",
				vec!["E2130"],
			),
		];
		for (source, expected) in rejected {
			let codes = check_codes(&format!("{helpers}{source}"));
			assert_eq!(codes, expected, "{source}");
		}
	}

	#[test]
	fn move_checking_rejects_partial_moves_and_moves_out_of_memory() {
		let codes = check_codes(
			r#"
			struct Token(id: u32);
			struct Pair(a: Token, b: u32);
			func consume(t: Token) {}
			func bad(p: Pair) {
				consume(p.a);
			}
			"#,
		);
		assert_eq!(codes, vec!["E2129"]);

		let codes = check_codes(
			r#"
			memory mem: u32;
			struct Token(id: u32);
			func consume(t: Token) {}
			func bad(p: mem::*Token) {
				consume(p.*);
			}
			"#,
		);
		assert_eq!(codes, vec!["E2129"]);
	}

	#[test]
	fn borrow_checking_enforces_aliasing_xor_mutation_and_nll_release() {
		// Multiple shared borrows and reads while shared-borrowed -> OK.
		let codes = check_codes(
			r#"
			struct Boxed(mut x: u32);
			func read(&b: Boxed) -> u32 { b.x }
			func ok(b: Boxed) -> u32 {
				local r1 = &b;
				local r2 = &b;
				read(r1) + read(r2)
			}
			"#,
		);
		assert!(codes.is_empty(), "unexpected errors: {codes:?}");

		// Mutating while shared-borrowed -> E2130.
		let codes = check_codes(
			r#"
			struct Boxed(mut x: u32);
			func read(&b: Boxed) -> u32 { b.x }
			func bad(mut b: Boxed) -> u32 {
				local r = &b;
				b.x = 2;
				read(r)
			}
			"#,
		);
		assert_eq!(codes, vec!["E2130"]);

		// Mutating AFTER last use of shared borrow (NLL release) -> OK.
		let codes = check_codes(
			r#"
			struct Boxed(mut x: u32);
			func read(&b: Boxed) -> u32 { b.x }
			func ok(mut b: Boxed) -> u32 {
				local r = &b;
				local v = read(r);
				b.x = 2;
				v + b.x
			}
			"#,
		);
		assert!(codes.is_empty(), "unexpected errors: {codes:?}");

		// Exclusive borrow on immutable binding -> E2001.
		let codes = check_codes(
			r#"
			func inc(&mut x: u32) { x += 1; }
			func bad(x: u32) {
				inc(&mut x);
			}
			"#,
		);
		assert_eq!(codes, vec!["E2001"]);

		// Two simultaneous `&mut` borrows in one call -> E2130.
		let codes = check_codes(
			r#"
			func swap(&mut a: u32, &mut b: u32) {}
			func bad(mut x: u32) {
				swap(&mut x, &mut x);
			}
			"#,
		);
		assert_eq!(codes, vec!["E2130"]);
	}

	#[test]
	fn borrow_tuples_mode_mismatches_and_escapes() {
		// Tuple of borrows passed to multi-param function -> OK + WriteBack recorded!
		let mut strings = Keyword::create_interner();
		let src = r#"
			struct Token(id: u32);
			func take(&a: u32, &mut b: u32, c: Token) {}
			func ok(a: u32, mut b: u32, c: Token) {
				local args = (&a, &mut b, c);
				take(args);
			}
		"#;
		let compilation = source_graph(src, &mut strings);
		let sema = tir::check(&compilation, &mut strings);
		assert!(!sema.diagnostics.has_errors(), "{:?}", sema.diagnostics);
		let file = sema.decls.namespaces.file_id(
			sema.decls
				.namespaces
				.package_scope(sema.decls.root_package)
				.into(),
		);
		let ok_fn = (0..sema.decls.functions.len())
			.map(|i| FunctionIdx::new(i as u32))
			.find(|&f| {
				sema.decls.file_id(sema.decls.functions[usize::from(f)].loc)
					== file
					&& strings.resolve(sema.decls.name(f).inner) == Some("ok")
			})
			.unwrap();
		let ownership = sema
			.body_ownership(BodyOwner::Function(ok_fn))
			.expect("ownership recorded");
		assert_eq!(ownership.write_backs().len(), 1);
		assert_eq!(ownership.write_backs()[0].param, ParamIdx::new(1));

		// Mode mismatch: owned passed where `&` expected -> E2131.
		let codes = check_codes(
			r#"
			func read(&x: u32) -> u32 { x }
			func bad(x: u32) -> u32 { read(x) }
			"#,
		);
		assert_eq!(codes, vec!["E2131"]);

		// Returning a borrow -> E2132.
		let codes = check_codes(
			r#"
			func bad(x: u32) -> u32 { &x }
			"#,
		);
		assert_eq!(codes, vec!["E2132"]);

		// Storing a borrow in a struct field -> E2132.
		let codes = check_codes(
			r#"
			struct Holder(v: u32);
			func bad(x: u32) -> Holder { Holder{ v = &x } }
			"#,
		);
		assert_eq!(codes, vec!["E2132"]);
	}

	#[test]
	fn borrowed_fields_are_rejected() {
		let codes = check_codes(
			r#"
			struct S(&a: u32, &mut b: u32);
			enum E(&raw: u8) { A = 0 }
			"#,
		);
		assert_eq!(codes, vec!["E2133", "E2133", "E2133"]);
	}

	#[test]
	fn temporary_and_literal_shared_borrows_are_implicit() {
		// Literals, statics, and fresh temporaries can be passed to `&`
		// parameters without a prefix `&`.
		let codes = check_codes(
			r#"
			memory mem: u32;
			func read_u32(&x: u32) -> u32 { x }
			func read_bytes(&s: mem::*[u8]) -> u32 { s.len() }
			func make_u32() -> u32 { 42 }
			func ok(a: u32) -> u32 {
				local x = read_u32(5);
				local y = read_u32(a + 1);
				local z = read_u32(make_u32());
				local w = read_bytes("hello");
				x + y + z + w
			}
			"#,
		);
		assert!(codes.is_empty(), "expected no errors, got {codes:?}");

		// Places rooted in a local still require explicit `&`.
		let codes = check_codes(
			r#"
			struct Pair(a: u32, b: u32);
			func read_u32(&x: u32) -> u32 { x }
			func bad_local(a: u32) -> u32 { read_u32(a) }
			func bad_field(p: Pair) -> u32 { read_u32(p.a) }
			"#,
		);
		assert_eq!(codes, vec!["E2131", "E2131"]);

		// `&mut` always remains explicit, even on temporaries.
		let codes = check_codes(
			r#"
			func bump(&mut x: u32) { x += 1; }
			func bad() { bump(5); }
			"#,
		);
		assert_eq!(codes, vec!["E2131"]);
	}

	#[test]
	fn shared_address_of_produces_shared_loan() {
		// `.&` satisfies `&M::*T` directly without a redundant prefix `&`.
		let codes = check_codes(
			r#"
			memory mem: u32;
			struct Pair(mut a: u32, b: u32);
			func addr(&p: mem::*u32) -> u32 { ptr::address(&p) }
			func ok(p: mem::*Pair) -> u32 {
				addr(p.a.&)
			}
			"#,
		);
		assert!(codes.is_empty(), "expected no errors, got {codes:?}");

		// Holding a live `.&` pointer conflicts with `&mut` on the root local.
		let codes = check_codes(
			r#"
			memory mem: u32;
			struct Pair(mut a: u32, b: u32);
			func touch(&mut p: mem::*Pair) { p.a += 1; }
			func bad(mut p: mem::*Pair) -> u32 {
				local a = p.a.&;
				touch(&mut p);
				a.*
			}
			"#,
		);
		assert_eq!(codes, vec!["E2130"]);
	}

	const BORROW_HELPERS: &str = r#"
		struct Token(id: u32);
		struct S(mut a: u32, mut b: u32);
		func consume(t: Token) -> u32 { local Token(id) = t; id }
		func peek(&t: Token) -> u32 { t.id }
		func get(&x: u32) -> u32 { x }
	"#;

	fn check_with_helpers(source: &str) -> Vec<String> {
		check_codes(&format!("{BORROW_HELPERS}{source}"))
	}

	#[test]
	fn branches_must_give_the_same_borrow() {
		let accepted = [
			// The same place on both branches: the borrow is kept.
			"func f(c: Bool) -> u32 {
				local t = Token{ id = 1 };
				local b = if (c) { &t } else { &t };
				peek(b)
			}",
			// A branch that never finishes gives nothing to join.
			"func f(c: Bool) -> u32 {
				local t = Token{ id = 1 };
				local b = if (c) { &t } else { return 0 };
				peek(b)
			}",
			"func f(k: u32) -> u32 {
				local mut x: u32 = 1;
				local r = match (k) { 0 => &mut x, _ => &mut x };
				get(&r)
			}",
		];
		for source in accepted {
			let codes = check_with_helpers(source);
			assert!(codes.is_empty(), "{source}: {codes:?}");
		}

		let rejected = [
			// Different bindings, different fields of one binding, owned
			// against borrowed, and different modes: each reported once.
			(
				"func f(c: Bool) -> u32 {
				local x: u32 = 1;
				local y: u32 = 2;
				local r = if (c) { &x } else { &y };
				get(r)
			}",
				vec!["E2131"],
			),
			(
				"func f(c: Bool) -> u32 {
				local mut s = S{ a = 1, b = 2 };
				local r = if (c) { &s.a } else { &s.b };
				get(r)
			}",
				vec!["E2131"],
			),
			(
				"func f(c: Bool, y: u32) -> u32 {
				local x: u32 = 1;
				local r = if (c) { &x } else { y };
				r
			}",
				vec!["E2131"],
			),
			(
				"func f(k: u32) -> u32 {
				local mut x: u32 = 1;
				local r = match (k) { 0 => &x, 1 => &mut x, _ => &x };
				0
			}",
				vec!["E2131"],
			),
			// The joined borrow stays: the origin is locked while it lives,
			// and it is not an owned value to consume.
			(
				"func f(c: Bool) -> u32 {
				local t = Token{ id = 1 };
				local b = if (c) { &t } else { &t };
				local k = consume(t);
				k + peek(b)
			}",
				vec!["E2130"],
			),
			(
				"func f(c: Bool) -> u32 {
				local t = Token{ id = 1 };
				local b = if (c) { &t } else { &t };
				consume(b) + consume(t)
			}",
				vec!["E2131"],
			),
		];
		for (source, expected) in rejected {
			assert_eq!(check_with_helpers(source), expected, "{source}");
		}
	}

	#[test]
	fn breaks_and_loop_states_must_give_the_same_borrow() {
		let accepted = [
			// A `block`'s `break` and result agree.
			"func f(c: Bool) -> u32 {
				local x: u32 = 5;
				local r = block :out { if (c) { break :out &x }; &x };
				get(r)
			}",
			// A loop state carries a borrow; `continue` names its parts in
			// any order.
			"func f() -> u32 {
				local t = Token{ id = 3 };
				loop (r = &t, n: u32 = 0, acc: u32 = 0) {
					if (n == 3) { break acc };
					continue { acc = acc + peek(r), r, n = n + 1 };
				}
			}",
		];
		for source in accepted {
			let codes = check_with_helpers(source);
			assert!(codes.is_empty(), "{source}: {codes:?}");
		}

		let rejected = [
			(
				"func f(c: Bool) -> u32 {
				local x: u32 = 1;
				local y: u32 = 2;
				local r = loop { if (c) { break &x }; break &y; };
				get(r)
			}",
				vec!["E2131"],
			),
			(
				"func f() -> u32 {
				local t = Token{ id = 1 };
				local b = loop { break &t; };
				consume(b) + consume(t)
			}",
				vec!["E2131"],
			),
			// A next state, by `continue` or by the body's result, borrows
			// what the first state borrows.
			(
				"func f() -> u32 {
				local x: u32 = 1;
				local y: u32 = 2;
				loop (r = &x, n: u32 = 0) {
					if (n == 1) { break get(r) };
					continue (&y, n + 1);
				}
			}",
				vec!["E2131"],
			),
			(
				"func f() -> u32 {
				local x: u32 = 1;
				loop (r = &x, n: u32 = 0) {
					if (n == 1) { break get(r) };
					(n, n + 1)
				}
			}",
				vec!["E2131"],
			),
			// A borrow in the loop state locks its origin across iterations.
			(
				"func f() -> u32 {
				local mut x: u32 = 1;
				loop (r = &x, n: u32 = 0) {
					if (n == 1) { break get(r) };
					x = 5;
					(r, n + 1)
				}
			}",
				vec!["E2130"],
			),
			(
				"func f() -> u32 {
				local t = Token{ id = 4 };
				loop (r = &t, n: u32 = 0) {
					if (n == 1) { break consume(r) + consume(t) };
					(r, n + 1)
				}
			}",
				vec!["E2131"],
			),
		];
		for (source, expected) in rejected {
			assert_eq!(check_with_helpers(source), expected, "{source}");
		}
	}

	#[test]
	fn loop_iterations_start_from_the_first_state() {
		let accepted = [
			// Moved, then reassigned before the next iteration.
			"func f(c: Bool) -> u32 {
				local mut t = Token{ id = 1 };
				loop {
					local n = consume(t);
					t = Token{ id = n };
					if (c) { break n };
				}
			}",
			// Moved only on a path that leaves the loop.
			"func f(c: Bool) -> u32 {
				local t = Token{ id = 1 };
				loop { if (c) { break consume(t) }; }
			}",
			// Declared inside the loop: every iteration has its own.
			"func f(c: Bool) -> u32 {
				loop {
					local t = Token{ id = 1 };
					local n = consume(t);
					if (c) { break n };
				}
			}",
			// A loop parameter is given a new value by each next state.
			"func f() -> u32 {
				loop (t = Token{ id = 0 }, n: u32 = 0) {
					if (n == 3) { break consume(t) };
					continue (Token{ id = consume(t) }, n + 1);
				}
			}",
		];
		for source in accepted {
			let codes = check_with_helpers(source);
			assert!(codes.is_empty(), "{source}: {codes:?}");
		}

		let rejected = [
			// Moved on a path that repeats, by `continue` or by the end of
			// the body: reported once, whichever paths repeat.
			"func f(c: Bool, d: Bool) -> u32 {
				local t = Token{ id = 1 };
				loop {
					if (c) { _ = consume(t); continue };
					if (d) { _ = consume(t); };
					if (c) { break 0 };
				}
			}",
			// Overwriting a held value first does not give it back: the
			// first iteration would drop it.
			"func f(c: Bool) -> u32 {
				local mut t = Token{ id = 1 };
				loop {
					t = Token{ id = 2 };
					local n = consume(t);
					if (c) { break n };
				}
			}",
		];
		for source in rejected {
			let codes = check_with_helpers(source);
			assert_eq!(codes, vec!["E2129"], "{source}");
		}
	}

	#[test]
	fn a_mut_borrow_has_one_holder_and_is_marked_where_it_mutates() {
		let helpers = "
			memory heap: u32;
			func inc(&mut x: u32) { x += 1; }
			func swap(&mut a: u32, &mut b: u32) { local t = a; a = b; b = t; }
			func look(&x: u32) -> u32 { x }
			func add(&mut x: u32, &y: u32) { x += y; }
		";
		let accepted = [
			// Declared `&mut`: passed as it is, it lends its borrow to the
			// call and keeps it, as a `&mut` parameter does.
			"func f() -> u32 {
				local mut a: u32 = 0;
				local &mut r = &mut a;
				inc(r);
				inc(r);
				inc(&mut r);
				a
			}",
			"func g(&mut x: u32) { inc(x); inc(x); }",
			// A binding declared `&mut` expects one as a parameter does: a
			// name declared `&mut` given to it lends its borrow, and is
			// used again once the binding is done.
			"func g(&mut x: u32) { local &mut r = x; inc(r); r += 1; }",
			"func f() -> u32 {
				local mut a: u32 = 0;
				local &mut r = &mut a;
				local &mut q = r;
				inc(q);
				inc(r);
				a
			}",
			// A name passes bare only the mode it is declared with; a
			// shared borrow of a `&mut` one is written `&r`, declared or
			// not, and it is used again after.
			"func f() -> u32 {
				local mut a: u32 = 1;
				local &mut r = &mut a;
				local n = look(&r) + look(&r);
				local &q = &r;
				local m = look(q);
				inc(r);
				n + m + a
			}",
			"func g(&mut x: u32) -> u32 { look(&x) }",
			"func f() -> u32 {
				local mut a: u32 = 1;
				local r = &mut a;
				look(&r)
			}",
			// Undeclared, it is read, or moved to a binding declared `&mut`.
			"func f() -> u32 {
				local mut a: u32 = 0;
				local r = &mut a;
				local n = r + 1;
				local &mut q = r;
				inc(q);
				a + n
			}",
			// Declared `&mut`: written with `=` and `op=`, fields included.
			"func f() -> u32 {
				local mut a: u32 = 0;
				local &mut r = &mut a;
				r += 1;
				r = r + 1;
				a
			}",
			"func f() -> u32 {
				local mut s = S{ a = 1, b = 2 };
				local &mut r = &mut s;
				r.a = 5;
				s.a
			}",
			// Declared `&`: a temporary is borrowed, as by a `&` parameter.
			"func f() -> u32 {
				local &t = Token{ id = 1 };
				peek(t)
			}",
		];
		for source in accepted {
			let codes = check_with_helpers(&format!("{helpers}{source}"));
			assert!(codes.is_empty(), "{source}: {codes:?}");
		}

		let rejected = [
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local &mut r = &mut a;
					local q = r;
					inc(r);
					a
				}",
				vec!["E2129"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local &mut r = &mut a;
					local &mut q = r;
					inc(r);
					inc(q);
					a
				}",
				vec!["E2130"],
			),
			// What a name may mutate through is said where it is declared:
			// holding a `&mut` borrow is not enough.
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local r = &mut a;
					inc(r);
					a
				}",
				vec!["E2131"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local r = &mut a;
					inc(&mut r);
					a
				}",
				vec!["E2001"],
			),
			// A `&mut` borrow is not passed bare where `&` is expected,
			// declared or not, so a callee that starts to mutate shows at
			// the call.
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local r = &mut a;
					look(r)
				}",
				vec!["E2131"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local &mut r = &mut a;
					look(r)
				}",
				vec!["E2131"],
			),
			("func g(&mut x: u32) -> u32 { look(x) }", vec!["E2131"]),
			// A binding whose mode differs is reported once, not again
			// where it is used.
			(
				"func f() -> u32 {
					local mut a: u32 = 1;
					local &mut r = &mut a;
					local &q = r;
					look(q)
				}",
				vec!["E2131"],
			),
			// A shared borrow lent from a name declared `&mut` keeps it
			// from mutating while the borrow is live.
			(
				"func f() -> u32 {
					local mut a: u32 = 1;
					local &mut r = &mut a;
					local &q = &r;
					inc(r);
					look(q)
				}",
				vec!["E2130"],
			),
			// One call cannot get two names for one place.
			(
				"func f() -> u32 {
					local mut a: u32 = 1;
					local &mut r = &mut a;
					swap(r, r);
					a
				}",
				vec!["E2130"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 1;
					local &mut r = &mut a;
					add(r, &r);
					a
				}",
				vec!["E2130"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local r = &mut a;
					r += 1;
					a
				}",
				vec!["E2001"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local mut r = &mut a;
					a
				}",
				vec!["E2001"],
			),
			// A declared mode is checked against what the value gives.
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local &mut r = a;
					a
				}",
				vec!["E2131"],
			),
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					local &r = &mut a;
					a
				}",
				vec!["E2131"],
			),
			// A tuple holding a `&mut` borrow is a value: using it moves it.
			(
				"func f() -> u32 {
					local mut a: u32 = 1;
					local mut b: u32 = 2;
					local args = (&mut a, &mut b);
					swap(args);
					swap(args);
					a
				}",
				vec!["E2129"],
			),
			// Neither a loop state nor a place in memory can be named.
			(
				"func f() -> u32 {
					local mut a: u32 = 0;
					loop (r = &mut a, n: u32 = 0) {
						if (n == 2) { break 0 };
						continue (r, n + 1);
					}
				}",
				vec!["E2132"],
			),
			(
				"func f(p: heap::*u32) {
					local &mut r = &mut p.*;
					inc(r);
				}",
				vec!["E2131"],
			),
		];
		for (source, expected) in rejected {
			let codes = check_with_helpers(&format!("{helpers}{source}"));
			assert_eq!(codes, expected, "{source}");
		}
	}

	#[test]
	fn borrows_cannot_leave_the_construct_declaring_their_origin() {
		let rejected = [
			"func f() -> u32 {
				local r = block { local x: u32 = 4; &x };
				get(r)
			}",
			"func f(k: u32) -> u32 {
				local r = match (k) { n => &n };
				get(r)
			}",
			"func f() -> u32 {
				local r = loop (n: u32 = 0) { break &n; };
				get(r)
			}",
			// The function's own body: `return`'s rule reports it, once.
			"func f() -> u32 { local x: u32 = 1; &x }",
		];
		for source in rejected {
			assert_eq!(check_with_helpers(source), vec!["E2132"], "{source}");
		}
	}
}
