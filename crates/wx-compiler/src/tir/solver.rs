//! The solver: associated-type normalization and impl selection, which recurse
//! into each other and so are one engine, `Solver`. Its queries are methods
//! of the `Semantics` that holds its state, so a query can re-enter body
//! checking.
//!
//! Declaration identity stays in projections; abstract equalities come from
//! equality clauses; concrete values come from selected impl members, whose
//! values the solver judges once (`Verdict`). Evidence comparison uses the
//! same traversal and budget, reducing assumed equalities without selecting
//! providers. Structural substitution remains independent in `types.rs`.

use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::ast::{ConstCompareOp, StringInterner};
#[cfg(test)]
use crate::diagnostics::SourceSpan;

use super::clauses::{
	AssumptionEnvIdx, BindingRef, Clause, ConstGraph, PublishedClauses,
	Readiness, RepresentableSource, SelfSubstitution, SourceClauseId, TraitRef,
	known_distinct,
};
use super::decls::{
	AliasIdx, ConstIdx, Declarations, MemberKind, MemberOwner, TraitIdx,
	TraitImplIdx,
};
use super::eval::{
	Allocation, ConstValue, ConstValueState, EvaluatedConst, GlobalInstance,
	Instance, ResolvedConstant, StaticInstance, const_param_scalar,
};
use super::finiteness::{FiniteType, Finiteness};
use super::impls::ImplTarget;
use super::layout::Layouts;
use super::literals::{Integer, RejectedValue, UntypedValue};
use super::members::{TraitImplLookup, TraitMemberSelection};
use super::signatures::Semantics;
use super::types::{
	FrameType, GenericFrameArena, GenericFrameIdx, INLINE_GENERIC_ARGS,
	ImplArgs, ImplKind, Primitive, Projection, Substitution, Type, TypeIndex,
	TypeInterner, TypeList,
};

/// Why the solver (normalization and impl selection, which are one recursive
/// engine) has no answer. It only reports why; whoever wrote the type or the
/// requirement owns any diagnostic, so a query never emits one.
#[derive(Clone, PartialEq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum SolverError {
	/// A fact the answer depends on is not final yet (declarations are still
	/// being built). It is not evidence of absence; ask again once construction
	/// has advanced.
	Pending,
	/// There is no answer because the input derives from an error another
	/// construct owns: an erroneous receiver, a poisoned value, a provider that
	/// supplies nothing, or a check that already reported its violation. The
	/// owner reports it; consumers recover silently.
	Poisoned,
	/// The recursion budget ran out. The asking site reports it.
	Overflow,
	/// A projection requires itself. The asking site reports it.
	Cycle(Box<ProjectionCycle>),
}

/// Which of a run's clauses a proof reads, and how their subjects meet the
/// use.
#[derive(Clone, Copy)]
pub(super) enum Subjects {
	/// Every clause, its subject substituted like its other types: clauses
	/// proved where they are written.
	All,
	/// The clauses whose subject names a parameter, read as `All` reads
	/// them: an item's requirements proved for a use's arguments. A clause
	/// about a type without one is the same at every use; normalizing the
	/// item's env proves it once, where it is written.
	Parametric,
	/// The clauses about paths over `root`, each read over `subject`: one
	/// argument's share of an env, or an associated declaration's clauses,
	/// whose root is a projection.
	Rooted { root: TypeIndex, subject: TypeIndex },
}

impl Subjects {
	/// Whether a clause about `ty` is read.
	fn reads(self, types: &TypeInterner, ty: TypeIndex) -> bool {
		match self {
			Subjects::All => true,
			Subjects::Parametric => types.has_param(ty),
			Subjects::Rooted { root, .. } => is_path_over(types, ty, root),
		}
	}

	/// `ty`, a clause's subject, as the use states it.
	fn stated(
		self,
		types: &mut TypeInterner,
		(envs, frame, args): (
			&GenericFrameArena,
			GenericFrameIdx,
			&[TypeIndex],
		),
		ty: TypeIndex,
	) -> TypeIndex {
		match self {
			Subjects::All | Subjects::Parametric => types.substitute(
				ty,
				Substitution {
					frames: envs,
					frame,
					args,
				},
			),
			Subjects::Rooted { root, subject } => {
				rebase(types, ty, root, subject)
			}
		}
	}
}

/// Why a bound does not hold, for the check that owns it to report. `written`
/// is the clause's subject as the declaration writes it.
pub(super) enum UnsatisfiedClause {
	/// `subject` lacks `trait_index`, which the bound `source` requires.
	/// `subject` is the clause's subject as stated, with the use's arguments;
	/// `reduced` is what it reduces to.
	Trait {
		written: TypeIndex,
		subject: TypeIndex,
		reduced: TypeIndex,
		trait_index: TraitIdx,
		source: SourceClauseId,
		/// The written bound this failure came from. A bound brings in its
		/// trait's own clauses as well (`T: Ord` brings `T: PartialEq`), and
		/// those derive from it: the first failure of each `origin` is the one
		/// reported.
		origin: SourceClauseId,
	},
	/// The constant `read` (the clause's, with the use's arguments) is not
	/// representable as `ty`, which `source` requires; `value` is what is
	/// known of it. `written` is what the clause is about as written: a
	/// trait constant's `Self`, or the reference.
	Representable {
		written: TypeIndex,
		read: TypeIndex,
		ty: TypeIndex,
		value: RejectedValue,
		source: RepresentableSource,
		origin: SourceClauseId,
	},
	/// The projection the equality `source` names has another value.
	/// `projection` and `required` are the equality's sides as stated, with
	/// the use's arguments; `found` and `expected` are what they reduce to.
	Equality {
		written: TypeIndex,
		projection: TypeIndex,
		required: TypeIndex,
		found: TypeIndex,
		expected: TypeIndex,
		source: BindingRef,
		origin: SourceClauseId,
	},
	/// The constant comparison `lhs op rhs` could not be proved.
	Compare {
		written: TypeIndex,
		lhs: TypeIndex,
		op: ConstCompareOp,
		rhs: TypeIndex,
		lhs_val: Option<i128>,
		rhs_val: Option<i128>,
		source: RepresentableSource,
		origin: SourceClauseId,
	},
}

impl UnsatisfiedClause {
	pub(super) fn written(&self) -> TypeIndex {
		match *self {
			UnsatisfiedClause::Trait { written, .. }
			| UnsatisfiedClause::Equality { written, .. }
			| UnsatisfiedClause::Representable { written, .. }
			| UnsatisfiedClause::Compare { written, .. } => written,
		}
	}

	/// The written bound this failure came from; its trait's own clauses share
	/// it, so only the first failure of each origin is reported.
	pub(super) fn origin(&self) -> SourceClauseId {
		match *self {
			UnsatisfiedClause::Trait { origin, .. }
			| UnsatisfiedClause::Equality { origin, .. }
			| UnsatisfiedClause::Representable { origin, .. }
			| UnsatisfiedClause::Compare { origin, .. } => origin,
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::diagnostics::Diagnostics;
	use crate::{symbols, vfs};

	#[test]
	fn normalization_copies_lists_only_after_a_change() {
		let source = vfs::VirtualFileSource::new(
			[
				("/app/wx.json", r#"{ "entry": "main.wx" }"#),
				(
					"/app/main.wx",
					"const FOUR: u32 = 2 + 2; const FIVE: u32 = 2 + 3;",
				),
			]
			.into_iter()
			.map(|(path, source)| {
				(vfs::AbsolutePath::new(path), source.to_owned())
			})
			.collect(),
		);
		let mut strings = symbols::Keyword::create_interner();
		let unit = vfs::open_manifest(
			vfs::AbsolutePath::new("/app"),
			&source,
			&mut strings,
		)
		.unwrap();
		let mut sema = crate::tir::check(&unit, &mut strings);
		assert!(!sema.diagnostics().has_errors());
		let mut named = |name| {
			let index = sema
				.decls
				.constants
				.iter()
				.position(|decl| {
					strings.resolve(sema.decls.item(decl.loc).name.inner)
						== Some(name)
				})
				.unwrap();
			sema.types
				.intern_const_ref(ConstIdx::new(index as u32), &[])
		};
		let four = named("FOUR");
		let five = named("FIVE");
		let cases: &[&[TypeIndex]] = &[
			&[TypeIndex::U32, four, TypeIndex::BOOL],
			&[TypeIndex::U32, TypeIndex::BOOL, four],
			&[
				TypeIndex::U32,
				four,
				TypeIndex::BOOL,
				five,
				TypeIndex::CHAR,
				TypeIndex::U8,
			],
		];
		for &original in cases {
			let list = sema.types.push_list(original);
			// Named constants stay symbolic without VALUES; no copy is needed.
			assert_eq!(
				sema.normalize_list(
					&strings,
					AssumptionEnvIdx::ROOT,
					list,
					NormalizationDepth::Deep,
					RewriteMode::Types,
				),
				Ok(None)
			);
			let actual = sema
				.normalize_list(
					&strings,
					AssumptionEnvIdx::ROOT,
					list,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)
				.unwrap()
				.expect("a named constant changed");
			let expected: SmallVec<[TypeIndex; 4]> = original
				.iter()
				.map(|&ty| {
					if ty == four {
						sema.types.intern(Type::value(4))
					} else if ty == five {
						sema.types.intern(Type::value(5))
					} else {
						ty
					}
				})
				.collect();
			assert_eq!(actual, expected);
			assert_eq!(actual.spilled(), original.len() > 4);
		}

		// Normalizing the nested tuple stores a new list before the outer
		// list is copied. Its unchanged prefix/suffix must still be read from
		// the original run, not from a slice held across recursive mutation.
		let nested = sema.types.intern_tuple(&[four, five]);
		let list =
			sema.types
				.push_list(&[TypeIndex::U8, nested, TypeIndex::U32]);
		let actual = sema
			.normalize_list(
				&strings,
				AssumptionEnvIdx::ROOT,
				list,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			)
			.unwrap()
			.unwrap();
		let four = sema.types.intern(Type::value(4));
		let five = sema.types.intern(Type::value(5));
		let nested = sema.types.intern_tuple(&[four, five]);
		assert_eq!(&actual[..], &[TypeIndex::U8, nested, TypeIndex::U32]);
	}
}

/// How many counts `metadata`, a `pointer_metadata` answer, holds: its
/// tuples flattened.
pub(super) fn metadata_len(types: &TypeInterner, metadata: TypeIndex) -> usize {
	match *types.resolve(metadata) {
		Type::Tuple { elements } => types
			.list(elements)
			.iter()
			.map(|&element| metadata_len(types, element))
			.sum(),
		_ => 1,
	}
}

/// Whether `ty` is one Wasm value type, as wx spells it in a `Repr`.
fn is_stack_scalar(ty: TypeIndex) -> bool {
	matches!(
		ty,
		TypeIndex::I32
			| TypeIndex::I64
			| TypeIndex::F32
			| TypeIndex::F64
			| TypeIndex::V128
			| TypeIndex::FUNCREF
	)
}

/// Whether `ty` is `root` or a projection path over it.
fn is_path_over(
	types: &TypeInterner,
	mut ty: TypeIndex,
	root: TypeIndex,
) -> bool {
	loop {
		if ty == root {
			return true;
		}
		match types.projection(ty) {
			Some(Projection { base, .. }) => ty = base,
			None => return false,
		}
	}
}

/// `ty`, a projection path over `root`, with `root` replaced by `onto`.
fn rebase(
	types: &mut TypeInterner,
	ty: TypeIndex,
	root: TypeIndex,
	onto: TypeIndex,
) -> TypeIndex {
	if ty == root {
		return onto;
	}
	let Some(Projection {
		declaration: assoc_type_index,
		base,
	}) = types.projection(ty)
	else {
		unreachable!("a clause's subject is a projection path over its root")
	};
	let base = rebase(types, base, root, onto);
	types.intern_projection(assoc_type_index, base)
}

/// Whether a projection anywhere in `ty` passes through a membership in
/// `failed`, so whatever `ty` reduces to derives from that failure.
fn reads_failed(
	decls: &Declarations,
	types: &TypeInterner,
	ty: TypeIndex,
	failed: &[(TypeIndex, TraitIdx)],
) -> bool {
	if !types.has_projection(ty) {
		return false;
	}
	let reads = |ty| reads_failed(decls, types, ty, failed);
	if let Some(Projection { declaration, base }) = types.projection(ty) {
		return failed.contains(&(base, decls.alias_trait(declaration)))
			|| reads(base);
	}
	match *types.resolve(ty) {
		Type::Tuple { elements: list }
		| Type::Struct {
			type_args: list, ..
		}
		| Type::Function {
			type_args: list, ..
		}
		| Type::ConstRef {
			type_args: list, ..
		} => types.list(list).iter().any(|&part| reads(part)),
		Type::TypedFuncref { param, result } => reads(param) || reads(result),
		Type::Pointer { to, memory, .. } => reads(to) || reads(memory),
		Type::Array { of, length } => reads(of) || reads(length),
		Type::Slice { of } => reads(of),
		Type::Singleton { value } => reads(value),
		_ => false,
	}
}

/// A projection that normalization reached again while normalizing it: the
/// loop, read from the projection that closed it.
#[derive(Clone, PartialEq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct ProjectionCycle {
	/// The projection that was requested again.
	pub(super) projection: TypeIndex,
	/// The projections in flight when it came back, outermost first.
	pub(super) steps: Box<[TypeIndex]>,
	/// The definition in the loop that owns it: the first defined, so the
	/// report does not depend on which was asked for first. `None` for a loop
	/// found within one derivation.
	pub(super) owner: Option<Definition>,
	/// For a loop an impl's requirements own: the bound being proved when it
	/// closed, where the impl's check reports it.
	pub(super) bound: Option<SourceClauseId>,
}

/// A definition the solver judges once, in its own scope, and which owns the
/// loops through it (`Verdict`). These are the definitions on the solver's own
/// path: a projection reduces through an impl member's value, and selecting
/// an impl proves its requirements. Another declaration's bounds are proved
/// only where it is used, by the obligation that uses it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum Definition {
	/// An impl member's value.
	Member(ImplMember),
	/// An impl's requirements (the bounds on its parameters), proved for its
	/// own parameters in its own scope: the instantiation every other one is
	/// a substitution of.
	Requirements(ImplKind),
}

impl Definition {
	/// Definition order, which picks a loop's owner: an impl's requirements
	/// come before its members, as its header comes before its body.
	fn order(self) -> (u8, usize, u8, usize) {
		match self {
			Self::Requirements(ImplKind::Trait(index)) => {
				(0, usize::from(index), 0, 0)
			}
			Self::Member(member) => {
				let (impl_index, declaration) = member.order();
				(0, impl_index, 1, declaration)
			}
			Self::Requirements(ImplKind::Inherent(index)) => {
				(1, usize::from(index), 0, 0)
			}
		}
	}
}

/// One associated type of one trait impl: the value the impl supplies, or the
/// trait's default when it supplies none. The unit the solver judges, since a
/// default means something different in every impl that inherits it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct ImplMember {
	pub(super) impl_index: TraitImplIdx,
	pub(super) declaration: AliasIdx,
}

impl ImplMember {
	/// Definition order, which picks a loop's owner.
	fn order(self) -> (usize, usize) {
		(usize::from(self.impl_index), usize::from(self.declaration))
	}
}

/// A trait impl's trait arguments as `written` in its header, matched
/// against the `required` ones; an inherent impl has none.
#[derive(Clone, Copy)]
pub(super) struct ImplTraitArgs {
	pub(super) written: TypeList,
	pub(super) required: TypeList,
}

/// What the solver has concluded about a `Definition`, judged on first use
/// (`Solver::assoc_value`, `Solver::requirements_verdict`). The signatures
/// keep what was written.
///
/// A loop through definitions has no root cause, so the definitions own it:
/// the first defined keeps the failure for its own check to report, and
/// every other reader of a poisoned definition fails silently, as it would
/// for a value that failed to lower. The verdict depends on the definitions
/// alone, so it does not matter who asks first.
#[derive(Clone, PartialEq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum Verdict {
	/// Not asked for yet.
	Unchecked,
	/// Being judged; reaching it again closes a loop through definitions.
	InProgress,
	/// A member's value normalizes, or an impl's requirements are decided, in
	/// the impl's own scope. Readers still take what is written and judge it
	/// in their own context.
	Resolved,
	/// The value has no meaning because it derives from a failure another
	/// construct owns and reports.
	Poisoned,
	/// The judgement ran out of budget. The definition owns this, and its
	/// check reports it.
	Overflowed,
	/// The definition requires itself through definitions only, and owns the
	/// loop. Its check reports it.
	Cyclic(Box<ProjectionCycle>),
	/// A member's value normalizes but stores itself directly, through a
	/// projection the member picks. The member owns this; finiteness
	/// reported it where the cycle closed (`finiteness.rs`).
	Infinite,
	/// A member's value is well-formed and finite, but does not satisfy the
	/// trait's bounds on that associated type. The member's bound check
	/// (`conformance.rs` or `TypeObligation::Bounds`) owns reporting it;
	/// every other reader sees `Poisoned`.
	Unsatisfied,
}

/// What the facts in scope establish for a trait requirement, without impl
/// dispatch. Ordered by strength, so combining two readings keeps the
/// stronger (`max`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Assumption {
	/// The facts are final and none proves it.
	Unproven,
	/// No fact read so far proves it; an unfinished table may still add one.
	Pending,
	/// A fact proves it.
	Holds,
}

/// One frame of the solver's stack: work started and not yet finished, the
/// solver's counterpart of a `query_stack` frame. The stack is the path a
/// cycle is read from.
///
/// A projection is rewritten by one of two facts, and a loop is judged by
/// which it passes through:
///
/// ```text
/// func f<T: Tr::{ A == U::A }, U: Tr::{ A == T::A }>() {}
/// // T::A -> U::A -> T::A through equalities: a tautology, T::A stays abstract
///
/// impl W: Tr { type A = <W as Tr>::A; }
/// // W::A -> W::A through a definition only: a cycle, reported by its member
/// ```
pub(super) enum SolverFrame {
	/// A projection being normalized; its `ty` advances as the base reduces.
	/// Evidence comparison and provider reduction differ in `facts`, so they
	/// are distinct cycle keys.
	Projection(Normalization),
	/// The projection below was rewritten by an equality written in a bound
	/// (`T: Tr::{ A == U }` rewrites `T::A` to `U`). It states what the
	/// caller may assume, not what a type is, so a loop through one is a
	/// tautology.
	Equality,
	/// A definition: an impl member's value being judged (`impl W: Tr
	/// { type A = u32; }` rewrites `W::A` to `u32`). Selected by
	/// `requested_by` (`None` when its own check asked). The member's verdict is
	/// `InProgress` while this frame is on the stack, as a signature's query state
	/// is while its frame is on `query_stack`. The judgement starts with a full
	/// recursion budget, so running out of it is a verdict on the definition
	/// alone; `outer_budget` is the budget to restore once it is done.
	Judgement {
		member: ImplMember,
		requested_by: Option<TypeIndex>,
	},
	/// A member's already-normalized, finite value being checked against its
	/// trait declaration's bounds. The member's verdict is `InProgress` while
	/// this frame is on the stack; re-entering `assoc_value` for the same
	/// member reads its written value and marks this frame read so nothing
	/// derived from the unvalidated member is cached.
	MemberBounds { member: ImplMember },
	/// A definition: an impl's requirements being judged for its own
	/// parameters in its own scope (`impl<T: Tr::{ A == W<T> }> ..`
	/// proves `T: Tr` and `T::A = W<T>`). Selecting the impl for those same
	/// parameters there again closes a loop; for other arguments it is
	/// ordinary recursion (`impl<T: Tr> Box<T>: Tr`). `bound` is the bound
	/// being proved, where a loop it owns is reported; the budget is the
	/// judgement's own, as for a member.
	Requirements {
		impl_kind: ImplKind,
		bound: Option<SourceClauseId>,
		outer_budget: usize,
	},
	/// A constant being checked or evaluated (`Semantics::const_value`),
	/// with the arguments its body is read with. Its state is `InProgress`
	/// while this frame is on the stack; reading it again closes a loop
	/// through constants. The budget is the evaluation's own, as for a
	/// judgement.
	Evaluation {
		instance: Instance,
		outer_budget: usize,
	},
}

/// The projections in flight on `frames`, outermost first.
fn projection_steps(frames: &[SolverFrame]) -> Vec<TypeIndex> {
	frames
		.iter()
		.filter_map(|frame| match frame {
			SolverFrame::Projection(step) => Some(step.ty),
			SolverFrame::Equality
			| SolverFrame::Judgement { .. }
			| SolverFrame::MemberBounds { .. }
			| SolverFrame::Requirements { .. }
			| SolverFrame::Evaluation { .. } => None,
		})
		.collect()
}

/// The first defined definition on a loop's frames.
fn loop_owner(frames: &[SolverFrame]) -> Option<Definition> {
	frames
		.iter()
		.filter_map(|frame| match *frame {
			SolverFrame::Judgement { member, .. }
			| SolverFrame::MemberBounds { member, .. } => {
				Some(Definition::Member(member))
			}
			SolverFrame::Requirements { impl_kind, .. } => {
				Some(Definition::Requirements(impl_kind))
			}
			SolverFrame::Projection(_)
			| SolverFrame::Equality
			| SolverFrame::Evaluation { .. } => None,
		})
		.min_by_key(|definition| definition.order())
}

/// The derivation currently being computed. Shared across re-entrant
/// signature queries and value judgements, not recreated per API call, so
/// cycle detection sees every frame of a loop, whichever judgement it crosses.
pub(super) struct SolverState {
	pub(super) frames: Vec<SolverFrame>,
	/// How many more levels the innermost judgement (or the request, outside
	/// any judgement) may recurse. Equals `Solver::recursion_limit` when no frame is open.
	pub(super) recursion_budget: usize,
	/// Roll back an assumed equality chain that made no finite progress.
	pub(super) blocked_at: Option<usize>,
	/// What the innermost request's answer depends on so far.
	pub(super) dependence: Dependence,
}

impl SolverState {
	/// The answer in flight read the frame at `at`, open now.
	pub(super) fn read_frame(&mut self, at: usize) {
		self.dependence = self.dependence.join(Dependence {
			lowest_frame: Some(at),
			unanswered: false,
		});
	}
}

/// What an answer depends on besides its `Normalization`.
#[derive(Clone, Copy)]
pub(super) struct Dependence {
	/// The outermost open frame it read: a cycle, a re-entered judgement or a
	/// rollback. It holds only while that frame is open.
	lowest_frame: Option<usize>,
	/// It is built on a step that left no answer: a normalization not stored,
	/// or a judgement whose verdict was dropped. Asked again, that step runs
	/// again and may meet a frame open then.
	unanswered: bool,
}

impl Dependence {
	/// A function of its request alone.
	const NONE: Self = Self {
		lowest_frame: None,
		unanswered: false,
	};

	fn join(self, other: Self) -> Self {
		Self {
			lowest_frame: match (self.lowest_frame, other.lowest_frame) {
				(Some(a), Some(b)) => Some(a.min(b)),
				(a, b) => a.or(b),
			},
			unanswered: self.unanswered || other.unanswered,
		}
	}

	/// Whether the answer of a request opened at `frame` reads no frame
	/// below its own, so it holds once that request is done.
	fn holds_after(self, frame: usize) -> bool {
		self.lowest_frame.is_none_or(|lowest| lowest >= frame)
	}

	/// Whether it also repeats no unanswered step, so asking again could
	/// meet no frame open then: it may be read at any depth.
	fn is_final_after(self, frame: usize) -> bool {
		!self.unanswered && self.holds_after(frame)
	}
}

/// The engine that normalizes types and selects impls, with everything it
/// keeps: the derivation in flight, the finished-answer cache and the rule for
/// when it may be used, and the verdicts on the definitions it judges.
pub(super) struct Solver {
	/// The recursion budget each request and each judgement starts with. Fixed
	/// configuration, not state; only tests change it.
	pub(super) recursion_limit: usize,
	pub(super) state: SolverState,
	/// Each request's final answer. `Pending` means a fact is not final yet,
	/// and `Poisoned` is not a permanent verdict (a budget overflow can be
	/// retried), so neither is remembered. Every stored answer was final when
	/// computed, so no "facts are final" switch is needed.
	pub(super) normalized: FxHashMap<Normalization, Normalized>,
	/// The verdict on each definition asked about; absent is `Unchecked`. A
	/// definition is `InProgress` exactly while its judgement's frame
	/// (`SolverFrame::Judgement`, `SolverFrame::Requirements`) is on the stack.
	pub(super) verdicts: FxHashMap<Definition, Verdict>,
	/// Every aggregate layout asked for, by its concrete type.
	pub(super) layouts: Layouts,
	pub(super) finiteness: Finiteness,
	/// Each constant's value query state, by `ConstIdx` (`eval.rs`); for one
	/// with parameters, its check's only.
	pub(super) const_values: Vec<ConstValueState>,
	/// The value query state of each instance of a constant with parameters
	/// asked for; absent is `Checked`.
	pub(super) instance_values: FxHashMap<Instance, ConstValueState>,
	/// The bytes constant values point into, by `AllocIdx` (`eval.rs`).
	pub(super) allocations: Vec<Allocation>,
	/// The value of each piece of a function's static data evaluated, per
	/// instance; `None` once its failure is reported (`static_value`).
	pub(super) static_values: FxHashMap<StaticInstance, Option<ConstValue>>,
	/// The evaluated initializer of each global in a parameterized package,
	/// per package instance; `None` once its failure is reported.
	pub(super) global_instance_values:
		FxHashMap<GlobalInstance, Option<ConstValue>>,
}

impl Solver {
	pub(super) fn new(constant_count: usize, struct_count: usize) -> Self {
		let recursion_limit = 128;
		Self {
			recursion_limit,
			state: SolverState {
				frames: Vec::new(),
				recursion_budget: recursion_limit,
				blocked_at: None,
				dependence: Dependence::NONE,
			},
			normalized: FxHashMap::default(),
			verdicts: FxHashMap::default(),
			layouts: Layouts::default(),
			finiteness: Finiteness::new(struct_count),
			const_values: vec![ConstValueState::Unchecked; constant_count],
			instance_values: FxHashMap::default(),
			allocations: Vec::new(),
			static_values: FxHashMap::default(),
			global_instance_values: FxHashMap::default(),
		}
	}

	/// Forgets `definition`'s judgement, cut short without a verdict; it is
	/// judged again when asked, so the answer in flight is built on a step
	/// that left no answer.
	fn drop_verdict(&mut self, definition: Definition) {
		self.verdicts.remove(&definition);
		self.state.dependence = self.state.dependence.join(Dependence {
			lowest_frame: None,
			unanswered: true,
		});
	}

	pub(super) fn verdict(&self, definition: Definition) -> &Verdict {
		self.verdicts
			.get(&definition)
			.unwrap_or(&Verdict::Unchecked)
	}

	#[cfg(test)]
	pub(super) fn set_limit_for_test(&mut self, limit: usize) {
		debug_assert!(self.state.frames.is_empty());
		self.recursion_limit = limit;
		self.state.recursion_budget = limit;
	}
}

impl Semantics {
	/// `member`'s value, judged once: normalized in its impl's `Self` scope with
	/// a budget of its own, so the verdict depends on the definitions alone and
	/// is memoized whoever asks first. `requested_by` is the projection that
	/// selected it, `None` when its own check asks.
	///
	/// Answers the value as written in the impl's environment; the caller
	/// instantiates it. The judgement is a frame on the same stack, so
	/// reaching the member again sees the whole loop: through definitions only,
	/// it is a cycle owned by its first defined member (see `Verdict`);
	/// through an equality, it is a tautology the derivation itself blocks.
	pub(super) fn assoc_value(
		&mut self,
		strings: &StringInterner,
		member: ImplMember,
		requested_by: Option<TypeIndex>,
	) -> Result<TypeIndex, SolverError> {
		match self.solver.verdict(Definition::Member(member)) {
			Verdict::Unchecked => {}
			Verdict::InProgress => {
				return self.reenter_judgement(member, requested_by);
			}
			Verdict::Resolved => return self.impl_member_value(member),
			Verdict::Poisoned
			| Verdict::Overflowed
			| Verdict::Cyclic(_)
			| Verdict::Infinite
			| Verdict::Unsatisfied => {
				return Err(SolverError::Poisoned);
			}
		}
		let value = match self.impl_member_value(member) {
			Ok(value) => value,
			// No value (lowering failed and reported, or neither the impl nor the
			// trait supplies one, which conformance owns); nothing to judge.
			Err(SolverError::Poisoned) => {
				self.solver
					.verdicts
					.insert(Definition::Member(member), Verdict::Poisoned);
				return Err(SolverError::Poisoned);
			}
			Err(error) => return Err(error),
		};
		let impl_frame = self.trait_impls[usize::from(member.impl_index)]
			.as_ref()
			.expect("a member with a value has a resolved impl header")
			.generic_params;
		// Before the judgement starts: normalizing the impl's env is not part
		// of judging this value.
		let normalized_env = self.normalize_env(strings, impl_frame);
		self.judge_member_step(
			member,
			value,
			SolverFrame::Judgement {
				member,
				requested_by,
			},
			|this| {
				this.normalize(
					strings,
					normalized_env,
					value,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)
				.map(|_| true)
			},
		)?;
		// Judged with the verdict already `Resolved`: an instance walk that
		// normalizes through this member again reads its value, and finiteness
		// sees the repeat on its own stack.
		match self.type_is_finite(strings, normalized_env, value) {
			Ok(true) => {}
			Ok(false) => {
				self.solver
					.verdicts
					.insert(Definition::Member(member), Verdict::Infinite);
				return Err(SolverError::Poisoned);
			}
			// Reached through normalization from an owner in progress, which
			// owns that loop; the value itself is meaningful.
			Err(SolverError::Poisoned) => return Ok(value),
			Err(SolverError::Pending) => {
				self.solver
					.verdicts
					.insert(Definition::Member(member), Verdict::Unchecked);
				return Err(SolverError::Pending);
			}
			Err(SolverError::Overflow | SolverError::Cycle(_)) => {
				unreachable!("finiteness answers only `Pending` or `Poisoned`")
			}
		}
		self.check_member_bounds(strings, member, normalized_env, value)
	}

	/// Verifies `member`'s already-normalized, finite `value` against its trait
	/// declaration's bounds (e.g. `PointerSize` on `Memory::Size`, `StackValue`
	/// on `Global::Value`, or user bounds on a trait's associated type).
	fn check_member_bounds(
		&mut self,
		strings: &StringInterner,
		member: ImplMember,
		normalized_env: AssumptionEnvIdx,
		value: TypeIndex,
	) -> Result<TypeIndex, SolverError> {
		let Some(clauses) = self
			.alias(member.declaration)
			.map(|declared| declared.clauses.requirements())
		else {
			self.solver.drop_verdict(Definition::Member(member));
			return Err(SolverError::Pending);
		};
		if clauses.is_empty() {
			return Ok(value);
		}
		let trait_index = self
			.impl_dispatch
			.trait_header(member.impl_index)
			.trait_decl
			.expect("a judged impl names its trait")
			.inner;
		let receiver = self.trait_impls[usize::from(member.impl_index)]
			.as_ref()
			.expect("a member with a value has a resolved impl header")
			.target()
			.in_own_frame();
		let trait_frame = self.traits[usize::from(trait_index)].generic_params;
		let root = self.types.intern_projection(
			member.declaration,
			self.generic_frames.param_types(trait_frame)[0],
		);
		let args = self.generic_frames.trait_args(trait_frame, receiver);
		self.judge_member_step(
			member,
			value,
			SolverFrame::MemberBounds { member },
			|this| {
				this.satisfies_clauses(
					strings,
					normalized_env,
					clauses,
					Subjects::Rooted {
						root,
						subject: value,
					},
					(trait_frame, &args),
					None,
					None,
				)
			},
		)
	}

	/// Runs one framed stage of judging `member`'s `value` under a fresh
	/// recursion budget, handling outer-tautology unwinding and recording
	/// `member`'s `Verdict`. `work` returns `Ok(true)` if the stage passed,
	/// or `Ok(false)` if the member's own bounds failed.
	fn judge_member_step(
		&mut self,
		member: ImplMember,
		value: TypeIndex,
		frame: SolverFrame,
		work: impl FnOnce(&mut Self) -> Result<bool, SolverError>,
	) -> Result<TypeIndex, SolverError> {
		let definition = Definition::Member(member);
		self.solver.verdicts.insert(definition, Verdict::InProgress);
		let index = self.solver.state.frames.len();
		let outer_budget = std::mem::replace(
			&mut self.solver.state.recursion_budget,
			self.solver.recursion_limit,
		);
		self.solver.state.frames.push(frame);
		let result = work(self);
		let popped = self.solver.state.frames.pop();
		debug_assert!(matches!(
			popped,
			Some(
				SolverFrame::Judgement { .. }
					| SolverFrame::MemberBounds { .. }
			)
		));
		self.solver.state.recursion_budget = outer_budget;
		// A tautology further out is unwinding through this judgement, which was
		// cut short: there is no verdict yet, so it is judged again when asked.
		if self
			.solver
			.state
			.blocked_at
			.is_some_and(|blocked| blocked < index)
		{
			self.solver.drop_verdict(definition);
			return Ok(value);
		}
		let (verdict, answer) = match result {
			Ok(true) => (Verdict::Resolved, Ok(value)),
			Ok(false) => (Verdict::Unsatisfied, Err(SolverError::Poisoned)),
			Err(SolverError::Pending) => {
				self.solver.drop_verdict(definition);
				return Err(SolverError::Pending);
			}
			Err(SolverError::Poisoned) => {
				(Verdict::Poisoned, Err(SolverError::Poisoned))
			}
			// Another member owns the loop. Its own judgement, further out,
			// answers `Poisoned` once it has kept the loop, so members past it
			// unwind as derived failures.
			Err(SolverError::Cycle(cycle))
				if cycle.owner.is_some_and(|owner| owner != definition) =>
			{
				(Verdict::Poisoned, Err(SolverError::Cycle(cycle)))
			}
			// The budget counts from this judgement, so running out is a verdict
			// on the definition, like a cycle.
			Err(SolverError::Overflow) => {
				(Verdict::Overflowed, Err(SolverError::Poisoned))
			}
			Err(SolverError::Cycle(cycle)) => {
				(Verdict::Cyclic(cycle), Err(SolverError::Poisoned))
			}
		};
		self.solver.verdicts.insert(definition, verdict);
		answer
	}

	/// `member` was reached again while its judgement is on the stack. An
	/// equality on the way back makes the loop a tautology, not an error: the
	/// value as written goes on, and the derivation blocks once its projections
	/// repeat (`projection_cycle`), as it does for any loop through an
	/// equality. Through definitions only, the loop is a cycle, read from the
	/// stack and owned by its first defined member.
	fn reenter_judgement(
		&mut self,
		member: ImplMember,
		requested_by: Option<TypeIndex>,
	) -> Result<TypeIndex, SolverError> {
		if let Some(start) = self.solver.state.frames.iter().position(|frame| {
			matches!(frame, SolverFrame::MemberBounds { member: judged, .. } if *judged == member)
		}) {
			self.solver.state.read_frame(start);
			return self.impl_member_value(member);
		}
		let start = self
			.solver
			.state
			.frames
			.iter()
			.position(|frame| {
				matches!(frame, SolverFrame::Judgement { member: judged, .. } if *judged == member)
			})
			.expect("an in-progress judgement is on the stack");
		self.solver.state.read_frame(start);
		let loop_frames = &self.solver.state.frames[start..];
		if loop_frames
			.iter()
			.any(|frame| matches!(frame, SolverFrame::Equality))
		{
			return self.impl_member_value(member);
		}
		// Through an impl's requirements too: read from its projections, and
		// owned by the first defined definition on it.
		if loop_frames
			.iter()
			.any(|frame| matches!(frame, SolverFrame::Requirements { .. }))
		{
			let mut steps = projection_steps(loop_frames);
			steps.push(
				requested_by.expect("only a projection re-enters a judgement"),
			);
			return Err(SolverError::Cycle(Box::new(ProjectionCycle {
				projection: steps[0],
				steps: steps.into_boxed_slice(),
				owner: loop_owner(loop_frames),
				bound: None,
			})));
		}
		let mut members = Vec::new();
		// Each judgement after the first was selected by the projection on its
		// frame;
		// this request selected `member` again and closes the loop.
		let mut steps = Vec::new();
		for frame in loop_frames {
			if let SolverFrame::Judgement {
				member,
				requested_by,
				..
			} = *frame
			{
				if !members.is_empty() {
					steps.push(
						requested_by
							.expect("only a projection re-enters a judgement"),
					);
				}
				members.push(member);
			}
		}
		steps.push(
			requested_by.expect("only a projection re-enters a judgement"),
		);
		let (at, owner) = members
			.iter()
			.copied()
			.enumerate()
			.min_by_key(|(_, member)| member.order())
			.expect("the loop has a member");
		// Read the loop from the owner: its value requires the first step.
		steps.rotate_left(at);
		Err(SolverError::Cycle(Box::new(ProjectionCycle {
			projection: steps[0],
			steps: steps.into_boxed_slice(),
			owner: Some(Definition::Member(owner)),
			bound: None,
		})))
	}
}

/// One normalization: `ty` under the assumptions of `env`, reduced to `depth`
/// by `facts`. Two are the same exactly when their answers must be, so it keys
/// both cycle detection and the cache.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Normalization {
	env: AssumptionEnvIdx,
	pub(super) ty: TypeIndex,
	depth: NormalizationDepth,
	facts: RewriteMode,
}

impl Normalization {
	/// `ty` under `env`'s assumptions. Only an abstract type reads them
	/// (`TypeInterner::is_abstract`), and every abstract type has a
	/// parameter in it, so a type with none means the same in every scope:
	/// its request is the root's, computed and cached once for all of them.
	fn new(
		types: &TypeInterner,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Self {
		let env = if types.has_param(ty) {
			env
		} else {
			AssumptionEnvIdx::ROOT
		};
		debug_assert!(
			types.has_projection(ty),
			"a type without a projection (a `Const` is one) is already normal"
		);
		Self {
			env,
			ty,
			depth,
			facts,
		}
	}
}

/// A request's final answer (`Solver::normalized`). `TypeIndex` has no
/// niche yet, so this is twice its size; once it has one, `Cyclic` takes it.
#[derive(Clone, Copy)]
pub(super) enum Normalized {
	/// Its normal form, read only by a request with nothing in flight: a
	/// nested one could skip a cycle through a frame open now.
	Type(TypeIndex),
	/// It requires itself through projections alone: a loop no definition
	/// owns, so no verdict holds it. It follows from the request alone, so it
	/// is read at any depth, and answers `Poisoned`: the request that found it
	/// reported it.
	Cyclic,
}

/// How far into a type a normalization reduces.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum NormalizationDepth {
	/// Only the outermost type: enough to select an impl.
	Shallow,
	/// The type and every type nested in it.
	Deep,
}

/// Whether normalization also evaluates constant references in types.
/// Equalities and impl definitions are always applied. Part of a request's
/// identity: the same type with and without constant evaluation can differ.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum RewriteMode {
	/// Evaluate constant references (`ConstRef` -> `Value`).
	TypesAndValues,
	/// Leave constant references as written, whether or not they can be
	/// evaluated.
	Types,
}

/// What the assumptions in scope say a projection equals. Unfinished facts are
/// not an answer (`SolverError::Pending`), and neither absence nor competing
/// equalities make an abstract projection invalid.
pub(super) enum EqualityLookup {
	Known(TypeIndex),
	Absent,
	Ambiguous,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct ContextualEquality {
	pub(super) value: TypeIndex,
	pub(super) context: Option<SelfSubstitution>,
}

impl Semantics {
	/// The value an impl supplies for an associated type, as lowered in its own
	/// environment. Instantiation and any normalization made possible by
	/// substitution belong to the caller. Reads the finished slot: an unfilled
	/// one is an unfinished fact (`Pending`), never something to construct here.
	fn assoc_type_value(
		&self,
		provider: AliasIdx,
	) -> Result<TypeIndex, SolverError> {
		let Some(provider) = self.alias(provider) else {
			return Err(SolverError::Pending);
		};
		match provider.value {
			Some(TypeIndex::ERROR) => Err(SolverError::Poisoned),
			Some(value) => Ok(value),
			None => unreachable!("an impl provider has a value"),
		}
	}

	/// `member`'s value in its impl's environment, as written: the impl's own,
	/// or the trait's default with `Self` the impl's target. Readers go through
	/// `Solver::assoc_value`, which judges it.
	pub(super) fn impl_member_value(
		&mut self,
		member: ImplMember,
	) -> Result<TypeIndex, SolverError> {
		let Some(header) =
			self.trait_impls[usize::from(member.impl_index)].as_ref()
		else {
			return Err(SolverError::Pending);
		};
		let target = header.target().in_own_frame();
		match self.decls.select_trait_member(
			member.impl_index,
			MemberKind::AssociatedType(member.declaration),
		) {
			TraitMemberSelection::Impl(MemberKind::AssociatedType(
				provider,
			)) => self.assoc_type_value(provider),
			TraitMemberSelection::Impl(_) => {
				unreachable!("a selected member has its declaration's kind")
			}
			TraitMemberSelection::TraitDeclaration(_) => {
				let default = self.assoc_type_default(member.declaration)?;
				let trait_index = self
					.impl_dispatch
					.trait_header(member.impl_index)
					.trait_decl
					.expect("a selected impl names its trait")
					.inner;
				let frame =
					self.traits[usize::from(trait_index)].generic_params;
				let args = self.generic_frames.trait_args(frame, target);
				Ok(self.types.substitute(
					default,
					Substitution {
						frames: &self.generic_frames,
						frame,
						args: &args,
					},
				))
			}
		}
	}

	/// The default a trait declaration supplies when the selected impl omits
	/// the member, in the trait's `Self` scope. A declaration without a default
	/// has no value; the later conformance pass owns the missing-member report.
	fn assoc_type_default(
		&self,
		declaration: AliasIdx,
	) -> Result<TypeIndex, SolverError> {
		let Some(declaration) = self.alias(declaration) else {
			return Err(SolverError::Pending);
		};
		match declaration.value {
			Some(TypeIndex::ERROR) | None => Err(SolverError::Poisoned),
			Some(value) => Ok(value),
		}
	}
}

impl Solver {
	fn projection_cycle(
		&mut self,
		normalization: Normalization,
	) -> Result<bool, SolverError> {
		let Some(start) = self.state.frames.iter().position(|frame| {
			matches!(frame, SolverFrame::Projection(step) if *step == normalization)
		}) else {
			return Ok(false);
		};
		self.state.read_frame(start);
		let loop_frames = &self.state.frames[start..];
		if loop_frames
			.iter()
			.any(|frame| matches!(frame, SolverFrame::Equality))
		{
			self.state.blocked_at = Some(
				self.state
					.blocked_at
					.map_or(start, |previous| previous.min(start)),
			);
			return Ok(true);
		}
		// The loop goes through a definition: a value being judged or an impl's
		// requirements being proved. Repeating the projection reaches that
		// definition again one step later, where it reads the loop and its owner
		// (`reenter_judgement`, `reenter_requirements`).
		if loop_frames.iter().any(|frame| {
			matches!(
				frame,
				SolverFrame::Judgement { .. }
					| SolverFrame::MemberBounds { .. }
					| SolverFrame::Requirements { .. }
			)
		}) {
			return Ok(false);
		}
		Err(SolverError::Cycle(Box::new(ProjectionCycle {
			projection: normalization.ty,
			steps: projection_steps(loop_frames).into_boxed_slice(),
			owner: None,
			bound: None,
		})))
	}

	/// The impl's own instantiation was selected again while its requirements
	/// are judged. Through an equality on the way back the loop is a
	/// tautology: the requirements are taken to hold, and nothing read through
	/// them is cached. Through definitions only, it is a cycle, owned by the
	/// first defined definition on it.
	fn reenter_requirements(
		&mut self,
		impl_kind: ImplKind,
	) -> Result<(), SolverError> {
		let start = self
			.state
			.frames
			.iter()
			.position(|frame| {
				matches!(frame, SolverFrame::Requirements { impl_kind: judged, .. } if *judged == impl_kind)
			})
			.expect("an in-progress judgement is on the stack");
		self.state.read_frame(start);
		let loop_frames = &self.state.frames[start..];
		if loop_frames
			.iter()
			.any(|frame| matches!(frame, SolverFrame::Equality))
		{
			return Ok(());
		}
		let steps = projection_steps(loop_frames);
		Err(SolverError::Cycle(Box::new(ProjectionCycle {
			projection: *steps
				.first()
				.expect("a selection is reached again through a projection"),
			steps: steps.into_boxed_slice(),
			owner: loop_owner(loop_frames),
			bound: None,
		})))
	}

	/// Records on a requirements judgement's frame the bound being proved,
	/// where a loop that closes in it is reported.
	fn record_proving(
		&mut self,
		judgement: Option<usize>,
		bound: SourceClauseId,
	) {
		let Some(judgement) = judgement else {
			return;
		};
		let SolverFrame::Requirements { bound: proving, .. } =
			&mut self.state.frames[judgement]
		else {
			unreachable!("the judgement's own frame")
		};
		*proving = Some(bound);
	}
}

impl Semantics {
	/// The cache layer around `normalize_uncached`. An answer that read a frame
	/// below its own request (cycle and rollback state, an open judgement)
	/// holds only while that frame is open, so it is not stored. Neither is one
	/// whose derivation left a step unanswered (`Dependence`). Every other
	/// step it took is answered for good, so asking it again repeats none of
	/// them and can meet no frame open now: a stored answer is read at any
	/// depth.
	pub(super) fn normalize(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		// Nothing to reduce: no frame is opened or read, and no budget spent,
		// since a type without a projection cannot loop.
		if !self.types.has_projection(ty) {
			return Ok(ty);
		}
		let has_infer_var = self.types.has_infer_var(ty);
		let normalization = Normalization::new(
			&self.types,
			assumption_context,
			ty,
			depth,
			facts,
		);
		let frame = self.solver.state.frames.len();
		if !has_infer_var {
			match self.solver.normalized.get(&normalization).copied() {
				// Unless a tautology is unwinding past it, which needs the frames
				// it reads marked (`normalize_uncached`).
				Some(Normalized::Cyclic)
					if self.solver.state.blocked_at.is_none() =>
				{
					return Err(SolverError::Poisoned);
				}
				Some(Normalized::Type(normalized)) => return Ok(normalized),
				_ => {}
			}
		}
		let outer = std::mem::replace(
			&mut self.solver.state.dependence,
			Dependence::NONE,
		);
		let result = self.normalize_uncached(
			strings,
			normalization.env,
			ty,
			depth,
			facts,
		);
		let dependence = self.solver.state.dependence;
		// A request that started with nothing in flight leaves nothing behind.
		debug_assert!(frame != 0 || self.solver.state.frames.is_empty());
		debug_assert!(frame != 0 || self.solver.state.blocked_at.is_none());
		// A loop is read only to fail silently, so it is stored even when its
		// own unanswered steps would find it again.
		let answer = if has_infer_var {
			None
		} else {
			match result {
				Ok(normalized)
					if dependence.is_final_after(frame)
						&& !self.types.has_infer_var(normalized) =>
				{
					Some(Normalized::Type(normalized))
				}
				Err(SolverError::Cycle(ref cycle))
					if cycle.owner.is_none()
						&& dependence.holds_after(frame) =>
				{
					Some(Normalized::Cyclic)
				}
				_ => None,
			}
		};
		if let Some(answer) = answer {
			self.solver.normalized.insert(normalization, answer);
		}
		// The frames it read are read by the request around it too; a step it
		// leaves unanswered is that request's unanswered step.
		self.solver.state.dependence = outer.join(Dependence {
			lowest_frame: dependence.lowest_frame,
			unanswered: answer.is_none(),
		});
		result
	}

	fn normalize_uncached(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		if let Some(blocked) = self.solver.state.blocked_at {
			// Unwinding to `blocked`: the answer is only a way out.
			self.solver.state.read_frame(blocked);
			return Ok(ty);
		}
		if self.solver.state.recursion_budget == 0 {
			// Budget exhaustion is a failure the asking site reports, never an
			// unfinished fact; a top-level request can be retried with more.
			return Err(SolverError::Overflow);
		}
		self.solver.state.recursion_budget -= 1;
		let result = match *self.types.resolve(ty) {
			Type::Alias { .. } => self.normalize_projection(
				strings,
				assumption_context,
				ty,
				depth,
				facts,
			),
			Type::ConstRef {
				constant,
				type_args,
			} => self.normalize_const(
				strings,
				assumption_context,
				constant,
				type_args,
				depth,
				facts,
			),
			_ => match depth {
				NormalizationDepth::Shallow => Ok(ty),
				NormalizationDepth::Deep => self.normalize_children(
					strings,
					assumption_context,
					ty,
					depth,
					facts,
				),
			},
		};
		self.solver.state.recursion_budget += 1;
		result
	}

	/// A constant in a type means its value, evaluated here on first use;
	/// a trait's declaration reads the one its `Self` selects
	/// (`resolve_constant`). Without `VALUES`, or while `Self` is not known,
	/// it keeps its normalized arguments.
	fn normalize_const(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		constant: ConstIdx,
		type_args: TypeList,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		let mut args: SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]> =
			self.types.list(type_args).into();
		for item in args.iter_mut() {
			*item = self.normalize(
				strings,
				assumption_context,
				*item,
				depth,
				facts,
			)?;
		}
		if facts == RewriteMode::Types {
			return Ok(self.types.intern_const_ref(constant, &args));
		}
		let value = match self.resolve_constant(
			strings,
			assumption_context,
			constant,
			&args,
		)? {
			ResolvedConstant::Instance(instance) => {
				self.instance_bits(strings, instance)
			}
			ResolvedConstant::Exact(value) => u64::try_from(value).ok(),
			ResolvedConstant::Length(length) => {
				return self.normalize(
					strings,
					assumption_context,
					length,
					depth,
					facts,
				);
			}
			ResolvedConstant::Abstract => {
				return Ok(self.types.intern_const_ref(constant, &args));
			}
			// An address or an item, never a count: a length of its type is reported
			// where it is written (`TypeObligation::ConstantType`).
			ResolvedConstant::DataEnd(_) | ResolvedConstant::Item => None,
		};
		match value {
			Some(bits) => Ok(self.types.intern(Type::value(bits))),
			// Reported by the constant's own check, or where it is named.
			None => Err(SolverError::Poisoned),
		}
	}

	fn normalize_projection(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		projection: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		let normalization = Normalization::new(
			&self.types,
			assumption_context,
			projection,
			depth,
			facts,
		);
		if self.solver.projection_cycle(normalization)? {
			return Ok(projection);
		}
		self.solver
			.state
			.frames
			.push(SolverFrame::Projection(normalization));
		// Keep the frame active across receiver normalization, provider queries,
		// and traversal of the resulting type, including compound results.
		let result = self.reduce_projection(
			strings,
			assumption_context,
			projection,
			depth,
			facts,
		);
		let index = self.solver.state.frames.len() - 1;
		self.solver.state.frames.pop();
		if let Some(blocked) = self.solver.state.blocked_at {
			if index == blocked {
				self.solver.state.blocked_at = None;
			}
			return Ok(projection);
		}
		result
	}

	fn reduce_projection(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		projection: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		let Some(Projection {
			declaration: assoc_type_index,
			base,
		}) = self.types.projection(projection)
		else {
			unreachable!()
		};
		// Receiver-specific nested facts must be read before reducing the
		// receiver to a value that no longer carries their provenance.
		if self.types.is_param_or_projection(base) {
			match self.projection_equality(
				assumption_context,
				base,
				assoc_type_index,
			)? {
				EqualityLookup::Known(value) => {
					return self.reduce_by_equality(
						strings,
						assumption_context,
						projection,
						value,
						depth,
						facts,
					);
				}
				EqualityLookup::Absent | EqualityLookup::Ambiguous => {}
			}
		}
		let next_base =
			self.normalize(strings, assumption_context, base, depth, facts)?;
		if next_base == TypeIndex::ERROR {
			return Err(SolverError::Poisoned);
		}
		// A base reduced to a type with no parameter (`T::A` to `i32`) leaves a
		// request that is the root's from here on.
		let (projection, assumption_context) = if next_base == base {
			(projection, assumption_context)
		} else {
			let next =
				self.types.intern_projection(assoc_type_index, next_base);
			let normalization = Normalization::new(
				&self.types,
				assumption_context,
				next,
				depth,
				facts,
			);
			if self.solver.projection_cycle(normalization)? {
				return Ok(projection);
			}
			let Some(SolverFrame::Projection(current)) =
				self.solver.state.frames.last_mut()
			else {
				unreachable!("the reducing projection is the innermost frame")
			};
			*current = normalization;
			(next, normalization.env)
		};
		if self.types.is_param_or_projection(next_base) {
			match self.projection_equality(
				assumption_context,
				next_base,
				assoc_type_index,
			)? {
				EqualityLookup::Known(value) => {
					return self.reduce_by_equality(
						strings,
						assumption_context,
						projection,
						value,
						depth,
						facts,
					);
				}
				EqualityLookup::Absent | EqualityLookup::Ambiguous => {}
			}
		}
		self.project_value(
			strings,
			Normalization::new(
				&self.types,
				assumption_context,
				projection,
				depth,
				facts,
			),
		)
	}

	/// Computes compiler-defined associated values directly, or selects a
	/// declared provider. Repr establishes membership while computing its value;
	/// the other builtin rules apply to their receiver's structural shape.
	fn project_value(
		&mut self,
		strings: &StringInterner,
		request: Normalization,
	) -> Result<TypeIndex, SolverError> {
		let Some(Projection {
			declaration: assoc_type_index,
			base,
		}) = self.types.projection(request.ty)
		else {
			unreachable!(
				"a projection's value is computed after receiver rewriting"
			)
		};
		let intrinsics = &self.decls.intrinsics;
		let member = Some(assoc_type_index);
		if member == intrinsics.stack_value_repr {
			return self.compute_stack_value_repr(strings, request);
		}
		if member == intrinsics.stack_value_flat {
			return self.compute_stack_value_flat(strings, request);
		}
		if member == intrinsics.stack_value_copy_out {
			return self.compute_stack_value_copy_out(strings, request);
		}
		let value = match *self.types.resolve(base) {
			Type::Slice { of } | Type::Array { of, .. }
				if member == intrinsics.slice_value =>
			{
				of
			}
			Type::Pointer { to, memory, .. }
				if member == intrinsics.pointer_metadata =>
			{
				let size = self.address_size(strings, request.env, memory)?;
				self.compute_pointer_metadata(
					strings,
					request.env,
					to,
					memory,
					size,
					request.facts,
				)?
				.unwrap_or_else(|| self.pointer_metadata_projection(to, memory))
			}
			Type::Pointer { memory, .. }
				if member == intrinsics.pointer_memory =>
			{
				memory
			}
			Type::Pointer { to, .. }
				if member == intrinsics.pointer_pointee =>
			{
				to
			}
			Type::TypedFuncref { param, .. }
				if member == intrinsics.call_args =>
			{
				param
			}
			Type::TypedFuncref { result, .. }
				if member == intrinsics.call_result =>
			{
				result
			}
			Type::Vector { lane } if member == intrinsics.vector_lane => {
				TypeIndex::primitive(lane)
			}
			Type::Vector { lane } if member == intrinsics.vector_lanes => {
				// At most 16 lanes, `u8x16`'s.
				let lanes = [TypeIndex::primitive(lane); 16];
				self.types.intern_tuple(&lanes[..lane.lanes() as usize])
			}
			_ if member == intrinsics.lane_vector
				&& let Some(lane) = Primitive::of(base) =>
			{
				TypeIndex::vector(lane)
			}
			// Call::Args and Call::Result on a callable struct, for example,
			// come from its impl rather than the function-reference rule.
			_ => return self.declared_projection_value(strings, request),
		};
		// Unknown metadata is already the canonical projection. Normalizing it
		// again here would reenter its own active frame.
		if value == request.ty {
			return Ok(value);
		}
		self.normalize(
			strings,
			request.env,
			value,
			request.depth,
			request.facts,
		)
	}

	fn declared_projection_value(
		&mut self,
		strings: &StringInterner,
		request: Normalization,
	) -> Result<TypeIndex, SolverError> {
		let Some(Projection {
			declaration: assoc_type_index,
			base,
		}) = self.types.projection(request.ty)
		else {
			unreachable!("the request names an associated type")
		};
		let trait_index = self.decls.alias_trait(assoc_type_index);
		let Normalization {
			env: assumption_context,
			ty: projection,
			depth,
			facts,
		} = request;
		if self.types.has_infer_var(base) {
			return Err(SolverError::Pending);
		}
		if self.types.is_param_or_projection(base) {
			return Ok(projection);
		}
		// A missing provider stays silent: the construct requiring the trait
		// owns the report, and consumers recover from its poisoned projection.
		let Some(found) = self.find_trait_impl_query(
			strings,
			assumption_context,
			base,
			trait_index,
		)?
		else {
			return Err(SolverError::Poisoned);
		};
		let (impl_index, args) = match found {
			TraitImplLookup::Concrete { impl_index, args } => {
				(impl_index, args)
			}
			// An abstract impl, or a builtin trait with no rule for this
			// associated member, supplies no value to reduce further.
			TraitImplLookup::Abstract | TraitImplLookup::Builtin => {
				return Ok(projection);
			}
		};
		let member = ImplMember {
			impl_index,
			declaration: assoc_type_index,
		};
		let value = self.assoc_value(strings, member, Some(projection))?;
		let instantiated = if args.is_empty() {
			value
		} else {
			let frame = self.trait_impls[usize::from(impl_index)]
				.as_ref()
				.expect("a generic selected impl has a resolved header")
				.generic_params;
			debug_assert_ne!(frame, GenericFrameIdx::ROOT);
			self.types.substitute(
				value,
				Substitution {
					frames: &self.generic_frames,
					frame,
					args: &args,
				},
			)
		};
		self.normalize(strings, assumption_context, instantiated, depth, facts)
	}

	/// An equality in scope gives `projection` the value `value`. One that
	/// restates the projection (`A = T::A` for `T::A`) leaves it abstract.
	fn reduce_by_equality(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		projection: TypeIndex,
		value: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		if value == projection {
			return Ok(projection);
		}
		self.solver.state.frames.push(SolverFrame::Equality);
		let result =
			self.normalize(strings, assumption_context, value, depth, facts);
		self.solver.state.frames.pop();
		result
	}

	/// Normalized elements, copied only after the first changed one. Read by
	/// position: recursive normalization may grow the interner's list arena.
	fn normalize_list(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		list: TypeList,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<Option<SmallVec<[TypeIndex; 4]>>, SolverError> {
		let mut normalized: Option<SmallVec<[TypeIndex; 4]>> = None;
		for index in 0..list.len() {
			let original = self.types.list(list)[index];
			let next = self.normalize(
				strings,
				assumption_context,
				original,
				depth,
				facts,
			)?;
			if next != original {
				normalized.get_or_insert_with(|| {
					SmallVec::from_slice(self.types.list(list))
				})[index] = next;
			}
		}
		Ok(normalized)
	}

	/// Rebuild a structured type from its normalized children. Unchanged
	/// lists keep their original type without copying or re-interning.
	fn normalize_children(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		depth: NormalizationDepth,
		facts: RewriteMode,
	) -> Result<TypeIndex, SolverError> {
		let rebuilt = match *self.types.resolve(ty) {
			Type::Tuple { elements } => {
				let Some(elements) = self.normalize_list(
					strings,
					assumption_context,
					elements,
					depth,
					facts,
				)?
				else {
					return Ok(ty);
				};
				return Ok(self.types.intern_tuple(&elements));
			}
			Type::Struct {
				struct_index,
				type_args,
			} => {
				let Some(type_args) = self.normalize_list(
					strings,
					assumption_context,
					type_args,
					depth,
					facts,
				)?
				else {
					return Ok(ty);
				};
				return Ok(self.types.intern_struct(struct_index, &type_args));
			}
			Type::Enum {
				enum_index,
				type_args,
			} => {
				let Some(type_args) = self.normalize_list(
					strings,
					assumption_context,
					type_args,
					depth,
					facts,
				)?
				else {
					return Ok(ty);
				};
				return Ok(self.types.intern_enum(enum_index, &type_args));
			}
			Type::Memory {
				memory_index,
				type_args,
			} => {
				let Some(type_args) = self.normalize_list(
					strings,
					assumption_context,
					type_args,
					depth,
					facts,
				)?
				else {
					return Ok(ty);
				};
				return Ok(self.types.intern_memory(memory_index, &type_args));
			}
			Type::Global {
				global_index,
				type_args,
			} => {
				let Some(type_args) = self.normalize_list(
					strings,
					assumption_context,
					type_args,
					depth,
					facts,
				)?
				else {
					return Ok(ty);
				};
				return Ok(self.types.intern_global(global_index, &type_args));
			}
			Type::Function {
				func_index,
				type_args,
			} => {
				let Some(type_args) = self.normalize_list(
					strings,
					assumption_context,
					type_args,
					depth,
					facts,
				)?
				else {
					return Ok(ty);
				};
				return Ok(self.types.intern_function(func_index, &type_args));
			}
			Type::TypedFuncref { param, result } => Type::TypedFuncref {
				param: self.normalize(
					strings,
					assumption_context,
					param,
					depth,
					facts,
				)?,
				result: self.normalize(
					strings,
					assumption_context,
					result,
					depth,
					facts,
				)?,
			},
			Type::Pointer { to, memory } => Type::Pointer {
				to: self.normalize(
					strings,
					assumption_context,
					to,
					depth,
					facts,
				)?,
				memory: self.normalize(
					strings,
					assumption_context,
					memory,
					depth,
					facts,
				)?,
			},
			Type::Array { of, length } => Type::Array {
				of: self.normalize(
					strings,
					assumption_context,
					of,
					depth,
					facts,
				)?,
				length: self.normalize(
					strings,
					assumption_context,
					length,
					depth,
					facts,
				)?,
			},
			Type::Slice { of } => Type::Slice {
				of: self.normalize(
					strings,
					assumption_context,
					of,
					depth,
					facts,
				)?,
			},
			Type::Singleton { value } => Type::Singleton {
				value: self.normalize(
					strings,
					assumption_context,
					value,
					depth,
					facts,
				)?,
			},
			Type::Alias { .. } | Type::ConstRef { .. } => {
				unreachable!(
					"projections are handled before structural traversal"
				)
			}
			Type::Error
			| Type::InferVar(_)
			| Type::Never
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64
			| Type::Funcref
			| Type::V128
			| Type::Vector { .. }
			| Type::GenericParam { .. }
			| Type::IntValue { .. }
			| Type::CharValue(_) => return Ok(ty),
		};
		Ok(self.types.intern(rebuilt))
	}

	pub(super) fn find_trait_impl_query(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		required_trait: TraitIdx,
	) -> Result<Option<TraitImplLookup>, SolverError> {
		self.find_applied_trait_impl_query(
			strings,
			assumption_context,
			receiver,
			required_trait,
			TypeList::EMPTY,
		)
	}

	pub(super) fn find_applied_trait_impl_query(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		required_trait: TraitIdx,
		required_trait_args: TypeList,
	) -> Result<Option<TraitImplLookup>, SolverError> {
		if self.types.has_infer_var(receiver) {
			return Err(SolverError::Pending);
		}
		if receiver == TypeIndex::ERROR {
			return Err(SolverError::Poisoned);
		}
		// Every type is a stack value by its structure, whatever impls exist.
		if Some(required_trait) == self.decls.intrinsics.stack_value {
			return match self.stack_value_repr(
				strings,
				assumption_context,
				receiver,
			) {
				Ok(_) => Ok(Some(TraitImplLookup::Builtin)),
				Err(SolverError::Poisoned) => {
					match self.explain_non_stack_value(
						strings,
						assumption_context,
						receiver,
					)? {
						Some(_) => Ok(None),
						None => Err(SolverError::Poisoned),
					}
				}
				Err(error) => Err(error),
			};
		}
		// Every type is `Sized` by its linear-memory layout, whatever impls exist.
		if Some(required_trait) == self.decls.intrinsics.sized {
			return Ok(self
				.is_sized(strings, assumption_context, receiver)?
				.then_some(TraitImplLookup::Builtin));
		}
		// Only an abstract type takes a trait from assumptions. Any other type
		// has the trait exactly when its impl says so: there is one impl per
		// trait and constructor, so a local assumption cannot make it hold, only
		// make the declaration that assumes it impossible to use. A type no impl
		// can target (a tuple, a pointer) is no exception: it has no impl.
		let mut assumed = Assumption::Unproven;
		if self.types.is_param_or_projection(receiver) {
			assumed = self.states_applied_trait(
				assumption_context,
				receiver,
				required_trait,
				required_trait_args,
			)?;
			if assumed == Assumption::Holds {
				return Ok(Some(TraitImplLookup::Abstract));
			}
		}
		let normalized = self.normalize(
			strings,
			assumption_context,
			receiver,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		)?;
		if normalized == TypeIndex::ERROR {
			return Err(SolverError::Poisoned);
		}
		if let Some(holds) = self.decls.intrinsics.implements_structurally(
			self.types.resolve(normalized),
			required_trait,
		) {
			return Ok(holds.then_some(TraitImplLookup::Builtin));
		}
		if let Some(holds) = self.structural_equality(
			strings,
			assumption_context,
			normalized,
			required_trait,
		)? {
			return Ok(holds.then_some(TraitImplLookup::Builtin));
		}
		if let Some(holds) = self.structural_copy(
			strings,
			assumption_context,
			normalized,
			required_trait,
		)? {
			return Ok(holds.then_some(TraitImplLookup::Builtin));
		}
		if let Some(target) =
			ImplTarget::from_type(self.types.resolve(normalized))
		{
			let candidate =
				self.impl_dispatch.trait_candidates(target).iter().find_map(
					|&(trait_index, impl_index)| {
						(trait_index == required_trait).then_some(impl_index)
					},
				);
			let Some(impl_index) = candidate else {
				return Ok(None);
			};
			return Ok(self
				.match_trait_impl_candidate_query(
					strings,
					assumption_context,
					impl_index,
					normalized,
					required_trait_args,
				)?
				.map(|args| TraitImplLookup::Concrete { impl_index, args }));
		}
		if normalized != receiver
			&& self.types.is_param_or_projection(normalized)
		{
			assumed = assumed.max(self.states_applied_trait(
				assumption_context,
				normalized,
				required_trait,
				required_trait_args,
			)?);
		}
		match assumed {
			Assumption::Holds => Ok(Some(TraitImplLookup::Abstract)),
			Assumption::Unproven => Ok(None),
			Assumption::Pending => Err(SolverError::Pending),
		}
	}

	/// Whether `ty`, normalized, has `required_trait` by the rule of
	/// structural equality: an enum is `Eq` and `PartialEq` when its repr is
	/// `Eq`, a tuple when every element is, and any other type is
	/// `PartialEq` when its `Eq` impl applies (`impl u8: Eq {}`, `impl S:
	/// Eq {}`), since the compiler then supplies its `==`. `None` when the
	/// rule says nothing: any other trait, `Eq` of a type that is neither an
	/// enum nor a tuple (its impl decides), and `PartialEq` of a type with no
	/// `Eq`, such as a float with its written impl.
	fn structural_equality(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		required_trait: TraitIdx,
	) -> Result<Option<bool>, SolverError> {
		let intrinsics = &self.decls.intrinsics;
		let partial_eq = intrinsics.partial_eq == Some(required_trait);
		if !partial_eq && intrinsics.eq != Some(required_trait) {
			return Ok(None);
		}
		let eq = intrinsics.eq.expect("core declares `Eq`");
		match *self.types.resolve(ty) {
			// An enum holds one of its variants' values, so it is equal to
			// another exactly when their reprs are.
			Type::Enum { enum_index, .. } => {
				let repr = self.enums[usize::from(enum_index)].repr;
				if repr == TypeIndex::ERROR {
					return Err(SolverError::Poisoned);
				}
				self.first_part_without_trait(
					strings,
					assumption_context,
					&[repr],
					eq,
				)
				.map(|part| Some(part.is_none()))
			}
			Type::Tuple { elements } => {
				let elements: SmallVec<[TypeIndex; 4]> =
					self.types.list(elements).into();
				self.first_part_without_trait(
					strings,
					assumption_context,
					&elements,
					eq,
				)
				.map(|part| Some(part.is_none()))
			}
			// Any other type is `Eq` through its impl (a struct's, an
			// integer's), and with it `PartialEq`, whose `==` the compiler
			// supplies; without one, a written `PartialEq` decides.
			_ if partial_eq => Ok(self
				.find_trait_impl_query(strings, assumption_context, ty, eq)?
				.is_some()
				.then_some(true)),
			_ => Ok(None),
		}
	}

	/// Whether `ty`, normalized, is `Copy` by the recursive tuple rule: a
	/// tuple is `Copy` when every element is. Non-recursive builtin types
	/// (primitives, enums, items, references, pointers, slices, arrays) are
	/// already answered by `implements_structurally`; structs are answered by
	/// their written `impl S: Copy;`.
	fn structural_copy(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		required_trait: TraitIdx,
	) -> Result<Option<bool>, SolverError> {
		if self.decls.intrinsics.copy != Some(required_trait) {
			return Ok(None);
		}
		let Type::Tuple { elements } = *self.types.resolve(ty) else {
			return Ok(None);
		};
		let elements: SmallVec<[TypeIndex; 4]> =
			self.types.list(elements).into();
		self.first_part_without_trait(
			strings,
			assumption_context,
			&elements,
			required_trait,
		)
		.map(|part| Some(part.is_none()))
	}

	/// The first of `parts` that does not implement `required_trait` under
	/// `assumption_context`, by position; `None` when every one does. Shared
	/// by structural `Eq` and `Copy` for tuple elements, enum reprs, and
	/// struct fields.
	pub(super) fn first_part_without_trait(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		parts: &[TypeIndex],
		required_trait: TraitIdx,
	) -> Result<Option<usize>, SolverError> {
		for (position, &part) in parts.iter().enumerate() {
			if self
				.find_trait_impl_query(
					strings,
					assumption_context,
					part,
					required_trait,
				)?
				.is_none()
			{
				return Ok(Some(position));
			}
		}
		Ok(None)
	}

	/// The representation is also the proof that `ty` is a `StackValue`.
	/// Concrete and symbolic answers share the ordinary normalization cache,
	/// environment key, budget and rollback rules. Absence is not cached.
	pub(super) fn stack_value_repr(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<TypeIndex, SolverError> {
		let assoc_type_index = self
			.decls
			.intrinsics
			.stack_value_repr
			.expect("`StackValue` declares `Repr`");
		let projection = self.types.intern_projection(assoc_type_index, ty);
		self.normalize(
			strings,
			assumption_context,
			projection,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)
	}

	/// Finds the offending part only after the representation query failed.
	/// Successful children use that same query; the diagnostic walk needs no
	/// element vector. Solver errors remain the responsibility of their owner.
	#[cold]
	pub(super) fn explain_non_stack_value(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<Option<TypeIndex>, SolverError> {
		let ty = self.finite(strings, assumption_context, ty)?;
		self.explain_parts(strings, ty)
	}

	/// A part of a type whose representation failed: one with its own
	/// representation is fine, and only the rest is looked through.
	fn explain_part(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<TypeIndex>, SolverError> {
		match self.stack_value_repr(strings, ty.env(), ty.ty()) {
			Ok(_) => Ok(None),
			Err(SolverError::Poisoned) => self.explain_parts(strings, ty),
			Err(error) => Err(error),
		}
	}

	fn explain_parts(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<Option<TypeIndex>, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Deep)?;
		let env = ty.env();
		match *self.types.resolve(ty.ty()) {
			Type::Enum { .. } | Type::Tuple { .. } | Type::Struct { .. } => {
				for part in self.parts(ty) {
					if let Some(part) = self.explain_part(strings, part)? {
						return Ok(Some(part));
					}
				}
			}
			Type::Pointer { to, memory, .. } => {
				let size = self.address_size(strings, env, memory)?;
				let metadata =
					self.pointer_metadata_value(strings, env, to, memory)?;
				for part in [size, metadata] {
					let part = self.finite(strings, env, part)?;
					if let Some(part) = self.explain_part(strings, part)? {
						return Ok(Some(part));
					}
				}
			}
			Type::Slice { .. } | Type::Array { .. } => {
				return Ok(Some(ty.ty()));
			}
			Type::GenericParam { .. } | Type::Alias { .. } => {
				let stack_value = self
					.decls
					.intrinsics
					.stack_value
					.expect("core declares `StackValue`");
				if !self.assumes(env, ty.ty(), stack_value)? {
					return Ok(Some(ty.ty()));
				}
			}
			// No value of an untyped constant's type exists at runtime.
			Type::ConstInt | Type::ConstFloat | Type::ConstChar => {
				return Ok(Some(ty.ty()));
			}
			Type::Error
			| Type::IntValue { .. }
			| Type::CharValue(_)
			| Type::ConstRef { .. } => {
				return Err(SolverError::Poisoned);
			}
			_ => {}
		}
		Ok(None)
	}

	/// Proves and computes `<ty as StackValue>::Repr`. An abstract receiver
	/// needs evidence of the bound and keeps its symbolic representation.
	/// `!` for an uninhabited type, so `transmute` makes no
	/// `!` out of `()` and a global is never one. With no abstract part, the
	/// flat tuple of its scalars; otherwise the projection again, over the
	/// canonical self type: the flat tuple of its elements, which flattens as
	/// `ty` does. So
	/// `Wrap<T>` gives `T::Repr`, and `Pair<T, u32>` and `(T, u32)` both give
	/// `<(T, i32) as StackValue>::Repr`.
	fn compute_stack_value_repr(
		&mut self,
		strings: &StringInterner,
		request: Normalization,
	) -> Result<TypeIndex, SolverError> {
		let Some(Projection {
			declaration: assoc_type_index,
			base: ty,
		}) = self.types.projection(request.ty)
		else {
			unreachable!("the request names StackValue::Repr")
		};
		let trait_index = self.decls.alias_trait(assoc_type_index);
		let assumption_context = request.env;
		if self.types.is_param_or_projection(ty) {
			// A symbolic Repr is a finished answer only under evidence of the
			// bound. Unbounded parameters must not seed the positive cache.
			return if self.assumes(assumption_context, ty, trait_index)? {
				Ok(request.ty)
			} else {
				Err(SolverError::Poisoned)
			};
		}
		let ty = self.finite(strings, assumption_context, ty)?;
		let mut elements = Vec::new();
		if !self.push_opened_elements(strings, ty, &mut elements)? {
			return Err(SolverError::Poisoned);
		}
		if elements.contains(&TypeIndex::NEVER) {
			return Ok(TypeIndex::NEVER);
		}
		let base = self.types.intern_tuple(&elements);
		if elements.iter().copied().all(is_stack_scalar) {
			return Ok(base);
		}
		Ok(self.types.intern_projection(assoc_type_index, base))
	}

	/// Appends the elements of `value`, a part's normalized `Repr`; `false`
	/// when it is not one this can read (an equality gave it another kind of
	/// type), and the part stays as it is.
	fn splice_repr(&self, value: TypeIndex, out: &mut Vec<TypeIndex>) -> bool {
		if is_stack_scalar(value) {
			out.push(value);
			return true;
		}
		match *self.types.resolve(value) {
			Type::Tuple { elements } => {
				let elements = self.types.list(elements);
				elements
					.iter()
					.all(|&element| self.splice_repr(element, out))
			}
			Type::Alias { alias, args }
				if Some(alias) == self.decls.intrinsics.stack_value_repr =>
			{
				let base = self.types.list(args)[0];
				// A canonical self type is a flat tuple of elements or one
				// abstract part; any other is left unreduced by a loop.
				match *self.types.resolve(base) {
					Type::Tuple { elements } => {
						out.extend_from_slice(self.types.list(elements));
						true
					}
					_ if self.types.is_param_or_projection(base) => {
						out.push(base);
						true
					}
					_ => false,
				}
			}
			_ => false,
		}
	}

	/// `<ty as StackValue>::Flat`, through the normalization cache as `Repr`.
	pub(super) fn stack_value_flat(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<TypeIndex, SolverError> {
		let assoc_type_index = self
			.decls
			.intrinsics
			.stack_value_flat
			.expect("`StackValue` declares `Flat`");
		let projection = self.types.intern_projection(assoc_type_index, ty);
		self.normalize(
			strings,
			assumption_context,
			projection,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)
	}

	/// Computes `<ty as StackValue>::Flat`: `ty` with its tuples spliced in
	/// place, so `()` adds nothing, and every other type kept whole. Being a
	/// `StackValue` is `Repr`'s judgement. An abstract part that may be a
	/// tuple keeps the answer symbolic, over the flat tuple of the parts
	/// found, as `Repr` does: `(T, (u32, u32))` gives
	/// `<(T, u32, u32) as StackValue>::Flat`.
	fn compute_stack_value_flat(
		&mut self,
		strings: &StringInterner,
		request: Normalization,
	) -> Result<TypeIndex, SolverError> {
		let Some(Projection {
			declaration: assoc_type_index,
			base: ty,
		}) = self.types.projection(request.ty)
		else {
			unreachable!("the request names StackValue::Flat")
		};
		let env = request.env;
		self.stack_value_repr(strings, env, ty)?;
		// Unless a bound says what it flattens to, it may be a tuple.
		if self.types.is_param_or_projection(ty) {
			return Ok(request.ty);
		}
		let ty = self.finite(strings, env, ty)?;
		let mut elements = Vec::new();
		let symbolic = self.push_flat(strings, ty, &mut elements)?;
		let base = self.types.intern_tuple(&elements);
		if symbolic {
			return Ok(self.types.intern_projection(assoc_type_index, base));
		}
		Ok(base)
	}

	/// `<ty as StackValue>::CopyOut`, through the normalization cache as
	/// `Repr`.
	pub(super) fn stack_value_copy_out(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<TypeIndex, SolverError> {
		let assoc_type_index = self
			.decls
			.intrinsics
			.stack_value_copy_out
			.expect("`StackValue` declares `CopyOut`");
		let projection = self.types.intern_projection(assoc_type_index, ty);
		self.normalize(
			strings,
			assumption_context,
			projection,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)
	}

	/// Computes `<ty as StackValue>::CopyOut`, what a `&mut` parameter of
	/// `ty` gives back: `()` for a pointer, which is the reference (its writes
	/// go to memory), and `ty` itself for any other stack value, which is the
	/// borrowed value. Being a `StackValue` is `Repr`'s judgement. A parameter
	/// or a projection may be either, so unless a bound says which, the
	/// answer stays symbolic until it is instantiated.
	fn compute_stack_value_copy_out(
		&mut self,
		strings: &StringInterner,
		request: Normalization,
	) -> Result<TypeIndex, SolverError> {
		let Some(Projection { base: ty, .. }) =
			self.types.projection(request.ty)
		else {
			unreachable!("the request names StackValue::CopyOut")
		};
		self.stack_value_repr(strings, request.env, ty)?;
		if self.types.is_param_or_projection(ty) {
			return Ok(request.ty);
		}
		Ok(match *self.types.resolve(ty) {
			Type::Pointer { .. } => TypeIndex::UNIT,
			_ => ty,
		})
	}

	/// Appends `ty` with its tuples spliced in place; true when an abstract
	/// part stayed symbolic.
	fn push_flat(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
		out: &mut Vec<TypeIndex>,
	) -> Result<bool, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Deep)?;
		match *self.types.resolve(ty.ty()) {
			Type::Tuple { .. } => {
				let mut symbolic = false;
				for part in self.parts(ty) {
					symbolic |= self.push_flat(strings, part, out)?;
				}
				Ok(symbolic)
			}
			Type::GenericParam { .. } | Type::Alias { .. } => {
				let flat = self.stack_value_flat(strings, ty.env(), ty.ty())?;
				let symbolic =
					self.types.projection(flat).filter(|projection| {
						Some(projection.declaration)
							== self.decls.intrinsics.stack_value_flat
					});
				let spliced =
					symbolic.map_or(flat, |projection| projection.base);
				match *self.types.resolve(spliced) {
					Type::Tuple { elements } => {
						out.extend_from_slice(self.types.list(elements));
					}
					_ => out.push(spliced),
				}
				Ok(symbolic.is_some())
			}
			_ => {
				out.push(ty.ty());
				Ok(false)
			}
		}
	}

	/// Appends the elements of `ty` opened one step: a struct's fields, an
	/// enum's repr, a pointer's address and metadata, each as
	/// `push_elements` gives it. Any other type is its own elements.
	fn push_opened_elements(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
		out: &mut Vec<TypeIndex>,
	) -> Result<bool, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Deep)?;
		let env = ty.env();
		match *self.types.resolve(ty.ty()) {
			Type::Struct { .. } | Type::Enum { .. } => {
				for part in self.parts(ty) {
					if !self.push_elements(strings, part, out)? {
						return Ok(false);
					}
				}
				Ok(true)
			}
			// An address, as wide as its memory's `Size`, then the pointee's
			// counts, each as wide again (`Pointer::Metadata`).
			Type::Pointer { to, memory, .. } => {
				let size = self.address_size(strings, env, memory)?;
				let metadata =
					self.pointer_metadata_value(strings, env, to, memory)?;
				for part in [size, metadata] {
					let part = self.finite(strings, env, part)?;
					if !self.push_elements(strings, part, out)? {
						return Ok(false);
					}
				}
				Ok(true)
			}
			_ => self.push_elements(strings, ty, out),
		}
	}

	/// Appends `ty`'s elements to `out`: a tuple spliced in place, a scalar
	/// lowered, and any other type as its own `Repr` gives it. False when it
	/// has no representation; offending parts are located separately, only
	/// when reporting an error.
	fn push_elements(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
		out: &mut Vec<TypeIndex>,
	) -> Result<bool, SolverError> {
		// Deep, as a declaration's other checks read it: a loop through an
		// equality stays the projection it is, not unfolded a step at a time.
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Deep)?;
		let lowered = match *self.types.resolve(ty.ty()) {
			// A constant is no value's type; lowering puts one only where a
			// constant is expected.
			Type::InferVar(_) => return Err(SolverError::Pending),
			Type::Error
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::IntValue { .. }
			| Type::CharValue(_)
			| Type::ConstRef { .. } => return Err(SolverError::Poisoned),
			// Uninhabited: the whole type's one element.
			Type::Never => TypeIndex::NEVER,
			Type::Function { .. }
			| Type::Memory { .. }
			| Type::Global { .. }
			| Type::Singleton { .. } => return Ok(true),
			Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32 => TypeIndex::I32,
			Type::U64 | Type::I64 => TypeIndex::I64,
			Type::F32 | Type::F64 | Type::Funcref | Type::V128 => ty.ty(),
			Type::Vector { .. } => TypeIndex::V128,
			Type::TypedFuncref { .. } => TypeIndex::FUNCREF,
			// A slice or an array is never a value: only a pointer holds one.
			Type::Slice { .. } | Type::Array { .. } => return Ok(false),
			Type::Tuple { .. } => {
				for part in self.parts(ty) {
					if !self.push_elements(strings, part, out)? {
						return Ok(false);
					}
				}
				return Ok(true);
			}
			Type::Struct { .. }
			| Type::Enum { .. }
			| Type::Pointer { .. }
			| Type::GenericParam { .. }
			| Type::Alias { .. } => {
				return self.push_repr_of(strings, ty, out);
			}
		};
		out.push(lowered);
		Ok(true)
	}

	/// Appends the elements of `ty`'s own `Repr`, asked of the cached query:
	/// an abstract part stands for itself unless an equality in scope says
	/// what it is held as.
	fn push_repr_of(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
		out: &mut Vec<TypeIndex>,
	) -> Result<bool, SolverError> {
		let repr = match self.stack_value_repr(strings, ty.env(), ty.ty()) {
			Ok(repr) => repr,
			Err(SolverError::Poisoned) => return Ok(false),
			Err(error) => return Err(error),
		};
		if repr == TypeIndex::NEVER {
			out.push(TypeIndex::NEVER);
			return Ok(true);
		}
		let start = out.len();
		if !self.splice_repr(repr, out) {
			out.truncate(start);
			out.push(ty.ty());
		}
		Ok(true)
	}

	/// The type of an address into `memory`: a declared memory's `Size`, or
	/// `M::Size` for an abstract one.
	pub(super) fn address_size(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		memory: TypeIndex,
	) -> Result<TypeIndex, SolverError> {
		let memory = self.normalize(
			strings,
			assumption_context,
			memory,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		)?;
		let size = match *self.types.resolve(memory) {
			Type::Memory {
				memory_index,
				type_args,
			} => self.memory_size_type(strings, memory_index, type_args)?,
			Type::InferVar(_) => return Err(SolverError::Pending),
			Type::Error => return Err(SolverError::Poisoned),
			_ => self.memory_size(memory).ok_or(SolverError::Poisoned)?,
		};
		Ok(size)
	}

	/// `<M::*T as Pointer>::Metadata`, reduced by the ordinary normalization
	/// query. Its projection supplies the cache key, active frame, recursion
	/// budget and equality rollback; recursive element metadata goes through
	/// that same query. Shared and exclusive pointers give one metadata type.
	pub(super) fn pointer_metadata_value(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		to: TypeIndex,
		memory: TypeIndex,
	) -> Result<TypeIndex, SolverError> {
		let projection = self.pointer_metadata_projection(to, memory);
		self.normalize(
			strings,
			assumption_context,
			projection,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)
	}

	/// The canonical query identity, also the answer when the shape is unknown.
	fn pointer_metadata_projection(
		&mut self,
		to: TypeIndex,
		memory: TypeIndex,
	) -> TypeIndex {
		let assoc_type_index = self
			.decls
			.intrinsics
			.pointer_metadata
			.expect("`Pointer` declares `Metadata`");
		let pointer = self.types.intern(Type::Pointer { to, memory });
		self.types.intern_projection(assoc_type_index, pointer)
	}

	/// The query's known shape, for layout and constant evaluation: `None`
	/// when metadata remains a rigid `Pointer::Metadata` projection.
	pub(super) fn pointer_metadata(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		pointee: TypeIndex,
		memory: TypeIndex,
	) -> Result<Option<TypeIndex>, SolverError> {
		let metadata = self.pointer_metadata_value(
			strings,
			assumption_context,
			pointee,
			memory,
		)?;
		Ok(self.known_pointer_metadata(metadata))
	}

	fn known_pointer_metadata(&self, metadata: TypeIndex) -> Option<TypeIndex> {
		match *self.types.resolve(metadata) {
			Type::Alias { alias, .. }
				if alias
					== self
						.decls
						.intrinsics
						.pointer_metadata
						.expect("`Pointer` declares `Metadata`") =>
			{
				None
			}
			_ => Some(metadata),
		}
	}

	/// Whether `ty` has a compile-time-known layout in linear memory (`Sized`).
	/// `Ok(true)` for primitives, pointers, enums, zero-sized items, arrays of
	/// `Sized` elements, structs and tuples whose fields are all `Sized`, and
	/// abstract types assumed `Sized`. `Ok(false)` for slices, function
	/// references, unassumed abstract types, and aggregates containing one.
	/// `Err(SolverError::Poisoned)` for error or infinite types.
	pub(super) fn is_sized(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Result<bool, SolverError> {
		let ty = self.finite(strings, assumption_context, ty)?;
		self.finite_is_sized(strings, ty)
	}

	fn finite_is_sized(
		&mut self,
		strings: &StringInterner,
		ty: FiniteType,
	) -> Result<bool, SolverError> {
		let ty =
			self.normalize_finite(strings, ty, NormalizationDepth::Shallow)?;
		let env = ty.env();
		match *self.types.resolve(ty.ty()) {
			Type::InferVar(_) => Err(SolverError::Pending),
			Type::Error
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::IntValue { .. }
			| Type::CharValue(_)
			| Type::ConstRef { .. } => Err(SolverError::Poisoned),
			Type::Never
			| Type::Function { .. }
			| Type::Memory { .. }
			| Type::Global { .. }
			| Type::Singleton { .. }
			| Type::U8
			| Type::I8
			| Type::U16
			| Type::I16
			| Type::U32
			| Type::I32
			| Type::U64
			| Type::I64
			| Type::F32
			| Type::F64
			| Type::V128
			| Type::Vector { .. }
			| Type::Enum { .. }
			| Type::Pointer { .. } => Ok(true),
			Type::Funcref | Type::TypedFuncref { .. } | Type::Slice { .. } => {
				Ok(false)
			}
			Type::Array { .. } | Type::Tuple { .. } | Type::Struct { .. } => {
				for part in self.parts(ty) {
					if !self.finite_is_sized(strings, part)? {
						return Ok(false);
					}
				}
				Ok(true)
			}
			Type::GenericParam { .. } | Type::Alias { .. } => {
				let Some(sized) = self.decls.intrinsics.sized else {
					return Ok(false);
				};
				self.assumes(env, ty.ty(), sized)
			}
		}
	}

	/// The builtin reduction, called with a metadata projection on the solver
	/// stack. A slice pairs its length with its element's metadata, `()`
	/// included, so the length is the first part whatever the element: an
	/// element not known yet keeps its metadata as a projection. An array
	/// carries its element's, and a struct or tuple the tuple of its fields';
	/// an abstract pointee is thin only when assumed `Sized`.
	fn compute_pointer_metadata(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		pointee: TypeIndex,
		memory: TypeIndex,
		size: TypeIndex,
		facts: RewriteMode,
	) -> Result<Option<TypeIndex>, SolverError> {
		// Keep looping equalities rigid. Shallow reduction would unfold
		// `T::Item = [T::Item]` once per element and start the loop afresh.
		let pointee = self.normalize(
			strings,
			assumption_context,
			pointee,
			NormalizationDepth::Deep,
			facts,
		)?;
		match *self.types.resolve(pointee) {
			Type::Slice { of } => {
				let projection = self.pointer_metadata_projection(of, memory);
				let element = self.normalize(
					strings,
					assumption_context,
					projection,
					NormalizationDepth::Deep,
					facts,
				)?;
				Ok(Some(self.types.intern_tuple(&[size, element])))
			}
			// Every element shares the one metadata, as a slice's do.
			Type::Array { of, .. } => self.part_metadata(
				strings,
				assumption_context,
				of,
				memory,
				facts,
			),
			// One part per field in declaration order, `()` included, so a
			// field's part does not move when another's type is substituted;
			// all `()` is a thin pointer.
			Type::Struct { .. } | Type::Tuple { .. } => {
				let pointee =
					self.finite(strings, assumption_context, pointee)?;
				let mut parts = SmallVec::<[TypeIndex; 4]>::new();
				for field in self.parts(pointee) {
					let Some(part) = self.part_metadata(
						strings,
						assumption_context,
						field.ty(),
						memory,
						facts,
					)?
					else {
						return Ok(None);
					};
					parts.push(part);
				}
				if parts.iter().all(|&part| part == TypeIndex::UNIT) {
					return Ok(Some(TypeIndex::UNIT));
				}
				Ok(Some(self.types.intern_tuple(&parts)))
			}
			Type::GenericParam { .. } | Type::Alias { .. } => {
				let Some(sized) = self.decls.intrinsics.sized else {
					return Ok(Some(TypeIndex::UNIT));
				};
				if self.assumes(assumption_context, pointee, sized)? {
					Ok(Some(TypeIndex::UNIT))
				} else {
					Ok(None)
				}
			}
			_ => Ok(Some(TypeIndex::UNIT)),
		}
	}

	/// The metadata a pointer to `part` carries, through the same query, so
	/// caching, cycles and the budget apply; `None` while it is unknown.
	fn part_metadata(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		part: TypeIndex,
		memory: TypeIndex,
		facts: RewriteMode,
	) -> Result<Option<TypeIndex>, SolverError> {
		let projection = self.pointer_metadata_projection(part, memory);
		let metadata = self.normalize(
			strings,
			assumption_context,
			projection,
			NormalizationDepth::Deep,
			facts,
		)?;
		Ok(self.known_pointer_metadata(metadata))
	}

	/// Whether the facts in scope prove `ty: required` (`states_trait`);
	/// `Pending` while a table they come from is unfinished.
	pub(super) fn assumes(
		&self,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		required: TraitIdx,
	) -> Result<bool, SolverError> {
		match self.states_trait(assumption_context, ty, required)? {
			Assumption::Holds => Ok(true),
			Assumption::Unproven => Ok(false),
			Assumption::Pending => Err(SolverError::Pending),
		}
	}

	/// Whether the facts in scope state `ty: required` of `ty` as written:
	///
	/// 1. a declaration on `ty`'s own path states it (`type Item: Marker`);
	/// 2. a clause in scope states it of `ty` as written.
	///
	/// The first holds wherever `ty` is used; the second is the scope's own,
	/// and only an abstract `ty` takes it. Nothing is normalized, so a member
	/// is selected by this alone (`notes/member-selection-and-equalities.md`).
	/// It reads finished declaration bounds and never demands one: an
	/// unfinished table is `Assumption::Pending`, never an error.
	pub(super) fn states_trait(
		&self,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		required: TraitIdx,
	) -> Result<Assumption, SolverError> {
		self.states_applied_trait(
			assumption_context,
			ty,
			required,
			TypeList::EMPTY,
		)
	}

	pub(super) fn states_applied_trait(
		&self,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		required: TraitIdx,
		required_args: TypeList,
	) -> Result<Assumption, SolverError> {
		let tables = self.clause_tables();
		let mut declared = tables.declared_traits(
			&self.types,
			assumption_context,
			ty,
			self.solver.state.recursion_budget,
		);
		if required_args.is_empty()
			&& declared.any(|declared| declared.trait_index == required)
		{
			return Ok(Assumption::Holds);
		}
		let mut readiness = declared.readiness;
		if self.types.is_abstract(ty) {
			readiness =
				readiness.and(tables.assumptions_readiness(assumption_context));
			if required_args.is_empty() {
				if tables
					.assumed_subjects(assumption_context, required)
					.any(|subject| subject == ty)
				{
					return Ok(Assumption::Holds);
				}
			} else {
				let required = TraitRef {
					trait_index: required,
					args: required_args,
				};
				for env in self.assumption_envs.chain(assumption_context) {
					if env.reflexive == Some((ty, required)) {
						return Ok(Assumption::Holds);
					}
					if self.clauses.traits(env.clauses.range()).any(|clause| {
						clause.subject == ty && clause.trait_ref() == required
					}) {
						return Ok(Assumption::Holds);
					}
				}
			}
		}
		match readiness {
			Readiness::Ready => Ok(Assumption::Unproven),
			Readiness::Pending => Ok(Assumption::Pending),
			Readiness::Overflowed => Err(SolverError::Overflow),
		}
	}

	/// The impl's arguments, when its complete target matches `receiver` with
	/// arguments that meet the impl's own parameter bounds; no declaration
	/// frame is changed. Reads the finished header: one still missing is
	/// `Pending`.
	pub(super) fn match_trait_impl_candidate_query(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		impl_index: TraitImplIdx,
		receiver: TypeIndex,
		required_trait_args: TypeList,
	) -> Result<Option<ImplArgs>, SolverError> {
		let Some(header) = self.trait_impls[usize::from(impl_index)].as_ref()
		else {
			return Err(SolverError::Pending);
		};
		let (header_trait_args, target) = (header.trait_args, header.target());
		self.match_impl_target_and_bounds(
			strings,
			assumption_context,
			ImplKind::Trait(impl_index),
			target,
			receiver,
			ImplTraitArgs {
				written: header_trait_args,
				required: required_trait_args,
			},
		)
	}

	/// The candidate impl's arguments for `receiver`, when its target matches
	/// and its requirements hold for them. `assumption_context` is the
	/// caller's; the impl's requirements are proved in the caller's
	/// assumptions, never the candidate's.
	pub(super) fn match_impl_target_and_bounds(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		impl_kind: ImplKind,
		target: FrameType,
		receiver: TypeIndex,
		trait_args: ImplTraitArgs,
	) -> Result<Option<ImplArgs>, SolverError> {
		let Some(args) = self.match_impl_args(
			strings,
			assumption_context,
			target,
			receiver,
			trait_args,
		)?
		else {
			return Ok(None);
		};
		let holds = self.impl_requirements_hold(
			strings,
			assumption_context,
			impl_kind,
			&args,
		)?;
		Ok(holds.then_some(args))
	}

	/// The impl's arguments, when `target`, written in the impl's frame,
	/// matches `receiver` and its trait arguments match the required ones.
	fn match_impl_args(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		target: FrameType,
		receiver: TypeIndex,
		trait_args: ImplTraitArgs,
	) -> Result<Option<ImplArgs>, SolverError> {
		let impl_frame = target.frame();
		let target = target.in_own_frame();
		// Structural matching below compares `receiver`'s nested children
		// against `target`'s pattern directly, with no normalization of its
		// own (`TypeInterner::match_pattern` is `&self`, with no access to
		// this builder's normalization machinery) — so a receiver whose
		// *nested* type argument is still an unreduced projection (e.g.
		// `Wrap<S::Item>`) would otherwise fail to match a concrete impl
		// (`impl Wrap<i32>: Result`) even when that projection reduces to
		// exactly what the impl requires. Every caller of this function
		// (`find_trait_impl`, `type_satisfies_trait`, generic-impl matching)
		// converges here, so normalizing once, here, closes the gap for all
		// of them instead of requiring each to remember it independently.
		let receiver = self.normalize(
			strings,
			assumption_context,
			receiver,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		)?;
		let mut slots =
			SmallVec::<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>::from_elem(
				None,
				self.generic_frames.generic_count(impl_frame),
			);
		if self
			.types
			.match_pattern(
				target,
				receiver,
				&self.generic_frames,
				impl_frame,
				&mut slots,
			)
			.is_none()
		{
			return Ok(None);
		}
		let ImplTraitArgs { written, required } = trait_args;
		if !written.is_empty() && !required.is_empty() {
			if written.len() != required.len() {
				return Ok(None);
			}
			for at in 0..written.len() {
				let pattern = self.types.list(written)[at];
				let actual = self.normalize(
					strings,
					assumption_context,
					self.types.list(required)[at],
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)?;
				if self
					.types
					.match_pattern(
						pattern,
						actual,
						&self.generic_frames,
						impl_frame,
						&mut slots,
					)
					.is_none()
				{
					return Ok(None);
				}
			}
		}
		Ok(slots.into_iter().collect())
	}

	/// Whether `impl_kind`'s requirements hold for `args` under the caller's
	/// `assumption_context`. The requirements are a definition, judged once
	/// before any selection relies on them; while they are judged, the
	/// impl's own instantiation is that judgement and any other is proved
	/// as usual.
	pub(super) fn impl_requirements_hold(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		impl_kind: ImplKind,
		args: &[TypeIndex],
	) -> Result<bool, SolverError> {
		let impl_frame =
			self.impl_frame(impl_kind).ok_or(SolverError::Pending)?;
		if *self.solver.verdict(Definition::Requirements(impl_kind))
			== Verdict::InProgress
		{
			if assumption_context == self.normalize_env(strings, impl_frame)
				&& args == self.generic_frames.identity_args(impl_frame)
			{
				self.solver.reenter_requirements(impl_kind)?;
				return Ok(true);
			}
		} else {
			self.requirements_verdict(strings, impl_kind)?;
		}
		self.prove_requirements(
			strings,
			assumption_context,
			impl_frame,
			args,
			None,
		)
	}

	/// `impl_kind`'s requirements, judged once: proved for its own parameters
	/// in its own scope, with a budget of its own, so the verdict depends on
	/// the definitions alone and is memoized whoever asks first. A loop is a
	/// selection of the impl's own instantiation while this judgement runs
	/// (`reenter_requirements`); the verdict keeps a loop it owns, at the bound
	/// it closed in, for the impl's check to report (`TypeObligation::ImplRequirements`),
	/// and every reader of a failed verdict fails silently.
	///
	/// Whether the requirements hold there is no part of the verdict: in its
	/// own scope they are assumptions, and a selection proves them for its own
	/// arguments.
	/// The frame `impl_kind`'s header declares; `None` until it is resolved.
	pub(super) fn impl_frame(
		&self,
		impl_kind: ImplKind,
	) -> Option<GenericFrameIdx> {
		match impl_kind {
			ImplKind::Trait(index) => self.trait_impls[usize::from(index)]
				.as_ref()
				.map(|header| header.generic_params),
			ImplKind::Inherent(index) => self.inherent_impls
				[usize::from(index)]
			.as_ref()
			.map(|header| header.generic_params),
		}
	}

	pub(super) fn requirements_verdict(
		&mut self,
		strings: &StringInterner,
		impl_kind: ImplKind,
	) -> Result<(), SolverError> {
		let definition = Definition::Requirements(impl_kind);
		match self.solver.verdict(definition) {
			Verdict::Unchecked => {}
			Verdict::Resolved => return Ok(()),
			Verdict::InProgress => {
				unreachable!("a selection re-entering the judgement is a loop")
			}
			Verdict::Poisoned | Verdict::Overflowed | Verdict::Cyclic(_) => {
				return Err(SolverError::Poisoned);
			}
			Verdict::Infinite | Verdict::Unsatisfied => {
				unreachable!(
					"only a member's value is judged finite or bounded"
				)
			}
		}
		let impl_frame =
			self.impl_frame(impl_kind).ok_or(SolverError::Pending)?;
		let args: SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]> =
			self.generic_frames.identity_args(impl_frame).into();
		// Before the judgement starts, as for a member's value.
		let normalized_env = self.normalize_env(strings, impl_frame);
		self.solver.verdicts.insert(definition, Verdict::InProgress);
		let index = self.solver.state.frames.len();
		self.solver.state.frames.push(SolverFrame::Requirements {
			impl_kind,
			bound: None,
			outer_budget: std::mem::replace(
				&mut self.solver.state.recursion_budget,
				self.solver.recursion_limit,
			),
		});
		let result = self.prove_requirements(
			strings,
			normalized_env,
			impl_frame,
			&args,
			Some(index),
		);
		let Some(SolverFrame::Requirements {
			bound,
			outer_budget,
			..
		}) = self.solver.state.frames.pop()
		else {
			unreachable!("the judgement is the innermost frame once it is done")
		};
		self.solver.state.recursion_budget = outer_budget;
		// A tautology further out is unwinding through this judgement, which was
		// cut short: there is no verdict yet, so it is judged again when asked.
		if self
			.solver
			.state
			.blocked_at
			.is_some_and(|blocked| blocked < index)
		{
			self.solver.drop_verdict(definition);
			return Ok(());
		}
		let (verdict, answer) = match result {
			Ok(_) => (Verdict::Resolved, Ok(())),
			Err(SolverError::Pending) => {
				self.solver.drop_verdict(definition);
				return Err(SolverError::Pending);
			}
			Err(SolverError::Poisoned) => {
				(Verdict::Poisoned, Err(SolverError::Poisoned))
			}
			// Another definition owns the loop; this one derives from it.
			Err(SolverError::Cycle(cycle))
				if cycle.owner.is_some_and(|owner| owner != definition) =>
			{
				(Verdict::Poisoned, Err(SolverError::Cycle(cycle)))
			}
			Err(SolverError::Overflow) => {
				(Verdict::Overflowed, Err(SolverError::Poisoned))
			}
			// This impl owns the loop, or one found inside its requirements:
			// either way the requirement it closed in is where it is written.
			Err(SolverError::Cycle(mut cycle)) => {
				cycle.owner = Some(definition);
				cycle.bound = bound;
				(Verdict::Cyclic(cycle), Err(SolverError::Poisoned))
			}
		};
		self.solver.verdicts.insert(definition, verdict);
		answer
	}

	/// Whether every clause `impl_frame`'s item and the items around it state
	/// holds for `args` (the flat arguments of its chain) under
	/// `assumption_context`: each frame's requirements, proved whole. A
	/// judgement passes its frame, which records the bound being proved.
	fn prove_requirements(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		impl_frame: GenericFrameIdx,
		args: &[TypeIndex],
		judgement: Option<usize>,
	) -> Result<bool, SolverError> {
		let mut frame = Some(impl_frame);
		while let Some(current) = frame {
			if !self.satisfies_clauses(
				strings,
				assumption_context,
				self.assumption_envs.requirements(current),
				Subjects::Parametric,
				(impl_frame, args),
				None,
				judgement,
			)? {
				return Ok(false);
			}
			frame = self.generic_frames.parent(current);
		}
		Ok(true)
	}

	/// Whether `clauses`, which a declaration states, hold for a use: each
	/// membership, then each equality, as Rust proves `T: Tr<A = X, A:
	/// Other>`. `subjects` says which clauses are read and how a subject
	/// meets the use; every other type is substituted over `substitution`
	/// (the frame the clauses are written in and the arguments for its whole
	/// chain). A clause reached through a membership that does not hold is
	/// not proved: that membership is the failure. With `failures`, the
	/// failures are collected for the caller to report, at most one per
	/// written bound: a bound's trait states its own clauses too (`T: Ord`
	/// states `T: PartialEq`), and they share its origin, so the first one to
	/// fail represents the bound. Without, the first failure answers. A
	/// judgement passes its frame, which records the bound being proved.
	/// Clauses whose equality pass has not run yet have no answer
	/// (`SolverError::Pending`), not a failure.
	pub(super) fn satisfies_clauses(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		clauses: PublishedClauses,
		subjects: Subjects,
		(frame, arguments): (GenericFrameIdx, &[TypeIndex]),
		mut failures: Option<&mut Vec<UnsatisfiedClause>>,
		judgement: Option<usize>,
	) -> Result<bool, SolverError> {
		let Some(range) = clauses.final_range() else {
			return Err(SolverError::Pending);
		};
		// A clause that reads a membership already failed derives from that
		// failure, which is reported once. `failed` is empty, and no type is
		// walked, unless a clause has failed.
		let mut failed = Vec::new();
		let mut satisfied = true;
		// Read one clause at a time: proving one normalizes through `self`
		// again, and the arena only grows, so the range stays valid. Every
		// membership is proved first. `clauses` are bounds as written
		// (`PublishedRuns::requirements`); proving them already guarantees
		// what their traits and typesets bring in.
		for at in 0..range.len() {
			let Clause::Trait(clause) = self.clauses.get(range)[at] else {
				continue;
			};
			if !subjects.reads(&self.types, clause.subject)
				|| !failed.is_empty()
					&& reads_failed(
						&self.decls,
						&self.types,
						clause.subject,
						&failed,
					) {
				continue;
			}
			self.solver.record_proving(judgement, clause.origin);
			let stated = subjects.stated(
				&mut self.types,
				(&self.generic_frames, frame, arguments),
				clause.subject,
			);
			let receiver = if matches!(
				self.types.resolve(clause.subject),
				Type::Alias { .. }
			) {
				self.normalize(
					strings,
					assumption_context,
					stated,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)?
			} else {
				stated
			};
			let required_trait_args = if clause.trait_args.is_empty() {
				TypeList::EMPTY
			} else {
				self.types.substitute_type_list(
					clause.trait_args,
					Substitution {
						frames: &self.generic_frames,
						frame,
						args: arguments,
					},
				)
			};
			if self
				.find_applied_trait_impl_query(
					strings,
					assumption_context,
					receiver,
					clause.trait_index,
					required_trait_args,
				)?
				.is_some()
			{
				continue;
			}
			failed.push((clause.subject, clause.trait_index));
			let Some(failures) = failures.as_deref_mut() else {
				return Ok(false);
			};
			failures.push(UnsatisfiedClause::Trait {
				written: clause.subject,
				subject: stated,
				reduced: receiver,
				trait_index: clause.trait_index,
				source: clause.source,
				origin: clause.origin,
			});
			satisfied = false;
		}
		// Then what is stated through the memberships, each skipped when one
		// it reads failed.
		for at in 0..range.len() {
			match self.clauses.get(range)[at] {
				Clause::Trait(_) => {}
				Clause::Equality(clause) => {
					// A conflict is the declaration's own error.
					if !subjects.reads(&self.types, clause.projection)
						|| self.clauses.equalities(range).any(|other| {
							other.projection == clause.projection
								&& known_distinct(
									&self.types,
									other.value,
									clause.value,
								)
						})
						|| !failed.is_empty()
							&& (reads_failed(
								&self.decls,
								&self.types,
								clause.projection,
								&failed,
							) || reads_failed(
								&self.decls,
								&self.types,
								clause.value,
								&failed,
							)) {
						continue;
					}
					self.solver.record_proving(judgement, clause.origin);
					let projection = subjects.stated(
						&mut self.types,
						(&self.generic_frames, frame, arguments),
						clause.projection,
					);
					let required = if subjects.reads(&self.types, clause.value)
					{
						subjects.stated(
							&mut self.types,
							(&self.generic_frames, frame, arguments),
							clause.value,
						)
					} else {
						self.types.substitute(
							clause.value,
							Substitution {
								frames: &self.generic_frames,
								frame,
								args: arguments,
							},
						)
					};
					let found = self.normalize(
						strings,
						assumption_context,
						projection,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues,
					)?;
					let expected = self.normalize(
						strings,
						assumption_context,
						required,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues,
					)?;
					if found == expected
						|| found == TypeIndex::ERROR
						|| expected == TypeIndex::ERROR
					{
						continue;
					}
					let Some(failures) = failures.as_deref_mut() else {
						return Ok(false);
					};
					failures.push(UnsatisfiedClause::Equality {
						written: clause.projection,
						projection,
						required,
						found,
						expected,
						source: clause.source,
						origin: clause.origin,
					});
					satisfied = false;
				}
				Clause::Representable(clause) => {
					// A trait constant's clause is about its `Self`, which a
					// failed membership of that trait leaves unproved.
					let trait_subject =
						clause.trait_subject(&self.types, &self.decls);
					let written = trait_subject.unwrap_or(clause.constant);
					let trait_failed =
						match *self.types.resolve(clause.constant) {
							Type::ConstRef { constant, .. } => {
								match self.decls.constants
									[usize::from(constant)]
								.owner
								{
									MemberOwner::Trait(trait_index) => {
										failed.contains(&(written, trait_index))
									}
									_ => false,
								}
							}
							Type::GenericParam { .. } => false,
							_ => unreachable!(
								"a representability clause names a constant"
							),
						};
					if !subjects.reads(&self.types, written)
						|| !failed.is_empty()
							&& (trait_failed
								|| reads_failed(
									&self.decls,
									&self.types,
									written,
									&failed,
								)
								|| reads_failed(
									&self.decls,
									&self.types,
									clause.ty,
									&failed,
								)) {
						continue;
					}
					self.solver.record_proving(judgement, clause.origin);
					let param_ty = self.types.const_param_type(clause.constant);
					let read = self.subst_compare_term(
						strings,
						assumption_context,
						frame,
						arguments,
						&subjects,
						clause.constant,
						trait_subject,
					)?;
					let ty = if subjects.reads(&self.types, clause.ty) {
						subjects.stated(
							&mut self.types,
							(&self.generic_frames, frame, arguments),
							clause.ty,
						)
					} else {
						self.types.substitute(
							clause.ty,
							Substitution {
								frames: &self.generic_frames,
								frame,
								args: arguments,
							},
						)
					};
					let ty = self.normalize(
						strings,
						assumption_context,
						ty,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues,
					)?;
					if read == TypeIndex::ERROR || ty == TypeIndex::ERROR {
						continue;
					}
					let value = if param_ty.is_some() {
						match self.eval_compare_term(
							strings,
							assumption_context,
							read,
							param_ty,
						)? {
							CompareTermEval::Known(v) => {
								if self.value_representable(
									assumption_context,
									ty,
									v,
								) {
									continue;
								}
								RejectedValue::Known(v)
							}
							CompareTermEval::Abstract => {
								if self.assumed_representable(
									strings,
									assumption_context,
									read,
									ty,
								)? {
									continue;
								}
								RejectedValue::Unknown
							}
							CompareTermEval::Failed => continue,
						}
					} else {
						let Type::ConstRef {
							constant,
							type_args,
						} = *self.types.resolve(read)
						else {
							unreachable!(
								"substituting a constant reference yields one"
							)
						};
						let args =
							ImplArgs::from_slice(self.types.list(type_args));
						match self.untyped_value(
							strings,
							assumption_context,
							constant,
							&args,
						)? {
							UntypedValue::Known(value) => {
								if self.value_representable(
									assumption_context,
									ty,
									value,
								) {
									continue;
								}
								RejectedValue::Known(value)
							}
							UntypedValue::KnownFloat(value) => {
								if self.float_representable(
									assumption_context,
									ty,
									value,
								) {
									continue;
								}
								RejectedValue::Unknown
							}
							UntypedValue::Abstract(members) => {
								match self.abstract_constant_rejection(
									strings,
									assumption_context,
									read,
									members,
									ty,
								)? {
									None => continue,
									Some(rejected) => rejected,
								}
							}
							// Reported where the constant fails.
							UntypedValue::Failed => continue,
						}
					};
					let Some(failures) = failures.as_deref_mut() else {
						return Ok(false);
					};
					failures.push(UnsatisfiedClause::Representable {
						written,
						read,
						ty,
						value,
						source: clause.source,
						origin: clause.origin,
					});
					satisfied = false;
				}
				Clause::Compare(clause) => {
					let trait_subject =
						clause.trait_subject(&self.types, &self.decls);
					let written = trait_subject.unwrap_or(clause.lhs);
					let lhs_trait_failed = match *self.types.resolve(clause.lhs)
					{
						Type::ConstRef { constant, .. } => {
							match self.decls.constants[usize::from(constant)]
								.owner
							{
								MemberOwner::Trait(trait_index) => {
									failed.contains(&(written, trait_index))
								}
								_ => false,
							}
						}
						_ => false,
					};
					if !subjects.reads(&self.types, written)
						|| !failed.is_empty()
							&& (lhs_trait_failed
								|| reads_failed(
									&self.decls,
									&self.types,
									written,
									&failed,
								)
								|| reads_failed(
									&self.decls,
									&self.types,
									clause.rhs,
									&failed,
								)) {
						continue;
					}
					self.solver.record_proving(judgement, clause.origin);
					let lhs_param_ty = self.types.const_param_type(clause.lhs);
					let lhs = self.subst_compare_term(
						strings,
						assumption_context,
						frame,
						arguments,
						&subjects,
						clause.lhs,
						trait_subject,
					)?;
					if lhs == TypeIndex::ERROR {
						continue;
					}
					let rhs_param_ty = self.types.const_param_type(clause.rhs);
					let rhs_trait_subject =
						super::clauses::trait_constant_subject(
							&self.types,
							&self.decls,
							clause.rhs,
						);
					let rhs = self.subst_compare_term(
						strings,
						assumption_context,
						frame,
						arguments,
						&subjects,
						clause.rhs,
						rhs_trait_subject,
					)?;
					if rhs == TypeIndex::ERROR {
						continue;
					}
					let lhs_val = match self.eval_compare_term(
						strings,
						assumption_context,
						lhs,
						lhs_param_ty,
					)? {
						CompareTermEval::Known(v) => Some(v),
						CompareTermEval::Abstract => None,
						CompareTermEval::Failed => continue,
					};
					let rhs_val = match self.eval_compare_term(
						strings,
						assumption_context,
						rhs,
						rhs_param_ty,
					)? {
						CompareTermEval::Known(v) => Some(v),
						CompareTermEval::Abstract => None,
						CompareTermEval::Failed => continue,
					};
					let proved = match (lhs_val, rhs_val) {
						(Some(l), Some(r)) => clause.op.eval(l, r),
						_ => self.prove_abstract_compare(
							strings,
							assumption_context,
							(lhs, lhs_val),
							clause.op,
							(rhs, rhs_val),
						)?,
					};
					if proved {
						continue;
					}
					let Some(failures) = failures.as_deref_mut() else {
						return Ok(false);
					};
					failures.push(UnsatisfiedClause::Compare {
						written,
						lhs,
						op: clause.op,
						rhs,
						lhs_val,
						rhs_val,
						source: clause.source,
						origin: clause.origin,
					});
					satisfied = false;
				}
			}
		}
		Ok(satisfied)
	}

	#[allow(clippy::too_many_arguments)]
	fn subst_compare_term(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		frame: GenericFrameIdx,
		arguments: &[TypeIndex],
		subjects: &Subjects,
		written: TypeIndex,
		trait_subject: Option<TypeIndex>,
	) -> Result<TypeIndex, SolverError> {
		let sub = Substitution {
			frames: &self.generic_frames,
			frame,
			args: arguments,
		};
		match *self.types.resolve(written) {
			Type::IntValue { .. } | Type::CharValue(_) => Ok(written),
			Type::ConstRef {
				constant,
				type_args,
			} => {
				let mut args: ImplArgs =
					ImplArgs::from_slice(self.types.list(type_args));
				for arg in &mut args {
					*arg = self.types.substitute(*arg, sub);
				}
				if let Some(subject) = trait_subject {
					*args.last_mut().expect("a trait constant reads `Self`") =
						subjects.stated(
							&mut self.types,
							(&self.generic_frames, frame, arguments),
							subject,
						);
				}
				for arg in &mut args {
					*arg = self.normalize(
						strings,
						assumption_context,
						*arg,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues,
					)?;
				}
				if args.contains(&TypeIndex::ERROR) {
					return Ok(TypeIndex::ERROR);
				}
				Ok(self.types.intern_const_ref(constant, &args))
			}
			_ => {
				let ty = self.types.substitute(written, sub);
				self.normalize(
					strings,
					assumption_context,
					ty,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)
			}
		}
	}

	fn eval_compare_term(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		term: TypeIndex,
		param_ty: Option<TypeIndex>,
	) -> Result<CompareTermEval, SolverError> {
		match *self.types.resolve(term) {
			Type::IntValue { bits, negative } => {
				let value = if negative {
					Type::exact_int_value(bits, true)
				} else {
					match param_ty {
						Some(ty) if ty != TypeIndex::CONST_INT => {
							const_param_scalar(bits, ty)
								.exact_integer()
								.unwrap_or(i128::from(bits))
						}
						_ => i128::from(bits),
					}
				};
				Ok(CompareTermEval::Known(value))
			}
			Type::CharValue(ch) => {
				Ok(CompareTermEval::Known(i128::from(u32::from(ch))))
			}
			Type::ConstRef {
				constant,
				type_args,
			} => {
				let args = ImplArgs::from_slice(self.types.list(type_args));
				let resolved = match self
					.resolve_constant(strings, env, constant, &args)
				{
					Ok(resolved) => resolved,
					Err(SolverError::Pending) => {
						return Err(SolverError::Pending);
					}
					Err(_) => return Ok(CompareTermEval::Failed),
				};
				match resolved {
					ResolvedConstant::Exact(v) => Ok(CompareTermEval::Known(v)),
					ResolvedConstant::Instance(instance) => {
						match self.instance_value(strings, instance, None) {
							Ok(EvaluatedConst::Int(v)) => {
								Ok(CompareTermEval::Known(*v))
							}
							Ok(EvaluatedConst::Scalars(scalars))
								if scalars.len() == 1 =>
							{
								match scalars[0].exact_integer() {
									Some(v) => Ok(CompareTermEval::Known(v)),
									None => Ok(CompareTermEval::Failed),
								}
							}
							_ => Ok(CompareTermEval::Failed),
						}
					}
					ResolvedConstant::Length(length) => {
						let length = self.normalize(
							strings,
							env,
							length,
							NormalizationDepth::Deep,
							RewriteMode::TypesAndValues,
						)?;
						match self.types.resolve(length).as_exact_int() {
							Some(v) => Ok(CompareTermEval::Known(v)),
							None if length == TypeIndex::ERROR => {
								Ok(CompareTermEval::Failed)
							}
							None => Ok(CompareTermEval::Abstract),
						}
					}
					ResolvedConstant::Abstract
					| ResolvedConstant::DataEnd(_)
					| ResolvedConstant::Item => Ok(CompareTermEval::Abstract),
				}
			}
			Type::GenericParam { .. } => Ok(CompareTermEval::Abstract),
			_ => Ok(CompareTermEval::Failed),
		}
	}

	fn build_const_graph(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		seed_terms: &[TypeIndex],
	) -> Result<ConstGraph, SolverError> {
		let mut graph = ConstGraph::new();
		for &term in seed_terms {
			graph.ensure_term(term);
		}
		// Collect assumed comparison and representability clauses in scope.
		for scope in self.assumption_envs.chain(env) {
			for clause in self.clauses.get(scope.clauses.range()) {
				match *clause {
					Clause::Compare(assumed) => {
						if let Some(rhs) =
							self.types.resolve(assumed.rhs).as_ordered_const()
						{
							graph.assume_cmp_literal(
								assumed.lhs,
								assumed.op,
								rhs,
							);
						} else {
							graph.assume_cmp_terms(
								assumed.lhs,
								assumed.op,
								assumed.rhs,
							);
						}
					}
					Clause::Representable(assumed) => {
						if let Some((min, max)) =
							ordered_const_range(assumed.ty)
						{
							graph.assume_range(assumed.constant, min, max);
						}
					}
					Clause::Trait(_) | Clause::Equality(_) => {}
				}
			}
		}
		// Add intrinsic/type range facts and concrete values for every term.
		for i in 0..graph.term_count() {
			let term = graph.term(i);
			if let Some(ty) = self.types.const_param_type(term)
				&& let Some((min, max)) = ordered_const_range(ty)
			{
				graph.assume_range(term, min, max);
				continue;
			}
			if let Type::ConstRef { constant, .. } = *self.types.resolve(term) {
				if let CompareTermEval::Known(v) =
					self.eval_compare_term(strings, env, term, None)?
				{
					graph.assume_exact(term, v);
					continue;
				}
				if Some(constant) == self.decls.intrinsics.vector_lane_count {
					graph.assume_range(term, 2, 16);
				} else if Some(constant) == self.decls.intrinsics.sized_align {
					graph.assume_lower(term, 1);
				} else if Some(constant) == self.decls.intrinsics.sized_size
					|| Some(constant) == self.decls.intrinsics.array_len
				{
					graph.assume_lower(term, 0);
				}
				let declared = self.constants[usize::from(constant)].ty();
				let declared =
					declared.in_frame(&self.generic_frames, declared.frame());
				if let Some((min, max)) = ordered_const_range(declared) {
					graph.assume_range(term, min, max);
				}
			}
		}
		Ok(graph)
	}

	/// Whether `min <= term <= max` follows from the constant clauses and
	/// compiler facts in `env`.
	pub(super) fn proves_in_range(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		term: TypeIndex,
		min: i128,
		max: i128,
	) -> Result<bool, SolverError> {
		let graph = self.build_const_graph(strings, env, &[term])?;
		Ok(graph.proves_range(term, min, max))
	}

	fn prove_abstract_compare(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		(lhs, lhs_val): (TypeIndex, Option<i128>),
		op: ConstCompareOp,
		(rhs, rhs_val): (TypeIndex, Option<i128>),
	) -> Result<bool, SolverError> {
		let pair = [lhs, rhs];
		let seed = if rhs_val.is_none() {
			&pair[..]
		} else {
			&pair[..1]
		};
		let graph = self.build_const_graph(strings, env, seed)?;
		Ok(match (lhs_val, rhs_val) {
			(None, Some(r)) => graph.proves_cmp_literal(lhs, op, r),
			(Some(l), None) => graph.proves_cmp_literal(rhs, op.flip(), l),
			(None, None) => graph.proves_cmp_terms(lhs, op, rhs),
			(Some(_), Some(_)) => false,
		})
	}
}

enum CompareTermEval {
	Known(i128),
	Abstract,
	Failed,
}

impl Semantics {
	pub(super) fn projection_equality(
		&mut self,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		assoc_type_index: AliasIdx,
	) -> Result<EqualityLookup, SolverError> {
		let mut first = None;
		// No allocation for the usual zero/one-equality lookup. Competing
		// contexts are rare, and only need scalar handles for substitution.
		let mut alternatives = Vec::new();
		// The equalities on `<receiver as Tr>::A`, from each subject whose
		// clauses can describe `receiver`.
		let tables = self.clause_tables();
		let types = &self.types;
		let sources = tables.declarations_of(
			types,
			assumption_context,
			receiver,
			self.solver.state.recursion_budget,
		);
		match sources.readiness {
			Readiness::Ready => {}
			Readiness::Pending => return Err(SolverError::Pending),
			Readiness::Overflowed => return Err(SolverError::Overflow),
		}
		for source in sources {
			let equalities = source
				.clauses
				.final_range()
				.expect("a ready walk reached only final clauses");
			for clause in tables.clauses.equalities(equalities) {
				let Some(Projection {
					declaration: clause_assoc,
					base,
				}) = types.projection(clause.projection)
				else {
					unreachable!("an equality is on a projection")
				};
				if clause_assoc != assoc_type_index
					|| !source.names(
						types,
						tables.generic_frames,
						base,
						receiver,
					) {
					continue;
				}
				let candidate = ContextualEquality {
					value: clause.value,
					context: source.context,
				};
				match first {
					None => first = Some(candidate),
					Some(previous) if previous == candidate => {}
					Some(_) => {
						if !alternatives.contains(&candidate) {
							alternatives.push(candidate);
						}
					}
				}
			}
		}
		// Two values are ambiguous unless they agree once instantiated,
		// conflicting ones included (the declaration reports those).
		let Some(first) = first else {
			return Ok(EqualityLookup::Absent);
		};
		let value = self.instantiate_equality(first);
		for alternative in alternatives {
			if self.instantiate_equality(alternative) != value {
				return Ok(EqualityLookup::Ambiguous);
			}
		}
		Ok(EqualityLookup::Known(value))
	}

	fn instantiate_equality(&mut self, fact: ContextualEquality) -> TypeIndex {
		match fact.context {
			Some(context) => self.types.substitute(
				fact.value,
				Substitution {
					frames: &self.generic_frames,
					frame: context.frame,
					args: &[context.receiver],
				},
			),
			None => fact.value,
		}
	}
}

impl Semantics {
	/// Test conveniences over the queries: an unfinished fact stays symbolic, a
	/// failure becomes `ERROR`, and a divergence is reported at `site`. No
	/// production path normalizes this way: lowering stores types as written.
	#[cfg(test)]
	pub(super) fn normalize_head(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		site: SourceSpan,
	) -> TypeIndex {
		let result = self.normalize(
			strings,
			assumption_context,
			ty,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		);
		self.settle(strings, assumption_context, result, ty, site)
	}

	#[cfg(test)]
	pub(super) fn normalize_type(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		ty: TypeIndex,
		site: SourceSpan,
	) -> TypeIndex {
		let result = self.normalize(
			strings,
			assumption_context,
			ty,
			NormalizationDepth::Deep,
			RewriteMode::TypesAndValues,
		);
		self.settle(strings, assumption_context, result, ty, site)
	}

	#[cfg(test)]
	fn settle(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		result: Result<TypeIndex, SolverError>,
		ty: TypeIndex,
		site: SourceSpan,
	) -> TypeIndex {
		match result {
			Ok(result) => result,
			Err(SolverError::Overflow) => {
				self.diagnostics.push(self.overflow_diagnostic(site));
				TypeIndex::ERROR
			}
			Err(SolverError::Cycle(cycle)) => {
				let diagnostic =
					self.cycle_diagnostic(strings, env, &cycle, site);
				self.diagnostics.push(diagnostic);
				TypeIndex::ERROR
			}
			Err(SolverError::Pending) => ty,
			// Its owner reported it.
			Err(SolverError::Poisoned) => TypeIndex::ERROR,
		}
	}
}

/// Inclusive range `(min, max)` seeded into `ConstGraph` for ordered constant
/// types: integer types' exact ranges, and the Unicode scalar envelope
/// `0..=0x10FFFF` for `Char` and `char`.
fn ordered_const_range(ty: TypeIndex) -> Option<(i128, i128)> {
	if let Some(int) = Integer::from_type(ty) {
		return Some((i128::from(int.min()), i128::from(int.max())));
	}
	if ty == TypeIndex::CHAR || ty == TypeIndex::CONST_CHAR {
		return Some((0, i128::from(u32::from(char::MAX))));
	}
	None
}
