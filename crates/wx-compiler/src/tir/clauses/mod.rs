//! Clauses: as written, as statements about types, and as what each scope
//! assumes.
//!
//! A source clause is one clause as written, names resolved, spans kept:
//! `T: Container::{ Item == U }` on a parameter, its trait with its
//! bindings (`Item = U`, `Item: Marker`, `const LEN: u8`, each a source
//! binding), or a constant's `where (const Wrap<T>::K: u8)`. It is what
//! diagnostics point at, stored once in the `SourceClauseArena`.
//!
//! A clause is one statement about types, a source clause flattened: `T: Tr`
//! (a `TraitClause`), `<T as Tr>::A == X` (an `EqualityClause`), or a
//! constant's value representable as a type (a `RepresentableClause`). It
//! carries no span; it points back at its source clause. A declaration's
//! source clauses become its clauses (`PublishedClauses`): flat runs in the
//! `ClauseArena`, nested bindings as clauses on projections and each trait's
//! own clauses (its supertraits) substituted for `Self`. They are built in two
//! passes: memberships before any equality's value is resolved, so a
//! sibling's value can name members they supply, then equalities. (rustc's
//! term: a predicate that can stand in a `where` clause, as opposed to one
//! that is only ever proved, such as well-formedness.)
//!
//! The same clauses play two roles. Inside their declaration they are
//! assumed: an assumption env holds them. At a use of it they are proved: a
//! frame's requirements.
//!
//! Proving a use's clauses reads the tables directly
//! (`Solver::satisfies_clauses`). `ClauseTables` answers the two questions
//! asked of them otherwise:
//!
//! - what a scope assumes (`assumed_traits`, `assumptions_readiness`): every
//!   clause of its assumption env and the envs around it;
//! - what states something about a type (`declarations_of`,
//!   `declared_traits`): the associated declarations along its projection
//!   path, whatever the scope, then the scope's assumption envs for the
//!   parameter at its root. An associated declaration's clauses are read
//!   there rather than expanded into a parameter's: a recursive trait
//!   describes infinitely many paths.
//!
//! An assumption env is the clauses a scope may assume: its own, then,
//! through `parent`, those of the scopes around it. Each frame (an item's
//! generic parameter list, `GenericFrameIdx`) is read in one: its own when the
//! item writes clauses, else its parent's. Construction makes the frame's
//! written env, its clauses as written, which path selection reads. Once
//! every signature exists, `normalization` rewrites it by the equalities in
//! scope into its normalized env, which everything after construction reads.
//! A frame's requirements are the same clauses in the other role: proved at
//! each use, as written, never rewritten.
//!
//! A query's assumptions are named by an `AssumptionEnvIdx` called
//! `assumption_context`: the assumption env of the declaration whose bounds
//! (and enclosing declarations' bounds) apply. It is not the environment a
//! parameter was declared in: a query about an outer parameter can use extra
//! facts from an inner declaration's context, and outside a parameter's
//! declaration its bounds are not assumed. Where both meet
//! (`match_impl_target_and_bounds`) the `assumption_context` is the caller's
//! and `impl_frame` the candidate impl's generic frame: requirements are proved
//! in the caller's context.

use codespan_reporting::diagnostic::Diagnostic;
use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use crate::ast::{ConstCompareOp, Spanned, StringInterner};
use crate::diagnostics::{DiagnosticCode, SourceSpan};
use crate::index::index_newtype;
use crate::vfs::FileId;

use super::decls::{
	DeclKind, Declarations, MemberOwner, SignatureQuery, TraitIdx,
};
use super::members::{ConstantTarget, TypeProjectionTarget};
use super::signatures::{
	AliasSignature, QueryInfo, Semantics, SemanticsBuilder, SignatureStatus,
	TraitSignature,
};
use super::types::{
	GenericFrameArena, GenericFrameIdx, ImplArgs, Projection, Substitution,
	Type, TypeIndex, TypeInterner, TypeList,
};

mod compare;
mod normalization;

pub(super) use compare::ConstGraph;
pub(super) use normalization::{RewriteScope, RewrittenClauses};

index_newtype!(SourceClauseId);
index_newtype!(AssumptionEnvIdx);

/// One binding within a source clause. The index is stable because an
/// occurrence's completed binding slice is immutable after publication.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct BindingRef {
	pub(super) bound: SourceClauseId,
	pub(super) index: u32,
}

/// A trait as a use names it: its declaration, with the package arguments
/// of the instance it is read from (empty when its package has none). Two
/// instances of one package declare one `TraitIdx`; they are two `TraitRef`s.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct TraitRef {
	pub(super) trait_index: TraitIdx,
	pub(super) args: TypeList,
}

impl TraitRef {
	/// The arguments a member of this trait is read with on `receiver`: the
	/// trait frame's chain, `[package args…, Self]`.
	pub(super) fn member_args(
		self,
		types: &TypeInterner,
		receiver: TypeIndex,
	) -> ImplArgs {
		let mut args = ImplArgs::from_slice(types.list(self.args));
		args.push(receiver);
		args
	}
}

/// One source clause: a trait as written about a subject, names resolved,
/// with its bindings and its source location.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct SourceClause {
	pub(super) trait_index: TraitIdx,
	/// Applied package arguments of `trait_index` (empty when unparameterized).
	pub(super) trait_args: TypeList,
	pub(super) span: SourceSpan,
	pub(super) bindings: Box<[SourceBinding]>,
}

impl SourceClause {
	pub(super) fn trait_ref(&self) -> TraitRef {
		TraitRef {
			trait_index: self.trait_index,
			args: self.trait_args,
		}
	}
}

/// One source binding, an entry of a source clause's binding block: `Assoc =
/// Type`, `Assoc: Traits` or `const NAME: Type`.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct SourceBinding {
	pub(super) name: Spanned<SymbolU32>,
	pub(super) kind: BindingRequirement,
}

/// What an entry states, about the member it names under the trait that
/// declares it: the source clause's own trait, or one of its supertraits.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) enum BindingRequirement {
	/// `Assoc = Type`.
	Equals(TypeProjectionTarget, Spanned<TypeIndex>),
	/// `Assoc: Bounds`.
	Bound(TypeProjectionTarget, Box<[SourceClauseId]>),
	/// `const NAME: Type`: the constant's value is representable as the type.
	Representable(ConstantTarget, Spanned<TypeIndex>),
	/// `const NAME op RHS`: a comparison between integer constants.
	Compare(ConstantTarget, ConstCompareOp, Spanned<TypeIndex>),
}

/// The clause `subject: trait_index`, stated by a bound.
/// `source` is the written bound that states it, which for a supertrait's
/// clause is the bound in the supertrait's declaration; `origin` is the bound
/// written on this declaration's subject whose expansion brought it in.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct TraitClause {
	pub(super) subject: TypeIndex,
	pub(super) trait_index: TraitIdx,
	/// Applied package arguments of `trait_index` (empty when unparameterized).
	pub(super) trait_args: TypeList,
	pub(super) source: SourceClauseId,
	pub(super) origin: SourceClauseId,
}

impl TraitClause {
	pub(super) fn trait_ref(&self) -> TraitRef {
		TraitRef {
			trait_index: self.trait_index,
			args: self.trait_args,
		}
	}
}

/// The clause that the value of `constant`, a constant's reference
/// (`Type::ConstRef`), is representable as `ty`: `const LEN: u8` on
/// `T: Array` is `<T as Array>::LEN` representable as `u8`, and
/// `where (const Wrap<T>::K: u8)` is `K` of `impl<T> Wrap<T>` read with
/// `T`. `source` is where it is written; `origin` as for `TraitClause`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct RepresentableClause {
	pub(super) constant: TypeIndex,
	pub(super) ty: TypeIndex,
	pub(super) source: RepresentableSource,
	pub(super) origin: SourceClauseId,
}

impl RepresentableClause {
	/// The `Self` a trait constant's clause is about, the subject a path
	/// over a parameter reaches it by; `None` for another constant's, which
	/// is about its reference alone.
	pub(super) fn trait_subject(
		self,
		types: &TypeInterner,
		decls: &Declarations,
	) -> Option<TypeIndex> {
		trait_constant_subject(types, decls, self.constant)
	}
}

/// The `Self` of `constant`, a reference to a trait's constant: the last of
/// its arguments, after the trait's package's. `None` for another constant's.
pub(super) fn trait_constant_subject(
	types: &TypeInterner,
	decls: &Declarations,
	constant: TypeIndex,
) -> Option<TypeIndex> {
	let Type::ConstRef {
		constant,
		type_args,
	} = *types.resolve(constant)
	else {
		return None;
	};
	match decls.constants[usize::from(constant)].owner {
		MemberOwner::Trait(_) => types.list(type_args).last().copied(),
		_ => None,
	}
}

/// Whether `constant`, normalized, is a reference with no value yet: a
/// trait's constant over an abstract `Self`, or another constant read with
/// arguments that are still parameters.
pub(super) fn is_abstract_constant(
	types: &TypeInterner,
	decls: &Declarations,
	constant: TypeIndex,
) -> bool {
	if !matches!(types.resolve(constant), Type::ConstRef { .. }) {
		return false;
	}
	match trait_constant_subject(types, decls, constant) {
		Some(subject) => types.is_abstract(subject),
		None => types.has_param(constant),
	}
}

/// Whether `ty`, normalized, is a constant with no concrete value yet: a
/// constant parameter (`const N: u32`) or an abstract constant reference.
pub(super) fn is_abstract_const_term(
	types: &TypeInterner,
	decls: &Declarations,
	ty: TypeIndex,
) -> bool {
	matches!(types.resolve(ty), Type::GenericParam { .. })
		|| is_abstract_constant(types, decls, ty)
}

/// A constant comparison clause (`const LHS op RHS`).
/// `rhs` is a `Type::IntValue` (for an integer literal), a `Type::GenericParam`,
/// or a `Type::ConstRef`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct CompareClause {
	pub(super) lhs: TypeIndex,
	pub(super) op: ConstCompareOp,
	pub(super) rhs: TypeIndex,
	pub(super) source: RepresentableSource,
	pub(super) origin: SourceClauseId,
}

impl CompareClause {
	/// The `Self` when `lhs` is a trait constant, `None` otherwise.
	pub(super) fn trait_subject(
		self,
		types: &TypeInterner,
		decls: &Declarations,
	) -> Option<TypeIndex> {
		trait_constant_subject(types, decls, self.lhs)
	}

	/// Whether either side is still abstract (a parameter or an abstract
	/// constant reference).
	pub(super) fn is_abstract(
		self,
		types: &TypeInterner,
		decls: &Declarations,
	) -> bool {
		is_abstract_const_term(types, decls, self.lhs)
			|| is_abstract_const_term(types, decls, self.rhs)
	}
}

/// Where a representability or comparison clause is written.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum RepresentableSource {
	/// An entry of a trait bound (`T: Array::{ const LEN: u8 }`).
	Binding(BindingRef),
	/// A `where (const CONSTANT: Type)` predicate.
	Predicate(SourceClauseId),
}

/// A `where (const CONSTANT: Type)` predicate, as written: its type and
/// span. What it states is its `RepresentableClause`.
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct ConstantClause {
	pub(super) ty: Spanned<TypeIndex>,
	pub(super) span: SourceSpan,
}

/// The clause `projection == value`, stated by a bound.
/// `source` is the written equality; `origin` as for `TraitClause`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) struct EqualityClause {
	pub(super) projection: TypeIndex,
	pub(super) value: TypeIndex,
	pub(super) source: BindingRef,
	pub(super) origin: SourceClauseId,
}

/// One fact a bound states. Every kind lives in the one `ClauseArena`, and a
/// subject's clauses are one run of them; a reader of one kind filters
/// (`ClauseArena::traits`, `ClauseArena::equalities`).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum Clause {
	Trait(TraitClause),
	Equality(EqualityClause),
	Representable(RepresentableClause),
	Compare(CompareClause),
}

impl Clause {
	/// Whether `self` and `other` state the same fact, whatever writes them.
	pub(super) fn states_same(&self, other: &Clause) -> bool {
		match (self, other) {
			(Clause::Trait(a), Clause::Trait(b)) => {
				a.subject == b.subject
					&& a.trait_index == b.trait_index
					&& a.trait_args == b.trait_args
			}
			(Clause::Equality(a), Clause::Equality(b)) => {
				a.projection == b.projection && a.value == b.value
			}
			(Clause::Representable(a), Clause::Representable(b)) => {
				a.constant == b.constant && a.ty == b.ty
			}
			(Clause::Compare(a), Clause::Compare(b)) => {
				a.lhs == b.lhs && a.op == b.op && a.rhs == b.rhs
			}
			_ => false,
		}
	}
}

/// A run of clauses in the `ClauseArena`, owned by one subject.
#[derive(Clone, Copy)]
pub(super) struct ClauseRange {
	start: u32,
	len: u32,
}

impl ClauseRange {
	pub(super) const EMPTY: Self = Self { start: 0, len: 0 };

	fn new(start: u32, len: usize) -> Self {
		Self {
			start,
			len: u32::try_from(len).unwrap(),
		}
	}

	pub(super) fn len(self) -> usize {
		self.len as usize
	}

	/// The `len` clauses from `from`.
	fn slice(self, from: u32, len: u32) -> Self {
		debug_assert!(from + len <= self.len);
		Self {
			start: self.start + from,
			len,
		}
	}

	/// The first `mid` clauses, then the rest.
	pub(super) fn split_at(self, mid: usize) -> (Self, Self) {
		let mid = u32::try_from(mid).unwrap();
		debug_assert!(mid <= self.len);
		(
			Self { len: mid, ..self },
			Self {
				start: self.start + mid,
				len: self.len - mid,
			},
		)
	}
}

/// The clauses one subject's source clauses state: a parameter's
/// (`T: Tr::{ A == X, A: B }`), or an associated type declaration's (`type A: B`,
/// about `<Self as Tr>::A`).
/// Each source clause becomes a flat run of clauses, its nested bindings as
/// clauses on projections and each trait's own clauses (its supertraits, and
/// theirs) substituted for `Self`. They are published in two stages: the
/// memberships before any value is resolved, so a sibling's value can name
/// members they supply, then the whole run once the values are.
#[derive(Clone, Copy)]
pub(super) enum PublishedClauses {
	/// The memberships only: a read may conclude neither a proof nor a
	/// failure from what the values will decide. Not an answer
	/// (`SolverError::Pending`); ask again once construction has advanced.
	Provisional(ClauseRange),
	/// Every clause.
	Final(ClauseRange),
}

impl PublishedClauses {
	/// A subject whose bounds are not published yet.
	pub(super) const PENDING: Self = Self::Provisional(ClauseRange::EMPTY);
	/// A subject that assumes nothing.
	pub(super) const NONE: Self = Self::Final(ClauseRange::EMPTY);

	/// What is published: the memberships, or the whole run.
	pub(super) fn range(self) -> ClauseRange {
		match self {
			Self::Provisional(range) | Self::Final(range) => range,
		}
	}

	/// The same stage over `f(range)`.
	fn map(self, f: impl FnOnce(ClauseRange) -> ClauseRange) -> Self {
		match self {
			Self::Provisional(range) => Self::Provisional(f(range)),
			Self::Final(range) => Self::Final(f(range)),
		}
	}

	/// The whole run once it is published; `None` while it is provisional.
	pub(super) fn final_range(self) -> Option<ClauseRange> {
		match self {
			Self::Provisional(_) => None,
			Self::Final(range) => Some(range),
		}
	}

	/// The whole run, for tests that read finished clauses.
	#[cfg(test)]
	pub(super) fn resolved(self) -> ClauseRange {
		self.final_range().expect("the test's clauses are final")
	}

	/// Whether the clauses are final and state nothing.
	pub(super) fn is_empty(self) -> bool {
		self.final_range().is_some_and(|range| range.len() == 0)
	}
}

/// What one list of bounds publishes, one run `[brought | required |
/// written | inherited]`: `written` are bounds on subjects an env assumes
/// as written, `required` bounds on any other subject
/// (`TypeInterner::is_abstract`), `brought` and `inherited` what their
/// traits bring in. A use proves the bounds as written, `[required |
/// written]`: proving a bound proves what its trait brings in. An env
/// holding the bounds assumes `[written | inherited]`. Normalizing reads
/// the whole run: a required bound reads as a fact once rewritten, with
/// what its trait brings in.
#[derive(Clone, Copy)]
pub(super) struct PublishedRuns {
	all: PublishedClauses,
	brought: u32,
	required: u32,
	written: u32,
}

/// A published run's parts, for normalizing: the bounds as written, and
/// what their traits bring in.
pub(super) struct RunParts {
	pub(super) all: ClauseRange,
	pub(super) written: ClauseRange,
	pub(super) brought: [ClauseRange; 2],
}

impl PublishedRuns {
	/// A list of bounds that states nothing.
	pub(super) const NONE: Self = Self {
		all: PublishedClauses::NONE,
		brought: 0,
		required: 0,
		written: 0,
	};
	/// Bounds not published yet.
	pub(super) const PENDING: Self = Self {
		all: PublishedClauses::PENDING,
		brought: 0,
		required: 0,
		written: 0,
	};

	/// The same run with only its memberships readable, for tests that
	/// move a declaration back to an earlier stage of construction.
	#[cfg(test)]
	pub(super) fn provisional(self) -> Self {
		Self {
			all: PublishedClauses::Provisional(self.all.range()),
			..self
		}
	}

	/// What a use proves: the bounds as written.
	pub(super) fn requirements(self) -> PublishedClauses {
		self.all.map(|range| {
			range.slice(self.brought, self.required + self.written)
		})
	}

	/// What an env holding the bounds assumes.
	pub(super) fn assumed(self) -> PublishedClauses {
		let start = self.brought + self.required;
		self.all.map(|range| range.slice(start, range.len - start))
	}

	/// The whole run's parts once final.
	pub(super) fn final_parts(self) -> Option<RunParts> {
		let all = self.all.final_range()?;
		let (brought, rest) = all.split_at(self.brought as usize);
		let (written, inherited) =
			rest.split_at((self.required + self.written) as usize);
		Some(RunParts {
			all,
			written,
			brought: [brought, inherited],
		})
	}
}

/// Clauses collected in two buckets before publishing into `ClauseArena`:
/// `written` (directly stated on a bound or its `{ ... }` bindings) and
/// `inherited` (expanded from a trait's/typeset's own declaration).
pub(super) struct PartitionedClauses<T> {
	pub(super) written: Vec<T>,
	pub(super) inherited: Vec<T>,
}

impl<T> Default for PartitionedClauses<T> {
	fn default() -> Self {
		Self {
			written: Vec::new(),
			inherited: Vec::new(),
		}
	}
}

/// Every subject's clauses, append-only, addressed by `ClauseRange`.
#[derive(Default)]
pub(super) struct ClauseArena {
	clauses: Vec<Clause>,
}

impl ClauseArena {
	pub(super) fn get(&self, range: ClauseRange) -> &[Clause] {
		&self.clauses[range.start as usize..][..range.len as usize]
	}

	/// The memberships in `range`.
	pub(super) fn traits(
		&self,
		range: ClauseRange,
	) -> impl Iterator<Item = &TraitClause> + '_ {
		self.get(range).iter().filter_map(|clause| match clause {
			Clause::Trait(clause) => Some(clause),
			_ => None,
		})
	}

	/// The equalities in `range`.
	pub(super) fn equalities(
		&self,
		range: ClauseRange,
	) -> impl Iterator<Item = &EqualityClause> + '_ {
		self.get(range).iter().filter_map(|clause| match clause {
			Clause::Equality(clause) => Some(clause),
			_ => None,
		})
	}

	/// The representability clauses in `range`.
	pub(super) fn representable(
		&self,
		range: ClauseRange,
	) -> impl Iterator<Item = &RepresentableClause> + '_ {
		self.get(range).iter().filter_map(|clause| match clause {
			Clause::Representable(clause) => Some(clause),
			_ => None,
		})
	}

	pub(super) fn push(&mut self, clauses: &[Clause]) -> ClauseRange {
		let start = self.start();
		self.clauses.extend_from_slice(clauses);
		ClauseRange::new(start, clauses.len())
	}

	fn start(&self) -> u32 {
		u32::try_from(self.clauses.len())
			.expect("clause arena exceeded u32 index capacity")
	}

	/// The provisional run of memberships (`PublishedRuns`): `required`
	/// are bounds on subjects no env assumes as written, `traits` the rest.
	pub(super) fn push_traits(
		&mut self,
		required: &PartitionedClauses<TraitClause>,
		traits: &PartitionedClauses<TraitClause>,
	) -> PublishedRuns {
		let start = self.start();
		let parts = [
			&required.inherited,
			&required.written,
			&traits.written,
			&traits.inherited,
		];
		for part in parts {
			self.clauses.extend(part.iter().copied().map(Clause::Trait));
		}
		PublishedRuns {
			all: PublishedClauses::Provisional(ClauseRange::new(
				start,
				(self.start() - start) as usize,
			)),
			brought: count(required.inherited.len()),
			required: count(required.written.len()),
			written: count(traits.written.len()),
		}
	}

	/// The final run, laid out as `push_traits` lays it out, each part its
	/// memberships, then the clauses the values decide.
	pub(super) fn push_final(
		&mut self,
		(required_traits, required_values): (
			&PartitionedClauses<TraitClause>,
			&PartitionedClauses<Clause>,
		),
		(traits, values): (
			&PartitionedClauses<TraitClause>,
			&PartitionedClauses<Clause>,
		),
	) -> PublishedRuns {
		let start = self.start();
		let parts = [
			(&required_traits.inherited, &required_values.inherited),
			(&required_traits.written, &required_values.written),
			(&traits.written, &values.written),
			(&traits.inherited, &values.inherited),
		];
		for (traits, values) in parts {
			self.clauses
				.extend(traits.iter().copied().map(Clause::Trait));
			self.clauses.extend_from_slice(values);
		}
		PublishedRuns {
			all: PublishedClauses::Final(ClauseRange::new(
				start,
				(self.start() - start) as usize,
			)),
			brought: count(
				required_traits.inherited.len()
					+ required_values.inherited.len(),
			),
			required: count(
				required_traits.written.len() + required_values.written.len(),
			),
			written: count(traits.written.len() + values.written.len()),
		}
	}
}

fn count(len: usize) -> u32 {
	u32::try_from(len).expect("clause arena exceeded u32 index capacity")
}

/// The clauses in force in a scope (rustc's `ParamEnv`): its own, about any
/// subject in scope, then its parent's.
#[derive(Clone, Copy)]
pub(super) struct AssumptionEnv {
	pub(super) parent: Option<AssumptionEnvIdx>,
	pub(super) clauses: PublishedClauses,
	/// A trait's own `Self: Trait`, which no clause states, the trait read
	/// with its package's own parameters.
	pub(super) reflexive: Option<(TypeIndex, TraitRef)>,
}

/// What a frame's item states (rustc's `predicates_of` and `param_env`,
/// keyed by the item's frame): `requirements` are its own clauses as
/// written, which a use proves; `written` is the env construction made for
/// it, its clauses as written, which path selection reads; `normalization`
/// leads to its normalized env, which everything after construction reads,
/// its clauses rewritten by the equalities in scope
/// (`Semantics::normalize_env`). A trait impl function's bound on `Self` is in
/// `requirements` only, never in `written`.
#[derive(Clone, Copy)]
struct FrameClauses {
	written: AssumptionEnvIdx,
	normalization: EnvNormalization,
	bounds: PublishedRuns,
}

/// How far a frame's normalized env is (`Semantics::normalize_env`).
#[derive(Clone, Copy)]
pub(super) enum EnvNormalization {
	/// Not asked yet: only the written env exists.
	Unasked,
	/// Its clauses are being rewritten in `rewriting_env`, its clauses as
	/// written over its parent's normalized env; a read of the frame
	/// meanwhile (a clause normalizing back through it) sees that env, and
	/// the judgement it reaches again owns that loop.
	Rewriting { rewriting_env: AssumptionEnvIdx },
	/// The written env itself, the parent's normalized env, or a new flat
	/// one.
	Normalized(AssumptionEnvIdx),
}

/// Every scope's clauses. An item that writes no bound has no env of its
/// own and shares its parent's; `AssumptionEnvIdx::ROOT` assumes nothing.
/// An env's clauses are published once final and never change after.
pub(super) struct AssumptionEnvArena {
	envs: Vec<AssumptionEnv>,
	frames: Vec<FrameClauses>,
}

impl AssumptionEnvIdx {
	pub(super) const ROOT: AssumptionEnvIdx = AssumptionEnvIdx::new(0);
}

impl AssumptionEnvArena {
	pub(super) fn new() -> Self {
		Self {
			envs: vec![AssumptionEnv {
				parent: None,
				clauses: PublishedClauses::NONE,
				reflexive: None,
			}],
			frames: vec![FrameClauses {
				written: AssumptionEnvIdx::ROOT,
				normalization: EnvNormalization::Normalized(
					AssumptionEnvIdx::ROOT,
				),
				bounds: PublishedRuns::NONE,
			}],
		}
	}

	fn push(
		&mut self,
		parent: AssumptionEnvIdx,
		reflexive: Option<(TypeIndex, TraitRef)>,
		clauses: PublishedClauses,
	) -> AssumptionEnvIdx {
		let env = AssumptionEnvIdx::new(
			u32::try_from(self.envs.len())
				.expect("param env arena exceeded u32 index capacity"),
		);
		self.envs.push(AssumptionEnv {
			parent: Some(parent),
			clauses,
			reflexive,
		});
		env
	}

	/// A new env inside `parent` for construction, its clauses published
	/// later (`AssumptionEnvArena::publish`).
	pub(super) fn push_pending(
		&mut self,
		parent: AssumptionEnvIdx,
		reflexive: Option<(TypeIndex, TraitRef)>,
	) -> AssumptionEnvIdx {
		self.push(parent, reflexive, PublishedClauses::PENDING)
	}

	/// A new env inside `parent` holding `clauses`, final from the start.
	pub(super) fn push_final(
		&mut self,
		parent: AssumptionEnvIdx,
		reflexive: Option<(TypeIndex, TraitRef)>,
		clauses: ClauseRange,
	) -> AssumptionEnvIdx {
		self.push(parent, reflexive, PublishedClauses::Final(clauses))
	}

	/// Records that `frame`, just pushed, is read in `env`: its own, whose
	/// clauses it publishes next (`publish`), or one it shares, which leaves
	/// it requiring nothing.
	pub(super) fn bind_frame(
		&mut self,
		frame: GenericFrameIdx,
		env: AssumptionEnvIdx,
		own: bool,
	) {
		debug_assert_eq!(usize::from(frame), self.frames.len());
		self.frames.push(FrameClauses {
			written: env,
			normalization: EnvNormalization::Unasked,
			bounds: if own {
				PublishedRuns::PENDING
			} else {
				PublishedRuns::NONE
			},
		});
	}

	/// The env construction made for `frame`'s item, its clauses as
	/// written: its own, or the one it shares. Construction and path
	/// selection read it.
	pub(super) fn written(&self, frame: GenericFrameIdx) -> AssumptionEnvIdx {
		self.frames[usize::from(frame)].written
	}

	/// `frame`'s normalized env, for a reader that runs once every frame is
	/// normalized (bodies, lowering); any other asks
	/// `Semantics::normalize_env`.
	pub(super) fn normalized(
		&self,
		frame: GenericFrameIdx,
	) -> AssumptionEnvIdx {
		match self.frames[usize::from(frame)].normalization {
			EnvNormalization::Normalized(env) => env,
			EnvNormalization::Unasked | EnvNormalization::Rewriting { .. } => {
				unreachable!(
					"every frame is normalized once declarations are checked"
				)
			}
		}
	}

	pub(super) fn normalization(
		&self,
		frame: GenericFrameIdx,
	) -> EnvNormalization {
		self.frames[usize::from(frame)].normalization
	}

	pub(super) fn set_normalization(
		&mut self,
		frame: GenericFrameIdx,
		normalization: EnvNormalization,
	) {
		self.frames[usize::from(frame)].normalization = normalization;
	}

	/// The number of frames, for normalizing each one's env.
	pub(super) fn frame_count(&self) -> usize {
		self.frames.len()
	}

	/// The bounds `frame`'s item writes, as written, none of what their
	/// traits bring in: what a use of it proves. `PublishedClauses::NONE`
	/// for an item that writes no bound.
	pub(super) fn requirements(
		&self,
		frame: GenericFrameIdx,
	) -> PublishedClauses {
		self.frames[usize::from(frame)].bounds.requirements()
	}

	/// What `frame`'s item writes, as published (`PublishedRuns`).
	pub(super) fn bounds(&self, frame: GenericFrameIdx) -> PublishedRuns {
		self.frames[usize::from(frame)].bounds
	}

	/// What an env holding `frame`'s bounds assumes, a trait's supertraits
	/// included: what a bound naming the trait brings in.
	pub(super) fn assumed(&self, frame: GenericFrameIdx) -> PublishedClauses {
		self.frames[usize::from(frame)].bounds.assumed()
	}

	/// Publishes `bounds` as what `frame`'s item writes, and what its own
	/// env assumes when it has one: its memberships, then the whole run.
	pub(super) fn publish(
		&mut self,
		frame: GenericFrameIdx,
		bounds: PublishedRuns,
	) {
		let entry = &mut self.frames[usize::from(frame)];
		debug_assert!(
			matches!(entry.bounds.all, PublishedClauses::Provisional(_)),
			"only an item with bounds of its own publishes them"
		);
		entry.bounds = bounds;
		let env = entry.written;
		let published = &mut self.envs[usize::from(env)].clauses;
		debug_assert!(
			matches!(published, PublishedClauses::Provisional(_)),
			"an env's final clauses never change"
		);
		*published = bounds.assumed();
	}

	pub(super) fn get(&self, env: AssumptionEnvIdx) -> &AssumptionEnv {
		&self.envs[usize::from(env)]
	}

	/// `env`'s clauses, for tests that move an env back to an earlier
	/// stage of construction.
	#[cfg(test)]
	pub(super) fn clauses_mut(
		&mut self,
		env: AssumptionEnvIdx,
	) -> &mut PublishedClauses {
		&mut self.envs[usize::from(env)].clauses
	}

	/// `env`, then each env around it.
	pub(super) fn chain(
		&self,
		env: AssumptionEnvIdx,
	) -> impl Iterator<Item = &AssumptionEnv> + '_ {
		std::iter::successors(Some(self.get(env)), |env| {
			env.parent.map(|parent| self.get(parent))
		})
	}
}

/// Every source clause, by `SourceClauseId`.
#[derive(Default)]
pub(super) struct SourceClauseArena {
	entries: Vec<SourceClauseEntry>,
}

/// Construction state belongs to the arena, not to a written requirement.
/// A reservation carries only the identity and location needed by membership
/// lookup; the AST retains the unresolved binding expressions.
enum SourceClauseEntry {
	Reserved {
		trait_index: TraitIdx,
		trait_args: TypeList,
		span: SourceSpan,
	},
	Resolved(SourceClause),
	Constant(ConstantClause),
	Compare(SourceSpan),
}

impl SourceClauseArena {
	fn next_id(&self) -> SourceClauseId {
		SourceClauseId::new(
			u32::try_from(self.entries.len())
				.expect("bound arena exceeded u32 index capacity"),
		)
	}

	pub(super) fn reserve(
		&mut self,
		trait_index: TraitIdx,
		trait_args: TypeList,
		span: SourceSpan,
	) -> SourceClauseId {
		let id = self.next_id();
		self.entries.push(SourceClauseEntry::Reserved {
			trait_index,
			trait_args,
			span,
		});
		id
	}

	/// A `where (const CONSTANT: Type)` predicate, resolved as it is
	/// written.
	pub(super) fn push_constant(
		&mut self,
		clause: ConstantClause,
	) -> SourceClauseId {
		let id = self.next_id();
		self.entries.push(SourceClauseEntry::Constant(clause));
		id
	}

	/// A `where (const LHS op RHS)` predicate, resolved as it is written.
	pub(super) fn push_compare(&mut self, span: SourceSpan) -> SourceClauseId {
		let id = self.next_id();
		self.entries.push(SourceClauseEntry::Compare(span));
		id
	}

	pub(super) fn constant_predicate_span(
		&self,
		id: SourceClauseId,
	) -> SourceSpan {
		match &self.entries[usize::from(id)] {
			SourceClauseEntry::Constant(clause) => {
				SourceSpan::new(clause.span.file_id, clause.ty.span)
			}
			SourceClauseEntry::Compare(span) => *span,
			_ => unreachable!("a constant predicate is Constant or Compare"),
		}
	}

	/// The ids of the trait bounds, a constant's predicates left out.
	#[cfg(test)]
	pub(super) fn bound_ids(
		&self,
	) -> impl Iterator<Item = SourceClauseId> + '_ {
		(self.entries.iter().enumerate())
			.filter(|(_, entry)| {
				!matches!(
					entry,
					SourceClauseEntry::Constant(_)
						| SourceClauseEntry::Compare(_)
				)
			})
			.map(|(index, _)| SourceClauseId::new(index as u32))
	}

	pub(super) fn span(&self, id: SourceClauseId) -> SourceSpan {
		match &self.entries[usize::from(id)] {
			SourceClauseEntry::Reserved { span, .. } => *span,
			SourceClauseEntry::Resolved(bound) => bound.span,
			SourceClauseEntry::Constant(clause) => clause.span,
			SourceClauseEntry::Compare(span) => *span,
		}
	}

	pub(super) fn trait_index(&self, id: SourceClauseId) -> TraitIdx {
		match &self.entries[usize::from(id)] {
			SourceClauseEntry::Reserved { trait_index, .. } => *trait_index,
			SourceClauseEntry::Resolved(bound) => bound.trait_index,
			SourceClauseEntry::Constant(_) | SourceClauseEntry::Compare(_) => {
				unreachable!("a constant's predicate names no trait")
			}
		}
	}

	pub(super) fn trait_args(&self, id: SourceClauseId) -> TypeList {
		match &self.entries[usize::from(id)] {
			SourceClauseEntry::Reserved { trait_args, .. } => *trait_args,
			SourceClauseEntry::Resolved(bound) => bound.trait_args,
			SourceClauseEntry::Constant(_) | SourceClauseEntry::Compare(_) => {
				unreachable!("a constant's predicate names no trait")
			}
		}
	}

	pub(super) fn fill(&mut self, id: SourceClauseId, bound: SourceClause) {
		let slot = &mut self.entries[usize::from(id)];
		let SourceClauseEntry::Reserved {
			trait_index,
			trait_args,
			span,
		} = slot
		else {
			panic!("source bounds are immutable after publication")
		};
		debug_assert_eq!(*trait_index, bound.trait_index);
		debug_assert!(*trait_args == bound.trait_args);
		debug_assert!(*span == bound.span);
		*slot = SourceClauseEntry::Resolved(bound);
	}

	pub(super) fn get(&self, id: SourceClauseId) -> &SourceClause {
		match &self.entries[usize::from(id)] {
			SourceClauseEntry::Resolved(bound) => bound,
			SourceClauseEntry::Reserved { .. } => {
				panic!("source bound has not finished resolving")
			}
			SourceClauseEntry::Constant(_) | SourceClauseEntry::Compare(_) => {
				unreachable!("a constant's predicate names no trait")
			}
		}
	}

	/// The bound at `id` if it finished resolving: a bound a signature
	/// cycle cut short stays reserved.
	pub(super) fn resolved(&self, id: SourceClauseId) -> Option<&SourceClause> {
		match &self.entries[usize::from(id)] {
			SourceClauseEntry::Resolved(bound) => Some(bound),
			SourceClauseEntry::Reserved { .. } => None,
			SourceClauseEntry::Constant(_) | SourceClauseEntry::Compare(_) => {
				unreachable!("a constant's predicate names no trait")
			}
		}
	}

	pub(super) fn binding(&self, reference: BindingRef) -> &SourceBinding {
		&self.get(reference.bound).bindings[reference.index as usize]
	}
}

impl Semantics {
	/// The declaration whose signature holds `trait_index`'s: its typeset's
	/// for a trait a typeset generates.
	pub(super) fn trait_query(&self, trait_index: TraitIdx) -> SignatureQuery {
		match self.decls.traits[usize::from(trait_index)].typeset {
			Some(typeset_index) => SignatureQuery::Typeset(typeset_index),
			None => SignatureQuery::Trait(trait_index),
		}
	}

	/// The clauses the values in the written bounds `ids` decide about
	/// `subject`, equalities then representability, each trait's
	/// own included, appended to `out`, which may hold other subjects'. Two
	/// values an outer constructor tells apart are a conflict, reported here.
	pub(super) fn collect_value_clauses(
		&mut self,
		strings: &StringInterner,
		out: &mut PartitionedClauses<Clause>,
		subject: TypeIndex,
		ids: &[SourceClauseId],
	) {
		let mut builder = ValueClauseBuilder {
			source_clauses: &self.source_clauses,
			clauses: &self.clauses,
			assumption_envs: &self.assumption_envs,
			traits: &self.traits,
			generic_frames: &self.generic_frames,
			types: &mut self.types,
			equalities: Vec::new(),
			representable: Vec::new(),
			compares: Vec::new(),
			conflicts: Vec::new(),
		};
		for &id in ids {
			builder.collect_written(subject, id, id);
		}
		let written_eq_len = builder.equalities.len();
		let written_rep_len = builder.representable.len();
		let written_cmp_len = builder.compares.len();
		for &id in ids {
			builder.collect_inherited(subject, id, id);
		}
		let ValueClauseBuilder {
			equalities,
			representable,
			compares,
			conflicts,
			..
		} = builder;
		if !conflicts.is_empty() {
			let subject = self.type_formatter(strings).display_type(subject);
			for conflict in conflicts {
				self.diagnostics.push(report_conflicting_assoc_type_binding(
					strings,
					&self.decls,
					&self.source_clauses,
					&subject,
					conflict,
				));
			}
		}
		out.written.extend(
			equalities[..written_eq_len]
				.iter()
				.copied()
				.map(Clause::Equality),
		);
		out.written.extend(
			representable[..written_rep_len]
				.iter()
				.copied()
				.map(Clause::Representable),
		);
		out.written.extend(
			compares[..written_cmp_len]
				.iter()
				.copied()
				.map(Clause::Compare),
		);
		out.inherited.extend(
			equalities[written_eq_len..]
				.iter()
				.copied()
				.map(Clause::Equality),
		);
		out.inherited.extend(
			representable[written_rep_len..]
				.iter()
				.copied()
				.map(Clause::Representable),
		);
		out.inherited.extend(
			compares[written_cmp_len..]
				.iter()
				.copied()
				.map(Clause::Compare),
		);
	}
}

struct AssocBindingConflict {
	first: BindingRef,
	second: BindingRef,
	/// The written bound whose expansion brought the two values together.
	merge_point: SourceClauseId,
}

/// The value pass over written bounds: the clauses resolved values decide,
/// equalities and representability. It walks the same bounds as the membership
/// pass, which already demanded every trait they name, so it forces nothing: it
/// reads finished tables and borrows what it walks. A trait still being built
/// has no final `Self` clauses yet, and lends none.
struct ValueClauseBuilder<'a> {
	source_clauses: &'a SourceClauseArena,
	clauses: &'a ClauseArena,
	assumption_envs: &'a AssumptionEnvArena,
	traits: &'a [TraitSignature],
	generic_frames: &'a GenericFrameArena,
	types: &'a mut TypeInterner,
	equalities: Vec<EqualityClause>,
	representable: Vec<RepresentableClause>,
	compares: Vec<CompareClause>,
	conflicts: Vec<AssocBindingConflict>,
}

impl ValueClauseBuilder<'_> {
	/// The equalities and representability clauses written directly on `id`
	/// and its nested `{ ... }` bindings, as brought in by `origin`.
	fn collect_written(
		&mut self,
		subject: TypeIndex,
		id: SourceClauseId,
		origin: SourceClauseId,
	) {
		let bound = self.source_clauses.get(id);
		for (index, binding) in bound.bindings.iter().enumerate() {
			let source = BindingRef {
				bound: id,
				index: u32::try_from(index)
					.expect("bound binding count exceeded u32 capacity"),
			};
			match &binding.kind {
				BindingRequirement::Equals(target, value) => {
					let written_since = self.equalities.len();
					let projection = target.project(self.types, subject);
					push_equality_clause(
						self.types,
						&mut self.equalities,
						EqualityClause {
							projection,
							value: value.inner,
							source,
							origin,
						},
						written_since,
						&mut self.conflicts,
					);
				}
				BindingRequirement::Bound(target, nested) => {
					let projection = target.project(self.types, subject);
					for &nested in nested {
						self.collect_written(projection, nested, origin);
					}
				}
				BindingRequirement::Representable(target, ty) => {
					let constant = self.trait_constant(bound, *target, subject);
					self.representable.push(RepresentableClause {
						constant,
						ty: ty.inner,
						source: RepresentableSource::Binding(source),
						origin,
					});
				}
				BindingRequirement::Compare(target, op, rhs) => {
					let lhs = self.trait_constant(bound, *target, subject);
					self.compares.push(CompareClause {
						lhs,
						op: *op,
						rhs: rhs.inner,
						source: RepresentableSource::Binding(source),
						origin,
					});
				}
			}
		}
	}

	/// The reference `<subject as Trait>::NAME` to `target`, a constant of
	/// `bound`'s trait or of one of its supertraits. A supertrait is read as
	/// the bound's trait names it, with the bound's arguments substituted, as
	/// `inherit_trait_clauses` reads its clause.
	fn trait_constant(
		&mut self,
		bound: &SourceClause,
		target: ConstantTarget,
		subject: TypeIndex,
	) -> TypeIndex {
		let trait_ref = if target.trait_index == bound.trait_index {
			bound.trait_ref()
		} else {
			let frame =
				self.traits[usize::from(bound.trait_index)].generic_params;
			let own_self = self.generic_frames.param_types(frame)[0];
			let range = self.assumption_envs.assumed(frame).range();
			let written = self
				.clauses
				.traits(range)
				.find(|clause| {
					clause.subject == own_self
						&& clause.trait_index == target.trait_index
				})
				.expect(
					"a binding's target is its bound's trait's or a supertrait's",
				)
				.trait_args;
			let bound_args = bound.trait_ref().member_args(self.types, subject);
			let substitution = Substitution {
				frames: self.generic_frames,
				frame,
				args: &bound_args,
			};
			TraitRef {
				trait_index: target.trait_index,
				args: self.types.substitute_type_list(written, substitution),
			}
		};
		let args = trait_ref.member_args(self.types, subject);
		self.types.intern_const_ref(target.constant, &args)
	}

	/// The equalities and representability clauses inherited from `id`'s
	/// trait (and its nested bounds' traits), as brought in by `origin`.
	fn collect_inherited(
		&mut self,
		subject: TypeIndex,
		id: SourceClauseId,
		origin: SourceClauseId,
	) {
		let bound = self.source_clauses.get(id);
		for binding in &bound.bindings {
			if let BindingRequirement::Bound(target, nested) = &binding.kind {
				let projection = target.project(self.types, subject);
				for &nested in nested {
					self.collect_inherited(projection, nested, origin);
				}
			}
		}
		let frame = self.traits[usize::from(bound.trait_index)].generic_params;
		let Some(range) = self.assumption_envs.assumed(frame).final_range()
		else {
			return;
		};
		let inherited_since = self.equalities.len();
		let args = bound.trait_ref().member_args(self.types, subject);
		let substitution = Substitution {
			frames: self.generic_frames,
			frame,
			args: &args,
		};
		for clause in self.clauses.get(range) {
			match *clause {
				Clause::Trait(_) => {}
				Clause::Equality(clause) => {
					let projection =
						self.types.substitute(clause.projection, substitution);
					let value =
						self.types.substitute(clause.value, substitution);
					push_equality_clause(
						self.types,
						&mut self.equalities,
						EqualityClause {
							projection,
							value,
							origin,
							..clause
						},
						inherited_since,
						&mut self.conflicts,
					);
				}
				Clause::Representable(clause) => {
					self.representable.push(RepresentableClause {
						constant: self
							.types
							.substitute(clause.constant, substitution),
						ty: self.types.substitute(clause.ty, substitution),
						origin,
						..clause
					});
				}
				Clause::Compare(clause) => {
					self.compares.push(CompareClause {
						lhs: self.types.substitute(clause.lhs, substitution),
						rhs: self.types.substitute(clause.rhs, substitution),
						origin,
						..clause
					});
				}
			}
		}
	}
}

impl PartitionedClauses<TraitClause> {
	/// Adds a directly written membership unless already written; removes any
	/// earlier inherited copy of the same membership so it is not duplicated.
	pub(super) fn push_written(&mut self, clause: TraitClause) {
		if self.written.iter().any(|existing| {
			existing.subject == clause.subject
				&& existing.trait_ref() == clause.trait_ref()
		}) {
			return;
		}
		self.inherited.retain(|existing| {
			!(existing.subject == clause.subject
				&& existing.trait_ref() == clause.trait_ref())
		});
		self.written.push(clause);
	}

	/// Adds an inherited membership unless already present (written or
	/// inherited).
	pub(super) fn push_inherited(&mut self, clause: TraitClause) {
		if self.written.iter().chain(&self.inherited).any(|existing| {
			existing.subject == clause.subject
				&& existing.trait_ref() == clause.trait_ref()
		}) {
			return;
		}
		self.inherited.push(clause);
	}
}

/// Adds `clause` unless its value is already known for its projection. A
/// value an outer constructor tells apart from a known one is a conflict,
/// reported once for that value; both values stay, so the projection reads as
/// ambiguous. The clauses from `inherited_since` on came with `clause` from
/// one supertrait, whose own declaration reported their conflicts.
fn push_equality_clause(
	types: &TypeInterner,
	out: &mut Vec<EqualityClause>,
	clause: EqualityClause,
	inherited_since: usize,
	conflicts: &mut Vec<AssocBindingConflict>,
) {
	let mut conflict = None;
	for (index, existing) in out.iter().enumerate() {
		if existing.projection != clause.projection {
			continue;
		}
		if existing.value == clause.value {
			return;
		}
		if conflict.is_none()
			&& known_distinct(types, existing.value, clause.value)
		{
			conflict = Some((index, existing.source));
		}
	}
	if let Some((index, first)) = conflict
		&& index < inherited_since
	{
		conflicts.push(AssocBindingConflict {
			first,
			second: clause.source,
			merge_point: clause.origin,
		});
	}
	out.push(clause);
}

/// The clause tables, borrowed: what a scope assumes, and what a type's own
/// declarations state about it. Shared by signature construction and body
/// checking; it does not demand signatures, normalize types, or prove
/// requirements.
#[derive(Clone, Copy)]
pub(super) struct ClauseTables<'a> {
	pub(super) decls: &'a Declarations,
	pub(super) generic_frames: &'a GenericFrameArena,
	pub(super) assumption_envs: &'a AssumptionEnvArena,
	pub(super) traits: &'a [TraitSignature],
	pub(super) aliases: &'a [Option<AliasSignature>],
	pub(super) clauses: &'a ClauseArena,
}

impl<'a> ClauseTables<'a> {
	pub(super) fn new(
		decls: &'a Declarations,
		generic_frames: &'a GenericFrameArena,
		assumption_envs: &'a AssumptionEnvArena,
		traits: &'a [TraitSignature],
		aliases: &'a [Option<AliasSignature>],
		clauses: &'a ClauseArena,
	) -> Self {
		Self {
			decls,
			generic_frames,
			assumption_envs,
			traits,
			aliases,
			clauses,
		}
	}

	/// The memberships assumed in `assumption_context` and the frames around
	/// it, as `(subject, trait)`: every scope's trait clauses, and a
	/// trait's own `Self: Trait`, which no clause states.
	pub(super) fn assumed_traits(
		&self,
		assumption_context: AssumptionEnvIdx,
	) -> impl Iterator<Item = (TypeIndex, TraitRef)> + 'a {
		let Self {
			assumption_envs,
			clauses,
			..
		} = *self;
		assumption_envs
			.chain(assumption_context)
			.flat_map(move |env| {
				env.reflexive.into_iter().chain(
					clauses
						.traits(env.clauses.range())
						.map(|clause| (clause.subject, clause.trait_ref())),
				)
			})
	}

	/// The subjects assumed in `assumption_context` to implement `trait_index`.
	pub(super) fn assumed_subjects(
		&self,
		assumption_context: AssumptionEnvIdx,
		trait_index: TraitIdx,
	) -> impl Iterator<Item = TypeIndex> + 'a {
		self.assumed_traits(assumption_context)
			.filter(move |&(_, assumed)| assumed.trait_index == trait_index)
			.map(|(subject, _)| subject)
	}

	/// Whether every scope has its equalities: a membership read
	/// before that can still be one an equality's value has to confirm.
	pub(super) fn assumptions_readiness(
		&self,
		assumption_context: AssumptionEnvIdx,
	) -> Readiness {
		self.assumption_envs
			.chain(assumption_context)
			.fold(Readiness::Ready, |readiness, env| {
				readiness.and(Readiness::from(env.clauses))
			})
	}

	/// The subjects whose clauses can describe `receiver` in
	/// `assumption_context`: each associated declaration on its projection
	/// path, outermost first, then, for a parameter at its root, each
	/// assumption env in scope. Missing or provisional declarations make the
	/// path `Pending`; reading never forces them.
	pub(super) fn declarations_of<'t>(
		&self,
		types: &'t TypeInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		recursion_budget: usize,
	) -> DeclarationSources<'a, 't> {
		let reflexive_trait = self
			.assumption_envs
			.chain(assumption_context)
			.find_map(|env| env.reflexive)
			.and_then(|(self_type, trait_ref)| {
				(self_type == receiver).then_some(trait_ref)
			});
		let mut sources = DeclarationSources {
			tables: *self,
			types,
			receiver,
			current: Some(receiver),
			context: assumption_context,
			scope: None,
			remaining: recursion_budget,
			readiness: Readiness::Ready,
			reflexive_trait,
		};
		// Computed up front, so stopping early cannot hide `Pending`.
		let mut readiness = Readiness::Ready;
		let mut walk = DeclarationSources { ..sources };
		for source in walk.by_ref() {
			readiness = readiness.and(Readiness::from(source.clauses));
		}
		if walk.remaining == 0 {
			readiness = readiness.and(Readiness::Overflowed);
		}
		sources.readiness = readiness;
		sources
	}

	/// The traits clauses assume of `receiver` itself, its own `Self: Trait`
	/// first. Duplicates are not removed.
	pub(super) fn declared_traits<'t>(
		&self,
		types: &'t TypeInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		recursion_budget: usize,
	) -> DeclaredTraits<'a, 't> {
		let sources = self.declarations_of(
			types,
			assumption_context,
			receiver,
			recursion_budget,
		);
		DeclaredTraits {
			readiness: sources.readiness,
			reflexive: sources.reflexive_trait,
			sources,
			current: None,
		}
	}
}

/// One subject whose clauses can describe a receiver (`declarations_of`).
#[derive(Clone, Copy)]
pub(super) struct DeclarationSource {
	pub(super) clauses: PublishedClauses,
	/// For an associated declaration, its trait's `Self` read as the
	/// projection's base. `None` for a scope's assumption env, whose clauses
	/// name the receiver in its own terms.
	pub(super) context: Option<SelfSubstitution>,
}

impl DeclarationSource {
	/// Whether `subject`, a subject of this source's clauses, is `receiver`:
	/// for a declaration, the same projections over its `Self` as over the
	/// base it is read with. Compared without interning.
	pub(super) fn names(
		self,
		types: &TypeInterner,
		generic_frames: &GenericFrameArena,
		mut subject: TypeIndex,
		mut receiver: TypeIndex,
	) -> bool {
		let Some(context) = self.context else {
			return subject == receiver;
		};
		let self_type = generic_frames.param_types(context.frame)[0];
		loop {
			if subject == self_type {
				return receiver == context.receiver;
			}
			match (types.projection(subject), types.projection(receiver)) {
				(Some(a), Some(b)) if a.declaration == b.declaration => {
					(subject, receiver) = (a.base, b.base);
				}
				_ => return false,
			}
		}
	}
}

/// The sources along a receiver's projection path (`declarations_of`).
pub(super) struct DeclarationSources<'a, 't> {
	tables: ClauseTables<'a>,
	types: &'t TypeInterner,
	/// The receiver the sources describe.
	pub(super) receiver: TypeIndex,
	current: Option<TypeIndex>,
	/// Where the receiver is read: whose assumption envs describe a
	/// parameter at its root.
	context: AssumptionEnvIdx,
	/// The next assumption env to read, once the walk reached the root.
	scope: Option<AssumptionEnvIdx>,
	remaining: usize,
	pub(super) readiness: Readiness,
	/// `Self: Trait` for a trait's own `Self`, which no clause states.
	pub(super) reflexive_trait: Option<TraitRef>,
}

impl Iterator for DeclarationSources<'_, '_> {
	type Item = DeclarationSource;

	fn next(&mut self) -> Option<DeclarationSource> {
		// The root env assumes nothing.
		if let Some(env) =
			self.scope.filter(|&env| env != AssumptionEnvIdx::ROOT)
		{
			let env = self.tables.assumption_envs.get(env);
			self.scope = env.parent;
			return Some(DeclarationSource {
				clauses: env.clauses,
				context: None,
			});
		}
		let current = self.current.take()?;
		if self.remaining == 0 {
			return None;
		}
		match *self.types.resolve(current) {
			Type::GenericParam { .. } => {
				self.scope = Some(self.context);
				self.next()
			}
			Type::Alias { .. } => {
				let Projection {
					declaration: assoc_type_index,
					base,
				} = self.types.projection(current)?;
				let trait_index =
					self.tables.decls.alias_trait(assoc_type_index);
				self.current = Some(base);
				self.remaining -= 1;
				Some(DeclarationSource {
					clauses: self.tables.aliases[usize::from(assoc_type_index)]
						.as_ref()
						.map_or(PublishedClauses::PENDING, |signature| {
							signature.clauses.assumed()
						}),
					context: Some(SelfSubstitution {
						frame: self.tables.traits[usize::from(trait_index)]
							.generic_params,
						receiver: base,
					}),
				})
			}
			_ => None,
		}
	}
}

/// The traits assumed of a receiver itself (`declared_traits`), each with
/// the package arguments its clause gives it. An associated declaration's
/// clauses give them in the terms of the declaration's package, which are
/// the reader's own only when both are one package: a projection does not
/// record which instance of its trait it reads.
pub(super) struct DeclaredTraits<'a, 't> {
	pub(super) readiness: Readiness,
	reflexive: Option<TraitRef>,
	sources: DeclarationSources<'a, 't>,
	current: Option<(DeclarationSource, std::slice::Iter<'a, Clause>)>,
}

impl Iterator for DeclaredTraits<'_, '_> {
	type Item = TraitRef;

	fn next(&mut self) -> Option<TraitRef> {
		if let Some(trait_ref) = self.reflexive.take() {
			return Some(trait_ref);
		}
		loop {
			if let Some((source, clauses)) = &mut self.current {
				let (tables, types) = (self.sources.tables, self.sources.types);
				let receiver = self.sources.receiver;
				if let Some(clause) = clauses.find_map(|clause| match clause {
					Clause::Trait(clause)
						if source.names(
							types,
							tables.generic_frames,
							clause.subject,
							receiver,
						) =>
					{
						Some(clause)
					}
					_ => None,
				}) {
					return Some(clause.trait_ref());
				}
			}
			let source = self.sources.next()?;
			let clauses =
				self.sources.tables.clauses.get(source.clauses.range());
			self.current = Some((source, clauses.iter()));
		}
	}
}

/// How an associated declaration's clauses are read on a projection path:
/// its trait's `Self`, the one `frame` declares, is the projection's base.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct SelfSubstitution {
	pub(super) frame: GenericFrameIdx,
	pub(super) receiver: TypeIndex,
}

/// Whether the clauses a read reached are final, so its equalities are safe
/// to read. Separate from `EqualityLookup` (the caller-facing
/// result of an actual lookup): `Pending` and `Overflowed` used to collapse
/// into the same `facts_ready: bool = false`, but they call for different
/// handling — `Pending` is a normal, temporary state a caller can retry once
/// the dependency it's waiting on resolves; `Overflowed` never resolves no
/// matter how many times it's retried, and needs its own diagnostic instead
/// of silently masquerading as "not resolved yet".
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Readiness {
	Ready,
	Pending,
	Overflowed,
}

impl Readiness {
	/// Keeps the more severe of two readiness observations gathered while
	/// walking a receiver path — order of collection shouldn't matter.
	pub(super) fn and(self, other: Readiness) -> Readiness {
		match (self, other) {
			(Readiness::Overflowed, _) | (_, Readiness::Overflowed) => {
				Readiness::Overflowed
			}
			(Readiness::Pending, _) | (_, Readiness::Pending) => {
				Readiness::Pending
			}
			(Readiness::Ready, Readiness::Ready) => Readiness::Ready,
		}
	}
}

impl From<PublishedClauses> for Readiness {
	fn from(clauses: PublishedClauses) -> Self {
		match clauses {
			PublishedClauses::Provisional(_) => Readiness::Pending,
			PublishedClauses::Final { .. } => Readiness::Ready,
		}
	}
}

impl Semantics {
	pub(super) fn clause_tables(&self) -> ClauseTables<'_> {
		ClauseTables::new(
			&self.decls,
			&self.generic_frames,
			&self.assumption_envs,
			&self.traits,
			&self.aliases,
			&self.clauses,
		)
	}
}

/// Only incompatible outer constructors establish a conflict here. Symbolic
/// values and differing arguments remain unavailable for reduction; semantic
/// equality checking belongs to a later phase.
pub(super) fn known_distinct(
	types: &TypeInterner,
	a: TypeIndex,
	b: TypeIndex,
) -> bool {
	match (types.resolve(a), types.resolve(b)) {
		// A type without a fixed outer constructor could still become either.
		(
			Type::Error
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::GenericParam { .. }
			| Type::Alias { .. },
			_,
		)
		| (
			_,
			Type::Error
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar
			| Type::GenericParam { .. }
			| Type::Alias { .. },
		) => false,
		// A nominal type is its declaration: two declarations never meet,
		// whatever their arguments.
		(
			Type::Struct {
				struct_index: a, ..
			},
			Type::Struct {
				struct_index: b, ..
			},
		) => a != b,
		(
			Type::Enum { enum_index: a, .. },
			Type::Enum { enum_index: b, .. },
		) => a != b,
		(
			Type::Memory {
				memory_index: a, ..
			},
			Type::Memory {
				memory_index: b, ..
			},
		) => a != b,
		(
			Type::Global {
				global_index: a, ..
			},
			Type::Global {
				global_index: b, ..
			},
		) => a != b,
		(
			Type::Function { func_index: a, .. },
			Type::Function { func_index: b, .. },
		) => a != b,
		(Type::Tuple { elements: a }, Type::Tuple { elements: b }) => {
			a.len() != b.len()
		}
		// Otherwise the constructor itself: a primitive, `!`, an array, a
		// slice, a pointer or a function reference, whose arguments may
		// still agree.
		(a, b) => std::mem::discriminant(a) != std::mem::discriminant(b),
	}
}

pub(super) fn report_not_a_trait_bound(
	namespaces: &super::decls::Namespaces,
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
	loc: super::decls::ItemLoc,
	kind: DeclKind,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	let noun = kind.noun();
	Diagnostic::error()
		.with_code(DiagnosticCode::NotATraitBound.code())
		.with_message(format!("expected trait, found {noun} `{name_str}`"))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("not a trait"),
		)
		.with_label(
			loc.source_span(namespaces).secondary_label().with_message(
				format!("`{name_str}` is the {noun} declared here"),
			),
		)
}

pub(super) fn report_duplicate_assoc_type_binding(
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::DuplicateAssocTypeBinding.code())
		.with_message(format!(
			"associated type `{name_str}` is bound more than once in this `where` clause"
		))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("duplicate binding"),
		)
}

/// Two paths reaching the same trait pin one associated type to
/// incompatible values. The references retain both original value spans.
fn report_conflicting_assoc_type_binding(
	strings: &StringInterner,
	decls: &Declarations,
	arena: &SourceClauseArena,
	subject: &str,
	conflict: AssocBindingConflict,
) -> Diagnostic<FileId> {
	let first = arena.binding(conflict.first);
	let second = arena.binding(conflict.second);
	let BindingRequirement::Equals(target, first_value) = &first.kind else {
		unreachable!("conflict points to a source equality")
	};
	let BindingRequirement::Equals(_, second_value) = &second.kind else {
		unreachable!("conflict points to a source equality")
	};
	let trait_name = decls.name(target.trait_index).inner;
	let trait_str = strings.resolve(trait_name).unwrap();
	let assoc_str = strings.resolve(first.name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::DuplicateAssocTypeBinding.code())
		.with_message(format!(
			"`{subject}` requires conflicting bindings for `{trait_str}::{assoc_str}`"
		))
		.with_label(
			SourceSpan::new(
				arena.get(conflict.second.bound).span.file_id,
				second_value.span,
			)
			.primary_label()
			.with_message("conflicting value bound here"),
		)
		.with_label(
			SourceSpan::new(
				arena.get(conflict.first.bound).span.file_id,
				first_value.span,
			)
			.secondary_label()
			.with_message("first bound to this value here"),
		)
		.with_label(
			arena
				.get(conflict.merge_point)
				.span
				.secondary_label()
				.with_message("bounds merged here"),
		)
}

/// A binding names no member of the kind its entry needs: `noun` is
/// "an associated type" for `Name = ..`/`Name: ..`, "a constant" for `const
/// NAME: ..`.
pub(super) fn report_not_a_binding_member(
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
	trait_name: SymbolU32,
	noun: &str,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	let trait_str = strings.resolve(trait_name).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::NotATraitMember.code())
		.with_message(format!(
			"`{name_str}` is not {noun} of trait `{trait_str}`"
		))
		.with_label(SourceSpan::new(file_id, name.span).primary_label())
}

impl<'ast> SemanticsBuilder<'ast> {
	/// The frame whose `Self` clauses are the trait `bound` names, once its
	/// signature is available. While it is being built the bound closes a
	/// cycle, reported here at `bound`, and expands to nothing.
	fn trait_clause_frame(
		&mut self,
		sema: &mut Semantics,
		bound: SourceClauseId,
	) -> Option<GenericFrameIdx> {
		let trait_index = sema.source_clauses.trait_index(bound);
		self.trait_frame(sema, trait_index, sema.source_clauses.span(bound))
	}

	/// The frame of `trait_index`, once its signature is available. While it
	/// is being built, `reference` closes a cycle, reported here once.
	pub(super) fn trait_frame(
		&mut self,
		sema: &mut Semantics,
		trait_index: TraitIdx,
		reference: SourceSpan,
	) -> Option<GenericFrameIdx> {
		let query = sema.trait_query(trait_index);
		match self.ensure_signature(
			sema,
			QueryInfo {
				query,
				requested_at: Some(reference),
			},
		) {
			SignatureStatus::Available(_) => {
				Some(sema.traits[usize::from(trait_index)].generic_params)
			}
			SignatureStatus::Cycle => {
				let diagnostic = self
					.report_cyclic_implied_trait_bounds(sema, query, reference);
				sema.diagnostics.push(diagnostic);
				None
			}
			SignatureStatus::CycleReported => None,
		}
	}

	/// Appends the trait clauses of the trait `bound` names, with `Self`
	/// replaced by `subject`, as brought in by `origin`.
	pub(super) fn inherit_trait_clauses(
		&mut self,
		sema: &mut Semantics,
		out: &mut PartitionedClauses<TraitClause>,
		subject: TypeIndex,
		bound: SourceClauseId,
		origin: SourceClauseId,
	) {
		let Some(frame) = self.trait_clause_frame(sema, bound) else {
			return;
		};
		let bound_trait_args = sema.source_clauses.trait_args(bound);
		let mut flat_args: SmallVec<[TypeIndex; 4]> =
			sema.types.list(bound_trait_args).into();
		flat_args.push(subject);
		let range = sema.assumption_envs.assumed(frame).range();
		for clause in sema.clauses.traits(range) {
			let substitution = Substitution {
				frames: &sema.generic_frames,
				frame,
				args: &flat_args,
			};
			let subject = sema.types.substitute(clause.subject, substitution);
			let trait_args = sema
				.types
				.substitute_type_list(clause.trait_args, substitution);
			out.push_inherited(TraitClause {
				subject,
				trait_args,
				origin,
				..*clause
			});
		}
	}

	/// Demand the associated declarations along `receiver`'s projection path,
	/// whose clauses can describe it (`ClauseTables::declarations_of`). A
	/// declaration whose equalities are not resolved yet still supplies its
	/// memberships, but not an equality.
	pub(super) fn prepare_declarations_of(
		&mut self,
		sema: &mut Semantics,
		mut receiver: TypeIndex,
		reference: SourceSpan,
	) -> Result<(), ()> {
		while let Some(Projection {
			declaration: assoc_type_index,
			base,
		}) = sema.types.projection(receiver)
		{
			if sema.aliases[usize::from(assoc_type_index)].is_none() {
				self.ensure_assoc_type_bounds(
					sema,
					assoc_type_index,
					reference,
				)?;
			}
			receiver = base;
		}
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::tir::decls::EnumIdx;

	fn clause(index: u32, value: TypeIndex) -> EqualityClause {
		EqualityClause {
			projection: TypeIndex::UNIT,
			value,
			source: BindingRef {
				bound: SourceClauseId::new(0),
				index,
			},
			origin: SourceClauseId::new(0),
		}
	}

	/// A value with no fixed constructor: it could still equal any other.
	fn symbolic() -> Type {
		Type::GenericParam {
			index: 0,
			name: crate::symbols::Keyword::SelfPascal.symbol(),
			kind: crate::tir::types::ParamKind::Type,
		}
	}

	/// Pushes each value as a clause on one projection, returning the values
	/// kept and the conflicts found.
	fn push(values: &[Type]) -> (Vec<EqualityClause>, usize) {
		let mut types = TypeInterner::for_tests();
		let (mut out, mut conflicts) = (Vec::new(), Vec::new());
		for (index, &value) in values.iter().enumerate() {
			let value = types.intern(value);
			let written_since = out.len();
			push_equality_clause(
				&types,
				&mut out,
				clause(index as u32, value),
				written_since,
				&mut conflicts,
			);
		}
		(out, conflicts.len())
	}

	#[test]
	fn the_same_value_is_kept_once_with_its_first_source() {
		let (kept, conflicts) = push(&[Type::U32, Type::U32]);
		assert_eq!(conflicts, 0);
		assert_eq!(kept.len(), 1);
		assert_eq!(kept[0].source.index, 0);
	}

	#[test]
	fn a_distinct_concrete_value_conflicts_and_both_stay() {
		let (kept, conflicts) = push(&[Type::U32, Type::U64]);
		assert_eq!(conflicts, 1);
		assert_eq!(kept.len(), 2);
	}

	#[test]
	fn a_symbolic_value_stays_beside_a_concrete_one() {
		let (kept, conflicts) = push(&[Type::U32, symbolic()]);
		assert_eq!(conflicts, 0);
		assert_eq!(kept.len(), 2);
	}

	/// A concrete conflict is found even when a symbolic value came between:
	/// each value is compared with every value already known.
	#[test]
	fn a_concrete_conflict_is_found_past_a_symbolic_value() {
		let (_, conflicts) = push(&[Type::U32, symbolic(), Type::U64]);
		assert_eq!(conflicts, 1);
	}

	/// A supertrait's conflicting values come together, and its own
	/// declaration reported them: inheriting them reports nothing.
	#[test]
	fn a_conflict_within_one_supertraits_clauses_is_not_reported_again() {
		let types = TypeInterner::for_tests();
		let (mut out, mut conflicts) = (Vec::new(), Vec::new());
		for (index, value) in
			[TypeIndex::U32, TypeIndex::U64].into_iter().enumerate()
		{
			push_equality_clause(
				&types,
				&mut out,
				clause(index as u32, value),
				0,
				&mut conflicts,
			);
		}
		assert!(conflicts.is_empty());
		assert_eq!(out.len(), 2);
	}

	#[test]
	fn distinct_declarations_of_one_kind_are_known_distinct() {
		let mut types = TypeInterner::for_tests();
		let [a, b] =
			[0, 1].map(|index| types.intern_enum(EnumIdx::new(index), &[]));
		assert!(known_distinct(&types, a, b));
		assert!(!known_distinct(&types, a, a));
	}

	/// Each value that conflicts with an earlier one is its own report.
	#[test]
	fn each_conflicting_value_is_reported() {
		let (kept, conflicts) = push(&[Type::U32, Type::U64, Type::U16]);
		assert_eq!(conflicts, 2);
		assert_eq!(kept.len(), 3);
	}
}
