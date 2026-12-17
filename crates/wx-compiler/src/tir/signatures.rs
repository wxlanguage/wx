//! Phase 2: `Semantics`, what the program's declarations mean, and the
//! `SemanticsBuilder` that builds it from their syntax.
//!
//! `Semantics` owns Phase 1's output (`decls`, impl dispatch) and the
//! semantic state built on top of it: the type interner, bounds, scope
//! frames, per-kind signature tables, checked bodies, the solver, the
//! diagnostics and the name resolutions. It holds no syntax and borrows
//! nothing; an operation that reads a name takes the string interner as a
//! parameter. `SemanticsBuilder` borrows the prescan's AST entries, the
//! source files and the interner, and holds the query and obligation
//! machinery behind `ensure_signature`; its `build` forces every registered
//! declaration and checks every body, and it is dropped afterwards.
//! `Semantics` then stays live and mutable for later stages, which keep
//! interning types into it rather than reading a frozen copy.
//!
//! A type parameter's *identity* lives in `GenericFrameArena` (addressed by the
//! `GenericFrameIdx` each signature carries); what a scope's bounds state is a
//! resolved-signature fact in `assumption_envs` (`clauses::AssumptionEnvArena`), clauses
//! about any subject rather than one parameter's. Parameters are not
//! `decls.rs` citizens: nobody writes `foo::T`, so a parameter is only ever
//! reachable from the item that declares it.

use rustc_hash::FxHashMap;
use std::ops::Range;

use codespan_reporting::diagnostic::Diagnostic;
use smallvec::SmallVec;
use string_interner::symbol::SymbolU32;

use crate::ast::{self, Keyword, Spanned, StringInterner};
use crate::diagnostics::{
	DiagnosticCode, Diagnostics, SourceSpan, TextOffset, TextSpan,
};
use crate::tir::types::GenericFrameOwner;
use crate::vfs::{FileId, Files, PackageId};

use super::body::{
	Body, BodyIdx, BodyOwner, ConstBody, FunctionImplementation, Obligations,
	ParamIdx,
};
use super::clauses::{
	AssumptionEnvArena, AssumptionEnvIdx, BindingRequirement, Clause,
	ClauseArena, CompareClause, ConstantClause, PartitionedClauses,
	PublishedRuns, RepresentableClause, RepresentableSource, SourceBinding,
	SourceClause, SourceClauseArena, SourceClauseId, TraitClause, TraitRef,
	report_duplicate_assoc_type_binding, report_not_a_binding_member,
	report_not_a_trait_bound,
};
use super::decls::{
	AliasIdx, AstEntry, AstNodeRef, ConstIdx, DeclKind, Declarations, Declared,
	EnumIdx, FunctionIdx, GlobalIdx, InherentImplIdx, ItemLoc, ItemPath,
	MemberKind, MemberOwner, MemoryIdx, PackageInstanceIdx, PackageParamIdx,
	Scope, SignatureQuery, StructIdx, TraitIdx, TraitImplIdx, TypesetIdx,
};
use super::impls::{ImplDispatch, ImplTarget};
use super::imports::report_private_identifier;
use super::intrinsics::Intrinsic;
use super::literals::{parse_char_literal, unescape_string_literal};
use super::members::{
	ApplicableMember, ConstantTarget, MemberLookup, MemberMode,
	TraitMemberSelection, TypeProjectionTarget, report_ambiguous_type_member,
};
use super::numbers::NumberStorage;
use super::obligations::{BoundRequirements, TypeObligation};
use super::operators::OperatorTraits;
use super::ownership::{BindingMode, BorrowGraph, BorrowMode};
use super::paths::{PathResolver, PathTarget, collect_package_instances};
use super::resolutions::{NameResolutions, Reference, Route, Site};
use super::satisfaction::{
	OmittedTypeArgs, TypeArgsNotAllowedOn, bind_type_args,
	report_argument_kind, report_type_args_not_allowed,
};
use super::solver::{ImplMember, RewriteMode, Solver, SolverError};
use super::trait_scopes::TraitScopes;
use super::typecheck::{
	BodyBuilder, BodyContext, BodyScratch, InferVarOrigin, InferenceTable,
};
use super::types::{
	FrameType, FrameTypeList, GenericArgArena, GenericFrameArena,
	GenericFrameIdx, GenericParamDecl, ImplArgs, ImplKind, ParamKind,
	Substitution, Type, TypeIndex, TypeInterner, TypeList,
};

/// One accepted bound occurrence, decided once by
/// `Semantics::collect_bound_occurrences` and shared by both the
/// membership builder (`Semantics::trait_clauses`) and the source-bound
/// resolver (`Semantics::fill_source_bounds`), so the two cannot disagree
/// about which occurrences exist.
struct BoundOccurrence {
	id: SourceClauseId,
	trait_index: TraitIdx,
	trait_args: TypeList,
	span: SourceSpan,
	bindings: Vec<BindingOccurrence>,
}

struct BindingOccurrence {
	name: Spanned<SymbolU32>,
	kind: BindingOccurrenceKind,
}

/// A supplied named argument. Missing parameter slots contain `None`; an
/// invalid supplied argument retains its name and an `ERROR` value.
#[derive(Clone, Copy)]
struct PackageArgument {
	name_span: TextSpan,
	value: Spanned<TypeIndex>,
}

/// An entry and the member it names. A written type is not resolved yet:
/// `fill_source_bounds` resolves it once every sibling param has
/// provisional memberships published.
enum BindingOccurrenceKind {
	Equals(TypeProjectionTarget, ast::TypeId),
	Bound(TypeProjectionTarget, Vec<BoundOccurrence>),
	Representable(ConstantTarget, ast::TypeId),
	Compare(ConstantTarget, ast::ConstCompareOp, ast::ConstId),
}

impl BindingOccurrenceKind {
	/// Whether two entries name one member.
	fn same_member(&self, other: &Self) -> bool {
		match (self, other) {
			(
				Self::Equals(a, _) | Self::Bound(a, _),
				Self::Equals(b, _) | Self::Bound(b, _),
			) => a.assoc_type_index == b.assoc_type_index,
			(Self::Representable(a, _), Self::Representable(b, _)) => {
				a.constant == b.constant
			}
			_ => false,
		}
	}
}

/// An alias's resolved signature, `name: bounds = value`, each declaration
/// writing the parts its owner leaves to it: a trait's declaration its
/// bounds and maybe a default, an impl its value, a free alias both.
pub struct AliasSignature {
	/// The frame its bounds and value are read in: a free alias's own, its
	/// trait's `Self` frame or its impl's for a member.
	pub generic_params: GenericFrameIdx,
	/// As written. A trait declaration's are assumptions about
	/// `<Self as Trait>::Name`, a free alias's a claim about its value,
	/// proven where it is declared (`type X: Ord = u32;`); an impl's value
	/// has none (E2120).
	pub bounds: Box<[SourceClauseId]>,
	/// A trait declaration's bounds, published for whoever assumes them
	/// and for an impl, which proves them as written; its memberships can
	/// be read while equality values are still being resolved. `NONE` for
	/// any other alias.
	pub(super) clauses: PublishedRuns,
	/// What it stands for: a trait declaration's default, which it may
	/// lack; always present for any other alias.
	pub value: Option<TypeIndex>,
}

impl AliasSignature {
	/// An impl's value for an associated type, resolved in the impl's frame.
	pub(super) fn impl_value(
		generic_params: GenericFrameIdx,
		value: TypeIndex,
	) -> Self {
		Self {
			generic_params,
			bounds: Box::new([]),
			clauses: PublishedRuns::NONE,
			value: Some(value),
		}
	}
}

/// A trait's own resolved header: `trait X: Y + Z { ... }`. Member
/// signatures (`TraitFunction`/`TraitConst`/`TraitAssocType`) are separate
/// queries, same as an impl's; identity already lives in `decls.rs`.
pub struct TraitSignature {
	pub generic_params: GenericFrameIdx,
}

/// A package's parameters, as its items read them.
#[derive(Clone, Copy)]
pub struct PackageSignature {
	/// Its parameter frame (`GenericFrameOwner::Package`), or
	/// `GenericFrameIdx::ROOT` when it declares none.
	pub generic_params: GenericFrameIdx,
	/// That frame's own parameters as arguments: the leading arguments of
	/// every item it declares, read inside it. `EMPTY` when it declares none.
	pub own_args: TypeList,
}

impl PackageSignature {
	const UNPARAMETERIZED: Self = Self {
		generic_params: GenericFrameIdx::ROOT,
		own_args: TypeList::EMPTY,
	};
}

/// A resolved `func name<...>(params) -> Result { ... }` — covers an
/// `Item::Function`, with or without its body, and an `import` block's
/// function, which share one `FunctionSignature` shape in the AST and so
/// share one resolved shape here too. No name/identity fields:
/// unlike `AliasSignature`, nothing needs to display a function's name
/// from just this struct — the one place that will (diagnostics, once
/// bodies exist) already has the `SignatureQuery` to look the name up from `decls`.
pub struct FunctionSignature {
	/// The signature's scope scope, including enclosing impl/trait frames.
	/// Without own parameters this is the parent's scope. Bounds remain in
	/// the registry's parameter table; body assumptions use this same scope.
	pub generic_params: GenericFrameIdx,
	/// The parameter types as written, `self` included: a run of the
	/// interner's lists, which the function's `Call::Args` tuple is built
	/// from.
	param_types: TypeList,
	/// `TypeIndex::UNIT` when the source omits `-> Result`. For a borrowed
	/// result, `-> &{p} T`, the content type `T`.
	return_type: TypeIndex,
	/// `-> &{p} T` or `-> &mut{p} T`: whether the result is owned, borrows an
	/// origin, or had an invalid borrow declaration that was already reported.
	result_ownership: ResultOwnership,
}

/// Whether a function's result is owned, borrows an origin, or had an invalid
/// result borrow declaration that was already reported.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum ResultOwnership {
	Owned,
	Borrowed(ResultBorrow),
	Error,
}

/// What a function's result borrows: one of its borrowing parameters, in a
/// mode no stronger than the parameter's, or static data, shared
/// (`notes/borrow-bindings.md`, 5.1). The origin stands for the parameter's
/// whole value, and for a pointer, the memory reached through it.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub struct ResultBorrow {
	pub mode: BorrowMode,
	pub origin: ResultOrigin,
}

/// The origin a result names.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum ResultOrigin {
	/// The parameter at this position, `self` included.
	Parameter(ParamIdx),
	/// `&{static}`: data in a memory's data segment, which every evaluation
	/// of a literal or `static::<M>` reaches and nothing ends.
	Static,
}

impl FunctionSignature {
	pub fn param_types(&self) -> FrameTypeList {
		FrameTypeList::new(self.generic_params, self.param_types)
	}

	pub fn return_type(&self) -> FrameType {
		FrameType::new(self.generic_params, self.return_type)
	}

	pub fn result_ownership(&self) -> ResultOwnership {
		self.result_ownership
	}

	pub fn result_borrow(&self) -> Option<ResultBorrow> {
		match self.result_ownership {
			ResultOwnership::Borrowed(borrow) => Some(borrow),
			ResultOwnership::Owned | ResultOwnership::Error => None,
		}
	}
}

/// Field *types* only — names/dedup/lookup already settled in
/// `decls::StructDecl`, index-aligned with whichever `StructFields` variant
/// that struct has, so record vs. tuple doesn't need re-deriving here.
pub struct StructSignature {
	/// See `AliasSignature::generic_params`.
	pub generic_params: GenericFrameIdx,
	/// The field types as written, in declaration order: a run of the
	/// interner's lists, like a function's `param_types`.
	field_types: TypeList,
}

impl StructSignature {
	pub fn field_types(&self) -> FrameTypeList {
		FrameTypeList::new(self.generic_params, self.field_types)
	}
}

/// The repr every variant's value is held in. A variant is a constant
/// (`decls::EnumDecl::variants`), so its value is the constant query's, checked
/// after construction. `TypeIndex::ERROR` if `repr` was missing, resolved to
/// a non-integer type or is several fields — each already diagnosed once,
/// here, when that happened.
pub struct EnumSignature {
	pub repr: TypeIndex,
	/// The repr's fields' types as written, in declaration order, as
	/// `StructSignature::field_types` (`decls::EnumDecl::fields`): the one
	/// field's is `repr`.
	pub field_types: TypeList,
}

/// Resolved member types only — identity (the backing trait, the
/// pre-allocated synthetic impl slots) already lives in `decls::TypeSetDef`.
/// Index-aligned with the written member list; an invalid member (not a
/// legal `impl` target) still gets a slot here, carrying `TypeIndex::ERROR`,
/// same reasoning as a duplicate struct field still getting its own slot.
pub struct TypeSetSignature {
	pub(super) members: Box<[TypeIndex]>,
}

/// A `const`'s resolved type — covers both a free top-level `const` and a
/// trait/impl associated const, which share one shape the same reason
/// `FunctionSignature` covers both a free function and a method. No default
/// value here yet: evaluating one needs constant-expression evaluation,
/// which doesn't exist in this architecture yet (see `EnumSignature::repr`,
/// deferred for the identical reason).
pub struct ConstantSignature {
	ty: TypeIndex,
	/// The type scope the constant is declared in, where its type and
	/// initializer are read.
	pub generic_params: GenericFrameIdx,
}

impl ConstantSignature {
	pub fn ty(&self) -> FrameType {
		FrameType::new(self.generic_params, self.ty)
	}
}

/// The resolved header of `impl<...> Target { ... }`. Member signatures are
/// separate queries; names and identities already live in `decls.rs`.
pub struct InherentImplSignature {
	/// See `AliasSignature::generic_params`.
	pub generic_params: GenericFrameIdx,
	target: TypeIndex,
}

impl InherentImplSignature {
	pub fn target(&self) -> FrameType {
		FrameType::new(self.generic_params, self.target)
	}
}

/// The resolved header of `impl<...> Target: Trait { ... }`.
pub struct TraitImplSignature {
	/// See `AliasSignature::generic_params`.
	pub generic_params: GenericFrameIdx,
	/// Applied package arguments of the implemented trait (empty when the trait
	/// is in an unparameterized package).
	pub trait_args: TypeList,
	target: TypeIndex,
}

impl TraitImplSignature {
	pub fn target(&self) -> FrameType {
		FrameType::new(self.generic_params, self.target)
	}
}

/// A segment's type arguments bound to its parameters, by slot: what each
/// was written as and the type it resolved to, `None` for one left out.
pub(super) struct BoundTypeArgs {
	pub(super) written: SmallVec<[Option<ast::GenericArgument>; 4]>,
	pub(super) types: SmallVec<[Option<TypeIndex>; 4]>,
}

/// What a written `_` (or an omitted slot type) resolves to. Only a body owns
/// an `InferenceTable`, so signature resolution — a query that runs before
/// and independently of any body — always passes `Reject`.
///
/// Threaded by `&mut` so one resolution can hand it to many nested lookups;
/// the variant itself never changes, only the body's table does.
pub(super) enum InferPolicy<'a> {
	/// Allocate a fresh `InferVar` in this body's table.
	Infer(&'a mut InferenceTable),
	/// Report it: the type must be written.
	Reject,
}

/// A resolved export target, indexed in the corresponding definition arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportedItem {
	Function(FunctionIdx),
	Global(GlobalIdx),
	Memory(MemoryIdx),
}

impl Semantics {
	/// `package`'s parameter frame (`GenericFrameOwner::Package`), or
	/// `GenericFrameIdx::ROOT` when `package` declares no parameters.
	#[inline]
	pub fn package_frame(&self, package: PackageId) -> GenericFrameIdx {
		self.packages[package.as_usize()].generic_params
	}

	/// `package`'s own parameters as its items' leading arguments, read
	/// inside it; empty when it declares none.
	#[inline]
	pub(super) fn package_args(&self, package: PackageId) -> TypeList {
		self.packages[package.as_usize()].own_args
	}

	/// `trait_index` read in its own package, with that package's own
	/// parameters: the trait as its declaration and that package's bodies
	/// name it.
	pub(super) fn own_trait_ref(&self, trait_index: TraitIdx) -> TraitRef {
		let package = self.decls.package_id(trait_index.loc(&self.decls));
		TraitRef {
			trait_index,
			args: self.package_args(package),
		}
	}

	/// Composes the package arguments for an item in `target_pkg` reached
	/// through `instances` (outermost first). Returns empty when `target_pkg`
	/// declares no parameters, and `target_pkg`'s own rigid identity arguments
	/// when `instances` is empty (same-package reference).
	pub(super) fn compose_package_args(
		&mut self,
		instances: &[PackageInstanceIdx],
		target_pkg: PackageId,
	) -> SmallVec<[TypeIndex; 4]> {
		let target_frame = self.package_frame(target_pkg);
		if target_frame == GenericFrameIdx::ROOT {
			return SmallVec::new();
		}
		if instances.is_empty() {
			return self.generic_frames.identity_args(target_frame).into();
		}
		let mut current_args: SmallVec<[TypeIndex; 4]> = SmallVec::new();
		let mut current_frame = GenericFrameIdx::ROOT;
		for &inst in instances {
			let raw = self.package_instance_args[usize::from(inst)];
			let next_args = if current_frame == GenericFrameIdx::ROOT
				|| current_args.is_empty()
			{
				self.types.list(raw).into()
			} else {
				let mut substituted = SmallVec::with_capacity(raw.len());
				for index in 0..raw.len() {
					// Substitution may grow the list arena; retain only the
					// handle and copy one element before each recursive call.
					let ty = self.types.list(raw)[index];
					substituted.push(self.substitute_type(
						ty,
						current_frame,
						&current_args,
					));
				}
				substituted
			};
			let decl =
				&self.decls.namespaces.package_instances()[usize::from(inst)];
			current_frame = decl
				.package()
				.map_or(GenericFrameIdx::ROOT, |pkg| self.package_frame(pkg));
			current_args = next_args;
		}
		let expected = self.generic_frames.params(target_frame).len();
		if current_args.len() != expected {
			return smallvec::smallvec![TypeIndex::ERROR; expected];
		}
		current_args
	}

	/// Convenience wrapper around [`collect_package_instances`] +
	/// [`Self::compose_package_args`] for a written path.
	/// The trait `segments` name in a qualified path's `<T as Trait>`, as
	/// that path reaches it: with the package arguments of the instance it
	/// goes through.
	pub(super) fn qualified_trait_ref(
		&mut self,
		accessor: Scope,
		segments: &[ast::PathSegment],
		trait_index: TraitIdx,
	) -> TraitRef {
		let package = self.decls.package_id(trait_index.loc(&self.decls));
		let args = self.compose_path_package_args(accessor, segments, package);
		TraitRef {
			trait_index,
			args: self.types.push_list(&args),
		}
	}

	pub(super) fn compose_path_package_args(
		&mut self,
		accessor: Scope,
		segments: &[ast::PathSegment],
		target_pkg: PackageId,
	) -> SmallVec<[TypeIndex; 4]> {
		if self.package_frame(target_pkg) == GenericFrameIdx::ROOT {
			return SmallVec::new();
		}
		let instances =
			collect_package_instances(&self.decls, accessor, segments);
		self.compose_package_args(&instances, target_pkg)
	}

	/// The namespace in which a body's names and field accesses are checked.
	pub fn body_scope(&self, owner: BodyOwner) -> Scope {
		self.owner_scope(owner).namespace
	}

	/// Decides what building a constant's body left undecided.
	pub(super) fn decide_obligations(
		&mut self,
		strings: &StringInterner,
		const_index: ConstIdx,
	) {
		let Some(obligations) = self.const_obligations.remove(&const_index)
		else {
			return;
		};
		let ConstBody::Built(index) =
			self.const_bodies[usize::from(const_index)]
		else {
			unreachable!("a constant with obligations has a built body")
		};
		let mut body = std::mem::take(&mut self.bodies[usize::from(index)]);
		let scope = self.owner_scope(BodyOwner::Const(const_index));
		let env = self.assumption_envs.normalized(scope.generic_frame);
		BodyContext::new(self, strings, &mut body, scope, env)
			.decide(&obligations);
		self.bodies[usize::from(index)] = body;
	}

	/// The scope `owner`'s body is written in: the scope its declaration is
	/// in, and its own type parameters (a function's, a constant's: a
	/// variant's are the root's, an associated constant's its impl's or
	/// trait's; a global has none).
	pub(super) fn owner_scope(&self, owner: BodyOwner) -> LexicalScope {
		let (loc, frame) = match owner {
			BodyOwner::Function(index) => (
				self.decls.functions[usize::from(index)].loc,
				self.functions[usize::from(index)].generic_params,
			),
			BodyOwner::Const(index) => (
				self.decls.constants[usize::from(index)].loc,
				self.constants[usize::from(index)].generic_params,
			),
			BodyOwner::Global(index) => {
				let loc = self.decls.globals[usize::from(index)].loc;
				(loc, self.package_frame(self.decls.package_id(loc)))
			}
		};
		LexicalScope {
			file_id: self.decls.file_id(loc),
			namespace: self.decls.scope(loc),
			generic_frame: frame,
		}
	}

	/// All declaration signatures are available; only the selected crate's entries remain.
	fn resolve_exports(
		&mut self,
		strings: &StringInterner,
		asts: &[ast::AST],
	) -> FxHashMap<SymbolU32, ExportedItem> {
		let mut exports = FxHashMap::with_capacity_and_hasher(
			self.decls.exports.len(),
			Default::default(),
		);
		for (&external_name, source) in &self.decls.exports {
			let file_id = source.external_span.file_id;
			let reference = SourceSpan::new(file_id, source.name.span);
			let segments = [ast::PathSegment::new(source.name)];
			let Ok(key) = PathResolver::new(
				&mut self.diagnostics,
				&mut self.resolutions,
				strings,
				&self.decls,
				asts,
			)
			.resolve_definition(
				file_id,
				source.namespace,
				&segments,
			) else {
				continue;
			};
			let kind = key.symbol_kind(&self.decls);
			let item = match kind {
				DeclKind::Function(index)
					if self.functions[usize::from(index)].generic_params
						== GenericFrameIdx::ROOT =>
				{
					ExportedItem::Function(index)
				}
				DeclKind::Global(index) => ExportedItem::Global(index),
				DeclKind::Memory(index) => ExportedItem::Memory(index),
				_ => {
					let name = strings.resolve(source.name.inner).unwrap();
					let mut diagnostic = Diagnostic::error()
						.with_code(DiagnosticCode::CannotExportItem.code())
						.with_message(format!("cannot export `{name}`"))
						.with_label(reference.primary_label());
					if matches!(kind, DeclKind::Function(_)) {
						diagnostic = diagnostic.with_note("generic functions require a concrete wrapper before they can be exported");
					} else {
						diagnostic = diagnostic.with_note(
							"only functions, globals, and memories can be exported",
						);
					}
					self.diagnostics.push(diagnostic);
					continue;
				}
			};
			exports.insert(external_name, item);
		}
		exports
	}
}

/// Where a `SignatureQuery`'s data actually lives — one arena per item kind
/// `ensure_signature` can be asked about. `Trait`/`TraitImpl`/`InherentImpl`/
/// `Struct` and the other item kinds use indices allocated in `decls.rs`
/// and keep resolved data in index-aligned slots here.
#[derive(Clone, Copy)]
#[expect(
	dead_code,
	reason = "most locations repeat their query's own index; tests check that"
)]
pub enum SignatureLocation {
	Trait(TraitIdx),
	TraitImpl(TraitImplIdx),
	InherentImpl(InherentImplIdx),
	Struct(StructIdx),
	Enum(EnumIdx),
	TypeSet(TypesetIdx),
	Alias(AliasIdx),
	Function(FunctionIdx),
	Constant(ConstIdx),
	Memory(MemoryIdx),
	Global(GlobalIdx),
	PackageParam(PackageParamIdx),
	PackageInstance(PackageInstanceIdx),
}

/// What `ensure_signature` found. `Cycle` is never stored anywhere — it's a
/// transient signal for whichever call is re-entering a query still
/// `InProgress` further down the stack; that caller reports the cycle once
/// (using `query_stack` to know what closed the loop) and substitutes
/// `TypeIndex::ERROR`, then keeps going. Every item in the cycle still
/// reaches its own `Done` normally.
///
/// `#[must_use]`: a bare `self.ensure_signature(..);` silently throwing away
/// the result is always a mistake — either the caller wants the resolved
/// `SignatureLocation` (and has to handle `Cycle`/`CycleReported` to get
/// one safely) or it only wants the forcing side effect and should say so
/// with an explicit `let _ = ..`, the way `TraitFunction`/`TraitConst`
/// already do (with a comment proving why `Cycle` can't actually happen for
/// that particular call).
#[must_use]
pub(super) enum SignatureStatus {
	/// Structural signature data is available at this location. Deferred
	/// checks may still be awaiting facts; this is not a completed proof.
	Available(SignatureLocation),
	/// Still being computed; the first re-entry has already been reported.
	CycleReported,
	/// The first re-entry into this unfinished signature.
	Cycle,
}

/// The lifecycle of one declaration's signature construction. Reentry into
/// construction reports a cycle once. Checks are not part of this lifecycle:
/// requirements are recorded during construction and solved afterwards by
/// `check_declaration`.
#[derive(Clone, Copy)]
enum QueryState {
	Pending,
	InProgress,
	/// Still `InProgress` — this query's own execution hasn't actually
	/// finished — but a cycle closing back through it has already been
	/// reported once. See the enum's own doc comment.
	CycleReported,
	Resolved(SignatureLocation),
}

/// `ast_index` is this `SignatureQuery`'s position in `SemanticsBuilder::entries`
/// — set once, at construction, from `decls.rs`'s parse-order record, so
/// `ensure_signature` never needs a second lookup to find the AST it's
/// supposed to resolve.
///
/// Keyed directly by `SignatureQuery` (`query_state: FxHashMap<SignatureQuery, QueryEntry>`
/// below) rather than through a `QueryKind`-tagged wrapper: signature
/// resolution is the only query this engine runs — a body doesn't get one
/// of its own, since (unlike a signature) it can't depend on anything that
/// could loop back through it, so it has nothing to force demand-driven or
/// detect a cycle in. Reintroduce the wrapper if a second kind that
/// genuinely needs this same state machine ever materializes; until then
/// it's speculative indirection with nothing to distinguish.
struct QueryEntry {
	ast_index: u32,
	state: QueryState,
	/// What the signature requires and construction could not decide: its run
	/// of `SemanticsBuilder::obligations`, checked once every signature exists.
	obligations: Range<u32>,
}

/// What a caller passes to `ensure_signature` — also pushed as-is onto
/// `query_stack` as that in-progress query's own frame. `requested_at` is
/// the span of the reference that demanded `query`; `None` only for a
/// top-level, non-reference demand (the per-`SignatureQuery` driver loop) —
/// `resolve_type` always supplies `Some` when it recurses because of a
/// written reference.
#[derive(Clone, Copy)]
pub(super) struct QueryInfo {
	pub(super) query: SignatureQuery,
	pub(super) requested_at: Option<SourceSpan>,
}

/// Builds `Semantics` from the AST: computes each declaration's signature on
/// demand, then checks what the signatures and the bodies require (`build`).
/// It is the only part of checking that holds syntax, and it is dropped once
/// `build` returns; nothing after it reads the AST. A sibling of `Semantics`,
/// not a wrapper: its operations take it as `sema`, so a body being built
/// holds both as disjoint borrows (`BodyBuilder`).
pub(super) struct SemanticsBuilder<'ast> {
	/// Source text, for literals whose value is read from their span.
	pub(super) files: &'ast Files,
	/// Each file's syntax tree, by its id ([`crate::vfs::CompilationUnit::asts`]), where
	/// a declaration's written types are read.
	pub(super) asts: &'ast [ast::AST],
	/// The only interning checking does is a string literal's contents.
	pub(super) strings: &'ast mut StringInterner,
	/// The prescan's declarations, in parse order (`Declarations::build`).
	entries: &'ast [AstEntry],
	query_state: FxHashMap<SignatureQuery, QueryEntry>,
	/// In-progress queries, in call order.
	query_stack: Vec<QueryInfo>,
	/// Every declaration's obligations, one contiguous run per declaration
	/// (`QueryEntry::obligations`).
	obligations: Vec<TypeObligation>,
	/// Each package's parameter-frame obligations, indexed by `PackageId`.
	package_obligations: Vec<Range<u32>>,
	/// Reusable per-body scratch buffers recycled across every body check.
	pub(super) body_scratch: BodyScratch,
}

/// Where code is written: the file its spans are in, the namespace its
/// names resolve from, and the generic frame its parameters come from. A
/// lowering entering a new frame narrows `generic_frame`. What the code may
/// assume is not part of it: construction reads the frame's written env,
/// body checking the env its caller chose.
#[derive(Clone, Copy)]
pub(super) struct LexicalScope {
	pub(super) file_id: FileId,
	pub(super) namespace: Scope,
	pub(super) generic_frame: GenericFrameIdx,
}

#[derive(Clone, Copy)]
enum BoundSubject {
	/// A trait's or typeset's `Self`, whose frame's env holds its clauses.
	Scope(GenericFrameIdx),
	Assoc(AliasIdx),
	/// A type a declaration gives and claims bounds of (a type alias's
	/// target): proven, never assumed, so published nowhere.
	Claim,
}

/// What the program's declarations mean: every type, signature, checked body,
/// constant value and export, and the queries that answer what they imply
/// (normalization, impl selection, evaluation). It holds no syntax; it is
/// built by `SemanticsBuilder` and stays live afterwards. See the module doc;
/// there is no separate finished form.
pub struct Semantics {
	/// Exact numeric literals, owned independently of syntax and source files.
	pub(super) numbers: NumberStorage,
	pub(super) diagnostics: Vec<Diagnostic<FileId>>,
	/// Every written name resolved so far; see `resolutions.rs`.
	pub resolutions: NameResolutions,
	/// The engine's state; its queries are `Semantics`' methods, so that one
	/// can re-enter body checking.
	pub(super) solver: Solver,

	pub decls: Declarations,
	/// Complete lexical trait sets, independent of namespace storage.
	pub(super) trait_scopes: TraitScopes,
	/// Built before the signature sweep and never mutated by its queries.
	pub(super) impl_dispatch: ImplDispatch,
	/// The trait and method each overloadable operator dispatches through.
	pub(super) operators: OperatorTraits,

	// The resolved data below is read across the sibling TIR modules.
	pub types: TypeInterner,
	pub(super) source_clauses: SourceClauseArena,
	/// What each parameter and associated declaration assumes, flat
	/// (`PublishedClauses`).
	pub(super) clauses: ClauseArena,
	pub generic_frames: GenericFrameArena,
	/// What each scope's bounds state (`clauses::AssumptionEnvArena`), kept apart
	/// from the frames' identities in `generic_frames`. Grown once per frame,
	/// right after `push_param_frame` created it.
	pub(super) assumption_envs: AssumptionEnvArena,
	/// Every use's generic arguments, with where each is given.
	pub generic_args: GenericArgArena,
	/// Every alias's signature, `None` until its query fills it; a trait's
	/// declaration publishes its clauses before its default is resolved.
	pub aliases: Vec<Option<AliasSignature>>,
	pub traits: Vec<TraitSignature>,
	pub structs: Vec<StructSignature>,
	pub enums: Vec<EnumSignature>,
	pub(super) typesets: Vec<TypeSetSignature>,
	pub functions: Vec<FunctionSignature>,
	pub constants: Vec<ConstantSignature>,
	/// Every checked body: function blocks, constant and global
	/// initializers. Each owner's table holds the index of its own (a
	/// `BodyOwner` column beside it, for the reverse lookup the LSP will
	/// want, could be added when something needs it).
	pub(super) bodies: Vec<Body>,
	/// Per-body ownership and borrow graphs, parallel to `bodies`.
	pub(super) body_ownership: Vec<Option<BorrowGraph>>,
	/// Each constant's checked initializer, by `ConstIdx`; all built before
	/// anything evaluates (`build_constant_bodies`). A trait constant without
	/// a default has none.
	pub(super) const_bodies: Vec<ConstBody>,
	/// What building a constant's body left undecided, until it is checked
	/// (`check_constant`). A constant with nothing pending has no entry.
	pub(super) const_obligations: FxHashMap<ConstIdx, Obligations>,
	/// Each function's implementation, by `FunctionIdx`. Source blocks are
	/// checked during the body phase; imports and compiler-provided core
	/// operations are bound at construction, independently of query readiness.
	pub(super) function_implementations: Vec<FunctionImplementation>,
	/// Each global's checked initializer, by `GlobalIdx`; `None` for an
	/// imported one.
	pub(super) global_bodies: Vec<Option<BodyIdx>>,
	/// Each global's initial value, evaluated at compile time; `None` until
	/// its body is checked and evaluated, and for an imported global or one
	/// whose evaluation failed (reported).
	pub(super) global_values: Vec<Option<super::eval::ConstValue>>,
	pub inherent_impls: Vec<Option<InherentImplSignature>>,
	pub trait_impls: Vec<Option<TraitImplSignature>>,
	/// Each package's parameters, indexed by `PackageId`.
	pub packages: Vec<PackageSignature>,
	/// Resolved default for each `PackageParamIdx` (`None` when the parameter
	/// has no default, or `Some(TypeIndex)` resolved in the parameter's own
	/// package frame).
	pub package_param_defaults: Vec<Option<TypeIndex>>,
	/// Resolved arguments for each `PackageInstanceIdx`, in the target
	/// package's `GenericFrame` slot order. Empty for unparameterized packages,
	/// unknown dependencies, and self-instances.
	pub package_instance_args: Vec<TypeList>,
	/// Resolved, exportable targets keyed by decoded external name; filled by `SemanticsBuilder::build`.
	pub(super) exports: FxHashMap<SymbolU32, ExportedItem>,
}

/// A type parameter's own bound, as written after it.
fn param_bound(param: &ast::GenericParam) -> Option<ast::BoundId> {
	match *param {
		ast::GenericParam::Type { bounds, .. } => bounds,
		ast::GenericParam::Const { .. } => None,
	}
}

/// The bounds an item's header writes on one subject: a parameter's own
/// and the `where` predicates' on it, merged.
struct WrittenBound {
	subject: TypeIndex,
	bounds: SmallVec<[ast::BoundId; 1]>,
}

impl Semantics {
	/// Substitute the flat arguments of `frame` into a type. The arguments
	/// must cover every parameter on its chain. This preserves projections;
	/// reducing them is a separate normalization query.
	pub fn substitute_type(
		&mut self,
		ty: TypeIndex,
		frame: GenericFrameIdx,
		args: &[TypeIndex],
	) -> TypeIndex {
		self.types.substitute(
			ty,
			super::types::Substitution {
				frames: &self.generic_frames,
				frame,
				args,
			},
		)
	}

	/// `ty` with `args` for the parameters of its frame's chain, every one
	/// of them.
	pub fn instantiate(
		&mut self,
		ty: FrameType,
		args: &[TypeIndex],
	) -> TypeIndex {
		self.types.instantiate(ty, &self.generic_frames, args)
	}

	/// Reduce a type using the assumptions of a body's owner. The query
	/// emits no diagnostic; an unavailable normalization has no answer.
	pub fn normalize_in_body(
		&mut self,
		strings: &StringInterner,
		owner: BodyOwner,
		ty: TypeIndex,
	) -> Option<TypeIndex> {
		let scope = self.owner_scope(owner);
		self.normalize(
			strings,
			self.assumption_envs.normalized(scope.generic_frame),
			ty,
			super::solver::NormalizationDepth::Deep,
			RewriteMode::Types,
		)
		.ok()
	}

	/// Every diagnostic checking and lowering reported, in the order they
	/// were found.
	pub fn diagnostics(&self) -> &[Diagnostic<FileId>] {
		&self.diagnostics
	}

	/// The trait an impl implements, if its written trait name resolved.
	pub fn trait_impl_trait(&self, index: TraitImplIdx) -> Option<TraitIdx> {
		self.impl_dispatch
			.trait_header(index)
			.trait_decl
			.map(|t| t.inner)
	}

	/// The declaration an inherent impl is written for, if its written
	/// target resolved.
	pub fn inherent_impl_target(
		&self,
		index: InherentImplIdx,
	) -> Option<ItemLoc> {
		self.impl_dispatch.inherent_target(index).map(|t| t.inner)
	}

	/// The declaration a trait impl is for: the one its written target
	/// names, if it resolved, or the declaration that generated it (a
	/// function's, a memory's or a global's own impls).
	pub fn trait_impl_target(&self, index: TraitImplIdx) -> Option<ItemLoc> {
		self.impl_dispatch
			.trait_header(index)
			.target
			.map(|t| t.inner)
	}

	/// The trait or impl `item` is a member of: a function's, a
	/// constant's or an associated type's. `Free` for anything else, an
	/// enum's variant included.
	pub fn member_owner(&self, item: ItemLoc) -> MemberOwner {
		let decls = &self.decls;
		match item.symbol_kind(decls) {
			DeclKind::Function(index) => {
				decls.functions[usize::from(index)].owner
			}
			DeclKind::Const(index) | DeclKind::EnumVariant(index) => {
				decls.constants[usize::from(index)].owner
			}
			DeclKind::AssocType(index) => {
				decls.aliases[usize::from(index)].owner
			}
			_ => MemberOwner::Free,
		}
	}

	/// The path to `item` from its package's root. `None` only for a member
	/// of an impl whose written target did not resolve, which is already
	/// reported: no path names it.
	///
	/// A row is reached through the namespace it is in (a module, an enum,
	/// an import block), and a member through its trait or through the
	/// declaration its impl is for: a member's row is in the table of the
	/// scope its trait or impl is written in, which is not the way to it.
	pub fn item_path(&self, item: ItemLoc) -> Option<ItemPath> {
		let decls = &self.decls;
		// The members passed through, innermost first, down to the
		// declaration a namespace holds.
		let mut members = vec![item];
		loop {
			let owner = match self.member_owner(*members.last().unwrap()) {
				MemberOwner::Trait(index) => {
					decls.traits[usize::from(index)].loc
				}
				MemberOwner::InherentImpl(index) => {
					self.inherent_impl_target(index)?
				}
				MemberOwner::TraitImpl(index) => {
					self.trait_impl_target(index)?
				}
				MemberOwner::Free => break,
			};
			members.push(owner);
		}
		let mut path = decls.declared_path(members.pop().unwrap());
		path.steps.extend(members.into_iter().rev());
		Some(path)
	}

	pub(super) fn new(
		decls: Declarations,
		impl_dispatch: ImplDispatch,
		diagnostics: Vec<Diagnostic<FileId>>,
		resolutions: NameResolutions,
		strings: &StringInterner,
	) -> Self {
		let operators = OperatorTraits::new(&decls, strings);
		let function_implementations = decls
			.functions
			.iter()
			.map(|_| FunctionImplementation::Declaration)
			.collect();
		Self {
			numbers: NumberStorage::default(),
			diagnostics,
			resolutions,
			operators,
			solver: Solver::new(decls.constants.len(), decls.structs.len()),
			types: TypeInterner::new(
				decls.intrinsics.bool.expect("core declares `Bool`"),
				decls.intrinsics.char.expect("core declares `Char`"),
			),
			source_clauses: SourceClauseArena::default(),
			clauses: ClauseArena::default(),
			generic_frames: GenericFrameArena::new(),
			assumption_envs: AssumptionEnvArena::new(),
			generic_args: GenericArgArena::default(),
			aliases: decls.aliases.iter().map(|_| None).collect(),
			traits: decls
				.traits
				.iter()
				.map(|_| TraitSignature {
					generic_params: GenericFrameIdx::ROOT,
				})
				.collect(),
			structs: decls
				.structs
				.iter()
				.map(|_| StructSignature {
					generic_params: GenericFrameIdx::ROOT,
					field_types: TypeList::EMPTY,
				})
				.collect(),
			enums: decls
				.enums
				.iter()
				.map(|_| EnumSignature {
					repr: TypeIndex::ERROR,
					field_types: TypeList::EMPTY,
				})
				.collect(),
			typesets: decls
				.typesets
				.iter()
				.map(|_| TypeSetSignature {
					members: Box::default(),
				})
				.collect(),
			functions: decls
				.functions
				.iter()
				.map(|_| FunctionSignature {
					generic_params: GenericFrameIdx::ROOT,
					param_types: TypeList::EMPTY,
					return_type: TypeIndex::ERROR,
					result_ownership: ResultOwnership::Owned,
				})
				.collect(),
			constants: decls
				.constants
				.iter()
				.map(|_| ConstantSignature {
					ty: TypeIndex::ERROR,
					generic_params: GenericFrameIdx::ROOT,
				})
				.collect(),
			const_bodies: decls
				.constants
				.iter()
				.map(|_| ConstBody::NotBuilt)
				.collect(),
			const_obligations: FxHashMap::default(),
			function_implementations,
			global_bodies: decls.globals.iter().map(|_| None).collect(),
			bodies: Vec::new(),
			body_ownership: Vec::new(),
			global_values: decls.globals.iter().map(|_| None).collect(),
			inherent_impls: decls.inherent_impls.iter().map(|_| None).collect(),
			trait_impls: decls.trait_impls.iter().map(|_| None).collect(),
			packages: decls
				.package_param_lists
				.iter()
				.map(|_| PackageSignature::UNPARAMETERIZED)
				.collect(),
			package_param_defaults: decls
				.package_params
				.iter()
				.map(|_| None)
				.collect(),
			package_instance_args: decls
				.namespaces
				.package_instances()
				.iter()
				.map(|_| TypeList::EMPTY)
				.collect(),
			exports: FxHashMap::default(),
			impl_dispatch,
			trait_scopes: TraitScopes::new(&decls),
			decls,
		}
	}

	/// What `Self` means inside an impl: the impl's target, found through the
	/// frame every impl owns. `None` outside an impl, and in the impl's own
	/// header, whose target is what `Self` would name.
	pub(super) fn resolve_impl_self(
		&self,
		frame: GenericFrameIdx,
	) -> Option<(ImplKind, TypeIndex)> {
		let impl_kind = self.generic_frames.enclosing_impl(frame)?;
		let target = match impl_kind {
			ImplKind::Inherent(index) => {
				self.inherent_impls[usize::from(index)].as_ref()?.target
			}
			ImplKind::Trait(index) => {
				self.trait_impls[usize::from(index)].as_ref()?.target
			}
		};
		Some((impl_kind, target))
	}

	/// Type arguments written on an impl's `Self`, which already names the
	/// target with its arguments: the target is shown, and a struct's own
	/// name suggested for writing other arguments.
	pub(super) fn report_type_args_on_impl_self(
		&self,
		strings: &StringInterner,
		ast: &ast::AST,
		file_id: FileId,
		segment: &ast::PathSegment,
		impl_kind: ImplKind,
	) -> Diagnostic<FileId> {
		// `Self` resolves only past the impl's header.
		let (impl_file, target_span, target) = match impl_kind {
			ImplKind::Inherent(index) => {
				let decl = &self.decls.inherent_impls[usize::from(index)];
				(
					decl.file_id,
					decl.target_span,
					self.inherent_impls[usize::from(index)]
						.as_ref()
						.unwrap()
						.target,
				)
			}
			ImplKind::Trait(index) => {
				let decl = &self.decls.trait_impls[usize::from(index)];
				(
					decl.file_id,
					decl.target_span,
					self.trait_impls[usize::from(index)]
						.as_ref()
						.unwrap()
						.target,
				)
			}
		};
		let impl_frame = self
			.impl_frame(impl_kind)
			.expect("`Self` resolves past the header");
		let target_name = self
			.type_formatter_in(
				strings,
				self.assumption_envs.written(impl_frame),
			)
			.display_type(target);
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::TypeArgumentsNotAllowed.code())
			.with_message("type arguments are not allowed on `Self`")
			.with_labels(vec![
				SourceSpan::new(file_id, ast.type_args_span(segment))
					.primary_label()
					.with_message(format!(
						"type argument{} not allowed",
						if ast.type_arg_values(segment).len() == 1 {
							""
						} else {
							"s"
						}
					)),
				SourceSpan::new(file_id, segment.ident.span)
					.secondary_label()
					.with_message("not allowed on `Self`"),
				SourceSpan::new(impl_file, target_span)
					.secondary_label()
					.with_message(format!(
						"`Self` is `{target_name}` in this impl"
					)),
			]);
		match self.types.resolve(target) {
			Type::Struct { struct_index, .. } => {
				let name = self.decls.name(*struct_index);
				diagnostic.with_note(format!(
					"to write other type arguments, use the struct's name `{}` instead",
					strings.resolve(name.inner).unwrap()
				))
			}
			_ => diagnostic,
		}
	}

	/// Inherent impl `impl_index`'s arguments when its target matches
	/// `receiver`, deeply normalized, its bounds aside: a member selected by
	/// name proves them at its use.
	pub(super) fn match_inherent_impl_target(
		&self,
		impl_index: InherentImplIdx,
		receiver: TypeIndex,
	) -> Result<Option<ImplArgs>, SolverError> {
		let header = self.inherent_impls[usize::from(impl_index)]
			.as_ref()
			.ok_or(SolverError::Pending)?;
		Ok(self.types.match_impl_target(
			header.target(),
			receiver,
			&self.generic_frames,
		))
	}

	/// A constant's declared type (`ERROR` when missing or unresolved), as
	/// written, and the scope it is written in.
	/// The integer type an enum's variant values are held in, or `ERROR`.
	pub(super) fn enum_repr(&self, enum_index: EnumIdx) -> TypeIndex {
		self.enums[usize::from(enum_index)].repr
	}

	/// An alias's signature; `None` until its query fills it, or, for a
	/// trait's declaration, publishes its clauses.
	pub fn alias(&self, index: AliasIdx) -> Option<&AliasSignature> {
		self.aliases[usize::from(index)].as_ref()
	}

	/// A global's value type, as written; `ERROR` when it is missing.
	pub(super) fn global_value_type(
		&self,
		global_index: GlobalIdx,
	) -> TypeIndex {
		let index = self.decls.globals[usize::from(global_index)]
			.value_assoc_type_index;
		self.alias(index)
			.and_then(|alias| alias.value)
			.unwrap_or(TypeIndex::ERROR)
	}

	/// A typeset's member types.
	pub(super) fn typeset_members(
		&self,
		typeset_index: TypesetIdx,
	) -> &[TypeIndex] {
		&self.typesets[usize::from(typeset_index)].members
	}

	/// Fills a function's synthetic `impl Call` and `impl Function`: generic
	/// over every parameter on the function's chain, with their bounds as
	/// their assumptions. `Args` is the one parameter type (`func(..)`'s
	/// rule), a method's `self` included; `Result` is what the function
	/// returns to Wasm (`call_result`).
	fn resolve_function_impls(
		&mut self,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		function_index: FunctionIdx,
		generic_frame: GenericFrameIdx,
		param_types: TypeList,
		return_type: TypeIndex,
		(args_span, result_span): (Option<TextSpan>, Option<TextSpan>),
	) {
		let function_decl = &self.decls.functions[usize::from(function_index)];
		let function_impls = function_decl.function_impls;
		let params = function_decl.params;
		let name_span = self.decls.item(function_decl.loc).name.span;
		let result = self.call_result(param_types, params, return_type);
		// The tuple is interned over the signature's own list, so nothing is
		// copied; none is the empty tuple, `()`.
		let args = match *self.types.list(param_types) {
			[param] => param,
			_ => self.types.intern(Type::Tuple {
				elements: param_types,
			}),
		};
		// Instantiating `generic_frame` takes an argument for every parameter on
		// its chain, outer first, so a member's type carries its parent's
		// parameters ahead of its own (`Wrap<T>::get<U>` is `get<T, U>`).
		let function_type = self.types.intern_function(
			function_index,
			self.generic_frames.identity_args(generic_frame),
		);
		// Each value is judged as the member's own (`TypeObligation::AssocValue`), so a
		// loop through it (`func f() -> f::Result`) is reported once, here.
		let call_trait = self.decls.intrinsics.call.expect(
			"checked by impls.rs's dispatch pass before any signature is resolved",
		);
		for (provider, value, span) in [
			(function_impls.args_assoc_type_index, args, args_span),
			(function_impls.result_assoc_type_index, result, result_span),
		] {
			if value == TypeIndex::ERROR {
				continue;
			}
			let name = self.decls.name(provider).inner;
			let Some(MemberKind::AssociatedType(declaration)) =
				self.decls.declared_trait_member(call_trait, name)
			else {
				continue;
			};
			obligations.push(TypeObligation::AssocValue {
				member: ImplMember {
					impl_index: function_impls.call_impl_index,
					declaration,
				},
				reference: SourceSpan::new(file_id, span.unwrap_or(name_span)),
			});
		}
		self.aliases[usize::from(function_impls.args_assoc_type_index)] =
			Some(AliasSignature::impl_value(generic_frame, args));
		self.aliases[usize::from(function_impls.result_assoc_type_index)] =
			Some(AliasSignature::impl_value(generic_frame, result));
		for trait_impl_index in [
			function_impls.call_impl_index,
			function_impls.function_impl_index,
		] {
			self.trait_impls[usize::from(trait_impl_index)] =
				Some(TraitImplSignature {
					generic_params: generic_frame,
					trait_args: TypeList::EMPTY,
					target: function_type,
				});
		}
	}

	/// What a function returns to Wasm, its `Call::Result`: the declared
	/// result, then what each `&mut` parameter gives back
	/// (`StackValue::CopyOut`), flattened as Wasm's results are:
	/// `(R, <P1 as StackValue>::CopyOut, ..)::Flat`. A function without
	/// `&mut` parameters returns its declared result. Left as projections for
	/// the solver, so a generic parameter's copy-out is known per instance.
	fn call_result(
		&mut self,
		param_types: TypeList,
		params: super::decls::ParamRange,
		return_type: TypeIndex,
	) -> TypeIndex {
		let intrinsics = &self.decls.intrinsics;
		let (Some(copy_out), Some(flat)) =
			(intrinsics.stack_value_copy_out, intrinsics.stack_value_flat)
		else {
			return return_type;
		};
		let exclusive = BindingMode::Borrowed(BorrowMode::Exclusive);
		let mut results: SmallVec<[TypeIndex; 4]> =
			SmallVec::from_elem(return_type, 1);
		for (at, &mode) in self.decls.params.modes(params).iter().enumerate() {
			if mode == exclusive {
				let param = self.types.list(param_types)[at];
				results.push(self.types.intern_projection(copy_out, param));
			}
		}
		if results.len() == 1 || results.contains(&TypeIndex::ERROR) {
			return return_type;
		}
		let results = self.types.intern_tuple(&results);
		self.types.intern_projection(flat, results)
	}

	/// A constant's body; `None` when it has none (a required trait
	/// constant) or, before `build_constant_bodies`, is not built yet.
	pub(super) fn const_body(&self, const_index: ConstIdx) -> Option<&Body> {
		match self.const_bodies[usize::from(const_index)] {
			ConstBody::Built(body) => Some(self.body(body)),
			ConstBody::NotBuilt | ConstBody::Missing => None,
		}
	}

	pub(super) fn body(&self, body: BodyIdx) -> &Body {
		&self.bodies[usize::from(body)]
	}

	pub fn body_ownership(&self, owner: BodyOwner) -> Option<&BorrowGraph> {
		let idx = match owner {
			BodyOwner::Const(c) => match self.const_bodies[usize::from(c)] {
				ConstBody::Built(b) => Some(b),
				ConstBody::NotBuilt | ConstBody::Missing => None,
			},
			BodyOwner::Function(f) => {
				self.function_implementations[usize::from(f)].body()
			}
			BodyOwner::Global(g) => self.global_bodies[usize::from(g)],
		}?;
		self.body_ownership[usize::from(idx)].as_ref()
	}

	fn push_body(&mut self, body: Body) -> BodyIdx {
		self.bodies.push(body);
		self.body_ownership.push(None);
		BodyIdx::new(u32::try_from(self.bodies.len() - 1).unwrap())
	}

	/// Keeps a constant's built body, and what it left to decide until the
	/// constants it reads are checked (`decide_obligations`).
	fn keep_const_body(
		&mut self,
		const_index: ConstIdx,
		body: Body,
		obligations: Obligations,
	) {
		self.const_bodies[usize::from(const_index)] =
			ConstBody::Built(self.push_body(body));
		if !obligations.is_empty() {
			self.const_obligations.insert(const_index, obligations);
		}
	}

	/// Checks the page limits a memory's `#[memory_limits]` records
	/// (`MemoryDecl::limits`) against what its `Size` can address: each a
	/// count of 64 KiB pages up to 65536 for `u32` and 2^48 for `u64`, and
	/// the minimum no greater than the maximum. Each failure is
	/// `InvalidMemoryLimits`.
	///
	/// What a left-out bound means is codegen's rule: no maximum, and a
	/// minimum of the pages the memory's static data takes.
	fn check_memory_limits(
		&mut self,
		file_id: FileId,
		memory_index: MemoryIdx,
		size: TypeIndex,
	) {
		let limits = self.decls.memories[usize::from(memory_index)].limits;
		// A `Size` that is neither is reported against `PointerSize`.
		let (page_bound, memory): (u64, &str) = match size {
			TypeIndex::U32 => (1 << 16, "a 32-bit memory"),
			TypeIndex::U64 => (1 << 48, "a 64-bit memory"),
			_ => return,
		};
		let mut fits = true;
		for (name, bound) in [
			("min_pages", limits.min_pages),
			("max_pages", limits.max_pages),
		] {
			let Some(pages) = bound else { continue };
			if pages.inner <= page_bound {
				continue;
			}
			fits = false;
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::InvalidMemoryLimits.code())
					.with_message(format!("`{name}` must be a number of pages"))
					.with_label(
						SourceSpan::new(file_id, pages.span)
							.primary_label()
							.with_message(format!(
								"expected an integer from 0 to {page_bound}"
							)),
					)
					.with_note(format!(
						"a page is 64 KiB, and {memory} has at most \
						 {page_bound} of them"
					)),
			);
		}
		if fits
			&& let (Some(min), Some(max)) = (limits.min_pages, limits.max_pages)
			&& min.inner > max.inner
		{
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::InvalidMemoryLimits.code())
					.with_message(format!(
						"the memory's minimum ({} pages) is above its maximum \
						 ({} pages)",
						min.inner, max.inner
					))
					.with_label(
						SourceSpan::new(file_id, min.span).primary_label(),
					)
					.with_label(
						SourceSpan::new(file_id, max.span)
							.secondary_label()
							.with_message("the maximum"),
					),
			);
		}
	}

	/// Fills in a `global` declaration's synthetic `Global` impl (and, for
	/// `global mut`, its `GlobalMut` impl too) once its `Value` type is
	/// already resolved. Shared by `AstNodeRef::Global` and
	/// `AstNodeRef::ImportedGlobal`, which differ only in how they arrive at
	/// `value` — a written global may omit its type and gets diagnosed for
	/// it, an imported one's type is mandatory in the grammar.
	fn resolve_global_signature(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		global_index: GlobalIdx,
		mut_at: Option<TextOffset>,
		value: Spanned<TypeIndex>,
	) -> SignatureLocation {
		let global_decl = &self.decls.globals[usize::from(global_index)];
		let trait_impl_index = global_decl.trait_impl_index;
		let value_assoc_type_index = global_decl.value_assoc_type_index;
		let mut_trait_impl_index = global_decl.mut_trait_impl_index;
		let pkg_frame =
			self.package_frame(self.decls.package_id(global_decl.loc));
		let pkg_args = self.generic_frames.identity_args(pkg_frame).to_vec();

		let global_type = self.types.intern_global(global_index, &pkg_args);

		// `Value`'s constraint lives on `Global`'s own declaration, checked
		// like `Memory::Size` (`resolve_memory_signature`).
		let global_trait = self.decls.intrinsics.global.expect(
			"checked by impls.rs's dispatch pass before any signature is resolved",
		);
		let value_symbol = strings
			.get("Value")
			.expect("interned by synthesize_global_impl during pre-scan");
		let Some(MemberKind::AssociatedType(declared_value_index)) =
			self.decls.declared_trait_member(global_trait, value_symbol)
		else {
			panic!("the core's `Global` trait must declare `type Value`")
		};
		if value.inner != TypeIndex::ERROR {
			self.record_bounds_check(
				obligations,
				pkg_frame,
				BoundRequirements::AssociatedType {
					declaration: declared_value_index,
					trait_index: global_trait,
					receiver: global_type,
					value: value.inner,
				},
				SourceSpan::new(file_id, value.span),
				GenericFrameOwner::Trait(global_trait),
			);
		}

		self.aliases[usize::from(value_assoc_type_index)] =
			Some(AliasSignature::impl_value(pkg_frame, value.inner));

		self.trait_impls[usize::from(trait_impl_index)] =
			Some(TraitImplSignature {
				generic_params: pkg_frame,
				trait_args: TypeList::EMPTY,
				target: global_type,
			});
		if let Some(mut_trait_impl_index) = mut_trait_impl_index {
			debug_assert!(mut_at.is_some());
			self.trait_impls[usize::from(mut_trait_impl_index)] =
				Some(TraitImplSignature {
					generic_params: pkg_frame,
					trait_args: TypeList::EMPTY,
					target: global_type,
				});
		}
		SignatureLocation::Global(global_index)
	}

	/// What a length names is not a constant: a `noun` called `name`.
	pub(super) fn report_length_not_constant(
		&mut self,
		strings: &StringInterner,
		noun: &str,
		name: SymbolU32,
		site: SourceSpan,
	) {
		let name = strings.resolve(name).unwrap();
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::ArrayRepeatCountNotConst.code())
				.with_message(format!(
					"expected a constant, found {noun} `{name}`"
				))
				.with_label(site.primary_label())
				.with_note("an array's length is a constant"),
		);
	}

	/// The array `length` written at `site` is a non-negative integer `size`
	/// holds (`TypeObligation::LengthFits`): `u64` for an array in no memory, its
	/// memory's `Size` for one a pointer holds. Nothing for `_` or a length
	/// already reported.
	fn record_length(
		&self,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		size: TypeIndex,
		length: TypeIndex,
		site: SourceSpan,
	) {
		if !self.types.has_infer_var(length) && length != TypeIndex::ERROR {
			obligations.push(TypeObligation::LengthFits {
				frame: scope.generic_frame,
				length,
				size,
				reference: site,
			});
		}
	}

	/// `memory`'s `Size`, `<memory as Memory>::Size`, as written; `None`
	/// when the core declares no `Memory`.
	pub(super) fn memory_size(
		&mut self,
		memory: TypeIndex,
	) -> Option<TypeIndex> {
		let size = self.decls.intrinsics.memory_size?;
		Some(self.types.intern_projection(size, memory))
	}

	/// Records that `ty`, written or made at `span`, is held by value.
	fn record_value_type(
		&mut self,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		ty: TypeIndex,
		span: TextSpan,
	) {
		if ty != TypeIndex::ERROR {
			obligations.push(TypeObligation::ValueType {
				frame: scope.generic_frame,
				ty,
				reference: SourceSpan::new(scope.file_id, span),
			});
		}
	}

	/// Whether `ty` represents a compile-time constant (a literal value, a
	/// reference to a constant/variant/associated constant, or a constant
	/// generic parameter) rather than a type.
	pub(super) fn is_constant_type(&self, ty: TypeIndex) -> bool {
		matches!(
			self.types.resolve(ty),
			Type::IntValue { .. } | Type::ConstRef { .. }
		) || self.types.const_param_type(ty).is_some()
	}

	/// Resolves a bound's own path to the trait it names — shared between a
	/// bare `Trait` bound and `WithBindings`'s left-hand `Trait` part.
	/// `None` if the path failed to resolve to a real trait; already
	/// diagnosed either way, by `resolve_path` itself or by the "expected a
	/// trait" report below.
	pub(super) fn resolve_trait_bound_path(
		&mut self,
		strings: &StringInterner,
		asts: &[ast::AST],
		file_id: FileId,
		namespace: Scope,
		segments: &[ast::PathSegment],
	) -> Option<TraitIdx> {
		let loc = PathResolver::new(
			&mut self.diagnostics,
			&mut self.resolutions,
			strings,
			&self.decls,
			asts,
		)
		.resolve_definition(file_id, namespace, segments)
		.ok()?;
		match loc.symbol_kind(&self.decls) {
			DeclKind::Trait(trait_index) => Some(trait_index),
			// A `typeset` bound resolves to its own compiler-generated
			// trait — `typeset_index` (and, through it, `trait_index`) is
			// Phase 1 data, read straight off `decls.rs`'s own output. No
			// forcing needed here for the same reason the `Trait` arm just
			// above doesn't force anything either — see `ast_node`'s own
			// doc comment: this function only answers "which item does
			// this name refer to," not "is its data ready yet," and
			// forcing here would actively break supertrait-cycle
			// reporting (this runs *inside* `collect_bounds`, called
			// while the referencing item's own query is still
			// `InProgress` — forcing here could flip a genuine cycle
			// straight to `CycleReported` before the one call site that
			// can actually report it, `Trait`'s own supertrait-forcing
			// loop, ever gets a turn).
			DeclKind::TypeSet(typeset_index) => Some(
				self.decls.typesets[usize::from(typeset_index)].trait_index,
			),
			other => {
				let last = segments
					.last()
					.expect("a path always has at least one segment");
				self.diagnostics.push(report_not_a_trait_bound(
					&self.decls.namespaces,
					file_id,
					strings,
					last.ident,
					loc,
					other,
				));
				None
			}
		}
	}
}

/// A type to infer, at `span`: a written `_`, a slot's type left out, at
/// its name, or a type argument an expression leaves out, at the name it is
/// for (`origin` says which). Inference needs a body's table to hold the
/// variable; a signature has none, so its policy rejects the `_` instead.
fn resolve_infer(
	sema: &mut Semantics,
	file_id: FileId,
	span: TextSpan,
	origin: InferVarOrigin,
	infer_policy: &mut InferPolicy<'_>,
) -> TypeIndex {
	match infer_policy {
		InferPolicy::Infer(infer) => {
			infer.fresh(&mut sema.types, origin, span).1
		}
		InferPolicy::Reject => {
			sema.diagnostics.push(report_rejected_infer(file_id, span));
			TypeIndex::ERROR
		}
	}
}

fn report_rejected_infer(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InferOutsideBody.code())
		.with_message("type inference is only available inside a body")
		.with_label(
			SourceSpan::new(file_id, span)
				.primary_label()
				.with_message("the type must be written"),
		)
}

fn report_const_param_as_type(
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::NotAType.code())
		.with_message(format!(
			"expected type, found constant parameter `{name_str}`"
		))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("not a type"),
		)
}

pub(super) fn report_not_a_type(
	namespaces: &super::decls::Namespaces,
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
	loc: ItemLoc,
	kind: DeclKind,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	let noun = kind.noun();
	Diagnostic::error()
		.with_code(DiagnosticCode::NotAType.code())
		.with_message(format!("expected type, found {noun} `{name_str}`"))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("not a type"),
		)
		.with_label(
			loc.source_span(namespaces).secondary_label().with_message(
				format!("`{name_str}` is the {noun} declared here"),
			),
		)
}

fn report_missing_enum_repr(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingEnumRepr.code())
		.with_message("enum requires a repr type")
		.with_label(
			SourceSpan::new(file_id, span)
				.primary_label()
				.with_message("add `(<type>)` here"),
		)
}

/// Associated types are parsed with generic parameters, as any type alias,
/// but are not generic yet: what a use's arguments mean for an impl's value
/// is not designed.
fn report_generic_assoc_type(
	file_id: FileId,
	params: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::Unsupported.code())
		.with_message("generic associated types are not supported yet")
		.with_label(SourceSpan::new(file_id, params).primary_label())
}

/// A `where` predicate on what the clause cannot bound yet: a projection
/// or an enclosing item's parameter, or anything but `Self` in a trait's
/// header.
fn report_unsupported_where_subject(
	subject: SourceSpan,
	why: &str,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::Unsupported.code())
		.with_message("this `where` subject is not supported yet")
		.with_label(subject.primary_label().with_message("bounded here"))
		.with_note(why.to_string())
}

/// `-> &{_} T`: a result cannot borrow a temporary of its callee.
fn report_unnamed_result_origin(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::BorrowEscape.code())
		.with_message("a result cannot borrow an unnamed origin")
		.with_label(at.primary_label().with_message("unnamed origin"))
		.with_note(
			"a result borrows one of the function's parameters, by name"
				.to_string(),
		)
}

/// `-> &mut{static} T`: every evaluation of static data reaches the same
/// bytes, so no borrow of it is exclusive.
fn report_exclusive_static_result(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::OwnershipMismatch.code())
		.with_message("a `&mut` result cannot borrow static data")
		.with_label(at.primary_label().with_message("static origin"))
		.with_note(
			"static data is shared by every use of it: `&{static} T`"
				.to_string(),
		)
}

/// `-> &{static}`: the short form takes a parameter's type, and static
/// data has none.
fn report_static_result_without_content(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::TypeAnnotationRequired.code())
		.with_message("a static result needs its type")
		.with_label(at.primary_label().with_message("no type after the origin"))
		.with_note("write the type it borrows: `&{static} M::*T`".to_string())
}

/// `-> &{p.a} T`: path origins come with 5.4.
fn report_unsupported_origin_path(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::Unsupported.code())
		.with_message("a field in a result's origin is not supported yet")
		.with_label(at.primary_label().with_message("field written here"))
		.with_note("borrow the whole parameter: `&{p}`".to_string())
}

/// `-> &{q} T` where no parameter is named `q`.
fn report_unknown_result_origin(
	strings: &StringInterner,
	at: SourceSpan,
	name: SymbolU32,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UndeclaredIdentifier.code())
		.with_message(format!(
			"no parameter named `{}` for the result to borrow",
			strings.resolve(name).unwrap_or("?")
		))
		.with_label(at.primary_label().with_message("not a parameter"))
}

/// `-> &{p} T` where `p` is owned: the callee would hand out a borrow of
/// its own value.
fn report_owned_result_origin(
	strings: &StringInterner,
	at: SourceSpan,
	param: SourceSpan,
	name: SymbolU32,
) -> Diagnostic<FileId> {
	let name = strings.resolve(name).unwrap_or("?");
	Diagnostic::error()
		.with_code(DiagnosticCode::OwnershipMismatch.code())
		.with_message(format!(
			"the result borrows `{name}`, which is not borrowed"
		))
		.with_label(at.primary_label().with_message("borrowed here"))
		.with_label(
			param
				.secondary_label()
				.with_message(format!("declare it `&{name}` or `&mut {name}`")),
		)
}

/// `-> &mut{p} T` where `p` is `&p`: a result cannot be stronger than its
/// source.
fn report_stronger_result_borrow(
	strings: &StringInterner,
	at: SourceSpan,
	param: SourceSpan,
	name: SymbolU32,
) -> Diagnostic<FileId> {
	let name = strings.resolve(name).unwrap_or("?");
	Diagnostic::error()
		.with_code(DiagnosticCode::OwnershipMismatch.code())
		.with_message(format!(
			"a `&mut` result cannot borrow `{name}`, which is borrowed shared"
		))
		.with_label(
			at.primary_label().with_message("borrowed exclusively here"),
		)
		.with_label(
			param
				.secondary_label()
				.with_message(format!("declare it `&mut {name}`")),
		)
}

/// `-> &mut{p} T` with a value `T`: its write-back when the loan ends is
/// not built yet.
fn report_exclusive_value_result(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::Unsupported.code())
		.with_message("a `&mut` result must be an address for now")
		.with_label(
			at.primary_label()
				.with_message("a value borrowed exclusively"),
		)
		.with_note(
			"return a pointer into memory, `&mut{p} M::*T`, or a `&` result"
				.to_string(),
		)
}

/// A borrow type, `&{place} T`: parsed, not yet checked anywhere
/// (`notes/borrow-bindings.md`, step 5).
fn report_unsupported_borrow_type(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::Unsupported.code())
		.with_message("borrow types are not supported yet")
		.with_label(at.primary_label().with_message("borrow type written here"))
}

/// A `where (const ...)` predicate about a constant parameter, whose type
/// already says what it holds.
fn report_constant_parameter_predicate(at: SourceSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::ConstantParameterPredicate.code())
		.with_message("a constant parameter's type states what its values are")
		.with_label(at.primary_label().with_message("a constant parameter"))
		.with_note(
			"a `const` clause narrows a named constant: an associated, impl or free one",
		)
}

/// Each predicate of `item`'s `where` clause, for an item whose clause is
/// not read yet: an associated type or a package type, which have no
/// subject of their own it could bound.
fn report_where_on_unscoped_item(
	sema: &mut Semantics,
	ast: &ast::AST,
	file_id: FileId,
	item: ast::ItemId,
) {
	let Some(predicates) =
		ast.item_scope(item).and_then(|scope| scope.predicates)
	else {
		return;
	};
	for predicate in ast.list(predicates.list) {
		let span = SourceSpan::new(
			file_id,
			match *predicate {
				ast::WherePredicate::Bound { subject, .. } => {
					ast.type_span(subject)
				}
				ast::WherePredicate::Representable { constant, .. } => {
					ast.const_span(constant)
				}
				ast::WherePredicate::Compare { lhs, .. } => ast.const_span(lhs),
			},
		);
		sema.diagnostics.push(report_unsupported_where_subject(
			span,
			"an associated type or a package type has no subject of its own \
			 to bound yet",
		));
	}
}

/// A function of an impl written without its body.
fn report_missing_function_body(
	file_id: FileId,
	name: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingItemBody.code())
		.with_message("missing body for `func` item")
		.with_label(
			SourceSpan::new(file_id, name)
				.primary_label()
				.with_message("expected `{ ... }` here"),
		)
}

/// A constant written without its body, its value, which only a trait's
/// leaves to the impls.
fn report_missing_constant_body(
	file_id: FileId,
	name: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingItemBody.code())
		.with_message("missing body for `const` item")
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("expected `= value` here"),
		)
}

/// A global written without its body, its initial value.
fn report_missing_global_body(
	file_id: FileId,
	name: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingItemBody.code())
		.with_message("missing body for `global` item")
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("expected `= value` here"),
		)
}

/// A type alias, or an impl's associated type, written without its body.
fn report_missing_type_alias_body(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingItemBody.code())
		.with_message("missing body for `type` item")
		.with_label(
			SourceSpan::new(file_id, span)
				.primary_label()
				.with_message("expected `= Type` here"),
		)
}

fn report_mutable_enum_repr(
	file_id: FileId,
	mut_span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MutableEnumRepr.code())
		.with_message("an enum's repr cannot be `mut`")
		.with_label(
			SourceSpan::new(file_id, mut_span)
				.primary_label()
				.with_message("its value is always one of the variants"),
		)
		.with_note("to change the value, assign a variant: `e = Name::Variant`")
}

fn report_borrowed_field(
	file_id: FileId,
	borrow_span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::BorrowedField.code())
		.with_message("borrowed fields are not supported")
		.with_label(
			SourceSpan::new(file_id, borrow_span)
				.primary_label()
				.with_message("fields must own their value"),
		)
}

fn report_enum_repr_not_integer(
	file_id: FileId,
	span: TextSpan,
	typeset_name: &str,
	typeset: SourceSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::EnumReprNotInteger.code())
		.with_message(format!(
			"enum repr type must satisfy the core `{typeset_name}` typeset"
		))
		.with_label(
			SourceSpan::new(file_id, span)
				.primary_label()
				.with_message(format!("not a member of `{typeset_name}`")),
		)
		.with_label(
			typeset
				.secondary_label()
				.with_message(format!("`{typeset_name}` is declared here")),
		)
}

fn report_duplicate_generic_param(
	strings: &StringInterner,
	file_id: FileId,
	name: Spanned<SymbolU32>,
	first: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::DuplicateGenericParam.code())
		.with_message(format!("the name `{name_str}` is already used for a generic parameter in this item's generic parameters"))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("already used"),
		)
		.with_label(
			SourceSpan::new(file_id, first.span)
				.secondary_label()
				.with_message(format!("first use of `{name_str}`")),
		)
}

/// Same wording as rustc's own `missing type for \`const\` item` message.
/// No suggested type yet, unlike rustc's `help:` — worth adding once this
/// architecture can infer one from the value expression.
fn report_missing_global_type(
	file_id: FileId,
	name: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingGlobalType.code())
		.with_message("missing type for `global` item")
		.with_label(SourceSpan::new(file_id, name.span).primary_label())
}

fn report_missing_constant_type(
	file_id: FileId,
	name: Spanned<SymbolU32>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingConstantType.code())
		.with_message("missing type for `const` item")
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("expected `: Type` here"),
		)
		.with_note(
			"an untyped constant names its literal kind: `const X: int = 4;`",
		)
}

/// The help repeats the pointer type as written, read from the source, so
/// the suggestion can be pasted in.
fn report_pointer_without_memory(
	files: &Files,
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	let written = files
		.get(file_id)
		.ok()
		.and_then(|file| file.source.get(core::ops::Range::<usize>::from(span)))
		.unwrap_or("*T");
	Diagnostic::error()
		.with_code(DiagnosticCode::PointerWithoutMemory.code())
		.with_message("missing memory in pointer type")
		.with_label(SourceSpan::new(file_id, span).primary_label())
		.with_note(format!(
			"write the memory before the pointer, like `heap::{written}`"
		))
}

impl<'ast> SemanticsBuilder<'ast> {
	/// Every declaration in `entries` starts `Pending`; its own arm in
	/// `ensure_signature` resolves it.
	pub(super) fn new(
		files: &'ast Files,
		asts: &'ast [ast::AST],
		strings: &'ast mut StringInterner,
		entries: &'ast [AstEntry],
	) -> Self {
		let query_state = entries
			.iter()
			.enumerate()
			.flat_map(|(index, entry)| {
				let ast_index = u32::try_from(index).unwrap();
				entry.node.queries().map(move |query| {
					(
						query,
						QueryEntry {
							ast_index,
							state: QueryState::Pending,
							obligations: 0..0,
						},
					)
				})
			})
			.collect();
		Self {
			files,
			asts,
			strings,
			entries,
			query_state,
			query_stack: Vec::new(),
			obligations: Vec::new(),
			package_obligations: Vec::new(),
			body_scratch: BodyScratch::default(),
		}
	}

	/// Forces every registered declaration, then resolves the export block.
	/// Impl dispatch is complete before this runs, so no signature query can
	/// meet an unindexed member. Impl parameter bounds are resolved here with
	/// every other signature, without an earlier header query.
	///
	/// Construction comes first and checks nothing; each declaration is then
	/// checked against the requirements its signature recorded, and the body
	/// phase checks what is written inside declarations. Afterwards every
	/// query is `Resolved`; `sema` stays live and mutable.
	pub(super) fn build(&mut self, sema: &mut Semantics) {
		self.build_package_frames(sema);
		for entry in self.entries {
			let _ = self.ensure_signature(
				sema,
				QueryInfo {
					query: entry.node.query(),
					requested_at: None,
				},
			);
		}
		self.build_constant_bodies(sema);
		self.check_declarations(sema);
		self.check_constant_bodies(sema);
		self.check_bodies(sema);
		sema.exports = sema.resolve_exports(self.strings, self.asts);
		debug_assert!(
			self.query_state
				.values()
				.all(|entry| matches!(entry.state, QueryState::Resolved(_)))
		);
	}

	/// Builds each parameterized package's own generic frame (`F_P`), resolving
	/// `package const` types and `package type` bounds in each declaration's
	/// own module scope.
	fn build_package_frames(&mut self, sema: &mut Semantics) {
		let pkg_count = sema.decls.package_param_lists.len();
		self.package_obligations = vec![0..0; pkg_count];
		let mut pkg_envs: Vec<Option<AssumptionEnvIdx>> = vec![None; pkg_count];

		// 1. Allocate every parameterized package's frame before resolving any
		// bounds or constant types, so items inside those packages already see
		// their enclosing package frame when forced.
		for pkg_idx in 0..pkg_count {
			let param_list = &sema.decls.package_param_lists[pkg_idx];
			if param_list.is_empty() {
				continue;
			}
			let package =
				sema.decls.package_params[usize::from(param_list[0])].package;
			let mut param_decls = Vec::with_capacity(param_list.len());
			let mut any_bounded = false;
			for &param_idx in param_list {
				let entry = &self.entries[self.query_state
					[&SignatureQuery::PackageParam(param_idx)]
					.ast_index
					as usize];
				let AstNodeRef::PackageParam { item, .. } = entry.node else {
					unreachable!();
				};
				match self.ast(entry.file_id).item(item) {
					ast::Item::PackageType { name, bounds, .. } => {
						any_bounded |= bounds.is_some();
						param_decls.push(GenericParamDecl {
							name,
							kind: ParamKind::Type,
						});
					}
					ast::Item::PackageConst { name, .. } => {
						param_decls.push(GenericParamDecl {
							name,
							kind: ParamKind::Const {
								ty: TypeIndex::ERROR,
							},
						});
					}
					_ => unreachable!(),
				}
			}
			let frame = sema.generic_frames.push_param_frame(
				&mut sema.types,
				GenericFrameOwner::Package(package),
				GenericFrameIdx::ROOT,
				param_decls,
			);
			let env = any_bounded.then(|| {
				sema.assumption_envs
					.push_pending(AssumptionEnvIdx::ROOT, None)
			});
			sema.assumption_envs.bind_frame(
				frame,
				env.unwrap_or(AssumptionEnvIdx::ROOT),
				any_bounded,
			);
			// `own_args` is filled once every constant parameter's declared
			// type is resolved (after step 2): until then its identity is not
			// final.
			sema.packages[pkg_idx] = PackageSignature {
				generic_params: frame,
				own_args: TypeList::EMPTY,
			};
			pkg_envs[pkg_idx] = env;
		}

		// 2. Resolve `package const` types and collect provisional trait bounds
		// on each `package type`, so sibling bounds and aliases can refer to
		// their memberships.
		let mut all_occurrences: Vec<Vec<(TypeIndex, Vec<BoundOccurrence>)>> =
			(0..pkg_count).map(|_| Vec::new()).collect();
		let mut pkg_obligations: Vec<Vec<TypeObligation>> =
			(0..pkg_count).map(|_| Vec::new()).collect();
		for pkg_idx in 0..pkg_count {
			let frame = sema.packages[pkg_idx].generic_params;
			if frame == GenericFrameIdx::ROOT {
				continue;
			}
			let param_len = sema.decls.package_param_lists[pkg_idx].len();
			let mut traits = PartitionedClauses::default();
			for slot in 0..param_len {
				let param_idx = sema.decls.package_param_lists[pkg_idx][slot];
				let entry = &self.entries[self.query_state
					[&SignatureQuery::PackageParam(param_idx)]
					.ast_index
					as usize];
				let AstNodeRef::PackageParam { item, .. } = entry.node else {
					unreachable!();
				};
				let (file_id, namespace) = (entry.file_id, entry.namespace);
				let scope = LexicalScope {
					file_id,
					namespace,
					generic_frame: frame,
				};
				match self.ast(file_id).item(item) {
					ast::Item::PackageConst { ty, .. } => {
						let resolved = self.resolve_const_param_type(
							sema,
							&mut pkg_obligations[pkg_idx],
							scope,
							ty,
						);
						sema.generic_frames.resolve_const_kind(
							&mut sema.types,
							frame,
							u32::try_from(slot).unwrap(),
							resolved,
						);
					}
					ast::Item::PackageType { bounds, .. } => {
						report_where_on_unscoped_item(
							sema,
							self.ast(file_id),
							file_id,
							item,
						);
						let subject =
							sema.generic_frames.param_types(frame)[slot];
						let mut occurrences = Vec::new();
						if let Some(bound) = bounds {
							self.collect_bound_occurrences(
								sema,
								file_id,
								namespace,
								bound,
								&mut occurrences,
							);
						}
						self.collect_occurrence_clauses(
							sema,
							&mut traits,
							subject,
							&occurrences,
						);
						all_occurrences[pkg_idx].push((subject, occurrences));
					}
					_ => unreachable!(),
				}
			}
			if pkg_envs[pkg_idx].is_some() {
				let provisional = sema
					.clauses
					.push_traits(&PartitionedClauses::default(), &traits);
				sema.assumption_envs.publish(frame, provisional);
			}
		}

		// A constant parameter's own type is re-interned once resolved
		// (`resolve_const_kind`), so record each package's own arguments only
		// now, when every parameter's identity is final. Recorded earlier,
		// they would name a constant parameter by the placeholder it had
		// before its declared type was known, while nested frames copy the
		// final one.
		for pkg_idx in 0..pkg_count {
			let frame = sema.packages[pkg_idx].generic_params;
			if frame == GenericFrameIdx::ROOT {
				continue;
			}
			sema.packages[pkg_idx].own_args = sema
				.types
				.push_list(sema.generic_frames.identity_args(frame));
		}

		// 3. Resolve equality RHSs (`::{ Assoc == ... }`) in each parameter's
		// own module scope and publish the frame's final clauses.
		for pkg_idx in 0..pkg_count {
			let frame = sema.packages[pkg_idx].generic_params;
			if frame == GenericFrameIdx::ROOT {
				continue;
			}
			let param_len = sema.decls.package_param_lists[pkg_idx].len();
			let mut type_entries = all_occurrences[pkg_idx].iter();
			let mut traits = PartitionedClauses::default();
			let mut equalities = PartitionedClauses::default();
			for slot in 0..param_len {
				let param_idx = sema.decls.package_param_lists[pkg_idx][slot];
				let entry = &self.entries[self.query_state
					[&SignatureQuery::PackageParam(param_idx)]
					.ast_index
					as usize];
				let AstNodeRef::PackageParam { item, .. } = entry.node else {
					unreachable!();
				};
				if !matches!(
					self.ast(entry.file_id).item(item),
					ast::Item::PackageType { .. }
				) {
					continue;
				}
				let (subject, occurrences) = type_entries.next().unwrap();
				let scope = LexicalScope {
					file_id: entry.file_id,
					namespace: entry.namespace,
					generic_frame: frame,
				};
				self.fill_source_bounds(
					sema,
					&mut pkg_obligations[pkg_idx],
					scope,
					*subject,
					occurrences,
				);
				self.collect_occurrence_clauses(
					sema,
					&mut traits,
					*subject,
					occurrences,
				);
				let ids: Box<[SourceClauseId]> =
					occurrences.iter().map(|o| o.id).collect();
				sema.collect_value_clauses(
					self.strings,
					&mut equalities,
					*subject,
					&ids,
				);
			}
			if pkg_envs[pkg_idx].is_some() {
				let bounds = sema.clauses.push_final(
					(
						&PartitionedClauses::default(),
						&PartitionedClauses::default(),
					),
					(&traits, &equalities),
				);
				sema.assumption_envs.publish(frame, bounds);
			}
			let start = u32::try_from(self.obligations.len()).unwrap();
			self.obligations.append(&mut pkg_obligations[pkg_idx]);
			let end = u32::try_from(self.obligations.len()).unwrap();
			self.package_obligations[pkg_idx] = start..end;
		}
	}

	/// Resolves any declared default on a `package type` or `package const`
	/// parameter in its own package's scope and parameter frame.
	fn resolve_package_param_default(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		param_index: PackageParamIdx,
		item: ast::ItemId,
	) {
		let file_id = scope.file_id;
		let infer_policy = &mut InferPolicy::Reject;
		match self.ast(file_id).item(item) {
			ast::Item::PackageType {
				name,
				default: Some(default_ty),
				..
			} => {
				let span = self.ast(file_id).type_span(default_ty);
				let mut value = self.resolve_type_expression(
					sema,
					obligations,
					scope,
					default_ty,
					infer_policy,
				);
				if value != TypeIndex::ERROR && sema.is_constant_type(value) {
					sema.diagnostics.push(report_argument_kind(
						self.strings,
						SourceSpan::new(file_id, span),
						name.inner,
						"a type",
						"a constant",
					));
					value = TypeIndex::ERROR;
				}
				sema.package_param_defaults[usize::from(param_index)] =
					Some(value);
			}
			ast::Item::PackageConst {
				default: Some(default_const),
				..
			} => {
				let span = self.ast(file_id).const_span(default_const);
				let slot =
					sema.decls.package_params[usize::from(param_index)].index;
				let expected_ty = sema
					.generic_frames
					.const_param_type_at(scope.generic_frame, slot)
					.unwrap_or(TypeIndex::ERROR);
				let mut value = self.constant_argument(
					sema,
					obligations,
					scope,
					default_const,
					infer_policy,
				);
				if expected_ty != TypeIndex::ERROR
					&& value != TypeIndex::ERROR
					&& !sema.check_constant_argument(
						self.strings,
						obligations,
						scope,
						SourceSpan::new(file_id, span),
						expected_ty,
						self.ast(file_id).constant(default_const),
						&mut value,
					) {
					value = TypeIndex::ERROR;
				}
				sema.package_param_defaults[usize::from(param_index)] =
					Some(value);
			}
			_ => {}
		}
	}

	/// Resolves and validates the named arguments of a
	/// `use package("dep")::<...>` instance site against the target package's
	/// parameter frame, recording its resolved slot-order argument list and
	/// bound-checking obligations.
	fn resolve_package_instance(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		instance: PackageInstanceIdx,
		tree: ast::UseTreeId,
	) {
		let file_id = scope.file_id;
		let decl =
			&sema.decls.namespaces.package_instances()[usize::from(instance)];
		let super::decls::PackageInstanceKind::Dependency {
			key,
			package: target_pkg,
		} = decl.kind
		else {
			return;
		};
		let site_span = key.span;
		let ast::UseTree::Package { type_args, .. } =
			self.ast(file_id).use_tree(tree)
		else {
			unreachable!();
		};
		let target_frame = sema.package_frame(target_pkg);
		let args = self.resolve_package_arguments(
			sema,
			obligations,
			scope,
			target_pkg,
			site_span,
			type_args,
		);
		if target_frame != GenericFrameIdx::ROOT {
			let generic_args =
				sema.generic_args.push(args.iter().map(|slot| {
					slot.as_ref().map_or((TypeIndex::ERROR, site_span), |arg| {
						(arg.value.inner, arg.value.span)
					})
				}));
			sema.record_bounds_check(
				obligations,
				scope.generic_frame,
				BoundRequirements::Frame {
					frame: target_frame,
					args: generic_args,
				},
				SourceSpan::new(file_id, site_span),
				GenericFrameOwner::Package(target_pkg),
			);
			sema.package_instance_args[usize::from(instance)] =
				sema.types.push_list(args.iter().map(|slot| {
					slot.as_ref()
						.map_or(&TypeIndex::ERROR, |arg| &arg.value.inner)
				}));
		}
	}

	/// Matches named arguments to package parameter slots, preserving supplied
	/// names independently of whether their values are valid. Does not publish
	/// the instance or record the target frame's requirements.
	fn resolve_package_arguments(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		target_pkg: PackageId,
		site_span: TextSpan,
		type_args: Option<ast::TypeArgsId>,
	) -> SmallVec<[Option<PackageArgument>; 4]> {
		let file_id = scope.file_id;
		let target_frame = sema.package_frame(target_pkg);
		let param_count = sema.generic_frames.params(target_frame).len();
		let mut args: SmallVec<[Option<PackageArgument>; 4]> =
			smallvec::smallvec![None; param_count];
		let mut written_by_slot: SmallVec<[Option<ast::GenericArgument>; 4]> =
			smallvec::smallvec![None; param_count];
		let mut arg_types: SmallVec<[TypeIndex; 4]> =
			smallvec::smallvec![TypeIndex::ERROR; param_count];
		let infer_policy = &mut InferPolicy::Reject;

		if let Some(type_args_id) = type_args {
			let type_args = self.ast(file_id).type_args(type_args_id);
			if let Some(labels) = type_args.labels {
				let entries: SmallVec<
					[(Spanned<SymbolU32>, ast::GenericArgument); 4],
				> = self
					.ast(file_id)
					.list(labels)
					.iter()
					.copied()
					.zip(
						self.ast(file_id)
							.list(type_args.values)
							.iter()
							.copied(),
					)
					.collect();

				for (label, written) in entries {
					if label.inner == Keyword::Error.symbol() {
						continue;
					}
					let slot = sema
						.generic_frames
						.params(target_frame)
						.iter()
						.position(|param| param.name.inner == label.inner);
					let Some(slot) = slot else {
						let name_str =
							self.strings.resolve(label.inner).unwrap();
						let mut diagnostic = Diagnostic::error()
							.with_code(
								DiagnosticCode::UnknownParameterName.code(),
							)
							.with_message(format!(
								"package has no parameter named `{name_str}`"
							))
							.with_label(
								SourceSpan::new(file_id, label.span)
									.primary_label()
									.with_message("unknown package parameter"),
							);
						if param_count == 0 {
							diagnostic = diagnostic.with_note(
								"this package declares no parameters",
							);
						}
						sema.diagnostics.push(diagnostic);
						self.resolve_type_argument(
							sema,
							obligations,
							scope,
							written,
							infer_policy,
						);
						continue;
					};

					let param_idx = sema.decls.package_param_lists
						[target_pkg.as_usize()][slot];
					sema.resolutions.record(
						Site::Name(SourceSpan::new(file_id, label.span)),
						Reference::Item {
							item: param_idx.loc(&sema.decls),
							route: Route::Direct,
						},
					);

					if let Some(first) = args[slot] {
						let name_str =
							self.strings.resolve(label.inner).unwrap();
						sema.diagnostics.push(
							Diagnostic::error()
								.with_code(
									DiagnosticCode::DuplicateNamedArgument
										.code(),
								)
								.with_message(format!(
									"duplicate argument for package parameter \
									 `{name_str}`"
								))
								.with_label(
									SourceSpan::new(file_id, label.span)
										.primary_label()
										.with_message("supplied again here"),
								)
								.with_label(
									SourceSpan::new(file_id, first.name_span)
										.secondary_label()
										.with_message("first supplied here"),
								),
						);
						continue;
					}

					let value_span =
						self.ast(file_id).generic_argument_span(written);
					let value = self.resolve_type_argument(
						sema,
						obligations,
						scope,
						written,
						infer_policy,
					);
					written_by_slot[slot] = Some(written);
					arg_types[slot] = value;
					args[slot] = Some(PackageArgument {
						name_span: label.span,
						value: Spanned {
							inner: value,
							span: value_span,
						},
					});
				}
			}
		}

		if target_frame != GenericFrameIdx::ROOT {
			sema.check_argument_kinds(
				self.strings,
				obligations,
				scope,
				self.asts,
				target_frame,
				&written_by_slot,
				&mut arg_types,
			);
			for (slot, arg) in args.iter_mut().enumerate() {
				if let Some(supplied) = arg {
					supplied.value.inner = arg_types[slot];
				}
			}

			// Fill omitted parameters from their declared defaults (if any).
			let mut defaulted: SmallVec<[bool; 4]> =
				smallvec::smallvec![false; param_count];
			let mut any_defaulted = false;
			for slot in 0..param_count {
				if args[slot].is_some() {
					continue;
				}
				let param_idx =
					sema.decls.package_param_lists[target_pkg.as_usize()][slot];
				_ = self.ensure_signature(
					sema,
					QueryInfo {
						query: SignatureQuery::PackageParam(param_idx),
						requested_at: Some(SourceSpan::new(file_id, site_span)),
					},
				);
				if let Some(default_ty) =
					sema.package_param_defaults[usize::from(param_idx)]
				{
					defaulted[slot] = true;
					any_defaulted = true;
					arg_types[slot] = default_ty;
					args[slot] = Some(PackageArgument {
						name_span: site_span,
						value: Spanned {
							inner: default_ty,
							span: site_span,
						},
					});
				}
			}

			if any_defaulted {
				// Expand defaults referencing sibling defaults strictly within
				// `target_frame`, leaving supplied slots as `target_frame`'s
				// own parameters so enclosing-package params are never
				// double-substituted.
				let mut sub: SmallVec<[TypeIndex; 4]> = (0..param_count)
					.map(|slot| {
						if defaulted[slot] {
							arg_types[slot]
						} else if args[slot].is_some() {
							sema.generic_frames.param_types(target_frame)[slot]
						} else {
							TypeIndex::ERROR
						}
					})
					.collect();
				for _ in 0..param_count {
					let mut changed = false;
					for slot in 0..param_count {
						if !defaulted[slot] {
							continue;
						}
						let next =
							sema.substitute_type(sub[slot], target_frame, &sub);
						if next != sub[slot] {
							sub[slot] = next;
							changed = true;
						}
					}
					if !changed {
						break;
					}
				}
				// Check for cyclic defaults (e.g. `A = B; B = A;` or `A = A;`).
				for slot in 0..param_count {
					if defaulted[slot]
						&& sema.types.references_param(sub[slot], |idx| {
							defaulted
								.get(idx as usize)
								.copied()
								.unwrap_or(false)
						}) {
						let param_idx = sema.decls.package_param_lists
							[target_pkg.as_usize()][slot];
						let param_loc = param_idx.loc(&sema.decls);
						let param_decl = sema.decls.item(param_loc);
						let param_name = self
							.strings
							.resolve(param_decl.name.inner)
							.unwrap();
						sema.diagnostics.push(
							Diagnostic::error()
								.with_code(
									DiagnosticCode::CyclicPackageInstance
										.code(),
								)
								.with_message(format!(
									"cyclic default for package parameter \
									 `{param_name}`"
								))
								.with_label(
									SourceSpan::new(file_id, site_span)
										.primary_label()
										.with_message(
											"instantiating package here",
										),
								)
								.with_label(
									SourceSpan::new(
										sema.decls.file_id(param_loc),
										param_decl.name.span,
									)
									.secondary_label()
									.with_message("default depends on itself"),
								),
						);
						sub[slot] = TypeIndex::ERROR;
					}
				}
				// Now perform one final substitution from `target_frame` to the
				// supplied arguments in the enclosing scope.
				let final_sub: SmallVec<[TypeIndex; 4]> = (0..param_count)
					.map(|slot| {
						if !defaulted[slot] && args[slot].is_some() {
							arg_types[slot]
						} else {
							TypeIndex::ERROR
						}
					})
					.collect();
				for slot in 0..param_count {
					if defaulted[slot] {
						let resolved = sema.substitute_type(
							sub[slot],
							target_frame,
							&final_sub,
						);
						arg_types[slot] = resolved;
						if let Some(supplied) = &mut args[slot] {
							supplied.value.inner = resolved;
						}
					}
				}
			}
		}

		// Report any missing required parameters.
		let missing: Vec<usize> = (0..param_count)
			.filter(|&slot| args[slot].is_none())
			.collect();
		if !missing.is_empty() {
			let names: Vec<String> = missing
				.iter()
				.map(|&slot| {
					let name = sema.generic_frames.params(target_frame)[slot]
						.name
						.inner;
					format!("`{}`", self.strings.resolve(name).unwrap())
				})
				.collect();
			let mut labels = vec![
				SourceSpan::new(file_id, site_span)
					.primary_label()
					.with_message(format!("missing {}", names.join(", "))),
			];
			for &slot in &missing {
				let param_idx =
					sema.decls.package_param_lists[target_pkg.as_usize()][slot];
				let param_loc = param_idx.loc(&sema.decls);
				let param_decl = sema.decls.item(param_loc);
				let param_file = sema.decls.file_id(param_loc);
				labels.push(
					SourceSpan::new(param_file, param_decl.name.span)
						.secondary_label()
						.with_message("required parameter declared here"),
				);
			}
			let plural = if missing.len() == 1 { "" } else { "s" };
			sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::MissingArguments.code())
					.with_message(format!(
						"missing required package argument{plural}: {}",
						names.join(", ")
					))
					.with_labels(labels),
			);
		}

		args
	}

	/// Ensures every explicit package instance traversed by `segments` has its
	/// arguments resolved, reporting a cycle if resolving an instance depends
	/// on itself (directly or mutually through another instance).
	/// Returns `Some(instances)` on success, or `None` if a cycle was detected.
	fn ensure_package_instances(
		&mut self,
		sema: &mut Semantics,
		scope: LexicalScope,
		segments: &[ast::PathSegment],
		reference: SourceSpan,
	) -> Option<SmallVec<[PackageInstanceIdx; 4]>> {
		let instances =
			collect_package_instances(&sema.decls, scope.namespace, segments);
		for &inst in &instances {
			let query = SignatureQuery::PackageInstance(inst);
			match self.ensure_signature(
				sema,
				QueryInfo {
					query,
					requested_at: Some(reference),
				},
			) {
				SignatureStatus::Available(_) => {}
				SignatureStatus::Cycle => {
					let diagnostic = self
						.report_cycle(
							sema,
							query,
							reference,
							DiagnosticCode::CyclicPackageInstance,
							|name| format!("instantiating package `{name}`"),
						)
						.with_note(
							"package instance arguments cannot depend on \
							 themselves",
						);
					sema.diagnostics.push(diagnostic);
					return None;
				}
				SignatureStatus::CycleReported => return None,
			}
		}
		Some(instances)
	}

	/// Checks every declaration, in definition order, which is the order
	/// their diagnostics come out in: what its signature recorded, then, for
	/// a trait impl, what it owes its trait (`conformance.rs`), which reads
	/// the syntax it compares.
	pub(super) fn check_declarations(&mut self, sema: &mut Semantics) {
		// The checker borrows the whole context; the runs it reads are taken
		// out for the sweep and put back unchanged.
		let obligations = std::mem::take(&mut self.obligations);
		for range in &self.package_obligations {
			for obligation in
				&obligations[range.start as usize..range.end as usize]
			{
				sema.check_obligation(self.strings, obligation)
					.expect("every signature and every constant body exists");
			}
		}
		for entry in self.entries {
			for query in entry.node.queries() {
				let range = self.query_state[&query].obligations.clone();
				for obligation in
					&obligations[range.start as usize..range.end as usize]
				{
					sema.check_obligation(self.strings, obligation).expect(
						"every signature and every constant body exists",
					);
				}
			}
			if let AstNodeRef::Struct { struct_index, .. } = entry.node {
				let judged = sema.struct_is_finite(self.strings, struct_index);
				assert!(judged.is_ok(), "every signature exists");
			}
			if let SignatureQuery::TraitImpl(impl_index) = entry.node.query() {
				let checked = self.check_conformance(sema, impl_index);
				assert!(
					checked.is_ok(),
					"every signature and every constant body exists"
				);
			}
		}
		self.obligations = obligations;
		// A frame no check asked about still reports its env's normalization, and
		// readers after this find every frame's env normalized.
		sema.normalize_every_env(self.strings);
	}

	/// Builds every constant's body (a variant's value included), in
	/// definition order, before anything evaluates: the solver evaluates a
	/// constant by reading its body and builds none, so every body an
	/// evaluation can reach must exist first. Nothing has a value yet, so what
	/// a body cannot decide without one is recorded beside it, and checked by
	/// `check_constant_bodies`.
	fn build_constant_bodies(&mut self, sema: &mut Semantics) {
		for entry in self.entries {
			match entry.node {
				AstNodeRef::Constant { const_index, .. }
				| AstNodeRef::TraitConst { const_index, .. }
				| AstNodeRef::TraitImplConstant { const_index, .. }
				| AstNodeRef::InherentImplConst { const_index, .. }
				| AstNodeRef::EnumVariant { const_index, .. } => {
					let reported = sema.diagnostics.len();
					self.build_const_body(sema, const_index);
					// A body built with an error is never checked or evaluated:
					// its constant has no value, and what it reported is all
					// there is to say.
					if sema.diagnostics[reported..].has_errors() {
						sema.solver.const_values[usize::from(const_index)] =
							super::eval::ConstValueState::Poisoned;
					}
				}
				_ => {}
			}
		}
	}

	/// Checks and evaluates every constant not yet read, and reports what each
	/// owns; an enum's discriminants. A constant is checked when its value is
	/// first asked for (`check_constant`), so this only visits the rest, in
	/// definition order, which is the order their diagnostics come out in.
	fn check_constant_bodies(&mut self, sema: &mut Semantics) {
		for entry in self.entries {
			match entry.node {
				AstNodeRef::Constant { const_index, .. }
				| AstNodeRef::TraitConst { const_index, .. }
				| AstNodeRef::TraitImplConstant { const_index, .. }
				| AstNodeRef::InherentImplConst { const_index, .. }
				| AstNodeRef::EnumVariant { const_index, .. } => {
					sema.evaluate_constant(self.strings, const_index);
					// A body built with an error has no value, but what else
					// it recorded is still decided and reported. Any other
					// was decided when its constant was checked.
					sema.decide_obligations(self.strings, const_index);
				}
				AstNodeRef::Enum { enum_index, .. } => {
					sema.check_discriminants(self.strings, enum_index);
				}
				_ => {}
			}
		}
	}

	/// The body phase. Every signature exists, every constant is built and
	/// every fact is final, so a body may ask the type system anything;
	/// nothing it does is recorded for later. Function blocks and global
	/// initializers, in definition order, which is the order their
	/// diagnostics come out in.
	fn check_bodies(&mut self, sema: &mut Semantics) {
		for entry in self.entries {
			let ast = self.ast(entry.file_id);
			match entry.node {
				AstNodeRef::Function { item, .. } => {
					if let ast::Item::Function {
						header,
						body: Some(block),
					} = ast.item(item)
					{
						self.check_function_body(sema, entry, &header, block);
					}
				}
				AstNodeRef::TraitFunction { item, .. } => {
					// A required trait method has no block.
					if let ast::Item::Function {
						header,
						body: Some(block),
					} = ast.item(item)
					{
						self.check_function_body(sema, entry, &header, block);
					}
				}
				AstNodeRef::TraitImplFunction { item, .. }
				| AstNodeRef::InherentImplFunction { item, .. } => {
					let ast::Item::Function { header, body } = ast.item(item)
					else {
						unreachable!("an impl's function")
					};
					// An impl provides its functions: each has its body.
					match body {
						Some(block) => self
							.check_function_body(sema, entry, &header, block),
						None => {
							sema.diagnostics.push(
								report_missing_function_body(
									entry.file_id,
									header.name.span,
								),
							);
						}
					}
				}
				AstNodeRef::Global { global_index, item } => {
					let ast::Item::Global { name, value, .. } = ast.item(item)
					else {
						unreachable!("a global's entry is a global")
					};
					let Some(value) = value else {
						sema.diagnostics.push(report_missing_global_body(
							entry.file_id,
							name,
						));
						continue;
					};
					let owner = BodyOwner::Global(global_index);
					let scope = sema.owner_scope(owner);
					let env =
						sema.assumption_envs.normalized(scope.generic_frame);
					let ty = sema.global_value_type(global_index);
					let reported = sema.diagnostics.len();
					let (mut body, obligations) =
						BodyBuilder::new(sema, self, scope, env, owner)
							.check_body(value, ty);
					BodyContext::new(sema, self.strings, &mut body, scope, env)
						.decide(&obligations);
					self.body_scratch.recycle_obligations(obligations);
					sema.global_bodies[usize::from(global_index)] =
						Some(sema.push_body(body));
					if !sema.diagnostics[reported..].has_errors()
						&& sema
							.generic_frames
							.generic_count(scope.generic_frame)
							== 0
					{
						sema.evaluate_global(self.strings, global_index);
					}
				}
				_ => {}
			}
		}
	}

	/// Checks a function's block into its implementation, in the
	/// function's own type scope: its parameters, and an enclosing impl's or
	/// trait's.
	fn check_function_body(
		&mut self,
		sema: &mut Semantics,
		entry: &AstEntry,
		header: &ast::FunctionHeader,
		block: ast::BlockId,
	) {
		let SignatureQuery::Function(function_index) = entry.node.query()
		else {
			unreachable!("a function's entry is a function")
		};
		let owner = BodyOwner::Function(function_index);
		let scope = sema.owner_scope(owner);
		let env = sema.assumption_envs.normalized(scope.generic_frame);
		let reported = sema.diagnostics.len();
		let (mut body, obligations) = BodyBuilder::new(
			sema, self, scope, env, owner,
		)
		.check_function(function_index, header, block);
		BodyContext::new(sema, self.strings, &mut body, scope, env)
			.decide(&obligations);
		self.body_scratch.recycle_obligations(obligations);
		let ownership = if !sema.diagnostics[reported..].has_errors() {
			Some(super::ownership::check_body_ownership(
				sema,
				self.strings,
				&body,
				function_index,
				scope.file_id,
				env,
			))
		} else {
			None
		};
		let body_idx = sema.push_body(body);
		sema.body_ownership[usize::from(body_idx)] = ownership;
		sema.function_implementations[usize::from(function_index)] =
			FunctionImplementation::Defined(body_idx);
		// Static data is evaluated at compile time, so what fails in it is
		// reported here, for a function with no parameters. A generic one's
		// may depend on its arguments: each instance is evaluated, and
		// reported, where it is lowered.
		if !sema.diagnostics[reported..].has_errors()
			&& sema.generic_frames.generic_count(scope.generic_frame) == 0
		{
			let static_count =
				sema.bodies[usize::from(body_idx)].statics().len();
			for i in 0..static_count {
				let expr = sema.bodies[usize::from(body_idx)].statics()[i];
				let _ =
					sema.static_value(self.strings, function_index, &[], expr);
			}
		}
	}

	#[cfg(test)]
	pub(super) fn signature_location(
		&self,
		query: SignatureQuery,
	) -> SignatureLocation {
		let QueryState::Resolved(location) = self.query_state[&query].state
		else {
			unreachable!("`build` leaves every query resolved")
		};
		location
	}

	/// The subject a `where` predicate written in an item bounds: any type
	/// in scope, `None` once its failure is reported. A shorthand member
	/// path through the item's own parameters (`C::Item` for its `C`) is
	/// not resolved here: their bounds are not published yet, so the path
	/// reports that it depends on unfinished bounds and says to qualify the
	/// trait (`<C as Container>::Item`). Publishing bounds level by level
	/// would lift this; the qualified path says the same.
	fn where_subject(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		subject: ast::TypeId,
	) -> Option<TypeIndex> {
		let ty = self.resolve_type(
			sema,
			obligations,
			scope,
			subject,
			&mut InferPolicy::Reject,
		);
		(ty != TypeIndex::ERROR).then_some(ty)
	}

	/// A constant parameter's declared type, resolved in its own frame:
	/// an integer primitive, `Bool` or `Char`. Any other is reported and is
	/// `ERROR`; an untyped or parameter-typed constant is not supported yet
	/// (`notes/constant-parameters.md`).
	fn resolve_const_param_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		type_expr: ast::TypeId,
	) -> TypeIndex {
		let ty =
			self.resolve_constant_type(sema, obligations, scope, type_expr);
		if ty == TypeIndex::ERROR
			|| ty.is_integer()
			|| ty == TypeIndex::CONST_INT
			|| ty == TypeIndex::CONST_CHAR
			|| ty == TypeIndex::BOOL
			|| ty == TypeIndex::CHAR
		{
			return ty;
		}
		let site = self.type_site(scope.file_id, type_expr);
		let diagnostic = if ty.is_const_kind() || sema.types.has_param(ty) {
			Diagnostic::bug()
				.with_code(DiagnosticCode::Unsupported.code())
				.with_message(
					"a constant parameter whose type is not fixed by its \
					 declaration is not supported yet",
				)
				.with_label(site.primary_label())
				.with_note("declare it as an integer, `Bool` or `Char`")
		} else {
			let found = sema.type_formatter(self.strings).display_type(ty);
			Diagnostic::error()
				.with_code(DiagnosticCode::InvalidConstParamType.code())
				.with_message(format!(
					"a constant parameter cannot be of type `{found}`"
				))
				.with_label(site.primary_label())
				.with_note("its type is an integer, `Bool` or `Char`")
		};
		sema.diagnostics.push(diagnostic);
		TypeIndex::ERROR
	}

	/// Resolves one item's whole `<...>` parameter list: the duplicate-name
	/// check moved here from `decls.rs`'s prescan (see the module doc
	/// comment), plus each parameter's own bounds — which may name a
	/// sibling declared *later* in the same list (`Src: Memory::{ Size
	/// == S }, S: PointerSize`), hence resolved against the frame pushed for
	/// these params, once every name in it is already registered, rather
	/// than against `ast_params` directly.
	///
	/// Returns that frame — parented at `parent`, so a bound naming
	/// something from outer context (`Self`, an enclosing impl's own `<T>`)
	/// still resolves, and for the caller to go on using as the scope for
	/// the rest of this item's own signature. The params' bounds are
	/// resolved here too, into the frame's env (`assumption_envs`).
	pub(super) fn resolve_generic_params(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		owner: GenericFrameOwner,
		parent: GenericFrameIdx,
		scope: Option<ast::ItemScope>,
	) -> GenericFrameIdx {
		let ast = self.ast(file_id);
		let params = ast.list(
			scope
				.and_then(|scope| scope.params)
				.map_or(ast::List::EMPTY, |params| params.list),
		);
		let predicate_list = scope
			.and_then(|scope| scope.predicates)
			.map_or(ast::List::EMPTY, |predicates| predicates.list);
		let predicates = ast.list(predicate_list);
		// An impl always owns a frame, even an empty one: it is where a `Self`
		// written inside the impl finds the impl it means (`resolve_impl_self`).
		let is_impl = matches!(
			owner,
			GenericFrameOwner::InherentImpl(_)
				| GenericFrameOwner::TraitImpl(_)
		);
		if params.is_empty() && predicates.is_empty() && !is_impl {
			return parent;
		}

		for (index, param) in params.iter().enumerate() {
			if let Some(colliding_param) = params[..index]
				.iter()
				.find(|p| p.name().inner == param.name().inner)
				.map(|p| p.name())
			{
				sema.diagnostics.push(report_duplicate_generic_param(
					self.strings,
					file_id,
					param.name(),
					colliding_param,
				));
			}
		}

		let generic_frame = sema.generic_frames.push_param_frame(
			&mut sema.types,
			owner,
			parent,
			params.iter().map(|param| GenericParamDecl {
				name: param.name(),
				kind: match param {
					ast::GenericParam::Type { .. } => ParamKind::Type,
					ast::GenericParam::Const { .. } => ParamKind::Const {
						ty: TypeIndex::ERROR,
					},
				},
			}),
		);
		// Only an item that writes a bound states clauses, in an env of its
		// own; any other shares its parent's. The frame is bound before a
		// constant parameter's type or a predicate's subject is resolved,
		// which read its env (`const N: M::Size`).
		let states_clauses = !predicates.is_empty()
			|| params.iter().any(|param| param_bound(param).is_some());
		let parent_env = sema.assumption_envs.written(parent);
		let own_env = states_clauses
			.then(|| sema.assumption_envs.push_pending(parent_env, None));
		sema.assumption_envs.bind_frame(
			generic_frame,
			own_env.unwrap_or(parent_env),
			states_clauses,
		);

		// What the bounds are written on: each parameter's, then each
		// `where` predicate's, a bound on one subject written twice being
		// merged. Every bound is a requirement; one is assumed as written
		// only when its subject is abstract (`TypeInterner::is_abstract`),
		// since any other type takes traits from impls alone. A bound on
		// another subject (`Self` in a trait impl's function, the impl's
		// target) is assumed once normalized (`Semantics::normalize_env`),
		// which construction cannot do.
		let scope = LexicalScope {
			file_id,
			namespace,
			generic_frame,
		};
		let own = sema.generic_frames.param_types(generic_frame).to_vec();
		let mut written: Vec<WrittenBound> = Vec::new();
		for (param, &subject) in params.iter().zip(&own) {
			written.push(WrittenBound {
				subject,
				bounds: param_bound(param).into_iter().collect(),
			});
		}
		let mut constant_predicates = Vec::new();
		let mut compare_predicates = Vec::new();
		for (predicate, &span) in
			predicates.iter().zip(ast.spans(predicate_list))
		{
			let (subject, bound) = match *predicate {
				ast::WherePredicate::Bound { subject, bound } => {
					(subject, bound)
				}
				// Resolved once constant parameters have their types, which
				// a constant's arguments and the type may name.
				ast::WherePredicate::Representable { constant, ty } => {
					constant_predicates.push((constant, ty, span));
					continue;
				}
				ast::WherePredicate::Compare { lhs, op, rhs } => {
					compare_predicates.push((lhs, op, rhs, span));
					continue;
				}
			};
			let Some(subject) =
				self.where_subject(sema, obligations, scope, subject)
			else {
				continue;
			};
			match written.iter_mut().find(|entry| entry.subject == subject) {
				Some(entry) => entry.bounds.push(bound),
				None => written.push(WrittenBound {
					subject,
					bounds: smallvec::smallvec![bound],
				}),
			}
		}
		match owner {
			GenericFrameOwner::Struct(index) => {
				sema.structs[usize::from(index)].generic_params = generic_frame
			}
			GenericFrameOwner::Function(index) => {
				sema.functions[usize::from(index)].generic_params =
					generic_frame
			}
			_ => {}
		}

		// A single walk per written bound decides which bound occurrences
		// exist; both the membership pass below and the source-bound pass
		// after it consume that same decided tree, so they cannot disagree
		// about what they saw. See `collect_bound_occurrences`.
		let mut bounded = Vec::new();
		for entry in &written {
			let mut occurrences = Vec::new();
			for &bound in &entry.bounds {
				self.collect_bound_occurrences(
					sema,
					file_id,
					namespace,
					bound,
					&mut occurrences,
				);
			}
			bounded.push((entry.subject, occurrences));
		}

		// Publish every sibling's memberships first: an equality's value,
		// resolved next, can name the members they supply. No value is
		// resolved here. A bound on a subject that is not abstract is
		// required as written and assumed by no env; the frame's own env
		// gets the rest, with what their traits bring in (`PublishedRuns`).
		let mut required_traits = PartitionedClauses::default();
		let mut own_traits = PartitionedClauses::default();
		for (subject, occurrences) in &bounded {
			let dst = if sema.types.is_abstract(*subject) {
				&mut own_traits
			} else {
				&mut required_traits
			};
			self.collect_occurrence_clauses(sema, dst, *subject, occurrences);
		}
		if states_clauses {
			let provisional =
				sema.clauses.push_traits(&required_traits, &own_traits);
			sema.assumption_envs.publish(generic_frame, provisional);
		}

		// Constant parameters' types, once every subject's memberships are
		// published: `const N: M::Size` selects `Size` from `M: Memory`.
		// The values of bindings, resolved next, may name these constants.
		for (index, param) in params.iter().enumerate() {
			if let ast::GenericParam::Const { ty, .. } = *param {
				let ty = self.resolve_const_param_type(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame,
					},
					ty,
				);
				sema.generic_frames.resolve_const_kind(
					&mut sema.types,
					generic_frame,
					u32::try_from(index).unwrap(),
					ty,
				);
			}
		}

		// Resolve source bounds now that every sibling has provisional
		// memberships published, so an equality RHS can reference them.
		// Bound IDs were published above; filling their sources preserves them.
		for (subject, occurrences) in &bounded {
			self.fill_source_bounds(
				sema,
				obligations,
				scope,
				*subject,
				occurrences,
			);
		}

		let mut required_values = PartitionedClauses::default();
		let mut own_values = PartitionedClauses::default();
		for (subject, occurrences) in &bounded {
			let ids: Box<[SourceClauseId]> =
				occurrences.iter().map(|o| o.id).collect();
			let dst = if sema.types.is_abstract(*subject) {
				&mut own_values
			} else {
				&mut required_values
			};
			sema.collect_value_clauses(self.strings, dst, *subject, &ids);
		}
		for (constant, ty, span) in constant_predicates {
			let Some(clause) = self.constant_predicate(
				sema,
				obligations,
				scope,
				(constant, ty),
				span,
			) else {
				continue;
			};
			let dst = if super::clauses::is_abstract_const_term(
				&sema.types,
				&sema.decls,
				clause.constant,
			) {
				&mut own_values
			} else {
				&mut required_values
			};
			dst.written.push(Clause::Representable(clause));
		}
		for (lhs, op, rhs, span) in compare_predicates {
			let Some(clause) = self.compare_predicate(
				sema,
				obligations,
				scope,
				(lhs, op, rhs),
				span,
			) else {
				continue;
			};
			let dst = if clause.is_abstract(&sema.types, &sema.decls) {
				&mut own_values
			} else {
				&mut required_values
			};
			dst.written.push(Clause::Compare(clause));
		}
		if states_clauses {
			let bounds = sema.clauses.push_final(
				(&required_traits, &required_values),
				(&own_traits, &own_values),
			);
			sema.assumption_envs.publish(generic_frame, bounds);
		}
		generic_frame
	}

	/// The representability clause `where (const CONSTANT: Type)` states,
	/// written at `span`: about an untyped constant, named by its reference.
	/// `None` when it names a constant parameter or a typed constant,
	/// reported.
	fn constant_predicate(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		(constant, ty): (ast::ConstId, ast::TypeId),
		span: TextSpan,
	) -> Option<RepresentableClause> {
		let ast = self.ast(scope.file_id);
		let ast::ConstArgument::Named(path) = ast.constant(constant) else {
			unreachable!("the parser reads a constant clause's path")
		};
		let at = SourceSpan::new(scope.file_id, ast.const_span(constant));
		let reference = self.resolve_const_path(
			sema,
			obligations,
			scope,
			Spanned {
				inner: path,
				span: at.span,
			},
			&mut InferPolicy::Reject,
		);
		match *sema.types.resolve(reference) {
			_ if reference == TypeIndex::ERROR => return None,
			Type::ConstRef { constant, .. } => {
				let status = self.ensure_signature(
					sema,
					QueryInfo {
						query: SignatureQuery::Const(constant),
						requested_at: None,
					},
				);
				// Without its signature (a cycle, reported where it closes) the
				// clause is kept as written.
				let declared = sema.constants[usize::from(constant)].ty;
				if matches!(status, SignatureStatus::Available(_))
					&& !declared.is_const_kind()
				{
					let diagnostic = sema.report_typed_constant_bound(
						self.strings,
						at,
						constant,
						declared,
					);
					sema.diagnostics.push(diagnostic);
					return None;
				}
			}
			Type::GenericParam { .. }
				if sema.types.const_param_type(reference)
					== Some(TypeIndex::CONST_INT) => {}
			_ => {
				sema.diagnostics
					.push(report_constant_parameter_predicate(at));
				return None;
			}
		}
		let resolved = self.resolve_type_expression(
			sema,
			obligations,
			scope,
			ty,
			&mut InferPolicy::Reject,
		);
		let id = sema.source_clauses.push_constant(ConstantClause {
			ty: Spanned {
				inner: resolved,
				span: ast.type_span(ty),
			},
			span: SourceSpan::new(scope.file_id, span),
		});
		Some(RepresentableClause {
			constant: reference,
			ty: resolved,
			source: RepresentableSource::Predicate(id),
			origin: id,
		})
	}

	fn check_compare_int_type(
		&self,
		sema: &mut Semantics,
		declared: TypeIndex,
		at: SourceSpan,
	) -> bool {
		if declared == TypeIndex::ERROR
			|| declared.is_integer()
			|| declared == TypeIndex::CONST_INT
			|| declared == TypeIndex::CHAR
			|| declared == TypeIndex::CONST_CHAR
		{
			return true;
		}
		let found = sema.type_formatter(self.strings).display_type(declared);
		sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::InvalidConstParamType.code())
				.with_message(format!(
					"a constant comparison requires an integer or character, \
					 found `{found}`"
				))
				.with_label(at.primary_label()),
		);
		false
	}

	/// Resolves one integer or character constant path for a comparison
	/// clause, returning `(reference, declared_ty)`.
	fn resolve_compare_path(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		constant: ast::ConstId,
		path: ast::ConstPath,
	) -> Option<(TypeIndex, TypeIndex)> {
		let at = SourceSpan::new(
			scope.file_id,
			self.ast(scope.file_id).const_span(constant),
		);
		let reference = self.resolve_const_path(
			sema,
			obligations,
			scope,
			Spanned {
				inner: path,
				span: at.span,
			},
			&mut InferPolicy::Reject,
		);
		if reference == TypeIndex::ERROR {
			return None;
		}
		let declared = match *sema.types.resolve(reference) {
			Type::ConstRef { constant, .. } => {
				let status = self.ensure_signature(
					sema,
					QueryInfo {
						query: SignatureQuery::Const(constant),
						requested_at: None,
					},
				);
				if matches!(status, SignatureStatus::Available(_)) {
					sema.constants[usize::from(constant)].ty
				} else {
					TypeIndex::CONST_INT
				}
			}
			Type::GenericParam { .. } => {
				sema.types.const_param_type(reference)?
			}
			_ => return None,
		};
		self.check_compare_int_type(sema, declared, at)
			.then_some((reference, declared))
	}

	/// Resolves the right-hand side of a constant comparison clause against
	/// `lhs_ty`, enforcing WX's one-way coercion rule: `char` coerces to
	/// `Char` and integers, while integers never coerce to `Char`/`char`.
	fn resolve_compare_rhs(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		lhs_ty: TypeIndex,
		rhs: ast::ConstId,
	) -> Option<TypeIndex> {
		let ast = self.ast(scope.file_id);
		let span = ast.const_span(rhs);
		let at = SourceSpan::new(scope.file_id, span);
		let lhs_is_char =
			lhs_ty == TypeIndex::CHAR || lhs_ty == TypeIndex::CONST_CHAR;
		match ast.constant(rhs) {
			ast::ConstArgument::Literal(
				ast::Literal::Int(_) | ast::Literal::NegInt(_),
			) if lhs_is_char => {
				let formatter = sema.type_formatter(self.strings);
				sema.diagnostics.push(super::literals::report_mismatch(
					&formatter,
					at,
					lhs_ty,
					TypeIndex::CONST_INT,
				));
				None
			}
			ast::ConstArgument::Literal(ast::Literal::Int(magnitude)) => {
				Some(sema.types.intern(Type::value(magnitude)))
			}
			ast::ConstArgument::Literal(ast::Literal::NegInt(magnitude)) => {
				Some(sema.types.intern(Type::exact_int(-i128::from(magnitude))))
			}
			ast::ConstArgument::Literal(ast::Literal::Char) => {
				let source = &self.files.get(scope.file_id).unwrap().source;
				match parse_char_literal(span.extract_str(source)) {
					Ok(ch) => Some(sema.types.intern(Type::CharValue(ch))),
					Err(error) => {
						sema.diagnostics.push(error.diagnostic(at));
						None
					}
				}
			}
			ast::ConstArgument::Literal(_) => {
				sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::InvalidConstParamType.code())
						.with_message(
							"a constant comparison requires an integer or \
							 character literal or constant",
						)
						.with_label(at.primary_label()),
				);
				None
			}
			ast::ConstArgument::Named(path) => {
				let (rhs_ref, rhs_ty) = self.resolve_compare_path(
					sema,
					obligations,
					scope,
					rhs,
					path,
				)?;
				let compatible = lhs_ty == TypeIndex::ERROR
					|| rhs_ty == TypeIndex::ERROR
					|| if lhs_is_char {
						rhs_ty == TypeIndex::CHAR
							|| rhs_ty == TypeIndex::CONST_CHAR
					} else {
						rhs_ty.is_integer()
							|| rhs_ty == TypeIndex::CONST_INT
							|| rhs_ty == TypeIndex::CONST_CHAR
					};
				if !compatible {
					let formatter = sema.type_formatter(self.strings);
					sema.diagnostics.push(super::literals::report_mismatch(
						&formatter, at, lhs_ty, rhs_ty,
					));
					return None;
				}
				Some(rhs_ref)
			}
			ast::ConstArgument::Infer | ast::ConstArgument::Error => None,
		}
	}

	/// The comparison clause `where (const LHS op RHS)` states, written at
	/// `span`.
	fn compare_predicate(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		(lhs, op, rhs): (ast::ConstId, ast::ConstCompareOp, ast::ConstId),
		span: TextSpan,
	) -> Option<CompareClause> {
		let ast = self.ast(scope.file_id);
		let ast::ConstArgument::Named(lhs_path) = ast.constant(lhs) else {
			unreachable!("the parser reads a constant clause's path")
		};
		let (lhs_ref, lhs_ty) =
			self.resolve_compare_path(sema, obligations, scope, lhs, lhs_path)?;
		let rhs_val =
			self.resolve_compare_rhs(sema, obligations, scope, lhs_ty, rhs)?;
		let id = sema
			.source_clauses
			.push_compare(SourceSpan::new(scope.file_id, span));
		Some(CompareClause {
			lhs: lhs_ref,
			op,
			rhs: rhs_val,
			source: RepresentableSource::Predicate(id),
			origin: id,
		})
	}

	/// Resolves a written impl target in the impl's own parameter frame. The
	/// dispatch head only identifies candidates; its arguments are checked and
	/// retained here so matching can use the full target later.
	fn resolve_impl_target(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		path: &ast::Path,
		target: Option<Spanned<ItemLoc>>,
	) -> TypeIndex {
		let Some(target) = target else {
			return TypeIndex::ERROR;
		};
		let segments = self.ast(scope.file_id).list(path.segments);
		let Some(segment) = segments.last() else {
			unreachable!("an impl target path is nonempty")
		};
		let Some(head) = ImplTarget::of_declaration(&sema.decls, target.inner)
		else {
			unreachable!("dispatch keeps only targets with a bucket")
		};
		let ImplTarget::Struct(struct_index) = head else {
			if segment.type_args.is_some() {
				sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::TypeArgumentCountMismatch.code(),
						)
						.with_message(
							"this impl target does not take type arguments",
						)
						.with_label(
							SourceSpan::new(scope.file_id, segment.ident.span)
								.primary_label(),
						),
				);
				return TypeIndex::ERROR;
			}
			return sema.impl_target_type(head);
		};
		let query = SignatureQuery::StructParams(struct_index);
		if matches!(self.query_state[&query].state, QueryState::Pending) {
			let _ = self.ensure_signature(
				sema,
				QueryInfo {
					query,
					requested_at: Some(SourceSpan::new(
						scope.file_id,
						segment.ident.span,
					)),
				},
			);
		}
		let params_frame =
			sema.structs[usize::from(struct_index)].generic_params;
		let Some(instances) = self.ensure_package_instances(
			sema,
			scope,
			segments,
			SourceSpan::new(scope.file_id, ast::AST::path_span(segments)),
		) else {
			return TypeIndex::ERROR;
		};
		let pkg_args = sema.compose_package_args(
			&instances,
			sema.decls.package_id(target.inner),
		);
		let args = self.resolve_free_item_type_args(
			sema,
			obligations,
			scope,
			segment,
			params_frame,
			&pkg_args,
			GenericFrameOwner::Struct(struct_index),
			&mut InferPolicy::Reject,
			OmittedTypeArgs::Missing,
		);
		let ty = sema.types.intern_struct(struct_index, &args);
		// The target is a written type, checked whole as `resolve_type`
		// checks one.
		if ty != TypeIndex::ERROR {
			let ast = self.ast(scope.file_id);
			obligations.push(TypeObligation::WellFormed {
				frame: scope.generic_frame,
				ty,
				reference: SourceSpan::new(
					scope.file_id,
					TextSpan::new(
						path.span(ast).start,
						ast.type_args_span(segment).end,
					),
				),
			});
		}
		ty
	}

	/// `query`'s own entry, its file and node — `decls.rs`'s output, so this is pure
	/// identity: reading it never forces `ensure_signature` and is valid
	/// the moment `Semantics` exists, before any query has run at
	/// all. This is how a pre-seeded kind's own index
	/// (`AstNodeRef::Trait { trait_index, .. }` and friends) is read
	/// without forcing that item's signature — the six pre-seeded kinds no
	/// longer get an early `SignatureLocation` seeded into `query_state`;
	/// they get this instead, which was already sitting there.
	pub(super) fn ast_entry(&self, query: SignatureQuery) -> &AstEntry {
		&self.entries[self.ast_index(query) as usize]
	}

	/// The declaration's position in parse order, which is definition order.
	pub(super) fn ast_index(&self, query: SignatureQuery) -> u32 {
		self.query_state[&query].ast_index
	}

	/// The demand-driven driver: computes `query`'s signature if it hasn't
	/// been already. The two checks below are safe to return early from —
	/// nothing has been pushed onto `query_stack` yet at that point. Past
	/// that, no early `return`: `query_stack`'s frame has to pop and
	/// `state` has to reach `Resolved` no matter which arm runs below, or
	/// this query is left `InProgress` forever.
	/// The syntax tree of the file `file_id`, where the ids a declaration
	/// written there holds are read.
	pub(super) fn ast(&self, file_id: FileId) -> &'ast ast::AST {
		&self.asts[file_id.as_usize()]
	}

	/// Where a function's one parameter type is written (when it writes one
	/// alone) and where its result type is, if written.
	fn function_type_spans(
		&self,
		file_id: FileId,
		header: &ast::FunctionHeader,
	) -> (Option<TextSpan>, Option<TextSpan>) {
		let ast = self.ast(file_id);
		let args = match ast.list(header.params) {
			[param] => param.ty.map(|ty| ast.type_span(ty)),
			_ => None,
		};
		(args, header.result.map(|result| ast.type_span(result)))
	}

	/// Where the type `ty`, written in the file `file_id`, is.
	pub(super) fn type_site(
		&self,
		file_id: FileId,
		ty: ast::TypeId,
	) -> SourceSpan {
		SourceSpan::new(file_id, self.ast(file_id).type_span(ty))
	}

	pub(super) fn ensure_signature(
		&mut self,
		sema: &mut Semantics,
		request: QueryInfo,
	) -> SignatureStatus {
		match self.query_state[&request.query].state {
			QueryState::Resolved(location) => {
				return SignatureStatus::Available(location);
			}
			QueryState::CycleReported => {
				return SignatureStatus::CycleReported;
			}
			QueryState::InProgress => {
				self.query_state.get_mut(&request.query).unwrap().state =
					QueryState::CycleReported;
				return SignatureStatus::Cycle;
			}
			QueryState::Pending => {}
		}

		self.query_state.get_mut(&request.query).unwrap().state =
			QueryState::InProgress;
		self.query_stack.push(request);

		let entry =
			&self.entries[self.query_state[&request.query].ast_index as usize];
		// A nested query keeps its own list, so this one's obligations join
		// the shared list as one run when it finishes.
		let mut obligations = Vec::new();
		let location = match request.query {
			SignatureQuery::StructParams(struct_index) => self
				.compute_struct_params(
					sema,
					&mut obligations,
					entry.file_id,
					entry.namespace,
					entry.node,
					struct_index,
				),
			_ => self.compute_signature(
				sema,
				&mut obligations,
				entry.file_id,
				entry.namespace,
				entry.node,
			),
		};

		self.query_stack.pop();
		let start = u32::try_from(self.obligations.len()).unwrap();
		self.obligations.extend(obligations);
		let end = u32::try_from(self.obligations.len()).unwrap();
		let entry = self.query_state.get_mut(&request.query).unwrap();
		entry.state = QueryState::Resolved(location);
		entry.obligations = start..end;
		SignatureStatus::Available(location)
	}

	/// Resolves a `func`'s generic params, parameter types and return type.
	/// Shared by `AstNodeRef::Function` and `AstNodeRef::ImportedFunction` —
	/// both a plain/declared free function and an imported one carry the
	/// exact same `ast::FunctionHeader` shape, so there's nothing about
	/// resolution itself that differs once that signature is in hand.
	fn resolve_function_signature(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		function_index: FunctionIdx,
		scope: Option<ast::ItemScope>,
		header: &ast::FunctionHeader,
	) -> SignatureLocation {
		let pkg_frame = sema
			.package_frame(sema.decls.namespaces.scope(namespace).package_id);
		let generic_frame = self.resolve_generic_params(
			sema,
			obligations,
			file_id,
			namespace,
			GenericFrameOwner::Function(function_index),
			pkg_frame,
			scope,
		);

		let param_types: SmallVec<[TypeIndex; 4]> = self
			.ast(file_id)
			.list(header.params)
			.iter()
			.map(|param| {
				// A free function has no `Self`: its `self` was reported
				// where it is written.
				let receiver =
					param.binding.name.inner == Keyword::SelfLower.symbol();
				if receiver {
					return TypeIndex::ERROR;
				}
				let policy = &mut InferPolicy::Reject;
				// A type left out is `_`, which a signature rejects; a slot
				// whose name is missing was reported by the parser.
				let Some(ty) = param.ty else {
					if param.binding.is_missing() {
						return TypeIndex::ERROR;
					}
					return resolve_infer(
						sema,
						file_id,
						param.binding.name.span,
						InferVarOrigin::Placeholder,
						policy,
					);
				};
				self.resolve_value_type(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame,
					},
					ty,
					policy,
				)
			})
			.collect();

		let param_types = sema.types.push_list(&param_types);
		let (return_type, result_ownership) = self.resolve_function_result(
			sema,
			obligations,
			LexicalScope {
				file_id,
				namespace,
				generic_frame,
			},
			function_index,
			header,
			param_types,
		);

		sema.resolve_function_impls(
			obligations,
			file_id,
			function_index,
			generic_frame,
			param_types,
			return_type,
			self.function_type_spans(file_id, header),
		);
		sema.functions[usize::from(function_index)] = FunctionSignature {
			generic_params: generic_frame,
			param_types,
			return_type,
			result_ownership,
		};
		SignatureLocation::Function(function_index)
	}

	/// Resolve a member in its parent's scope (the trait's or the impl's),
	/// with a child frame for method generics. Definition collection already
	/// validates receiver position.
	fn resolve_member_function_signature(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		function_index: FunctionIdx,
		parent: GenericFrameIdx,
		scope: Option<ast::ItemScope>,
		header: &ast::FunctionHeader,
	) -> SignatureLocation {
		let frame = self.resolve_generic_params(
			sema,
			obligations,
			file_id,
			namespace,
			GenericFrameOwner::Function(function_index),
			parent,
			scope,
		);

		// Definition collection diagnoses misplaced receivers.
		let param_types: SmallVec<[TypeIndex; 4]> = self
			.ast(file_id)
			.list(header.params)
			.iter()
			.map(|param| {
				let policy = &mut InferPolicy::Reject;
				// A type left out is `_`, which a signature rejects; a slot
				// whose name is missing was reported by the parser.
				let Some(ty) = param.ty else {
					if param.binding.is_missing() {
						return TypeIndex::ERROR;
					}
					return resolve_infer(
						sema,
						file_id,
						param.binding.name.span,
						InferVarOrigin::Placeholder,
						policy,
					);
				};
				self.resolve_value_type(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame: frame,
					},
					ty,
					policy,
				)
			})
			.collect();

		let param_types = sema.types.push_list(&param_types);

		if let Some(param) = self.ast(file_id).list(header.params).first()
			&& param.binding.name.inner == Keyword::SelfLower.symbol()
			&& let Some(written) = param.ty
		{
			let self_type = match sema.generic_frames.owner(parent) {
				GenericFrameOwner::Trait(_) => {
					sema.generic_frames.param_types(parent)[0]
				}
				GenericFrameOwner::InherentImpl(_)
				| GenericFrameOwner::TraitImpl(_) => {
					sema.resolve_impl_self(parent)
						.expect("a member's impl header is resolved")
						.1
				}
				_ => unreachable!("a member's parent is a trait or impl"),
			};
			obligations.push(TypeObligation::ReceiverType {
				frame,
				ty: sema.types.list(param_types)[0],
				self_type,
				reference: self.type_site(file_id, written),
			});
		}

		let (return_type, result_ownership) = self.resolve_function_result(
			sema,
			obligations,
			LexicalScope {
				file_id,
				namespace,
				generic_frame: frame,
			},
			function_index,
			header,
			param_types,
		);

		sema.resolve_function_impls(
			obligations,
			file_id,
			function_index,
			frame,
			param_types,
			return_type,
			self.function_type_spans(file_id, header),
		);
		sema.functions[usize::from(function_index)] = FunctionSignature {
			generic_params: frame,
			param_types,
			return_type,
			result_ownership,
		};
		SignatureLocation::Function(function_index)
	}

	/// A function's result: its type, and for `-> &{p} T`, what it borrows.
	/// A borrowed result's origin is one borrowing parameter, by name, in a
	/// mode no stronger than the parameter's; a `&mut` result is an address
	/// (`notes/borrow-bindings.md`, 5.1). Without a written type it is the
	/// parameter's. A result reported here is `ResultOwnership::Error`, of
	/// its content type, so the body's return is not reported again.
	fn resolve_function_result(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		function_index: FunctionIdx,
		header: &ast::FunctionHeader,
		param_types: TypeList,
	) -> (TypeIndex, ResultOwnership) {
		let Some(result) = header.result else {
			return (TypeIndex::UNIT, ResultOwnership::Owned);
		};
		let ast = self.ast(scope.file_id);
		let ast::TypeExpression::Borrow {
			mode,
			origin,
			content,
		} = ast.ty(result)
		else {
			let ty = self.resolve_value_type(
				sema,
				obligations,
				scope,
				result,
				&mut InferPolicy::Reject,
			);
			return (ty, ResultOwnership::Owned);
		};
		let mode = BorrowMode::from(mode);
		let site = |span| SourceSpan::new(scope.file_id, span);
		let origin = ast.list(origin);
		let params = ast.list(header.params);
		let found = params
			.iter()
			.position(|param| param.binding.name.inner == origin[0].inner);
		let checked = match (origin, found) {
			([root], _) if root.inner == Keyword::Underscore.symbol() => {
				Err(report_unnamed_result_origin(site(root.span)))
			}
			([_, field, ..], _) => {
				Err(report_unsupported_origin_path(site(field.span)))
			}
			([root], _) if root.inner == Keyword::Static.symbol() => {
				match (mode, content) {
					(BorrowMode::Exclusive, _) => {
						Err(report_exclusive_static_result(site(root.span)))
					}
					(_, None) => Err(report_static_result_without_content(
						site(ast.type_span(result)),
					)),
					_ => Ok(ResultOrigin::Static),
				}
			}
			([root], None) => Err(report_unknown_result_origin(
				self.strings,
				site(root.span),
				root.inner,
			)),
			([root], Some(at)) => {
				let param_mode = sema.decls.param_mode(function_index, at);
				match (param_mode, mode) {
					(BindingMode::Owned, _) => Err(report_owned_result_origin(
						self.strings,
						site(root.span),
						site(params[at].binding.name.span),
						root.inner,
					)),
					(
						BindingMode::Borrowed(BorrowMode::Shared),
						BorrowMode::Exclusive,
					) => Err(report_stronger_result_borrow(
						self.strings,
						site(root.span),
						site(params[at].binding.name.span),
						root.inner,
					)),
					_ => Ok(ResultOrigin::Parameter(ParamIdx::new(at as u32))),
				}
			}
			([], _) => unreachable!("the parser reads an origin's root"),
		};
		let content = match content {
			Some(content) => self.resolve_value_type(
				sema,
				obligations,
				scope,
				content,
				&mut InferPolicy::Reject,
			),
			None => match checked {
				Ok(ResultOrigin::Parameter(at)) => {
					sema.types.list(param_types)[usize::from(at)]
				}
				Ok(ResultOrigin::Static) => {
					unreachable!("a static result is checked for content")
				}
				Err(_) => TypeIndex::ERROR,
			},
		};
		let origin = match checked {
			Ok(origin) => origin,
			Err(diagnostic) => {
				sema.diagnostics.push(diagnostic);
				return (content, ResultOwnership::Error);
			}
		};
		// A `&mut` result of a value would need a write-back when its loan
		// ends; only an address, which writes through, is supported yet.
		if mode == BorrowMode::Exclusive
			&& content != TypeIndex::ERROR
			&& !matches!(sema.types.resolve(content), Type::Pointer { .. })
		{
			sema.diagnostics.push(report_exclusive_value_result(site(
				ast.type_span(result),
			)));
			return (content, ResultOwnership::Error);
		}
		(
			content,
			ResultOwnership::Borrowed(ResultBorrow { mode, origin }),
		)
	}

	/// Resolve a constant's required annotation in its declaration scope.
	fn resolve_constant_signature(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		const_index: ConstIdx,
		frame: GenericFrameIdx,
		name: Spanned<SymbolU32>,
		ty: Option<ast::TypeId>,
	) -> SignatureLocation {
		let lexical = LexicalScope {
			file_id,
			namespace,
			generic_frame: frame,
		};
		let ty = match ty {
			Some(type_expr) => self.resolve_constant_type(
				sema,
				obligations,
				lexical,
				type_expr,
			),
			None => {
				sema.diagnostics
					.push(report_missing_constant_type(file_id, name));
				TypeIndex::ERROR
			}
		};
		sema.constants[usize::from(const_index)] = ConstantSignature {
			ty,
			generic_params: frame,
		};
		SignatureLocation::Constant(const_index)
	}

	/// Checks a constant's initializer into its `Body` (`const_bodies`).
	fn build_const_body(
		&mut self,
		sema: &mut Semantics,
		const_index: ConstIdx,
	) {
		debug_assert!(matches!(
			sema.const_bodies[usize::from(const_index)],
			ConstBody::NotBuilt
		));
		let query = SignatureQuery::Const(const_index);
		let entry = &self.entries[self.query_state[&query].ast_index as usize];
		let scope = sema.owner_scope(BodyOwner::Const(const_index));
		// Built before any frame's env is normalized: evaluating constants
		// needs their bodies, and normalizing may evaluate.
		let assumption_env = sema.assumption_envs.written(scope.generic_frame);
		let ast = self.ast(entry.file_id);
		let value = match entry.node {
			AstNodeRef::Constant { item, .. }
			| AstNodeRef::TraitImplConstant { item, .. }
			| AstNodeRef::InherentImplConst { item, .. } => {
				let ast::Item::Const { name, value, .. } = ast.item(item)
				else {
					unreachable!("a constant's entry is a constant")
				};
				// Only a trait's constant leaves its value to the impls.
				let Some(value) = value else {
					sema.diagnostics.push(report_missing_constant_body(
						entry.file_id,
						name,
					));
					sema.const_bodies[usize::from(const_index)] =
						ConstBody::Missing;
					return;
				};
				value
			}
			AstNodeRef::TraitConst { item, .. } => {
				let ast::Item::Const { value, .. } = ast.item(item) else {
					unreachable!()
				};
				// A required trait constant has no initializer.
				let Some(value) = value else {
					sema.const_bodies[usize::from(const_index)] =
						ConstBody::Missing;
					return;
				};
				value
			}
			AstNodeRef::EnumVariant {
				enum_index,
				variant,
				..
			} => {
				let variant = ast.enum_variant(variant);
				let repr = sema.enum_repr(enum_index);
				// The run is contiguous (`EnumDecl::variants`), so the variant
				// before this one is the constant before it.
				let first =
					sema.decls.enums[usize::from(enum_index)].variants.start;
				let previous = (const_index != first)
					.then(|| ConstIdx::new(u32::from(const_index) - 1));
				let (body, obligations) = BodyBuilder::new(
					sema,
					self,
					scope,
					assumption_env,
					BodyOwner::Const(const_index),
				)
				.check_variant_value(&variant, previous, repr);
				if obligations.is_empty() {
					self.body_scratch.recycle_obligations(obligations);
					sema.keep_const_body(
						const_index,
						body,
						Obligations::default(),
					);
				} else {
					sema.keep_const_body(const_index, body, obligations);
				}
				return;
			}
			_ => unreachable!("a constant's entry is a constant"),
		};
		let ty = sema.constants[usize::from(const_index)].ty;
		let (body, obligations) = BodyBuilder::new(
			sema,
			self,
			scope,
			assumption_env,
			BodyOwner::Const(const_index),
		)
		.check_body(value, ty);
		if obligations.is_empty() {
			self.body_scratch.recycle_obligations(obligations);
			sema.keep_const_body(const_index, body, Obligations::default());
		} else {
			sema.keep_const_body(const_index, body, obligations);
		}
	}

	/// Resolves and validates a `memory` declaration's `Size` and fills in
	/// its synthetic `Memory` impl. Shared by `AstNodeRef::Memory` and
	/// `AstNodeRef::ImportedMemory` — a declared memory and an imported one
	/// resolve identically once their `size` type expression is in hand.
	fn resolve_memory_signature(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		memory_index: MemoryIdx,
		size: ast::TypeId,
	) -> SignatureLocation {
		let memory_decl = &sema.decls.memories[usize::from(memory_index)];
		let trait_impl_index = memory_decl.trait_impl_index;
		let size_assoc_type_index = memory_decl.size_assoc_type_index;
		let pkg_frame = sema
			.package_frame(sema.decls.namespaces.scope(namespace).package_id);
		let pkg_args = sema.generic_frames.identity_args(pkg_frame).to_vec();

		let resolved_size = self.resolve_assoc_value(
			sema,
			obligations,
			LexicalScope {
				file_id,
				namespace,
				generic_frame: pkg_frame,
			},
			trait_impl_index,
			size_assoc_type_index,
			size,
		);

		// `Size`'s actual constraint (`PointerSize`) lives on `Memory`'s own
		// declaration, not hardcoded here: the check recorded below validates
		// against it, the same path any other associated-type binding takes.
		let memory_trait = sema.decls.intrinsics.memory.expect(
			"checked by impls.rs's dispatch pass before any signature is resolved",
		);
		let size_symbol = self
			.strings
			.get("Size")
			.expect("interned by synthesize_memory_impl during pre-scan");
		let declared_size_index = {
			let trait_decl = &sema.decls.traits[usize::from(memory_trait)];
			let &member_index = trait_decl
				.bindings
				.get(&size_symbol)
				.expect("the core's `Memory` trait must declare `Size`");
			let MemberKind::AssociatedType(index) =
				trait_decl.members[usize::from(member_index)].kind
			else {
				panic!("the core's `Memory::Size` must be an associated type")
			};
			index
		};
		let memory_type = sema.types.intern_memory(memory_index, &pkg_args);
		sema.record_bounds_check(
			obligations,
			pkg_frame,
			BoundRequirements::AssociatedType {
				declaration: declared_size_index,
				trait_index: memory_trait,
				receiver: memory_type,
				value: resolved_size,
			},
			self.type_site(file_id, size),
			GenericFrameOwner::Trait(memory_trait),
		);

		sema.aliases[usize::from(size_assoc_type_index)] =
			Some(AliasSignature::impl_value(pkg_frame, resolved_size));
		sema.check_memory_limits(file_id, memory_index, resolved_size);
		sema.trait_impls[usize::from(trait_impl_index)] =
			Some(TraitImplSignature {
				generic_params: pkg_frame,
				trait_args: TypeList::EMPTY,
				target: memory_type,
			});
		SignatureLocation::Memory(memory_index)
	}

	/// Resolves a struct's type parameters into its frame.
	fn compute_struct_params(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		ast_node: AstNodeRef,
		struct_index: StructIdx,
	) -> SignatureLocation {
		let AstNodeRef::Struct { item, .. } = ast_node else {
			unreachable!("a struct's parameters are read from its declaration")
		};
		let scope = self.ast(file_id).item_scope(item);
		let pkg_frame = sema
			.package_frame(sema.decls.namespaces.scope(namespace).package_id);
		let generic_frame = self.resolve_generic_params(
			sema,
			obligations,
			file_id,
			namespace,
			GenericFrameOwner::Struct(struct_index),
			pkg_frame,
			scope,
		);
		sema.structs[usize::from(struct_index)].generic_params = generic_frame;
		SignatureLocation::Struct(struct_index)
	}

	fn compute_signature(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		file_id: FileId,
		namespace: Scope,
		ast_node: AstNodeRef,
	) -> SignatureLocation {
		let ast = self.ast(file_id);
		let pkg_frame = sema
			.package_frame(sema.decls.namespaces.scope(namespace).package_id);
		match ast_node {
			AstNodeRef::PackageParam { param_index, item } => {
				// Frame and bounds were built up front by `build_package_frames`;
				// resolve any declared default here.
				self.resolve_package_param_default(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame: pkg_frame,
					},
					param_index,
					item,
				);
				SignatureLocation::PackageParam(param_index)
			}
			AstNodeRef::PackageInstance { instance, tree } => {
				self.resolve_package_instance(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame: pkg_frame,
					},
					instance,
					tree,
				);
				SignatureLocation::PackageInstance(instance)
			}
			AstNodeRef::TypeAlias {
				item,
				type_alias_index,
			} => {
				let scope = ast.item_scope(item);
				let ast::Item::TypeAlias {
					name, body, bounds, ..
				} = &ast.item(item)
				else {
					unreachable!()
				};

				// A `#[intrinsic]` primitive (`type u8;`) is bodiless by
				// design — its identity already comes from
				// `decls.intrinsics`, so there's nothing here to resolve.
				// Checked first so a real, non-intrinsic alias only needs
				// to handle a missing body as a diagnosed error below.
				let (frame, target) =
					match sema.decls.intrinsics.identity_of(type_alias_index) {
						Some(target) => (GenericFrameIdx::ROOT, target),
						None => {
							let generic_frame = self.resolve_generic_params(
								sema,
								obligations,
								file_id,
								namespace,
								GenericFrameOwner::TypeAlias(type_alias_index),
								pkg_frame,
								scope,
							);
							let target = match body {
								Some(body) => self.resolve_type(
									sema,
									obligations,
									LexicalScope {
										file_id,
										namespace,
										generic_frame,
									},
									*body,
									&mut InferPolicy::Reject,
								),
								None => {
									sema.diagnostics.push(
										report_missing_type_alias_body(
											file_id, name.span,
										),
									);
									TypeIndex::ERROR
								}
							};
							(generic_frame, target)
						}
					};

				sema.aliases[usize::from(type_alias_index)] =
					Some(self.claimed_alias(
						sema,
						obligations,
						LexicalScope {
							file_id,
							namespace,
							generic_frame: frame,
						},
						type_alias_index,
						*bounds,
						target,
					));
				SignatureLocation::Alias(type_alias_index)
			}
			AstNodeRef::Constant { const_index, item } => {
				let ast::Item::Const { name, ty, .. } = ast.item(item) else {
					unreachable!()
				};
				self.resolve_constant_signature(
					sema,
					obligations,
					file_id,
					namespace,
					const_index,
					pkg_frame,
					name,
					ty,
				)
			}
			AstNodeRef::Trait { trait_index, item } => {
				let predicates = ast
					.item_scope(item)
					.and_then(|scope| scope.predicates)
					.map_or(&[][..], |predicates| ast.list(predicates.list));
				let item = &ast.item(item);
				let ast::Item::Trait {
					name, supertraits, ..
				} = item
				else {
					unreachable!()
				};

				// `Self` is owned by the trait itself (`owner: query`,
				// `param_index: 0`) — pushed *before* the supertrait clause
				// is resolved (a bound may reference it, e.g.
				// `trait X: Add::{ Rhs == Self } {}`) and once here, at `pkg_frame`, so
				// every member's own resolution (`TraitFunction`/
				// `TraitConst`) parents its own frame at this same one
				// rather than each minting its own `Self` binding.
				let self_frame = sema.generic_frames.push_param_frame(
					&mut sema.types,
					GenericFrameOwner::Trait(trait_index),
					pkg_frame,
					[GenericParamDecl {
						name: Spanned {
							inner: ast::Keyword::SelfPascal.symbol(),
							span: name.span,
						},
						kind: ParamKind::Type,
					}],
				);
				let self_type = sema.generic_frames.param_types(self_frame)[0];
				let parent_env = sema.assumption_envs.written(pkg_frame);
				let own = sema.own_trait_ref(trait_index);
				let env = sema
					.assumption_envs
					.push_pending(parent_env, Some((self_type, own)));
				sema.assumption_envs.bind_frame(self_frame, env, true);

				// The Self identity is available while its facts are collected;
				// the surrounding signature query remains in progress.
				sema.traits[usize::from(trait_index)] = TraitSignature {
					generic_params: self_frame,
				};
				let subject = sema.generic_frames.param_types(self_frame)[0];
				let scope = LexicalScope {
					file_id,
					namespace,
					generic_frame: self_frame,
				};
				// `where (Self: B)` in the header is a supertrait `B`; a
				// trait has no other subject to bound yet.
				let mut bounds: SmallVec<[ast::BoundId; 2]> =
					supertraits.iter().copied().collect();
				for predicate in predicates {
					let (written, bound) = match *predicate {
						ast::WherePredicate::Bound { subject, bound } => {
							(subject, bound)
						}
						ast::WherePredicate::Representable {
							constant, ..
						}
						| ast::WherePredicate::Compare {
							lhs: constant, ..
						} => {
							sema.diagnostics.push(
								report_unsupported_where_subject(
									SourceSpan::new(
										file_id,
										ast.const_span(constant),
									),
									"a trait states what its constants are \
									 representable as in their declarations, \
									 which is not supported yet",
								),
							);
							continue;
						}
					};
					let ty = self.resolve_type(
						sema,
						obligations,
						scope,
						written,
						&mut InferPolicy::Reject,
					);
					if ty == subject {
						bounds.push(bound);
					} else if ty != TypeIndex::ERROR {
						sema.diagnostics.push(
							report_unsupported_where_subject(
								self.type_site(file_id, written),
								"a trait's `where` bounds `Self`, as its \
								 supertraits do",
							),
						);
					}
				}
				let (_, clauses) = self.resolve_subject_bounds(
					sema,
					obligations,
					scope,
					&bounds,
					BoundSubject::Scope(self_frame),
					subject,
				);
				sema.assumption_envs.publish(self_frame, clauses);
				sema.traits[usize::from(trait_index)] = TraitSignature {
					generic_params: self_frame,
				};
				SignatureLocation::Trait(trait_index)
			}
			AstNodeRef::TraitFunction {
				trait_index,
				item,
				function_index,
			} => {
				let node = &ast.item(item);
				let ast::Item::Function { header, .. } = node else {
					unreachable!()
				};

				// Forces the trait's own header — supertraits and, what
				// this member actually needs, its `Self` frame — before
				// resolving anything against it. Can never close a cycle
				// back through *this* member: a trait's own header only
				// ever depends on other traits' signatures (its supertrait
				// clause), never on one of its own members', so there's no
				// path from here back to an in-progress `query`.
				let trait_query = SignatureQuery::Trait(trait_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: trait_query,
						requested_at: None,
					},
				);
				let self_frame =
					sema.traits[usize::from(trait_index)].generic_params;

				self.resolve_member_function_signature(
					sema,
					obligations,
					file_id,
					namespace,
					function_index,
					self_frame,
					ast.item_scope(item),
					header,
				)
			}
			AstNodeRef::TraitConst {
				const_index,
				trait_index,
				item,
			} => {
				let item = &ast.item(item);
				let ast::Item::Const { name, ty, .. } = item else {
					unreachable!()
				};

				// See `TraitFunction`'s identical force — same reasoning.
				let trait_query = SignatureQuery::Trait(trait_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: trait_query,
						requested_at: None,
					},
				);
				let self_frame =
					sema.traits[usize::from(trait_index)].generic_params;
				let lexical = LexicalScope {
					file_id,
					namespace,
					generic_frame: self_frame,
				};
				// A literal kind leaves this constant untyped; each use gives it a type.
				let resolved_ty = match ty {
					Some(ty) => self.resolve_constant_type(
						sema,
						obligations,
						lexical,
						*ty,
					),
					None => {
						sema.diagnostics
							.push(report_missing_constant_type(file_id, *name));
						TypeIndex::ERROR
					}
				};

				sema.constants[usize::from(const_index)] = ConstantSignature {
					ty: resolved_ty,
					generic_params: self_frame,
				};
				SignatureLocation::Constant(const_index)
			}
			AstNodeRef::TraitAssocType {
				assoc_type_index,
				trait_index,
				item,
			} => {
				// Its own parameters and clause would be resolved here, not
				// supported yet.
				if let Some(params) =
					ast.item_scope(item).and_then(|scope| scope.params)
				{
					sema.diagnostics
						.push(report_generic_assoc_type(file_id, params.span));
				}
				report_where_on_unscoped_item(sema, ast, file_id, item);
				let item = &ast.item(item);
				let ast::Item::TypeAlias {
					bounds,
					body: value,
					..
				} = item
				else {
					unreachable!()
				};

				// See `TraitFunction`'s identical force — same reasoning:
				// this member's own declared bound can reference the
				// trait's `Self` (`type Size: Memory::{ X == Self::Y }`),
				// which needs `self_scope` in scope to resolve at all.
				let trait_query = SignatureQuery::Trait(trait_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: trait_query,
						requested_at: None,
					},
				);
				let self_frame =
					sema.traits[usize::from(trait_index)].generic_params;

				let base = sema.generic_frames.param_types(self_frame)[0];
				let subject =
					sema.types.intern_projection(assoc_type_index, base);
				let (resolved_bounds, clauses) = self.resolve_subject_bounds(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame: self_frame,
					},
					bounds.as_slice(),
					BoundSubject::Assoc(assoc_type_index),
					subject,
				);
				let resolved_value = value.as_ref().map(|value| {
					self.resolve_type(
						sema,
						obligations,
						LexicalScope {
							file_id,
							namespace,
							generic_frame: self_frame,
						},
						*value,
						&mut InferPolicy::Reject,
					)
				});
				sema.aliases[usize::from(assoc_type_index)] =
					Some(AliasSignature {
						generic_params: self_frame,
						bounds: resolved_bounds,
						clauses,
						value: resolved_value,
					});
				SignatureLocation::Alias(assoc_type_index)
			}
			AstNodeRef::TraitImplFunction {
				item,
				block_index,
				function_index,
			} => {
				let node = &ast.item(item);
				let ast::Item::Function { header, .. } = node else {
					unreachable!()
				};
				let impl_decl_id = SignatureQuery::TraitImpl(block_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: impl_decl_id,
						requested_at: None,
					},
				);
				let impl_signature = sema.trait_impls[usize::from(block_index)]
					.as_ref()
					.expect("trait impl header is resolved");
				let frame = impl_signature.generic_params;
				self.resolve_member_function_signature(
					sema,
					obligations,
					file_id,
					namespace,
					function_index,
					frame,
					ast.item_scope(item),
					header,
				)
			}
			AstNodeRef::TraitImplConstant {
				item,
				block_index,
				const_index,
			} => {
				let item = &ast.item(item);
				let ast::Item::Const { name, ty, .. } = item else {
					unreachable!()
				};
				let impl_decl_id = SignatureQuery::TraitImpl(block_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: impl_decl_id,
						requested_at: None,
					},
				);
				let frame = sema.trait_impls[usize::from(block_index)]
					.as_ref()
					.expect("trait impl header is resolved")
					.generic_params;
				self.resolve_constant_signature(
					sema,
					obligations,
					file_id,
					namespace,
					const_index,
					frame,
					*name,
					*ty,
				)
			}
			AstNodeRef::TraitImplAssocType {
				assoc_type_index,
				item,
				block_index,
			} => {
				// Its own parameters and clause would be resolved here, not
				// supported yet.
				if let Some(params) =
					ast.item_scope(item).and_then(|scope| scope.params)
				{
					sema.diagnostics
						.push(report_generic_assoc_type(file_id, params.span));
				}
				report_where_on_unscoped_item(sema, ast, file_id, item);
				let item = &ast.item(item);
				let ast::Item::TypeAlias { name, body, .. } = item else {
					unreachable!()
				};

				// Forces the impl's own header — its generic params and,
				// what this member actually needs, the target type a `Self`
				// written here means — before resolving anything against
				// it. Same reasoning as `TraitFunction`'s force of
				// its trait, and equally cycle-free: an impl's own header
				// only ever depends on other items' signatures, never on
				// one of its own members'.
				let impl_decl_id = SignatureQuery::TraitImpl(block_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: impl_decl_id,
						requested_at: None,
					},
				);
				let frame = sema.trait_impls[usize::from(block_index)]
					.as_ref()
					.expect(
						"an impl's own header resolves before any of its members are forced",
					)
					.generic_params;

				let resolved_ty = match body {
					Some(ty) => self.resolve_assoc_value(
						sema,
						obligations,
						LexicalScope {
							file_id,
							namespace,
							generic_frame: frame,
						},
						block_index,
						assoc_type_index,
						*ty,
					),
					None => {
						sema.diagnostics.push(report_missing_type_alias_body(
							file_id, name.span,
						));
						TypeIndex::ERROR
					}
				};

				sema.aliases[usize::from(assoc_type_index)] =
					Some(AliasSignature::impl_value(frame, resolved_ty));
				SignatureLocation::Alias(assoc_type_index)
			}
			AstNodeRef::Memory { memory_index, item } => {
				let item = &ast.item(item);
				let ast::Item::Memory { size, .. } = item else {
					unreachable!()
				};
				self.resolve_memory_signature(
					sema,
					obligations,
					file_id,
					namespace,
					memory_index,
					*size,
				)
			}
			AstNodeRef::ImportedMemory {
				memory_index,
				import_entry,
				..
			} => {
				let ast::ImportEntry::Declaration {
					declaration: import_block,
					..
				} = &ast.import_entry(import_entry)
				else {
					unreachable!("an imported declaration's entry")
				};
				let ast::ImportDeclaration::Memory { size, .. } = import_block
				else {
					unreachable!()
				};
				self.resolve_memory_signature(
					sema,
					obligations,
					file_id,
					namespace,
					memory_index,
					*size,
				)
			}
			AstNodeRef::Global { global_index, item } => {
				let item = &ast.item(item);
				let ast::Item::Global {
					name, ty, mut_at, ..
				} = item
				else {
					unreachable!()
				};

				// `global x = 0;` (no explicit type) would need the value
				// expression's own type to stand in for it, which needs the
				// body phase this architecture doesn't have yet — rather
				// than leave this global's `Value` silently unresolved,
				// require the annotation and fall back to `ERROR`.
				let value = match ty {
					Some(ty) => {
						let global_decl =
							&sema.decls.globals[usize::from(global_index)];
						Spanned {
							inner: self.resolve_assoc_value(
								sema,
								obligations,
								LexicalScope {
									file_id,
									namespace,
									generic_frame: pkg_frame,
								},
								global_decl.trait_impl_index,
								global_decl.value_assoc_type_index,
								*ty,
							),
							span: self.ast(file_id).type_span(*ty),
						}
					}
					None => {
						sema.diagnostics
							.push(report_missing_global_type(file_id, *name));
						Spanned {
							inner: TypeIndex::ERROR,
							span: name.span,
						}
					}
				};
				sema.resolve_global_signature(
					self.strings,
					obligations,
					file_id,
					global_index,
					*mut_at,
					value,
				)
			}
			AstNodeRef::ImportedGlobal {
				global_index,
				import_entry,
				..
			} => {
				let ast::ImportEntry::Declaration {
					declaration: import_block,
					..
				} = &ast.import_entry(import_entry)
				else {
					unreachable!("an imported declaration's entry")
				};
				let ast::ImportDeclaration::Global { ty, mut_at, .. } =
					import_block
				else {
					unreachable!()
				};
				// Unlike `Item::Global`, an imported global's type is
				// mandatory in the grammar itself — there's no initializer
				// expression to fall back to anyway, so there's nothing to
				// diagnose here.
				let global_decl =
					&sema.decls.globals[usize::from(global_index)];
				let value = Spanned {
					inner: self.resolve_assoc_value(
						sema,
						obligations,
						LexicalScope {
							file_id,
							namespace,
							generic_frame: pkg_frame,
						},
						global_decl.trait_impl_index,
						global_decl.value_assoc_type_index,
						*ty,
					),
					span: self.ast(file_id).type_span(*ty),
				};
				sema.resolve_global_signature(
					self.strings,
					obligations,
					file_id,
					global_index,
					*mut_at,
					value,
				)
			}
			AstNodeRef::Struct { struct_index, item } => {
				let ast::Item::Struct { name, fields, .. } = &ast.item(item)
				else {
					unreachable!()
				};
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: SignatureQuery::StructParams(struct_index),
						requested_at: Some(SourceSpan::new(file_id, name.span)),
					},
				);
				let generic_frame =
					sema.structs[usize::from(struct_index)].generic_params;

				// One-to-one with `decls.structs[..].fields` — a duplicate
				// name still gets its own slot resolved there, so it does
				// here too (name lookup, not type resolution, is where a
				// duplicate is unreachable).
				let mut field_types: Vec<TypeIndex> =
					Vec::with_capacity(fields.len());
				for f in self.ast(file_id).list(*fields) {
					if let Some(borrow) = f.binding.borrow() {
						sema.diagnostics
							.push(report_borrowed_field(file_id, borrow.span));
					}
					let policy = &mut InferPolicy::Reject;
					// A type left out is `_`, which a signature rejects; a slot
					// whose name is missing was reported by the parser.
					let Some(ty_expr) = f.ty else {
						let ty = if f.binding.is_missing() {
							TypeIndex::ERROR
						} else {
							resolve_infer(
								sema,
								file_id,
								f.binding.name.span,
								InferVarOrigin::Placeholder,
								policy,
							)
						};
						field_types.push(ty);
						continue;
					};
					let ty = self.resolve_type(
						sema,
						obligations,
						LexicalScope {
							file_id,
							namespace,
							generic_frame,
						},
						ty_expr,
						policy,
					);
					field_types.push(ty);
				}

				sema.structs[usize::from(struct_index)].field_types =
					sema.types.push_list(&field_types);
				SignatureLocation::Struct(struct_index)
			}
			AstNodeRef::Function {
				item,
				func_index: function_index,
			} => {
				let node = &ast.item(item);
				let ast::Item::Function { header, .. } = node else {
					unreachable!()
				};
				if sema.decls.is_intrinsic(function_index) {
					let name = self
						.strings
						.resolve(sema.decls.name(function_index).inner)
						.unwrap();
					let intrinsic = Intrinsic::from_core_name(name)
						.unwrap_or_else(|| {
							panic!(
								"core declares an unknown intrinsic `{name}`"
							)
						});
					sema.function_implementations
						[usize::from(function_index)] =
						FunctionImplementation::Intrinsic(intrinsic);
				}
				self.resolve_function_signature(
					sema,
					obligations,
					file_id,
					namespace,
					function_index,
					ast.item_scope(item),
					header,
				)
			}
			AstNodeRef::ImportedFunction {
				function_index,
				import_entry,
				import_index,
			} => {
				let ast::ImportEntry::Declaration {
					declaration: import_block,
					..
				} = &ast.import_entry(import_entry)
				else {
					unreachable!("an imported declaration's entry")
				};
				let ast::ImportDeclaration::Function { header, scope, .. } =
					import_block
				else {
					unreachable!()
				};
				sema.function_implementations[usize::from(function_index)] =
					FunctionImplementation::Imported(import_index);
				// Its parameters were reported when read; its clause is
				// checked as any item's.
				let scope = scope.map(|scope| ast::ItemScope {
					params: None,
					..ast.scope(scope)
				});
				self.resolve_function_signature(
					sema,
					obligations,
					file_id,
					namespace,
					function_index,
					scope,
					header,
				)
			}
			AstNodeRef::InherentImplBlock { item, block_index } => {
				let scope = ast.item_scope(item);
				let ast::Item::InherentImpl { target, .. } = &ast.item(item)
				else {
					unreachable!()
				};
				let frame = self.resolve_generic_params(
					sema,
					obligations,
					file_id,
					namespace,
					GenericFrameOwner::InherentImpl(block_index),
					pkg_frame,
					scope,
				);
				let target_type = self.resolve_impl_target(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame: frame,
					},
					target,
					sema.impl_dispatch.inherent_target(block_index),
				);
				sema.inherent_impls[usize::from(block_index)] =
					Some(InherentImplSignature {
						generic_params: frame,
						target: target_type,
					});
				if !sema.generic_frames.param_types(frame).is_empty() {
					obligations.push(TypeObligation::ImplRequirements {
						impl_kind: ImplKind::Inherent(block_index),
						reference: SourceSpan::new(
							file_id,
							target.span(self.ast(file_id)),
						),
					});
				}
				SignatureLocation::InherentImpl(block_index)
			}
			AstNodeRef::InherentImplFunction {
				item,
				block_index,
				function_index,
			} => {
				let node = &ast.item(item);
				let ast::Item::Function { header, .. } = node else {
					unreachable!()
				};

				// Forces the impl block's own header — its generic params and
				// target type — before resolving anything against it. Can
				// never close a cycle back through *this* member: the
				// block's own header only depends on its target path/
				// generic bounds, never on one of its members' signatures.
				let impl_decl_id = SignatureQuery::InherentImpl(block_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: impl_decl_id,
						requested_at: None,
					},
				);
				let impl_signature = sema.inherent_impls
					[usize::from(block_index)]
				.as_ref()
				.expect("inherent impl header is resolved");
				let frame = impl_signature.generic_params;
				self.resolve_member_function_signature(
					sema,
					obligations,
					file_id,
					namespace,
					function_index,
					frame,
					ast.item_scope(item),
					header,
				)
			}
			AstNodeRef::InherentImplConst {
				const_index,
				item,
				block_index,
			} => {
				let item = &ast.item(item);
				let ast::Item::Const { name, ty, .. } = item else {
					unreachable!()
				};
				// See `InherentImplFunction`'s identical force — same
				// reasoning.
				let impl_decl_id = SignatureQuery::InherentImpl(block_index);
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: impl_decl_id,
						requested_at: None,
					},
				);
				let frame = sema.inherent_impls[usize::from(block_index)]
					.as_ref()
					.expect("inherent impl header is resolved")
					.generic_params;

				self.resolve_constant_signature(
					sema,
					obligations,
					file_id,
					namespace,
					const_index,
					frame,
					*name,
					*ty,
				)
			}
			AstNodeRef::InherentImplAssocType {
				alias_index,
				item,
				block_index,
			} => {
				// Its own parameters and clause would be resolved here, not
				// supported yet.
				if let Some(params) =
					ast.item_scope(item).and_then(|scope| scope.params)
				{
					sema.diagnostics
						.push(report_generic_assoc_type(file_id, params.span));
				}
				report_where_on_unscoped_item(sema, ast, file_id, item);
				let ast::Item::TypeAlias {
					name, bounds, body, ..
				} = ast.item(item)
				else {
					unreachable!()
				};
				// See `InherentImplFunction`'s identical force.
				let _ = self.ensure_signature(
					sema,
					QueryInfo {
						query: SignatureQuery::InherentImpl(block_index),
						requested_at: None,
					},
				);
				let frame = sema.inherent_impls[usize::from(block_index)]
					.as_ref()
					.expect("inherent impl header is resolved")
					.generic_params;
				let scope = LexicalScope {
					file_id,
					namespace,
					generic_frame: frame,
				};
				let target = match body {
					Some(ty) => self.resolve_type(
						sema,
						obligations,
						scope,
						ty,
						&mut InferPolicy::Reject,
					),
					None => {
						sema.diagnostics.push(report_missing_type_alias_body(
							file_id, name.span,
						));
						TypeIndex::ERROR
					}
				};
				sema.aliases[usize::from(alias_index)] =
					Some(self.claimed_alias(
						sema,
						obligations,
						scope,
						alias_index,
						bounds,
						target,
					));
				SignatureLocation::Alias(alias_index)
			}
			AstNodeRef::TraitImplBlock { item, block_index } => {
				let scope = ast.item_scope(item);
				let ast::Item::TraitImpl {
					trait_name, target, ..
				} = &ast.item(item)
				else {
					unreachable!()
				};
				let frame = self.resolve_generic_params(
					sema,
					obligations,
					file_id,
					namespace,
					GenericFrameOwner::TraitImpl(block_index),
					pkg_frame,
					scope,
				);
				let header = sema.impl_dispatch.trait_header(block_index);
				let impl_scope = LexicalScope {
					file_id,
					namespace,
					generic_frame: frame,
				};
				let trait_args = match header.trait_decl {
					Some(trait_decl) => {
						let trait_pkg = sema
							.decls
							.package_id(trait_decl.inner.loc(&sema.decls));
						if sema.package_frame(trait_pkg)
							== GenericFrameIdx::ROOT
						{
							TypeList::EMPTY
						} else {
							let trait_segments =
								self.ast(file_id).list(trait_name.segments);
							match self.ensure_package_instances(
								sema,
								impl_scope,
								trait_segments,
								SourceSpan::new(
									file_id,
									trait_name.span(self.ast(file_id)),
								),
							) {
								Some(instances) => {
									let args = sema.compose_package_args(
										&instances, trait_pkg,
									);
									sema.types.push_list(&args)
								}
								None => {
									let count = sema
										.generic_frames
										.params(sema.package_frame(trait_pkg))
										.len();
									let errs = vec![TypeIndex::ERROR; count];
									sema.types.push_list(&errs)
								}
							}
						}
					}
					None => TypeList::EMPTY,
				};
				let target_type = self.resolve_impl_target(
					sema,
					obligations,
					impl_scope,
					target,
					header.target,
				);
				sema.trait_impls[usize::from(block_index)] =
					Some(TraitImplSignature {
						generic_params: frame,
						trait_args,
						target: target_type,
					});
				if !sema.generic_frames.param_types(frame).is_empty() {
					obligations.push(TypeObligation::ImplRequirements {
						impl_kind: ImplKind::Trait(block_index),
						reference: SourceSpan::new(
							file_id,
							target.span(self.ast(file_id)),
						),
					});
				}
				// A default this impl inherits means something here that it
				// does not in the trait, so the impl owns its judgement; a
				// member the impl writes is checked where it is written.
				if let Some(trait_decl) = header.trait_decl {
					let trait_members = &sema.decls.traits
						[usize::from(trait_decl.inner)]
					.members;
					for trait_member in trait_members {
						let declaration @ MemberKind::AssociatedType(index) =
							trait_member.kind
						else {
							continue;
						};
						if let TraitMemberSelection::TraitDeclaration(_) = sema
							.decls
							.select_trait_member(block_index, declaration)
						{
							obligations.push(TypeObligation::AssocValue {
								member: ImplMember {
									impl_index: block_index,
									declaration: index,
								},
								reference: SourceSpan::new(
									file_id,
									target.span(self.ast(file_id)),
								),
							});
						}
					}
				}
				SignatureLocation::TraitImpl(block_index)
			}
			AstNodeRef::Enum { enum_index, item } => {
				let item = &ast.item(item);
				let ast::Item::Enum { repr, name, .. } = item else {
					unreachable!()
				};

				// The repr's value is one of the variants, so it is never
				// written in place: changing it is assigning a variant.
				for field in ast.list(*repr) {
					if let Some(span) = field.binding.mut_span() {
						sema.diagnostics
							.push(report_mutable_enum_repr(file_id, span));
					}
					if let Some(borrow) = field.binding.borrow() {
						sema.diagnostics
							.push(report_borrowed_field(file_id, borrow.span));
					}
				}

				// Every field's type, as a struct's are; the repr is the one
				// field's, an integer.
				let scope = LexicalScope {
					file_id,
					namespace,
					generic_frame: pkg_frame,
				};
				let mut field_types: Vec<TypeIndex> = ast
					.list(*repr)
					.iter()
					.map(|field| {
						let policy = &mut InferPolicy::Reject;
						// A type left out is `_`, which a signature rejects; a slot
						// whose name is missing was reported by the parser.
						let Some(ty) = field.ty else {
							if field.binding.is_missing() {
								return TypeIndex::ERROR;
							}
							return resolve_infer(
								sema,
								file_id,
								field.binding.name.span,
								InferVarOrigin::Placeholder,
								policy,
							);
						};
						self.resolve_type(sema, obligations, scope, ty, policy)
					})
					.collect();
				let repr_type = match (ast.list(*repr), &mut *field_types) {
					([], _) => {
						sema.diagnostics
							.push(report_missing_enum_repr(file_id, name.span));
						TypeIndex::ERROR
					}
					([field], [ty]) => {
						if let Some(written) = field.ty
							&& *ty != TypeIndex::ERROR
							&& !ty.is_integer()
						{
							let integer = sema.decls.intrinsics.integer.expect(
								"the core must declare the `Integer` typeset",
							);
							let typeset =
								&sema.decls.typesets[usize::from(integer)];
							let name = self
								.strings
								.resolve(
									sema.decls.item(typeset.loc).name.inner,
								)
								.unwrap();
							let diagnostic = report_enum_repr_not_integer(
								file_id,
								self.ast(file_id).type_span(written),
								name,
								sema.decls.declaration_span(typeset.loc),
							);
							sema.diagnostics.push(diagnostic);
							*ty = TypeIndex::ERROR;
						}
						*ty
					}
					// Several fields are a wider repr (`notes/open-enums.md`,
					// "Deferred: enums over a wider repr"): their types are
					// kept, and the repr they make is not supported yet.
					(fields, _) => {
						let spans = ast.spans(*repr);
						let span = TextSpan::new(
							spans[0].start,
							spans[fields.len() - 1].end,
						);
						sema.diagnostics.push(
							Diagnostic::bug()
								.with_code(DiagnosticCode::Unsupported.code())
								.with_message(
									"an enum's repr of several fields is not \
									 supported yet",
								)
								.with_label(
									SourceSpan::new(file_id, span)
										.primary_label(),
								),
						);
						TypeIndex::ERROR
					}
				};

				sema.enums[usize::from(enum_index)] = EnumSignature {
					repr: repr_type,
					field_types: sema.types.push_list(&field_types),
				};
				SignatureLocation::Enum(enum_index)
			}
			// A variant is a constant of its enum's type; its value, written or
			// counted from the previous variant, is a value of the enum's repr.
			AstNodeRef::EnumVariant {
				const_index,
				enum_index,
				..
			} => {
				let pkg_args =
					sema.generic_frames.identity_args(pkg_frame).to_vec();
				let ty = sema.types.intern_enum(enum_index, &pkg_args);
				sema.constants[usize::from(const_index)] = ConstantSignature {
					ty,
					generic_params: pkg_frame,
				};
				SignatureLocation::Constant(const_index)
			}
			AstNodeRef::TypeSet {
				typeset_index,
				item,
			} => {
				let item = &ast.item(item);
				let ast::Item::TypeSet {
					name,
					bounds,
					members,
					..
				} = item
				else {
					unreachable!()
				};
				let trait_index =
					sema.decls.typesets[usize::from(typeset_index)].trait_index;
				let member_impls = sema.decls.typesets
					[usize::from(typeset_index)]
				.member_impls
				.clone();

				// The typeset's own `: A + B` clause becomes its backing
				// trait's supertraits — same shape and cycle-forcing as a
				// hand-written `trait X: A + B {}`, `Self` included (e.g.
				// `typeset Int: Add::{ Rhs == Self } { ... }`). Members
				// don't get this frame — see below, where they're resolved.
				let self_frame = sema.generic_frames.push_param_frame(
					&mut sema.types,
					GenericFrameOwner::Trait(trait_index),
					pkg_frame,
					[GenericParamDecl {
						name: Spanned {
							inner: ast::Keyword::SelfPascal.symbol(),
							span: name.span,
						},
						kind: ParamKind::Type,
					}],
				);
				let self_type = sema.generic_frames.param_types(self_frame)[0];
				let own = sema.own_trait_ref(trait_index);
				let env = sema.assumption_envs.push_pending(
					sema.assumption_envs.written(pkg_frame),
					Some((self_type, own)),
				);
				sema.assumption_envs.bind_frame(self_frame, env, true);

				// The Self identity is available while its facts are collected;
				// the surrounding signature query remains in progress.
				sema.traits[usize::from(trait_index)] = TraitSignature {
					generic_params: self_frame,
				};
				let subject = sema.generic_frames.param_types(self_frame)[0];
				let (_, clauses) = self.resolve_subject_bounds(
					sema,
					obligations,
					LexicalScope {
						file_id,
						namespace,
						generic_frame: self_frame,
					},
					bounds.as_slice(),
					BoundSubject::Scope(self_frame),
					subject,
				);
				sema.assumption_envs.publish(self_frame, clauses);
				sema.traits[usize::from(trait_index)] = TraitSignature {
					generic_params: self_frame,
				};

				// Dispatch already registered each member as a synthetic impl.
				// Resolve its complete type and fill the pre-allocated signature.
				let mut resolved_members = Vec::with_capacity(members.len());
				let members = self.ast(file_id).list(*members);
				for (m, &impl_index) in members.iter().zip(member_impls.iter())
				{
					let member_ty = self.resolve_impl_target(
						sema,
						obligations,
						LexicalScope {
							file_id,
							namespace,
							generic_frame: pkg_frame,
						},
						m,
						sema.impl_dispatch.trait_header(impl_index).target,
					);
					// No frame of its own: a typeset member is a concrete type
					// (or depends only on enclosing package parameters), and the
					// synthetic impl has no members of its own to write a `Self`
					// reference in (see `TypeSetSignature`).
					let pkg_args =
						sema.generic_frames.identity_args(pkg_frame).to_vec();
					let trait_args = sema.types.push_list(&pkg_args);
					sema.trait_impls[usize::from(impl_index)] =
						Some(TraitImplSignature {
							generic_params: pkg_frame,
							trait_args,
							target: member_ty,
						});
					resolved_members.push(member_ty);
				}

				sema.typesets[usize::from(typeset_index)] = TypeSetSignature {
					members: resolved_members.into_boxed_slice(),
				};
				SignatureLocation::TypeSet(typeset_index)
			}
		}
	}

	/// A tag is an ordinary type with an additional Memory requirement.
	fn resolve_memory_tag(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		segments: &[ast::PathSegment],
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ty = self.resolve_type_path(
			sema,
			obligations,
			scope,
			segments,
			infer_policy,
		);
		if ty == TypeIndex::ERROR {
			return ty;
		}
		let required = sema
			.decls
			.intrinsics
			.memory
			.expect("memory tags require the intrinsic Memory trait");
		let reference = SourceSpan::new(
			scope.file_id,
			TextSpan::new(
				segments[0].ident.span.start,
				segments.last().unwrap().ident.span.end,
			),
		);
		let obligation = TypeObligation::TraitMembership {
			frame: scope.generic_frame,
			subject: ty,
			required,
			reference,
		};
		obligations.push(obligation);
		ty
	}

	/// The memory a pointer/slice/array type belongs to: its `heap::` tag.
	/// A type without one is an error; there is no default memory to guess
	/// from, however many are declared. Shared by `Pointer`/`Slice`/
	/// `Array`'s three arms in `resolve_type`, which otherwise differ only in
	/// which `Type` variant they intern.
	fn resolve_pointer_memory(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		memory: Option<&[ast::PathSegment]>,
		span: TextSpan,
		infer_policy: &mut InferPolicy<'_>,
	) -> Result<TypeIndex, ()> {
		match memory {
			Some(segments) => Ok(self.resolve_memory_tag(
				sema,
				obligations,
				scope,
				segments,
				infer_policy,
			)),
			None => {
				sema.diagnostics.push(report_pointer_without_memory(
					self.files,
					scope.file_id,
					span,
				));
				Err(())
			}
		}
	}

	/// A written type argument as `resolve_type_expression` lowers a type,
	/// and a constant one as `constant_argument` does. It is part of the
	/// type or path it is written in, which whoever wrote that checks as a
	/// whole (`TypeObligation::WellFormed`).
	pub(super) fn resolve_type_argument(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		arg: ast::GenericArgument,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		match arg {
			ast::GenericArgument::Type(ty) => self.resolve_type_expression_in(
				sema,
				obligations,
				scope,
				ty,
				infer_policy,
				MemberMode::TypeOrConst,
			),
			ast::GenericArgument::Const(constant) => self.constant_argument(
				sema,
				obligations,
				scope,
				constant,
				infer_policy,
			),
		}
	}

	/// A written constant argument as a constant in a type: a literal is its
	/// `Value` (a negative one sign-extended, a character its codepoint), and
	/// anything else is read as an array's length is. Whether it suits its
	/// parameter is checked where the arguments meet the parameters
	/// (`Semantics::check_argument_kinds`).
	fn constant_argument(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		constant: ast::ConstId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ast = self.ast(scope.file_id);
		let ast::ConstArgument::Literal(literal) = ast.constant(constant)
		else {
			return self.array_length(
				sema,
				obligations,
				scope,
				constant,
				infer_policy,
			);
		};
		let bits = match literal {
			ast::Literal::Int(magnitude) => magnitude,
			ast::Literal::NegInt(magnitude) => 0u64.wrapping_sub(magnitude),
			ast::Literal::Char => {
				let span = ast.const_span(constant);
				let source = &self.files.get(scope.file_id).unwrap().source;
				return match parse_char_literal(span.extract_str(source)) {
					Ok(value) => sema.types.intern(Type::CharValue(value)),
					Err(error) => {
						let site = SourceSpan::new(scope.file_id, span);
						sema.diagnostics.push(error.diagnostic(site));
						TypeIndex::ERROR
					}
				};
			}
			// A string is no constant argument, but its bytes' array is
			// what the mismatch with its parameter names.
			ast::Literal::String => {
				let span = ast.const_span(constant);
				let source = &self.files.get(scope.file_id).unwrap().source;
				return match unescape_string_literal(span.extract_str(source)) {
					Ok(contents) => {
						let length = sema.types.intern(Type::value(
							u64::try_from(contents.len()).unwrap(),
						));
						sema.types.intern(Type::Array {
							of: TypeIndex::U8,
							length,
						})
					}
					Err(error) => {
						sema.diagnostics.push(
							error.diagnostic(SourceSpan::new(
								scope.file_id,
								span,
							)),
						);
						TypeIndex::ERROR
					}
				};
			}
			// Reported where it meets its parameter, with its kind.
			ast::Literal::Float => return TypeIndex::ERROR,
		};
		sema.types.intern(Type::value(bits))
	}

	/// `[element; length]`, its length's count not checked: the caller knows
	/// what holds it.
	fn resolve_array_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		element: ast::TypeId,
		length: ast::ConstId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let of = self.resolve_type_expression(
			sema,
			obligations,
			scope,
			element,
			infer_policy,
		);
		let length =
			self.array_length(sema, obligations, scope, length, infer_policy);
		if length == TypeIndex::ERROR {
			return TypeIndex::ERROR;
		}
		sema.types.intern(Type::Array { of, length })
	}

	/// An array's length, as written: a `Value`, a constant
	/// named by a path (`Type::ConstRef`), or `Infer` for `_`. It has no type
	/// until a pointer holds the array (`length_representable`).
	fn array_length(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		length: ast::ConstId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ast = self.ast(scope.file_id);
		let site = SourceSpan::new(scope.file_id, ast.const_span(length));
		let diagnostic = match ast.constant(length) {
			ast::ConstArgument::Literal(ast::Literal::Int(bits)) => {
				return sema.types.intern(Type::value(bits));
			}
			// Reported by the parser.
			ast::ConstArgument::Error => return TypeIndex::ERROR,
			ast::ConstArgument::Infer => match infer_policy {
				InferPolicy::Infer(infer) => {
					return infer
						.fresh(
							&mut sema.types,
							InferVarOrigin::Placeholder,
							site.span,
						)
						.1;
				}
				InferPolicy::Reject => {
					report_rejected_infer(scope.file_id, site.span)
				}
			},
			ast::ConstArgument::Literal(ast::Literal::NegInt(_)) => {
				Diagnostic::error()
					.with_code(DiagnosticCode::ConstantOutOfRange.code())
					.with_message("an array's length is never negative")
					.with_label(site.primary_label())
			}
			ast::ConstArgument::Literal(_) => Diagnostic::error()
				.with_code(DiagnosticCode::TypeMistmatch.code())
				.with_message("an array's length is an integer")
				.with_label(
					site.primary_label().with_message("not an integer"),
				),
			ast::ConstArgument::Named(path) => {
				return self.resolve_const_path(
					sema,
					obligations,
					scope,
					Spanned {
						inner: path,
						span: site.span,
					},
					infer_policy,
				);
			}
		};
		sema.diagnostics.push(diagnostic);
		TypeIndex::ERROR
	}

	/// `const <literal | path>`, the zero-sized singleton type of one
	/// compile-time constant.
	fn resolve_singleton_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		constant: ast::ConstId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ast = self.ast(scope.file_id);
		let span = ast.const_span(constant);
		let site = SourceSpan::new(scope.file_id, span);
		let value = match ast.constant(constant) {
			ast::ConstArgument::Literal(ast::Literal::Int(magnitude)) => {
				sema.types.intern(Type::value(magnitude))
			}
			ast::ConstArgument::Literal(ast::Literal::NegInt(magnitude)) => {
				sema.types.intern(Type::exact_int(-i128::from(magnitude)))
			}
			ast::ConstArgument::Literal(ast::Literal::Char) => {
				let source = &self.files.get(scope.file_id).unwrap().source;
				match parse_char_literal(span.extract_str(source)) {
					Ok(ch) => sema.types.intern(Type::CharValue(ch)),
					Err(error) => {
						sema.diagnostics.push(error.diagnostic(site));
						return TypeIndex::ERROR;
					}
				}
			}
			ast::ConstArgument::Literal(_) => {
				sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::InvalidConstParamType.code())
						.with_message(
							"a singleton type requires an integer, character, \
							 or constant",
						)
						.with_label(site.primary_label()),
				);
				return TypeIndex::ERROR;
			}
			ast::ConstArgument::Named(path) => self.resolve_const_path(
				sema,
				obligations,
				scope,
				Spanned { inner: path, span },
				infer_policy,
			),
			ast::ConstArgument::Infer => resolve_infer(
				sema,
				scope.file_id,
				span,
				InferVarOrigin::Placeholder,
				infer_policy,
			),
			ast::ConstArgument::Error => return TypeIndex::ERROR,
		};
		if value == TypeIndex::ERROR {
			return TypeIndex::ERROR;
		}
		sema.types.intern(Type::Singleton { value })
	}

	/// The constant `path` names (`N`, `<T as Array>::LEN`,
	/// `Wrap::<T = u8>::K`), or a constant parameter.
	fn resolve_const_path(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		path: Spanned<ast::ConstPath>,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ast = self.ast(scope.file_id);
		match path.inner {
			ast::ConstPath::Ident(name) => self.resolve_type_path_in(
				sema,
				obligations,
				scope,
				&[ast::PathSegment::new(Spanned {
					inner: name,
					span: path.span,
				})],
				infer_policy,
				MemberMode::ConstOnly,
			),
			ast::ConstPath::Path(segments) => self.resolve_type_path_in(
				sema,
				obligations,
				scope,
				ast.list(segments),
				infer_policy,
				MemberMode::ConstOnly,
			),
			ast::ConstPath::Grouped { inner, segments } => {
				let root = self.resolve_type_expression(
					sema,
					obligations,
					scope,
					inner,
					infer_policy,
				);
				self.resolve_type_member_path_in(
					sema,
					obligations,
					scope,
					root,
					ast.list(segments),
					infer_policy,
					MemberMode::ConstOnly,
				)
			}
			ast::ConstPath::QualifiedPath { root, segments } => self
				.resolve_qualified_type_path_in(
					sema,
					obligations,
					scope,
					ast.qualified_root(root),
					ast.list(segments),
					infer_policy,
					MemberMode::ConstOnly,
				),
		}
	}

	/// Resolve a written type. `_` follows the caller's inference policy;
	/// nominal types retain their structure. The type is stored as written,
	/// with projections unreduced; it is normalized once as a whole to find
	/// cycles (`TypeObligation::WellFormed`), and readers normalize under
	/// their own assumptions.
	pub(super) fn resolve_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		type_expr: ast::TypeId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ty = self.resolve_type_expression(
			sema,
			obligations,
			scope,
			type_expr,
			infer_policy,
		);
		if ty != TypeIndex::ERROR {
			obligations.push(TypeObligation::WellFormed {
				frame: scope.generic_frame,
				ty,
				reference: self.type_site(scope.file_id, type_expr),
			});
		}
		ty
	}

	/// `resolve_type` for a type held by value (a parameter's, a result's, a
	/// local's), which must be a `StackValue` (`TypeObligation::ValueType`).
	pub(super) fn resolve_value_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		type_expr: ast::TypeId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		let ty = self.resolve_type(
			sema,
			obligations,
			scope,
			type_expr,
			infer_policy,
		);
		let span = self.ast(scope.file_id).type_span(type_expr);
		sema.record_value_type(obligations, scope, ty, span);
		ty
	}

	/// The signature of an alias written with its value, a free or an
	/// inherent one, in `scope`. `type X: Ord = u32;` claims `u32: Ord`,
	/// proven here; `X` stays `u32` wherever it is named.
	#[allow(clippy::too_many_arguments)]
	fn claimed_alias(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		alias: AliasIdx,
		bounds: Option<ast::BoundId>,
		target: TypeIndex,
	) -> AliasSignature {
		let frame = scope.generic_frame;
		let mut claimed = Box::default();
		if let Some(bound) = bounds
			&& target != TypeIndex::ERROR
		{
			let clauses;
			(claimed, clauses) = self.resolve_subject_bounds(
				sema,
				obligations,
				scope,
				&[bound],
				BoundSubject::Claim,
				target,
			);
			sema.record_bounds_check(
				obligations,
				frame,
				BoundRequirements::Claimed {
					frame,
					clauses: clauses.requirements(),
				},
				SourceSpan::new(
					scope.file_id,
					self.ast(scope.file_id).bound_span(bound),
				),
				GenericFrameOwner::TypeAlias(alias),
			);
		}
		AliasSignature {
			generic_params: frame,
			bounds: claimed,
			clauses: PublishedRuns::NONE,
			value: Some(target),
		}
	}

	/// Resolve the value an impl supplies for an associated type: a written
	/// member, or a memory's `Size` / a global's `Value`. Like `resolve_type`,
	/// but the generic well-formedness check is replaced by the member's own
	/// (`TypeObligation::AssocValue`), which reports the verdict the solver records for
	/// it; `scope` is the impl's `Self` scope. A value the trait does not
	/// declare is never selected, so it only gets the generic check.
	fn resolve_assoc_value(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		impl_index: TraitImplIdx,
		provider: AliasIdx,
		type_expr: ast::TypeId,
	) -> TypeIndex {
		let infer_policy = &mut InferPolicy::Reject;
		let declaration = sema
			.impl_dispatch
			.trait_header(impl_index)
			.trait_decl
			.and_then(|trait_decl| {
				let name = sema.decls.name(provider);
				sema.decls
					.declared_trait_member(trait_decl.inner, name.inner)
			});
		let Some(MemberKind::AssociatedType(declaration)) = declaration else {
			return self.resolve_type(
				sema,
				obligations,
				scope,
				type_expr,
				infer_policy,
			);
		};
		let ty = self.resolve_type_expression(
			sema,
			obligations,
			scope,
			type_expr,
			infer_policy,
		);
		// Lowering that failed has already reported; nothing to judge.
		if ty != TypeIndex::ERROR {
			obligations.push(TypeObligation::AssocValue {
				member: ImplMember {
					impl_index,
					declaration,
				},
				reference: self.type_site(scope.file_id, type_expr),
			});
		}
		ty
	}

	/// Resolve both ordinary type paths and explicit memory tags.
	pub(super) fn resolve_type_path(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		segments: &[ast::PathSegment],
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		self.resolve_type_path_in(
			sema,
			obligations,
			scope,
			segments,
			infer_policy,
			MemberMode::TypeOnly,
		)
	}

	fn resolve_type_path_in(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		segments: &[ast::PathSegment],
		infer_policy: &mut InferPolicy<'_>,
		mode: MemberMode,
	) -> TypeIndex {
		// The first segment tries `GenericFrame` regardless of how many
		// segments follow — `Self::Value`/`T::Size` never touch the
		// scope.namespace graph at all for their own first hop, same as a
		// bare `T`/`Self` doesn't. Only once that fails does the
		// scope.namespace graph get a turn. Either branch leaves `next`
		// at the first segment *not yet* consumed. Written arguments
		// don't change what the name means: a parameter shadows an
		// item of the same name with or without them, and takes none.
		let first = &segments[0];
		let site = Site::Name(SourceSpan::new(scope.file_id, first.ident.span));
		let (current, next) = if let Some((frame, index)) = sema
			.generic_frames
			.resolve(scope.generic_frame, first.ident.inner)
		{
			sema.resolutions
				.record(site, Reference::GenericParam { frame, index });
			match sema.generic_frames.param_kind(frame, index) {
				ParamKind::Const { .. }
					if !(mode.allows_const() && segments.len() == 1) =>
				{
					sema.diagnostics.push(report_const_param_as_type(
						scope.file_id,
						self.strings,
						first.ident,
					));
					return TypeIndex::ERROR;
				}
				ParamKind::Type
					if mode.requires_const() && segments.len() == 1 =>
				{
					sema.report_length_not_constant(
						self.strings,
						"type",
						first.ident.inner,
						SourceSpan::new(
							scope.file_id,
							ast::AST::path_span(segments),
						),
					);
					return TypeIndex::ERROR;
				}
				_ => {}
			}
			if first.type_args.is_some() {
				self.resolve_rejected_type_args(
					sema,
					obligations,
					scope,
					first,
					infer_policy,
				);
				sema.diagnostics.push(report_type_args_not_allowed(
					self.strings,
					&sema.decls,
					self.ast(scope.file_id),
					scope.file_id,
					first,
					TypeArgsNotAllowedOn::GenericParam {
						owner: sema.generic_frames.owner(frame),
						name: &sema.generic_frames.params(frame)
							[index as usize]
							.name,
						kind: sema.generic_frames.param_kind(frame, index),
					},
				));
			}
			(sema.generic_frames.param_types(frame)[index as usize], 1)
		} else if first.ident.inner == Keyword::SelfPascal.symbol()
			&& let Some((impl_kind, target)) =
				sema.resolve_impl_self(scope.generic_frame)
		{
			sema.resolutions.record(
				site,
				match impl_kind {
					ImplKind::Inherent(index) => {
						Reference::InherentImplSelf(index)
					}
					ImplKind::Trait(index) => Reference::TraitImplSelf(index),
				},
			);
			if first.type_args.is_some() {
				self.resolve_rejected_type_args(
					sema,
					obligations,
					scope,
					first,
					infer_policy,
				);
				sema.diagnostics.push(sema.report_type_args_on_impl_self(
					self.strings,
					self.ast(scope.file_id),
					scope.file_id,
					first,
					impl_kind,
				));
			}
			if mode.requires_const() && segments.len() == 1 {
				sema.report_length_not_constant(
					self.strings,
					"type",
					first.ident.inner,
					SourceSpan::new(
						scope.file_id,
						ast::AST::path_span(segments),
					),
				);
				return TypeIndex::ERROR;
			}
			(target, 1)
		} else {
			let walk = PathResolver::new(
				&mut sema.diagnostics,
				&mut sema.resolutions,
				self.strings,
				&sema.decls,
				self.asts,
			)
			.walk_path(scope.file_id, scope.namespace, segments);
			let Some(loc) = walk.target.loc() else {
				return TypeIndex::ERROR;
			};
			let stop = walk.stopped_at as usize;
			let Some(instances) = self.ensure_package_instances(
				sema,
				scope,
				&segments[..=stop],
				SourceSpan::new(scope.file_id, ast::AST::path_span(segments)),
			) else {
				return TypeIndex::ERROR;
			};
			let stopped = &segments[stop];
			if let PathTarget::Inaccessible(_) = walk.target {
				sema.diagnostics.push(report_private_identifier(
					&sema.decls.namespaces,
					self.strings,
					stopped.ident.inner,
					SourceSpan::new(scope.file_id, stopped.ident.span),
					Some(loc),
				));
			}

			if mode.allows_const() && walk.is_complete(segments) {
				match loc.symbol_kind(&sema.decls) {
					kind @ DeclKind::PackageConst(param_index) => {
						if stopped.type_args.is_some() {
							self.resolve_rejected_type_args(
								sema,
								obligations,
								scope,
								stopped,
								infer_policy,
							);
							sema.diagnostics.push(
								report_type_args_not_allowed(
									self.strings,
									&sema.decls,
									self.ast(scope.file_id),
									scope.file_id,
									stopped,
									TypeArgsNotAllowedOn::Declaration(kind),
								),
							);
							return TypeIndex::ERROR;
						}
						let decl = &sema.decls.package_params
							[usize::from(param_index)];
						let (package, index) = (decl.package, decl.index);
						let pkg_args =
							sema.compose_package_args(&instances, package);
						return pkg_args[index as usize];
					}
					kind @ (DeclKind::Const(constant)
					| DeclKind::EnumVariant(constant)) => {
						if stopped.type_args.is_some() {
							self.resolve_rejected_type_args(
								sema,
								obligations,
								scope,
								stopped,
								infer_policy,
							);
							sema.diagnostics.push(
								report_type_args_not_allowed(
									self.strings,
									&sema.decls,
									self.ast(scope.file_id),
									scope.file_id,
									stopped,
									TypeArgsNotAllowedOn::Declaration(kind),
								),
							);
							return TypeIndex::ERROR;
						}
						let pkg_args = sema.compose_package_args(
							&instances,
							sema.decls.package_id(loc),
						);
						return sema
							.types
							.intern_const_ref(constant, &pkg_args);
					}
					kind if mode.requires_const() => {
						sema.report_length_not_constant(
							self.strings,
							kind.noun(),
							stopped.ident.inner,
							SourceSpan::new(
								scope.file_id,
								ast::AST::path_span(segments),
							),
						);
						return TypeIndex::ERROR;
					}
					_ => {}
				}
			}

			let resolved = self.resolve_named_type(
				sema,
				obligations,
				scope,
				loc,
				&instances,
				stopped,
				infer_policy,
				OmittedTypeArgs::Missing,
			);

			(resolved, walk.stopped_at as usize + 1)
		};

		// Whatever's left continues through impl dispatch or a
		// bound instead of the scope.namespace graph — `members.rs`'s
		// job, not this module's.
		self.resolve_type_member_path_in(
			sema,
			obligations,
			scope,
			current,
			&segments[next..],
			infer_policy,
			mode,
		)
	}

	/// `<SelfType as Trait>::segment[::...]` in a type, generic argument, or
	/// array length: only the first segment is trait-qualified, and any later
	/// segments continue through `resolve_type_member_path_in`.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn resolve_qualified_type_path_in(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		root: ast::QualifiedPathRoot,
		segments: &[ast::PathSegment],
		infer_policy: &mut InferPolicy<'_>,
		mode: MemberMode,
	) -> TypeIndex {
		let ast = self.ast(scope.file_id);
		let base_ty = self.resolve_type_expression(
			sema,
			obligations,
			scope,
			root.self_type,
			infer_policy,
		);
		if base_ty == TypeIndex::ERROR {
			return TypeIndex::ERROR;
		}
		let trait_path = ast.list(root.trait_path);
		let Some(required_trait) = sema.resolve_trait_bound_path(
			self.strings,
			self.asts,
			scope.file_id,
			scope.namespace,
			trait_path,
		) else {
			return TypeIndex::ERROR;
		};
		let trait_ref = sema.qualified_trait_ref(
			scope.namespace,
			trait_path,
			required_trait,
		);

		let first = &segments[0];
		let Ok(declaration) = sema.resolve_trait_qualified_type_member(
			self.strings,
			obligations,
			scope.generic_frame,
			base_ty,
			required_trait,
			first.ident,
			scope.file_id,
		) else {
			return TypeIndex::ERROR;
		};
		let first_mode = if segments.len() == 1 {
			mode
		} else {
			MemberMode::TypeOnly
		};
		let current = self.lower_trait_type_member(
			sema,
			obligations,
			scope,
			base_ty,
			trait_ref,
			first,
			declaration,
			infer_policy,
			first_mode,
		);
		if segments.len() == 1 {
			return current;
		}
		self.resolve_type_member_path_in(
			sema,
			obligations,
			scope,
			current,
			&segments[1..],
			infer_policy,
			mode,
		)
	}

	/// Resolves written type arguments for a free declaration (`TypeAlias`,
	/// `Struct`, `Function`) whose generic frame may inherit from an enclosing
	/// package parameter frame, returning the full flat argument list
	/// `[package_args..., own_args...]`.
	#[allow(clippy::too_many_arguments)]
	fn resolve_free_item_type_args(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		stopped: &ast::PathSegment,
		params_frame: GenericFrameIdx,
		pkg_args: &[TypeIndex],
		owner: GenericFrameOwner,
		infer_policy: &mut InferPolicy<'_>,
		omitted: OmittedTypeArgs,
	) -> SmallVec<[TypeIndex; 4]> {
		let own = sema.generic_frames.own_frame(params_frame, owner);
		let own_parent = if own == GenericFrameIdx::ROOT {
			&[][..]
		} else {
			pkg_args
		};
		let mut args = self.resolve_own_type_args(
			sema,
			obligations,
			scope,
			stopped,
			own,
			own_parent,
			owner,
			infer_policy,
			omitted,
		);
		args.insert_from_slice(0, pkg_args);
		args
	}

	/// The type a definition a path stopped at names, with the arguments
	/// written on its segment (`stopped`): a struct, enum, alias, memory,
	/// global, function, or package type. Anything else is reported as not a type.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn resolve_named_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		loc: ItemLoc,
		instances: &[PackageInstanceIdx],
		stopped: &ast::PathSegment,
		infer_policy: &mut InferPolicy<'_>,
		omitted: OmittedTypeArgs,
	) -> TypeIndex {
		match loc.symbol_kind(&sema.decls) {
			kind @ DeclKind::PackageType(param_index) => {
				let decl = &sema.decls.package_params[usize::from(param_index)];
				let (package, index) = (decl.package, decl.index);
				let pkg_args = sema.compose_package_args(instances, package);
				let ty = pkg_args[index as usize];
				if stopped.type_args.is_some() {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						stopped,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						stopped,
						TypeArgsNotAllowedOn::Declaration(kind),
					));
					return TypeIndex::ERROR;
				}
				ty
			}
			// An intrinsic alias takes no arguments: it is a primitive,
			// not an alias with an empty parameter list.
			kind @ DeclKind::TypeAlias(type_alias_index)
				if stopped.type_args.is_some()
					&& sema
						.decls
						.intrinsics
						.identity_of(type_alias_index)
						.is_some() =>
			{
				self.resolve_rejected_type_args(
					sema,
					obligations,
					scope,
					stopped,
					infer_policy,
				);
				sema.diagnostics.push(report_type_args_not_allowed(
					self.strings,
					&sema.decls,
					self.ast(scope.file_id),
					scope.file_id,
					stopped,
					TypeArgsNotAllowedOn::Declaration(kind),
				));
				// What it names is unambiguous, so the type is kept.
				sema.decls.intrinsics.identity_of(type_alias_index).unwrap()
			}
			DeclKind::TypeAlias(type_alias_index) => {
				let query = SignatureQuery::Alias(type_alias_index);
				let reference =
					SourceSpan::new(scope.file_id, stopped.ident.span);
				let status = self.ensure_signature(
					sema,
					QueryInfo {
						query,
						requested_at: Some(reference),
					},
				);
				match status {
					SignatureStatus::Cycle => {
						let diagnostic = self
							.report_cyclic_type_alias(sema, query, reference);
						sema.diagnostics.push(diagnostic);
						TypeIndex::ERROR
					}
					SignatureStatus::CycleReported => TypeIndex::ERROR,
					SignatureStatus::Available(SignatureLocation::Alias(
						index,
					)) => {
						let AliasSignature {
							generic_params,
							value,
							..
						} = *sema
							.alias(index)
							.expect("a finished query filled its alias");
						let target = value.expect("a free alias has a value");
						let pkg_args = sema.compose_package_args(
							instances,
							sema.decls.package_id(loc),
						);
						let type_args = self.resolve_free_item_type_args(
							sema,
							obligations,
							scope,
							stopped,
							generic_params,
							&pkg_args,
							GenericFrameOwner::TypeAlias(index),
							infer_policy,
							omitted,
						);
						sema.types.substitute(
							target,
							Substitution {
								frames: &sema.generic_frames,
								frame: generic_params,
								args: &type_args,
							},
						)
					}
					SignatureStatus::Available(_) => unreachable!(
						"a TypeAlias DefId always resolves to SignatureLocation::Alias"
					),
				}
			}
			DeclKind::Struct(struct_index) => {
				// Naming a struct needs only its type parameters, never
				// its fields. A struct naming itself in its own
				// parameters reads the frame they started in.
				let query = SignatureQuery::StructParams(struct_index);
				if matches!(self.query_state[&query].state, QueryState::Pending)
				{
					let _ = self.ensure_signature(
						sema,
						QueryInfo {
							query,
							requested_at: Some(SourceSpan::new(
								scope.file_id,
								stopped.ident.span,
							)),
						},
					);
				}
				let params_frame =
					sema.structs[usize::from(struct_index)].generic_params;
				let pkg_args = sema.compose_package_args(
					instances,
					sema.decls.package_id(loc),
				);
				let type_args = self.resolve_free_item_type_args(
					sema,
					obligations,
					scope,
					stopped,
					params_frame,
					&pkg_args,
					GenericFrameOwner::Struct(struct_index),
					infer_policy,
					omitted,
				);
				sema.types.intern_struct(struct_index, &type_args)
			}
			DeclKind::Enum(enum_index) => {
				if stopped.type_args.is_some() {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						stopped,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						stopped,
						TypeArgsNotAllowedOn::Declaration(DeclKind::Enum(
							enum_index,
						)),
					));
					TypeIndex::ERROR
				} else {
					// Nominal identity is available from definition collection;
					// naming an enum does not depend on resolving its repr.
					let pkg_args = sema.compose_package_args(
						instances,
						sema.decls.package_id(loc),
					);
					sema.types.intern_enum(enum_index, &pkg_args)
				}
			}
			// Every memory declaration is its own nominal type,
			// including when referenced as a memory tag.
			kind @ DeclKind::Memory(memory_index) => {
				if stopped.type_args.is_none() {
					let pkg_args = sema.compose_package_args(
						instances,
						sema.decls.package_id(loc),
					);
					sema.types.intern_memory(memory_index, &pkg_args)
				} else {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						stopped,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						stopped,
						TypeArgsNotAllowedOn::Declaration(kind),
					));
					TypeIndex::ERROR
				}
			}
			kind @ (DeclKind::Module(_)
			| DeclKind::PackageInstance(_)
			| DeclKind::Import(_)
			| DeclKind::Trait(_)
			| DeclKind::TypeSet(_)
			| DeclKind::EnumVariant(_)
			| DeclKind::Const(_)
			| DeclKind::PackageConst(_)) => {
				sema.diagnostics.push(report_not_a_type(
					&sema.decls.namespaces,
					scope.file_id,
					self.strings,
					stopped.ident,
					loc,
					kind,
				));
				TypeIndex::ERROR
			}
			// A free function is its own zero-sized type, applied
			// like a struct (`foo<i32>`). The type-param frame is
			// pushed before the parameters are lowered, so a
			// function naming itself reads a valid `generic_params`.
			DeclKind::Function(func_index) => {
				let query = SignatureQuery::Function(func_index);
				if matches!(self.query_state[&query].state, QueryState::Pending)
				{
					let _ = self.ensure_signature(
						sema,
						QueryInfo {
							query,
							requested_at: Some(SourceSpan::new(
								scope.file_id,
								stopped.ident.span,
							)),
						},
					);
				}
				let params_frame =
					sema.functions[usize::from(func_index)].generic_params;
				let pkg_args = sema.compose_package_args(
					instances,
					sema.decls.package_id(loc),
				);
				let type_args = self.resolve_free_item_type_args(
					sema,
					obligations,
					scope,
					stopped,
					params_frame,
					&pkg_args,
					GenericFrameOwner::Function(func_index),
					infer_policy,
					omitted,
				);
				sema.types.intern_function(func_index, &type_args)
			}
			// Every global is its own nominal type, the one its
			// `Global` impl targets; it takes no arguments.
			kind @ DeclKind::Global(global_index) => {
				if stopped.type_args.is_none() {
					let pkg_args = sema.compose_package_args(
						instances,
						sema.decls.package_id(loc),
					);
					sema.types.intern_global(global_index, &pkg_args)
				} else {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						stopped,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						stopped,
						TypeArgsNotAllowedOn::Declaration(kind),
					));
					TypeIndex::ERROR
				}
			}
			// An associated type is a member: its row is never bound, so
			// it is only ever reached through `resolve_type_member_path`'s
			// own `MemberKind::AssociatedType`.
			DeclKind::AssocType(_) => unreachable!(
				"an associated type's row is never bound in a namespace"
			),
		}
	}

	/// The written arguments for a member function's own parameters. Without
	/// generics of its own the function stores its parent's frame, so it then
	/// takes none.
	pub(super) fn member_function_type_args(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		function: FunctionIdx,
		parent_args: &[TypeIndex],
		segment: &ast::PathSegment,
		infer_policy: &mut InferPolicy<'_>,
	) -> SmallVec<[TypeIndex; 4]> {
		let query = SignatureQuery::Function(function);
		if matches!(self.query_state[&query].state, QueryState::Pending) {
			let _ = self.ensure_signature(
				sema,
				QueryInfo {
					query,
					requested_at: Some(SourceSpan::new(
						scope.file_id,
						segment.ident.span,
					)),
				},
			);
		}
		let generic_params =
			sema.functions[usize::from(function)].generic_params;
		let own = if generic_params != GenericFrameIdx::ROOT
			&& matches!(
				sema.generic_frames.owner(generic_params),
				GenericFrameOwner::Function(owner) if owner == function
			) {
			generic_params
		} else {
			GenericFrameIdx::ROOT
		};
		self.resolve_own_type_args(
			sema,
			obligations,
			scope,
			segment,
			own,
			parent_args,
			GenericFrameOwner::Function(function),
			infer_policy,
			OmittedTypeArgs::Missing,
		)
	}

	/// The type arguments written on `segment` for `own`, `owner`'s own
	/// frame, by slot: each written one resolved and bound to its parameter,
	/// with the argument it was written as; `None` for a parameter left out,
	/// which is `omitted`. Every written argument is resolved, one no
	/// parameter takes too, for what is wrong inside it. `None` overall, once
	/// reported, when the arguments bind no parameters. In an expression a
	/// segment may write none at all, leaving every parameter out.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn bind_written_type_args(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		segment: &ast::PathSegment,
		own: GenericFrameIdx,
		owner: GenericFrameOwner,
		infer_policy: &mut InferPolicy<'_>,
		omitted: OmittedTypeArgs,
	) -> Option<BoundTypeArgs> {
		let ast = self.ast(scope.file_id);
		let written = ast.list(ast.type_arg_values(segment));
		let params = sema.generic_frames.params(own);
		let binding = match omitted {
			OmittedTypeArgs::Inferred if segment.type_args.is_none() => {
				Some(SmallVec::from_elem(None, params.len()))
			}
			_ => bind_type_args(ast, ast.segment_type_args(segment), params),
		};
		let resolved: SmallVec<[TypeIndex; 4]> = written
			.iter()
			.map(|&arg| {
				self.resolve_type_argument(
					sema,
					obligations,
					scope,
					arg,
					infer_policy,
				)
			})
			.collect();
		let Some(binding) = binding else {
			sema.report_unbound_type_args(
				self.strings,
				scope,
				self.asts,
				segment,
				own,
				owner,
			);
			return None;
		};
		sema.check_type_arg_names(
			self.strings,
			scope,
			self.asts,
			segment,
			own,
			owner,
			omitted,
		);
		Some(BoundTypeArgs {
			written: binding
				.iter()
				.map(|at| at.map(|at| written[at]))
				.collect(),
			types: binding.iter().map(|at| at.map(|at| resolved[at])).collect(),
		})
	}

	/// The arguments written on `segment` for `own`, `owner`'s own frame,
	/// each checked against its parameter; one left out is missing in a
	/// type and inferred in an expression. `parent_args` are the arguments
	/// of the frames around `own`, which its bounds may name. Arguments that
	/// bind no parameters make every one `ERROR`.
	#[allow(clippy::too_many_arguments)]
	fn resolve_own_type_args(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		segment: &ast::PathSegment,
		own: GenericFrameIdx,
		parent_args: &[TypeIndex],
		owner: GenericFrameOwner,
		infer_policy: &mut InferPolicy<'_>,
		omitted: OmittedTypeArgs,
	) -> SmallVec<[TypeIndex; 4]> {
		let Some(bound) = self.bind_written_type_args(
			sema,
			obligations,
			scope,
			segment,
			own,
			owner,
			infer_policy,
			omitted,
		) else {
			return SmallVec::from_elem(
				TypeIndex::ERROR,
				sema.generic_frames.params(own).len(),
			);
		};
		let mut args: SmallVec<[TypeIndex; 4]> = SmallVec::new();
		for (index, ty) in bound.types.iter().enumerate() {
			args.push(match (*ty, omitted) {
				(Some(ty), _) => ty,
				(None, OmittedTypeArgs::Missing) => TypeIndex::ERROR,
				(None, OmittedTypeArgs::Inferred) => {
					let name =
						sema.generic_frames.params(own)[index].name.inner;
					resolve_infer(
						sema,
						scope.file_id,
						segment.ident.span,
						InferVarOrigin::TypeParam { name },
						infer_policy,
					)
				}
			});
		}
		sema.check_type_args(
			self.strings,
			obligations,
			scope,
			self.asts,
			segment,
			own,
			parent_args,
			&bound.written,
			&mut args,
			owner,
		);
		args
	}

	/// Resolves type arguments written where none are taken, only to report
	/// what is wrong inside them; the caller then reports that they are not
	/// allowed.
	pub(super) fn resolve_rejected_type_args(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		segment: &ast::PathSegment,
		infer_policy: &mut InferPolicy<'_>,
	) {
		let ast = self.ast(scope.file_id);
		let written: SmallVec<[ast::GenericArgument; 4]> =
			ast.list(ast.type_arg_values(segment)).into();
		for arg in written {
			self.resolve_type_argument(
				sema,
				obligations,
				scope,
				arg,
				infer_policy,
			);
		}
	}

	/// Resolve identities and structure without reducing the resulting type.
	/// Member lookup can still normalize a receiver when needed to discover a
	/// member, but stored equality expressions retain symbolic projections.
	fn resolve_type_expression(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		type_expr: ast::TypeId,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		self.resolve_type_expression_in(
			sema,
			obligations,
			scope,
			type_expr,
			infer_policy,
			MemberMode::TypeOnly,
		)
	}

	fn resolve_type_expression_in(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		type_expr: ast::TypeId,
		infer_policy: &mut InferPolicy<'_>,
		mode: MemberMode,
	) -> TypeIndex {
		let ast = self.ast(scope.file_id);
		match ast.ty(type_expr) {
			// Reported by the parser.
			ast::TypeExpression::Error => TypeIndex::ERROR,
			ast::TypeExpression::Infer => resolve_infer(
				sema,
				scope.file_id,
				ast.type_span(type_expr),
				InferVarOrigin::Placeholder,
				infer_policy,
			),
			ast::TypeExpression::Never => TypeIndex::NEVER,
			ast::TypeExpression::Ident(_) | ast::TypeExpression::Path(_) => {
				let single;
				let segments = match ast.ty(type_expr) {
					ast::TypeExpression::Ident(name) => {
						single = [ast::PathSegment::new(Spanned {
							inner: name,
							span: ast.type_span(type_expr),
						})];
						&single[..]
					}
					ast::TypeExpression::Path(segments) => ast.list(segments),
					_ => unreachable!(),
				};
				let ty = self.resolve_type_path_in(
					sema,
					obligations,
					scope,
					segments,
					infer_policy,
					mode,
				);
				if !ty.is_const_kind() {
					return ty;
				}

				sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::MisplacedLiteralKind.code())
						.with_message(
							"a literal kind is only the type of a constant",
						)
						.with_label(
							SourceSpan::new(
								scope.file_id,
								ast.type_span(type_expr),
							)
							.primary_label()
							.with_message(
								"no value of this type exists at runtime",
							),
						)
						.with_note(
							"a literal kind types an untyped constant: `const X: int = 4;`",
						),
				);
				TypeIndex::ERROR
			}
			ast::TypeExpression::Grouped { inner, segments } => {
				// `<T>::Item` — no scope.namespace prefix to consume first
				// (unlike `Path`'s `T::Item`, where `T` might itself be a
				// multi-segment scope.namespace path): `inner` is already a full
				// type expression, so the member walk starts on it directly.
				let current = self.resolve_type_expression(
					sema,
					obligations,
					scope,
					inner,
					infer_policy,
				);
				self.resolve_type_member_path_in(
					sema,
					obligations,
					scope,
					current,
					ast.list(segments),
					infer_policy,
					mode,
				)
			}
			ast::TypeExpression::QualifiedPath { root, segments } => self
				.resolve_qualified_type_path_in(
					sema,
					obligations,
					scope,
					ast.qualified_root(root),
					ast.list(segments),
					infer_policy,
					mode,
				),
			ast::TypeExpression::Function { params, result, .. } => {
				// One parameter type: a single one is itself, any other count
				// is its tuple (`()` for none). Each is held by value.
				let mut elements = Vec::with_capacity(params.len());
				for param in ast.list(params) {
					let written = param.ty;
					let ty = self.resolve_type_expression(
						sema,
						obligations,
						scope,
						written,
						infer_policy,
					);
					sema.record_value_type(
						obligations,
						scope,
						ty,
						ast.type_span(written),
					);
					elements.push(ty);
				}
				let param = sema.types.intern_tuple(&elements);
				let result_type = match result {
					Some(result) => {
						let ty = self.resolve_type_expression(
							sema,
							obligations,
							scope,
							result,
							infer_policy,
						);
						sema.record_value_type(
							obligations,
							scope,
							ty,
							ast.type_span(result),
						);
						ty
					}
					None => TypeIndex::UNIT,
				};
				sema.types.intern(Type::TypedFuncref {
					param,
					result: result_type,
				})
			}
			ast::TypeExpression::Pointer { memory, inner } => {
				// An array written here is checked against the memory's `Size`
				// below, which implies it is a non-negative integer.
				let to = match ast.ty(inner) {
					ast::TypeExpression::Array {
						inner: element,
						length,
					} => self.resolve_array_type(
						sema,
						obligations,
						scope,
						element,
						length,
						infer_policy,
					),
					_ => self.resolve_type_expression(
						sema,
						obligations,
						scope,
						inner,
						infer_policy,
					),
				};
				let Ok(memory) = self.resolve_pointer_memory(
					sema,
					obligations,
					scope,
					memory.map(|memory| ast.list(memory)),
					ast.type_span(type_expr),
					infer_policy,
				) else {
					return TypeIndex::ERROR;
				};
				// The length of an array it points at, written here or through
				// an alias, is held as the memory's `Size`. Without a `Memory`
				// there is no `Size`, reported where the memory is declared.
				if let Type::Array { length, .. } = *sema.types.resolve(to)
					&& let Some(size) = sema.memory_size(memory)
				{
					let site = match ast.ty(inner) {
						ast::TypeExpression::Array { length, .. } => {
							ast.const_span(length)
						}
						_ => ast.type_span(inner),
					};
					sema.record_length(
						obligations,
						scope,
						size,
						length,
						SourceSpan::new(scope.file_id, site),
					);
				}
				sema.types.intern(Type::Pointer { to, memory })
			}
			ast::TypeExpression::Slice { inner } => {
				let of = self.resolve_type_expression(
					sema,
					obligations,
					scope,
					inner,
					infer_policy,
				);
				sema.types.intern(Type::Slice { of })
			}
			// In no memory: its length is one some memory can hold.
			ast::TypeExpression::Array { inner, length } => {
				let ty = self.resolve_array_type(
					sema,
					obligations,
					scope,
					inner,
					length,
					infer_policy,
				);
				if let Type::Array { length: count, .. } =
					*sema.types.resolve(ty)
				{
					sema.record_length(
						obligations,
						scope,
						TypeIndex::U64,
						count,
						SourceSpan::new(scope.file_id, ast.const_span(length)),
					);
				}
				ty
			}
			ast::TypeExpression::Const(constant) => self
				.resolve_singleton_type(
					sema,
					obligations,
					scope,
					constant,
					infer_policy,
				),
			ast::TypeExpression::Tuple { elements } => {
				let mut elems: SmallVec<[TypeIndex; 4]> =
					SmallVec::with_capacity(elements.len());
				for &element in ast.list(elements) {
					let ty = self.resolve_type_expression(
						sema,
						obligations,
						scope,
						element,
						infer_policy,
					);
					elems.push(ty);
				}
				sema.types.intern_tuple(&elems)
			}
			ast::TypeExpression::Borrow { .. } => {
				sema.diagnostics.push(report_unsupported_borrow_type(
					SourceSpan::new(scope.file_id, ast.type_span(type_expr)),
				));
				TypeIndex::ERROR
			}
		}
	}

	/// A constant may directly name a literal kind (`int`, `float`,
	/// `char`).
	/// Other annotations use ordinary type checking, which rejects literal
	/// kinds nested in compound types. Lookup still respects shadowing.
	fn resolve_constant_type(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		type_expr: ast::TypeId,
	) -> TypeIndex {
		let policy = &mut InferPolicy::Reject;
		let ast = self.ast(scope.file_id);
		let single;
		let segments = match ast.ty(type_expr) {
			ast::TypeExpression::Ident(name) => {
				single = [ast::PathSegment::new(Spanned {
					inner: name,
					span: ast.type_span(type_expr),
				})];
				&single[..]
			}
			ast::TypeExpression::Path(segments) => ast.list(segments),
			_ => {
				return self.resolve_type(
					sema,
					obligations,
					scope,
					type_expr,
					policy,
				);
			}
		};
		let ty =
			self.resolve_type_path(sema, obligations, scope, segments, policy);
		if ty != TypeIndex::ERROR {
			obligations.push(TypeObligation::WellFormed {
				frame: scope.generic_frame,
				ty,
				reference: SourceSpan::new(
					scope.file_id,
					ast.type_span(type_expr),
				),
			});
		}
		ty
	}

	/// The declaration a cycle diagnostic names for `query`, or `None` for an
	/// impl or package instance (which have no declaration row).
	fn query_decl(sema: &Semantics, query: SignatureQuery) -> Option<ItemLoc> {
		let decls = &sema.decls;
		Some(match query {
			SignatureQuery::StructParams(index)
			| SignatureQuery::Struct(index) => index.loc(decls),
			SignatureQuery::Enum(index) => index.loc(decls),
			SignatureQuery::Trait(index) => index.loc(decls),
			SignatureQuery::Typeset(index) => index.loc(decls),
			SignatureQuery::Alias(index) => index.loc(decls),
			SignatureQuery::Function(index) => index.loc(decls),
			SignatureQuery::Const(index) => index.loc(decls),
			SignatureQuery::Memory(index) => index.loc(decls),
			SignatureQuery::Global(index) => index.loc(decls),
			SignatureQuery::PackageParam(index) => index.loc(decls),
			SignatureQuery::PackageInstance(_)
			| SignatureQuery::TraitImpl(_)
			| SignatureQuery::InherentImpl(_) => {
				return None;
			}
		})
	}

	/// Builds the diagnostic for a cycle just detected while trying to
	/// re-enter `query`, found in progress on `query_stack`. Each label sits
	/// on a reference and names the item it requires: a frame's
	/// `requested_at` for the steps inside the cycle, `closing_reference` for
	/// the one that re-enters `query`. Labels render in source order, so each
	/// must read correctly on its own.
	///
	/// `describe` phrases what the caller was doing with `query` (e.g.
	/// `"computing the supertraits of \`A\`"`); the steps in between are
	/// described by their own kind.
	fn report_cycle(
		&self,
		sema: &Semantics,
		query: SignatureQuery,
		closing_reference: SourceSpan,
		code: DiagnosticCode,
		describe: impl Fn(&str) -> String,
	) -> Diagnostic<FileId> {
		let position = self
			.query_stack
			.iter()
			.position(|frame| frame.query == query)
			.expect(
				"Cycle is only ever returned for a query currently in progress",
			);
		let chain = &self.query_stack[position..];

		let root = match Self::query_decl(sema, query) {
			Some(loc) => {
				let name = sema.decls.item(loc).name.inner;
				describe(self.strings.resolve(name).unwrap())
			}
			None => self.describe_cycle_step(sema, query),
		};

		let mut diagnostic = Diagnostic::error()
			.with_code(code.code())
			.with_message(format!("cycle detected when {root}"));

		for frame in &chain[1..] {
			let reference = frame
				.requested_at
				.expect("a non-root frame always records why it was required");
			diagnostic = diagnostic.with_label(
				reference.secondary_label().with_message(format!(
					"...which requires {}...",
					self.describe_cycle_step(sema, frame.query)
				)),
			);
		}

		let closing = if chain.len() == 1 {
			format!("...which immediately requires {root} again")
		} else {
			format!("...which again requires {root}, completing the cycle")
		};
		diagnostic
			.with_label(closing_reference.primary_label().with_message(closing))
	}

	/// What computing `query`'s signature does, for a step inside a cycle.
	fn describe_cycle_step(
		&self,
		sema: &Semantics,
		query: SignatureQuery,
	) -> String {
		if let SignatureQuery::PackageInstance(index) = query {
			let name = sema.decls.namespaces.package_instances()
				[usize::from(index)]
			.key()
			.and_then(|key| self.strings.resolve(key.inner))
			.unwrap_or("package");
			return format!("instantiating package `{name}`");
		}
		let Some(key) = Self::query_decl(sema, query) else {
			return "resolving the header of this impl".to_owned();
		};
		let name = self
			.strings
			.resolve(sema.decls.item(key).name.inner)
			.unwrap();
		match query {
			SignatureQuery::Alias(index)
				if matches!(
					sema.decls.aliases[usize::from(index)].owner,
					MemberOwner::Free
				) =>
			{
				format!("expanding type alias `{name}`")
			}
			SignatureQuery::StructParams(_) => {
				format!("resolving the type parameters of struct `{name}`")
			}
			_ => format!(
				"resolving {} `{name}`",
				key.symbol_kind(&sema.decls).noun()
			),
		}
	}

	pub(super) fn report_cyclic_type_alias(
		&self,
		sema: &Semantics,
		query: SignatureQuery,
		closing_reference: SourceSpan,
	) -> Diagnostic<FileId> {
		self.report_cycle(
			sema,
			query,
			closing_reference,
			DiagnosticCode::CyclicTypeAlias,
			|name| format!("expanding type alias `{name}`"),
		)
		.with_note("type aliases cannot be recursive")
		.with_note(
			"consider a struct or enum with a pointer field instead, to break the cycle",
		)
	}

	fn report_cyclic_supertrait(
		&self,
		sema: &Semantics,
		query: SignatureQuery,
		closing_reference: SourceSpan,
	) -> Diagnostic<FileId> {
		self.report_cycle(
			sema,
			query,
			closing_reference,
			DiagnosticCode::CyclicTraitBounds,
			|name| format!("computing the supertraits of `{name}`"),
		)
		.with_note("a trait cannot require itself as a supertrait")
	}

	pub(super) fn report_cyclic_implied_trait_bounds(
		&self,
		sema: &Semantics,
		query: SignatureQuery,
		closing_reference: SourceSpan,
	) -> Diagnostic<FileId> {
		self.report_cycle(
			sema,
			query,
			closing_reference,
			DiagnosticCode::CyclicTraitBounds,
			|name| format!("computing the implied bounds of `{name}`"),
		)
	}

	/// Same family as `report_cyclic_implied_trait_bounds` — a trait
	/// associated type's own declared bound (`type Size: PointerSize`)
	/// closed a cycle while being forced, e.g. by
	/// `members::ensure_assoc_type_bounds`.
	pub(super) fn report_cyclic_assoc_type_bound(
		&self,
		sema: &Semantics,
		query: SignatureQuery,
		closing_reference: SourceSpan,
	) -> Diagnostic<FileId> {
		self.report_cycle(
			sema,
			query,
			closing_reference,
			DiagnosticCode::CyclicTraitBounds,
			|name| format!("computing the bound of associated type `{name}`"),
		)
	}

	fn resolve_subject_bounds(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		bounds: &[ast::BoundId],
		location: BoundSubject,
		subject: TypeIndex,
	) -> (Box<[SourceClauseId]>, PublishedRuns) {
		let mut occurrences = Vec::new();
		for &bound in bounds {
			self.collect_bound_occurrences(
				sema,
				scope.file_id,
				scope.namespace,
				bound,
				&mut occurrences,
			);
		}
		if matches!(location, BoundSubject::Scope(_))
			&& matches!(
				sema.generic_frames.owner(scope.generic_frame),
				GenericFrameOwner::Trait(_)
			) {
			for occurrence in &occurrences {
				let query = sema.trait_query(occurrence.trait_index);
				let reference = occurrence.span;
				if let SignatureStatus::Cycle = self.ensure_signature(
					sema,
					QueryInfo {
						query,
						requested_at: Some(reference),
					},
				) {
					let diagnostic =
						self.report_cyclic_supertrait(sema, query, reference);
					sema.diagnostics.push(diagnostic);
				}
			}
		}
		let mut traits = PartitionedClauses::default();
		self.collect_occurrence_clauses(
			sema,
			&mut traits,
			subject,
			&occurrences,
		);
		let provisional = sema
			.clauses
			.push_traits(&PartitionedClauses::default(), &traits);
		match location {
			BoundSubject::Scope(env) => {
				sema.assumption_envs.publish(env, provisional);
			}
			BoundSubject::Assoc(index) => {
				sema.aliases[usize::from(index)] = Some(AliasSignature {
					generic_params: scope.generic_frame,
					bounds: Box::new([]),
					clauses: provisional,
					value: None,
				})
			}
			BoundSubject::Claim => {}
		}
		self.fill_source_bounds(
			sema,
			obligations,
			scope,
			subject,
			&occurrences,
		);
		let ids: Box<[SourceClauseId]> =
			occurrences.iter().map(|o| o.id).collect();
		let mut equalities = PartitionedClauses::default();
		sema.collect_value_clauses(
			self.strings,
			&mut equalities,
			subject,
			&ids,
		);
		(
			ids,
			sema.clauses.push_final(
				(
					&PartitionedClauses::default(),
					&PartitionedClauses::default(),
				),
				(&traits, &equalities),
			),
		)
	}

	/// The memberships `occurrences` state about `subject`, published before
	/// any equality's value is resolved (`PublishedClauses`), appended to `out`,
	/// which may hold other subjects'.
	fn collect_occurrence_clauses(
		&mut self,
		sema: &mut Semantics,
		out: &mut PartitionedClauses<TraitClause>,
		subject: TypeIndex,
		occurrences: &[BoundOccurrence],
	) {
		for occurrence in occurrences {
			self.collect_trait_clauses(
				sema,
				out,
				subject,
				occurrence,
				occurrence.id,
			);
		}
	}

	/// The memberships `occurrence` states about `subject`: its trait, its
	/// nested bounds on projections, then the trait's own clauses.
	fn collect_trait_clauses(
		&mut self,
		sema: &mut Semantics,
		out: &mut PartitionedClauses<TraitClause>,
		subject: TypeIndex,
		occurrence: &BoundOccurrence,
		origin: SourceClauseId,
	) {
		out.push_written(TraitClause {
			subject,
			trait_index: occurrence.trait_index,
			trait_args: occurrence.trait_args,
			source: occurrence.id,
			origin,
		});
		for binding in &occurrence.bindings {
			let BindingOccurrenceKind::Bound(target, nested) = &binding.kind
			else {
				continue;
			};
			let projection = target.project(&mut sema.types, subject);
			for nested in nested {
				self.collect_trait_clauses(
					sema, out, projection, nested, origin,
				);
			}
		}
		self.inherit_trait_clauses(sema, out, subject, occurrence.id, origin);
	}

	/// Walks a bound expression exactly once, resolving trait paths,
	/// reserving a `SourceClauseId` per accepted occurrence, and reporting the
	/// "not an associated type"/duplicate-binding diagnostics. The result is
	/// consumed twice — once by `trait_clauses` to publish memberships (no
	/// equality RHS types resolved), once by
	/// `fill_source_bounds` to resolve those RHS types and fill in
	/// `self.source_clauses` — but which occurrences exist, and which bindings on
	/// them are accepted, is decided exactly once, here. The two former
	/// consumers used to re-walk the raw AST independently and could only be
	/// proven to agree by comparing how many `SourceClauseId`s each had reserved;
	/// walking a shared `BoundOccurrence` tree instead makes that agreement
	/// structural rather than an invariant to maintain by hand.
	fn collect_bound_occurrences(
		&mut self,
		sema: &mut Semantics,
		file_id: FileId,
		namespace: Scope,
		expr: ast::BoundId,
		out: &mut Vec<BoundOccurrence>,
	) {
		let ast = self.ast(file_id);
		let (segments, bindings) = match ast.bound(expr) {
			// Not written yet: the parser reported it, and it states nothing.
			ast::BoundExpression::Error => return,
			ast::BoundExpression::BoundList(list) => {
				for &entry in ast.list(list) {
					self.collect_bound_occurrences(
						sema, file_id, namespace, entry, out,
					);
				}
				return;
			}
			ast::BoundExpression::Path(segments) => {
				(ast.list(segments), ast::List::EMPTY)
			}
			ast::BoundExpression::WithBindings { path, bindings, .. } => {
				(ast.list(path), bindings)
			}
		};
		let Some(trait_index) = sema.resolve_trait_bound_path(
			self.strings,
			self.asts,
			file_id,
			namespace,
			segments,
		) else {
			return;
		};
		let span = SourceSpan::new(file_id, ast.bound_span(expr));
		let trait_pkg = sema.decls.package_id(trait_index.loc(&sema.decls));
		let trait_args = if sema.package_frame(trait_pkg)
			== GenericFrameIdx::ROOT
		{
			TypeList::EMPTY
		} else {
			let scope = LexicalScope {
				file_id,
				namespace,
				generic_frame: sema.package_frame(
					sema.decls.namespaces.scope(namespace).package_id,
				),
			};
			match self.ensure_package_instances(sema, scope, segments, span) {
				Some(instances) => {
					let args = sema.compose_package_args(&instances, trait_pkg);
					sema.types.push_list(&args)
				}
				None => {
					let count = sema
						.generic_frames
						.params(sema.package_frame(trait_pkg))
						.len();
					let errs = vec![TypeIndex::ERROR; count];
					sema.types.push_list(&errs)
				}
			}
		};
		let id = sema.source_clauses.reserve(trait_index, trait_args, span);
		let mut occurrence_bindings = Vec::new();
		for spanned_binding in ast.spanned(bindings) {
			let binding = spanned_binding.inner;
			let is_const = matches!(
				binding.kind,
				ast::GenericBindingKind::ConstType(_)
					| ast::GenericBindingKind::ConstCompare(_, _)
					| ast::GenericBindingKind::ConstTypeCompare(_, _, _)
			);
			let member = match self.binding_target(
				sema,
				TraitRef {
					trait_index,
					args: trait_args,
				},
				binding.name.inner,
				span,
			) {
				MemberLookup::Found(member) => {
					sema.resolutions.record(
						Site::Name(SourceSpan::new(file_id, binding.name.span)),
						Reference::Member(member.selected_kind(&sema.decls)),
					);
					Some(member)
				}
				MemberLookup::Ambiguous(candidates) => {
					let diagnostic = report_ambiguous_type_member(
						file_id,
						self.strings,
						&sema.decls,
						binding.name,
						&candidates,
					)
					.with_note(
						"name the trait that declares it in a bound of its own",
					);
					sema.diagnostics.push(diagnostic);
					continue;
				}
				MemberLookup::Error => continue,
				_ => None,
			};
			let mut extra_kind = None;
			let kind = match binding.kind {
				ast::GenericBindingKind::TypeEquals(ty) => member
					.as_ref()
					.and_then(ApplicableMember::type_declaration)
					.map(|target| BindingOccurrenceKind::Equals(target, ty)),
				ast::GenericBindingKind::TypeBound(rhs) => member
					.as_ref()
					.and_then(ApplicableMember::type_declaration)
					.map(|target| {
						let mut nested = Vec::new();
						self.collect_bound_occurrences(
							sema,
							file_id,
							namespace,
							rhs,
							&mut nested,
						);
						BindingOccurrenceKind::Bound(target, nested)
					}),
				ast::GenericBindingKind::TypeBoundEquals(rhs, ty) => member
					.as_ref()
					.and_then(ApplicableMember::type_declaration)
					.map(|target| {
						let mut nested = Vec::new();
						self.collect_bound_occurrences(
							sema,
							file_id,
							namespace,
							rhs,
							&mut nested,
						);
						extra_kind =
							Some(BindingOccurrenceKind::Equals(target, ty));
						BindingOccurrenceKind::Bound(target, nested)
					}),
				ast::GenericBindingKind::ConstType(ty) => member
					.as_ref()
					.and_then(ApplicableMember::constant_declaration)
					.map(|target| {
						BindingOccurrenceKind::Representable(target, ty)
					}),
				ast::GenericBindingKind::ConstCompare(op, value) => member
					.as_ref()
					.and_then(ApplicableMember::constant_declaration)
					.map(|target| {
						BindingOccurrenceKind::Compare(target, op, value)
					}),
				ast::GenericBindingKind::ConstTypeCompare(ty, op, value) => {
					member
						.as_ref()
						.and_then(ApplicableMember::constant_declaration)
						.map(|target| {
							extra_kind = Some(BindingOccurrenceKind::Compare(
								target, op, value,
							));
							BindingOccurrenceKind::Representable(target, ty)
						})
				}
			};
			let Some(kind) = kind else {
				// A name not written yet (`const }`) the parser reported.
				if binding.name.inner == Keyword::Error.symbol() {
					continue;
				}
				let noun = if is_const {
					"a constant"
				} else {
					"an associated type"
				};
				sema.diagnostics.push(report_not_a_binding_member(
					file_id,
					self.strings,
					binding.name,
					sema.decls.name(trait_index).inner,
					noun,
				));
				continue;
			};
			// A bound states what an untyped constant is representable as; a
			// typed constant's type is its declaration's.
			if let BindingOccurrenceKind::Representable(target, ty) = &kind {
				let status = self.ensure_signature(
					sema,
					QueryInfo {
						query: SignatureQuery::Const(target.constant),
						requested_at: None,
					},
				);
				// Without its signature (a cycle, reported where it closes)
				// the entry is kept as written.
				let declared = sema.constants[usize::from(target.constant)].ty;
				if matches!(status, SignatureStatus::Available(_))
					&& !declared.is_const_kind()
				{
					let diagnostic = sema.report_typed_constant_bound(
						self.strings,
						SourceSpan::new(
							file_id,
							TextSpan::new(
								binding.name.span.start,
								ast.type_span(*ty).end,
							),
						),
						target.constant,
						declared,
					);
					sema.diagnostics.push(diagnostic);
					continue;
				}
			}
			if occurrence_bindings
				.iter()
				.any(|b: &BindingOccurrence| b.kind.same_member(&kind))
			{
				sema.diagnostics.push(report_duplicate_assoc_type_binding(
					file_id,
					self.strings,
					binding.name,
				));
				continue;
			}
			occurrence_bindings.push(BindingOccurrence {
				name: binding.name,
				kind,
			});
			if let Some(extra) = extra_kind {
				occurrence_bindings.push(BindingOccurrence {
					name: binding.name,
					kind: extra,
				});
			}
		}
		out.push(BoundOccurrence {
			id,
			trait_index,
			trait_args,
			span,
			bindings: occurrence_bindings,
		});
	}

	/// Resolves every equality binding's RHS type and fills `self.source_clauses` at
	/// each occurrence's already-reserved `SourceClauseId`. Run once every sibling
	/// param has provisional memberships published, so an equality RHS can
	/// reference a sibling's associated types.
	/// `subject` is the type the occurrences bound, the `Self` of each trait
	/// they name.
	fn fill_source_bounds(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		subject: TypeIndex,
		occurrences: &[BoundOccurrence],
	) {
		let ast = self.ast(scope.file_id);
		for occurrence in occurrences {
			let mut source_bindings =
				Vec::with_capacity(occurrence.bindings.len());
			for binding in &occurrence.bindings {
				let kind = match &binding.kind {
					BindingOccurrenceKind::Equals(target, ty) => {
						// Store the resolved expression without reducing
						// its final value. Member lookup may still need
						// to expose a receiver's constructor.
						let value = self.resolve_type_expression(
							sema,
							obligations,
							scope,
							*ty,
							&mut InferPolicy::Reject,
						);
						let value = Spanned {
							inner: value,
							span: ast.type_span(*ty),
						};
						// A concrete value must be one the trait's associated
						// type can take: `Size = i32` against `type Size:
						// PointerSize` states a fact no impl can satisfy. An
						// abstract one is given the declared bounds instead,
						// by the normalized env (`normalize_env`).
						if value.inner != TypeIndex::ERROR
							&& !sema.types.is_abstract(value.inner)
						{
							sema.record_bounds_check(
								obligations,
								scope.generic_frame,
								BoundRequirements::AssociatedType {
									declaration: target.assoc_type_index,
									trait_index: target.trait_index,
									receiver: subject,
									value: value.inner,
								},
								SourceSpan::new(
									scope.file_id,
									ast.type_span(*ty),
								),
								GenericFrameOwner::Trait(target.trait_index),
							);
						}
						BindingRequirement::Equals(*target, value)
					}
					BindingOccurrenceKind::Bound(target, nested) => {
						let projection =
							target.project(&mut sema.types, subject);
						self.fill_source_bounds(
							sema,
							obligations,
							scope,
							projection,
							nested,
						);
						BindingRequirement::Bound(
							*target,
							nested.iter().map(|o| o.id).collect(),
						)
					}
					BindingOccurrenceKind::Representable(target, ty) => {
						let resolved = self.resolve_type_expression(
							sema,
							obligations,
							scope,
							*ty,
							&mut InferPolicy::Reject,
						);
						BindingRequirement::Representable(
							*target,
							Spanned {
								inner: resolved,
								span: ast.type_span(*ty),
							},
						)
					}
					BindingOccurrenceKind::Compare(target, op, value) => {
						let status = self.ensure_signature(
							sema,
							QueryInfo {
								query: SignatureQuery::Const(target.constant),
								requested_at: None,
							},
						);
						let lhs_ty = if matches!(
							status,
							SignatureStatus::Available(_)
						) {
							let declared =
								sema.constants[usize::from(target.constant)].ty;
							let at = SourceSpan::new(
								scope.file_id,
								binding.name.span,
							);
							if !self.check_compare_int_type(sema, declared, at)
							{
								continue;
							}
							declared
						} else {
							TypeIndex::CONST_INT
						};
						let Some(rhs) = self.resolve_compare_rhs(
							sema,
							obligations,
							scope,
							lhs_ty,
							*value,
						) else {
							continue;
						};
						BindingRequirement::Compare(
							*target,
							*op,
							Spanned {
								inner: rhs,
								span: ast.const_span(*value),
							},
						)
					}
				};
				source_bindings.push(SourceBinding {
					name: binding.name,
					kind,
				});
			}
			sema.source_clauses.fill(
				occurrence.id,
				SourceClause {
					trait_index: occurrence.trait_index,
					trait_args: occurrence.trait_args,
					span: occurrence.span,
					bindings: source_bindings.into_boxed_slice(),
				},
			);
		}
	}

	/// The associated type a binding named `name` in a bound of
	/// `trait_ref` constrains: the trait's own, or else the one its
	/// supertraits declare, as `T::Name` selects it (a trait reached twice is
	/// one candidate). Only an associated type is a binding's target, so a
	/// function of the same name is passed over.
	fn binding_target(
		&mut self,
		sema: &mut Semantics,
		trait_ref: TraitRef,
		name: SymbolU32,
		reference: SourceSpan,
	) -> MemberLookup {
		let trait_index = trait_ref.trait_index;
		let declared = |decls: &Declarations, trait_index| {
			decls
				.declared_trait_member(trait_index, name)
				.filter(|kind| {
					matches!(
						kind,
						MemberKind::AssociatedType(_) | MemberKind::Constant(_)
					)
				})
		};
		if let Some(declaration) = declared(&sema.decls, trait_index) {
			return MemberLookup::Found(
				ApplicableMember::AbstractTraitMember {
					trait_ref,
					declaration,
				},
			);
		}
		// A trait still being built has no supertraits to read yet; the bound
		// that reached it again reports the cycle.
		let query = sema.trait_query(trait_index);
		if matches!(self.query_state[&query].state, QueryState::InProgress) {
			return MemberLookup::Error;
		}
		let Some(frame) = self.trait_frame(sema, trait_index, reference) else {
			return MemberLookup::Error;
		};
		let own_self = sema.generic_frames.param_types(frame)[0];
		let range = sema.assumption_envs.assumed(frame).range();
		let supertraits = sema
			.clauses
			.traits(range)
			.filter(|clause| clause.subject == own_self)
			.map(|clause| clause.trait_ref())
			.filter(|supertrait| {
				declared(&sema.decls, supertrait.trait_index).is_some()
			});
		Semantics::select_declared_member(&sema.decls, supertraits, name)
	}
}

#[cfg(test)]
pub(super) mod tests {
	use std::collections::HashMap;

	use indoc::indoc;

	use super::*;
	use crate::testing::DiagnosticView;
	use crate::tir::clauses::PublishedClauses;
	use crate::tir::decls::{Declarations, MemberOwner, UseItemKind};
	use crate::tir::impls::ImplTarget;
	use crate::tir::resolutions::{Reference, Route, Site};
	use crate::tir::solver::{NormalizationDepth, RewriteMode, Verdict};
	use crate::tir::types::Projection;
	use crate::vfs;

	fn assert_graph_clean(graph: &vfs::CompilationUnit) {
		DiagnosticView::new(
			"parse",
			&graph.collect_parser_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		DiagnosticView::new(
			"link",
			&graph.collect_linker_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
	}

	/// The shipped core is the largest real input the sweep sees; it must
	/// stay free of diagnostics through every change to the solver.
	#[test]
	fn the_embedded_core_sweeps_without_diagnostics() {
		let case = TestCase::embedded_core();
		case.diagnostics().assert_none();
	}

	/// Every written name lands in one table, whichever stage resolved it:
	/// `use` paths in phase 1, path segments in the walk, generic parameters
	/// and selected members during signature construction.
	#[test]
	fn every_resolved_name_is_recorded_where_it_is_written() {
		const SOURCE: &str = indoc! {"
			mod m { pub struct S(); pub trait Tr { type A: StackValue; } }
			mod g { pub struct G(); }
			use m::S;
			use g::*;
			struct T();
			func f<T: m::Tr + StackValue>(a: S, b: m::S, c: T, d: T::A, e: <T as m::Tr>::A, x: G) {}
		"};
		let case = TestCase::new(SOURCE);
		case.diagnostics().assert_none();

		let root = case
			.sema
			.decls
			.namespaces
			.package_scope(case.sema.decls.root_package)
			.into();
		let file_id = case.sema.decls.namespaces.file_id(root);
		// The span of `name` inside the first occurrence of `context`.
		let span_of = |context: &str, name: &str| {
			let start =
				SOURCE.find(context).unwrap() + context.find(name).unwrap();
			TextSpan::from(start as u32..(start + name.len()) as u32)
		};
		let at =
			|context: &str, name: &str| {
				let span = SourceSpan::new(file_id, span_of(context, name));
				case.sema.resolutions.get(Site::Name(span)).unwrap_or_else(
					|| panic!("`{name}` in `{context}` is not recorded"),
				)
			};
		let declared = |referent: Reference| {
			let Reference::Item {
				item: loc,
				route: Route::Direct,
			} = referent
			else {
				panic!("expected a declared definition, got {referent:?}");
			};
			loc.symbol_kind(&case.sema.decls)
		};
		let imported = |referent: Reference| {
			let Reference::Item {
				item: declaration,
				route: Route::Import(import),
			} = referent
			else {
				panic!("expected an imported definition, got {referent:?}");
			};
			(
				declaration.symbol_kind(&case.sema.decls),
				&case.sema.decls.use_items[usize::from(import)].kind,
			)
		};
		let assoc_a = |referent: Reference| {
			let Reference::Member(MemberKind::AssociatedType(index)) = referent
			else {
				panic!("expected an associated type, got {referent:?}");
			};
			assert_eq!(
				case.strings.resolve(case.sema.decls.name(index).inner),
				Some("A")
			);
		};
		let struct_s = DeclKind::Struct(case.struct_index("m::S"));
		let struct_g = DeclKind::Struct(case.struct_index("g::G"));
		let tr = DeclKind::Trait(case.trait_index("m::Tr"));
		let param_t = Reference::GenericParam {
			frame: case.function_signature("f").generic_params,
			index: 0,
		};

		// Phase 1: both segments of the `use` path, each declared in the
		// namespace it was looked up in.
		assert!(matches!(declared(at("use m::S", "m")), DeclKind::Module(_)));
		assert_eq!(declared(at("use m::S", "S")), struct_s);

		// The walk: a name visible through a named `use` or a glob names that
		// `use` item next to the definition.
		let (declaration, import) = imported(at("a: S", "S"));
		assert_eq!(declaration, struct_s);
		assert!(matches!(
			import,
			UseItemKind::Name { name, .. } if name.span == span_of("use m::S", "S")
		));
		let (declaration, import) = imported(at("x: G", "G"));
		assert_eq!(declaration, struct_g);
		assert!(matches!(
			import,
			UseItemKind::Glob { span, .. } if *span == span_of("use g::*", "g::*")
		));
		assert!(matches!(declared(at("b: m::S", "m")), DeclKind::Module(_)));
		assert_eq!(declared(at("b: m::S", "S")), struct_s);
		assert_eq!(declared(at("T: m::Tr", "Tr")), tr);

		// Generic parameters shadow the struct `T`, and members are selected.
		assert_eq!(at("c: T", "T"), param_t);
		assert_eq!(at("d: T::A", "T"), param_t);
		assoc_a(at("d: T::A", "A"));
		assert_eq!(at("<T as m::Tr>", "T"), param_t);
		assert_eq!(declared(at("<T as m::Tr>", "Tr")), tr);
		assoc_a(at("<T as m::Tr>::A", "A"));
	}

	#[test]
	fn a_name_that_does_not_resolve_is_not_recorded() {
		let case = TestCase::new("func f(x: Missing) {}");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
		let file_id = case.sema.decls.namespaces.file_id(
			case.sema
				.decls
				.namespaces
				.package_scope(case.sema.decls.root_package)
				.into(),
		);
		assert!(
			!case
				.sema
				.resolutions
				.iter()
				.any(|(site, _)| site.span().file_id == file_id)
		);
	}

	#[test]
	fn primitive_operators_match_the_core_impls() {
		use crate::tir::operators::{is_primitive_binary, is_primitive_unary};
		// The compiler builds `PrimitiveBinary`/`PrimitiveUnary` exactly where the core has a
		// primitive impl (for `==`, its `Eq` impl), so the two must name the same pairs.
		let case = TestCase::embedded_core();
		let primitives = [
			TypeIndex::U8,
			TypeIndex::I8,
			TypeIndex::U16,
			TypeIndex::I16,
			TypeIndex::U32,
			TypeIndex::I32,
			TypeIndex::U64,
			TypeIndex::I64,
			TypeIndex::F32,
			TypeIndex::F64,
		];
		let implements = |trait_index: TraitIdx, ty: TypeIndex| {
			let target =
				ImplTarget::from_type(case.sema.types.resolve(ty)).unwrap();
			case.sema
				.impl_dispatch
				.trait_candidates(target)
				.iter()
				.any(|&(implemented, _)| implemented == trait_index)
		};
		for op in [
			ast::BinaryOp::Add,
			ast::BinaryOp::Sub,
			ast::BinaryOp::Mul,
			ast::BinaryOp::Div,
			ast::BinaryOp::Rem,
			ast::BinaryOp::BitAnd,
			ast::BinaryOp::BitOr,
			ast::BinaryOp::BitXor,
			ast::BinaryOp::LeftShift,
			ast::BinaryOp::RightShift,
			ast::BinaryOp::Eq,
			ast::BinaryOp::NotEq,
			ast::BinaryOp::Less,
			ast::BinaryOp::LessEq,
			ast::BinaryOp::Greater,
			ast::BinaryOp::GreaterEq,
		] {
			let method =
				case.sema.operators.binary(op).unwrap_or_else(|| {
					panic!("`{}` has no method", op.as_str())
				});
			for ty in primitives {
				// An integer's `==` is supplied from its `Eq` impl; a
				// float's `PartialEq` is written.
				let intrinsics = &case.sema.decls.intrinsics;
				let structural = Some(method.trait_index)
					== intrinsics.partial_eq
					&& implements(intrinsics.eq.unwrap(), ty);
				assert_eq!(
					implements(method.trait_index, ty) || structural,
					is_primitive_binary(op, ty),
					"`{}` on {ty:?}",
					op.as_str()
				);
			}
		}
		for op in [
			ast::UnaryOp::InvertSign,
			ast::UnaryOp::BitNot,
			ast::UnaryOp::Not,
		] {
			let method = case.sema.operators.unary(op).unwrap();
			for ty in primitives {
				assert_eq!(
					implements(method.trait_index, ty),
					is_primitive_unary(op, ty),
					"{op:?} on {ty:?}"
				);
			}
		}
	}

	mod const_initializers {
		use super::*;
		use crate::tir::body::{Body, ElementOrder, ExprIdx, ExprKind};
		use crate::tir::eval::{
			ConstScalar, ConstValue, ConstValueState, EvaluatedConst,
		};

		fn body<'c>(case: &'c TestCase, name: &str) -> &'c Body {
			let (DeclKind::Const(index) | DeclKind::EnumVariant(index)) =
				case.resolve(name)
			else {
				panic!("expected `{name}` to be a constant");
			};
			case.sema
				.const_body(index)
				.expect("a constant with an initializer has a body")
		}

		/// The checked tree as an S-expression, each node with its type:
		/// `(+ 1:u8 2:u8):u8`.
		fn shape(case: &TestCase, name: &str) -> String {
			fn render(case: &TestCase, body: &Body, expr: ExprIdx) -> String {
				let node = match body.kind(expr) {
					ExprKind::Error => "error".to_string(),
					ExprKind::Int(value) => value.to_string(),
					ExprKind::Float(value) => {
						match case.sema.read_float_literal(value, body.ty(expr))
						{
							Ok(value) => format!("{value:?}"),
							_ => case.sema.numbers.decimal_text(value),
						}
					}
					ExprKind::Char(value) => format!("{value:?}"),
					ExprKind::Const {
						constant: index, ..
					} => {
						let name = case.sema.decls.name(index).inner;
						case.strings.resolve(name).unwrap().to_string()
					}
					ExprKind::NextDiscriminant(index) => {
						let name = case.sema.decls.name(index).inner;
						format!(
							"(next {})",
							case.strings.resolve(name).unwrap()
						)
					}
					ExprKind::PrimitiveUnary { op, operand } => {
						format!(
							"({} {})",
							op.as_str(),
							render(case, body, operand)
						)
					}
					ExprKind::PrimitiveBinary { op, lhs, rhs } => format!(
						"({} {} {})",
						op.as_str(),
						render(case, body, lhs),
						render(case, body, rhs)
					),
					ExprKind::Borrow { mode, place } => {
						let inner = match body.place(place).kind {
							crate::tir::PlaceKind::Temp(expr)
							| crate::tir::PlaceKind::Static(expr) => render(case, body, expr),
							other => format!("{other:?}"),
						};
						format!("({} {inner})", mode.as_str())
					}
					ExprKind::Call {
						function: method,
						args,
						..
					}
					| ExprKind::AbstractCall { method, args, .. }
					| ExprKind::MethodCall {
						function: method,
						args,
						..
					}
					| ExprKind::AbstractMethodCall { method, args, .. } => {
						let (abstract_call, receiver) = match body.kind(expr) {
							ExprKind::AbstractCall { .. } => (true, None),
							ExprKind::MethodCall { receiver, .. } => {
								(false, Some(receiver))
							}
							ExprKind::AbstractMethodCall {
								receiver, ..
							} => (true, Some(receiver)),
							_ => (false, None),
						};
						let name = case.sema.decls.name(method).inner;
						let mut text = format!(
							"({}{}",
							if abstract_call { "abstract " } else { "call " },
							case.strings.resolve(name).unwrap()
						);
						let count = case.sema.functions[usize::from(method)]
							.param_types
							.len()
							- usize::from(receiver.is_some());
						for arg in receiver
							.into_iter()
							.chain(arguments(body, count, args))
						{
							text.push(' ');
							text.push_str(&render(case, body, arg));
						}
						text + ")"
					}
					ExprKind::Tuple { elements, .. } => {
						let mut text = "(".to_string();
						for (at, &element) in
							body.args(elements).iter().enumerate()
						{
							if at > 0 {
								text.push_str(", ");
							}
							text.push_str(&render(case, body, element));
						}
						if elements.len() == 1 {
							text.push(',');
						}
						text + ")"
					}
					// A named argument shows the field it gives: `(P y=2:u8)`.
					ExprKind::StructConstructor {
						struct_index,
						fields,
					} => {
						let decl =
							&case.sema.decls.structs[usize::from(struct_index)];
						let strings = &case.strings;
						let mut text = format!(
							"({}",
							strings
								.resolve(
									case.sema.decls.item(decl.loc).name.inner
								)
								.unwrap()
						);
						let (args, order) = match body.kind(fields) {
							ExprKind::Tuple { elements, order }
								if decl.fields.len() != 1 =>
							{
								(body.args(elements).to_vec(), order)
							}
							_ => (vec![fields], ElementOrder::InOrder),
						};
						for (at, &arg) in args.iter().enumerate() {
							text.push(' ');
							if let ElementOrder::Permuted { .. } = order {
								let name =
									case.sema.decls.fields.names(decl.fields)
										[usize::from(
											body.declared_index(order, at),
										)]
									.unwrap();
								text.push_str(strings.resolve(name).unwrap());
								text.push('=');
							}
							text.push_str(&render(case, body, arg));
						}
						text + ")"
					}
					// Function bodies' forms; the typecheck suite renders them.
					kind => format!("{kind:?}"),
				};
				let ty = case
					.sema
					.type_formatter(&case.strings)
					.display_type(body.ty(expr));
				format!("{node}:{ty}")
			}
			/// A call's `args`, the value of `count` parameters, as written:
			/// a tuple of several as its elements, any other value itself.
			fn arguments(
				body: &Body,
				count: usize,
				args: ExprIdx,
			) -> Vec<ExprIdx> {
				match body.kind(args) {
					ExprKind::Tuple { elements, .. } if count != 1 => {
						body.args(elements).to_vec()
					}
					_ => vec![args],
				}
			}
			let body = body(case, name);
			render(case, body, body.root())
		}

		#[test]
		fn untyped_literals_take_the_declared_type() {
			let case = TestCase::new(
				"const A: u8 = 1 + 2 * 3;
					const B: i8 = -128;
					const C: f32 = 1.5;
					const D: f64 = 2;
					const E: Char = 'a';
					const F: Bool = True;",
			);
			case.diagnostics().assert_none();
			assert_eq!(shape(&case, "A"), "(+ 1:u8 (* 2:u8 3:u8):u8):u8");
			assert_eq!(shape(&case, "B"), "(- 128:i8):i8");
			assert_eq!(shape(&case, "C"), "1.5:f32");
			assert_eq!(shape(&case, "D"), "2:f64");
			assert_eq!(shape(&case, "E"), "'a':Char");
			assert_eq!(shape(&case, "F"), "True:Bool");
		}

		#[test]
		fn a_typed_operand_types_an_untyped_one() {
			let case = TestCase::new(
				"const A: i64 = 1;
					const B: i64 = 2 * A;
					const C: Bool = A < 10;
					const D: Bool = A == 1 && True;",
			);
			case.diagnostics().assert_none();
			assert_eq!(shape(&case, "B"), "(* 2:i64 A:i64):i64");
			assert_eq!(shape(&case, "C"), "(< A:i64 10:i64):Bool");
			assert_eq!(
				shape(&case, "D"),
				"(&& (== A:i64 1:i64):Bool True:Bool):Bool"
			);
		}

		#[test]
		fn literals_must_be_representable_as_their_type() {
			for (initializer, code) in [
				("const A: u8 = 256;", DiagnosticCode::ConstantOutOfRange),
				("const A: i8 = -129;", DiagnosticCode::ConstantOutOfRange),
				("const A: i8 = 128;", DiagnosticCode::ConstantOutOfRange),
				("const A: u32 = -1;", DiagnosticCode::ConstantOutOfRange),
				("const A: u8 = 1 + 300;", DiagnosticCode::ConstantOutOfRange),
				("const A: f32 = 16777217;", DiagnosticCode::ConstantNotExact),
				("const A: f32 = 1e39;", DiagnosticCode::ConstantTooLarge),
				("const A: f64 = 1e-400;", DiagnosticCode::ConstantTooSmall),
				("const A: Bool = 1;", DiagnosticCode::TypeMistmatch),
				("const A: i32 = 1.5;", DiagnosticCode::TypeMistmatch),
				("const A: u8 = ^1.5;", DiagnosticCode::TypeMistmatch),
				(
					"const A: Char = '';",
					DiagnosticCode::InvalidCharacterLiteral,
				),
			] {
				let case = TestCase::new(initializer);
				case.diagnostics().assert_codes(&[code]);
			}
		}

		#[test]
		fn operand_types_must_agree() {
			for (initializer, code) in [
				(
					"const A: i32 = 1; const B: i64 = A;",
					DiagnosticCode::TypeMistmatch,
				),
				(
					"const A: i32 = 1; const B: i32 = A + True;",
					DiagnosticCode::TypeMistmatch,
				),
				(
					"const A: Bool = 1 < 2;",
					DiagnosticCode::ComparisonTypeAnnotationRequired,
				),
				(
					"const A: Bool = True + False;",
					DiagnosticCode::TraitBoundViolation,
				),
				(
					"const A: Bool = -True;",
					DiagnosticCode::TraitBoundViolation,
				),
				(
					"const A: u8 = 1; const B: u8 = -A;",
					DiagnosticCode::TraitBoundViolation,
				),
				("const A: Bool = True && 1;", DiagnosticCode::TypeMistmatch),
			] {
				let case = TestCase::new(initializer);
				case.diagnostics().assert_codes(&[code]);
			}
		}

		#[test]
		fn an_operator_on_a_user_type_calls_its_impl() {
			let case = TestCase::new(
				"struct V();
					impl V: Add { func add(self: Self, rhs: Self) -> Self { self } }
					impl V: PartialEq { func eq(&self: Self, &other: Self) -> Bool { True } }
					const X: V = V();
					const Y: V = X + X;
					const Z: Bool = X != X;",
			);
			// `X` is a construction; `Y` and `Z` call methods, and a call is
			// not a constant.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::NotConstEvaluatable,
				DiagnosticCode::NotConstEvaluatable,
			]);
			assert_eq!(shape(&case, "X"), "(V):V");
			assert_eq!(shape(&case, "Y"), "(call add X:V X:V):V");
			// `ne` is the trait's default: dispatched through the declaration.
			assert_eq!(
				shape(&case, "Z"),
				"(abstract ne (& X:V):V (& X:V):V):Bool"
			);
		}

		#[test]
		fn a_literal_of_abstract_type_is_representable_as_every_typeset_member()
		{
			let case = TestCase::new(
				"typeset Small { u8, i8 }
					trait Holder {
						type S: Small;
						const FITS: Self::S = 100;
						const TOO_BIG: Self::S = 200;
					}",
			);
			// `200` is representable as `u8` but not as `i8`.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypesetBoundViolation]);
		}

		#[test]
		fn a_declared_projection_type_is_normalized_first() {
			let case = TestCase::new(
				"trait Service { type Item; const VALUE: Self::Item; }
					struct S();
					impl S: Service { type Item = u16; const VALUE: Self::Item = 7; }",
			);
			case.diagnostics().assert_none();
		}

		/// A constant's evaluation state; `name` may be an enum variant.
		fn state<'c>(case: &'c TestCase, name: &str) -> &'c ConstValueState {
			let (DeclKind::Const(index) | DeclKind::EnumVariant(index)) =
				case.resolve(name)
			else {
				panic!("expected `{name}` to be a constant");
			};
			&case.sema.solver.const_values[usize::from(index)]
		}

		fn value(case: &TestCase, name: &str) -> ConstValue {
			match state(case, name) {
				ConstValueState::Evaluated(EvaluatedConst::Scalars(value)) => {
					value.clone()
				}
				state => panic!("`{name}` has no value: {state:?}"),
			}
		}

		/// The one number of `name`'s value.
		fn scalar(case: &TestCase, name: &str) -> ConstScalar {
			match *value(case, name) {
				[scalar] => scalar,
				ref other => panic!("`{name}` is not one number: {other:?}"),
			}
		}

		#[test]
		fn arithmetic_follows_the_operand_type() {
			let case = TestCase::new(
				"const A: u8 = 200 + 55;
					const B: i8 = -128;
					const C: i32 = 7 / -2;
					const D: i32 = -7 % 2;
					const E: u8 = ^1;
					const F: i8 = ^0;
					const G: u8 = 3 << 7;
					const H: i8 = -128 >> 1;
					const I: u64 = 18446744073709551615;
					const J: i64 = -9223372036854775808;
					const K: u32 = 6 & 3 | 8 ^ 1;",
			);
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "A"), ConstScalar::u8(255));
			assert_eq!(scalar(&case, "B"), ConstScalar::i8(-128));
			// Truncating division; the remainder has the dividend's sign.
			assert_eq!(scalar(&case, "C"), ConstScalar::i32(-3));
			assert_eq!(scalar(&case, "D"), ConstScalar::i32(-1));
			assert_eq!(scalar(&case, "E"), ConstScalar::u8(254));
			assert_eq!(scalar(&case, "F"), ConstScalar::i8(-1));
			// Bits shifted past the width are dropped, as at runtime.
			assert_eq!(scalar(&case, "G"), ConstScalar::u8(128));
			// A right shift on a signed type is arithmetic.
			assert_eq!(scalar(&case, "H"), ConstScalar::i8(-64));
			assert_eq!(scalar(&case, "I"), ConstScalar::u64(u64::MAX));
			assert_eq!(scalar(&case, "J"), ConstScalar::i64(i64::MIN));
			assert_eq!(scalar(&case, "K"), ConstScalar::u32((6 & 3) | (8 ^ 1)));
		}

		#[test]
		fn floats_round_at_their_width_and_comparisons_answer_bool() {
			let case = TestCase::new(
				"const A: f32 = 0.1 + 0.2;
					const B: f64 = 0.1 + 0.2;
					const C: Bool = A < 1.0;
					const D: Bool = (1: u8) < 2 && True != False;
					const E: f64 = 1.0 / 0.0;",
			);
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "A"), ConstScalar::f32(0.1 + 0.2));
			assert_eq!(scalar(&case, "B"), ConstScalar::f64(0.1 + 0.2));
			assert_eq!(scalar(&case, "C"), ConstScalar::bool(true));
			assert_eq!(scalar(&case, "D"), ConstScalar::bool(true));
			// IEEE results are values, not errors.
			assert!(scalar(&case, "E").expect_f64().is_infinite());
		}

		#[test]
		fn a_value_is_held_as_wasm_numbers() {
			use crate::tir::eval::Val;
			let case = TestCase::new(
				"const A: u8 = 255;
					const B: i8 = -1;
					const C: i64 = -2;
					const D: f32 = 0.5;
					const E: Bool = True;
					const F: Char = 'a';",
			);
			case.diagnostics().assert_none();
			// Narrow integers, `Bool` and `Char` are `I32`s; a signed one is
			// sign-extended; a float is its bits.
			for (name, val) in [
				("A", Val::I32(0xFF)),
				("B", Val::I32(u32::MAX)),
				("C", Val::I64(-2i64 as u64)),
				("D", Val::F32(0.5f32.to_bits())),
				("E", Val::I32(1)),
				("F", Val::I32(u32::from('a'))),
			] {
				assert_eq!(scalar(&case, name).val, val, "{name}");
			}
		}

		#[test]
		fn constants_read_each_other_in_any_order() {
			let case = TestCase::new(
				"const A: i32 = B * 2;
					const B: i32 = C + 1;
					const C: i32 = 20;",
			);
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "A"), ConstScalar::i32(42));
		}

		#[test]
		fn a_result_outside_the_type_is_an_error() {
			for initializer in [
				"const A: u8 = 255 + 1;",
				"const A: u8 = 0 - 1;",
				"const A: i8 = -128 - 1;",
				"const A: i8 = -(-128);",
				"const A: i16 = 200 * 200;",
				"const A: i32 = -2147483648 / -1;",
				"const A: i32 = 1 / 0;",
				"const A: i32 = 1 % 0;",
				"const A: u8 = 1 << 8;",
				"const A: i32 = 1 >> 32;",
			] {
				let case = TestCase::new(initializer);
				case.diagnostics()
					.assert_codes(&[DiagnosticCode::ConstEvaluationFailed]);
			}
		}

		#[test]
		fn a_constant_reading_a_failed_one_is_silent() {
			let case = TestCase::new(
				"const B: u8 = A;
					const A: u8 = 255 + 1;
					const C: Bool = False && A == 1;",
			);
			// `A` owns its overflow and `B` reads it silently. `C` names `A`
			// only in a branch it does not take, so it never reads it.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::ConstEvaluationFailed]);
			assert_eq!(state(&case, "B"), &ConstValueState::Poisoned);
			assert_eq!(scalar(&case, "C"), ConstScalar::bool(false));
		}

		#[test]
		fn a_branch_that_is_not_taken_is_not_a_dependency() {
			let case = TestCase::new(
				"const A: Bool = False && B;
					const B: Bool = A;",
			);
			// `A` is `false` without reading `B`, so there is no loop.
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "A"), ConstScalar::bool(false));
			assert_eq!(scalar(&case, "B"), ConstScalar::bool(false));
		}

		#[test]
		fn a_mismatched_initializer_has_no_value() {
			let case = TestCase::new(
				"enum E(value: i32) { A = 1 }
					const X: i32 = E::A;",
			);
			// `E::A` is held as an `i32`, but it is an `E`: reported once, and
			// `X` gets no value from it.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMistmatch]);
			assert_eq!(state(&case, "X"), &ConstValueState::Poisoned);
		}

		#[test]
		fn a_variant_value_naming_its_enum_reports_only_the_mismatch() {
			let case = TestCase::new("enum E(value: i32) { A = E::B, B }");
			// `B` counts on from `A`, and `A` names `B`; the mismatch makes `A`
			// an error before any loop is evaluated.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMistmatch]);
			assert_eq!(state(&case, "E::A"), &ConstValueState::Poisoned);
			assert_eq!(state(&case, "E::B"), &ConstValueState::Poisoned);
		}

		#[test]
		fn and_and_or_do_not_evaluate_a_side_they_do_not_need() {
			let case = TestCase::new(
				"const Z: i32 = 0;
					const A: Bool = False && 1 / Z == 0;
					const B: Bool = True || 1 / Z == 0;",
			);
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "A"), ConstScalar::bool(false));
			assert_eq!(scalar(&case, "B"), ConstScalar::bool(true));
		}

		#[test]
		fn a_loop_through_constants_is_reported_once_at_its_first_member() {
			for source in [
				"const A: i32 = B; const B: i32 = C + 1; const C: i32 = A;",
				"const C: i32 = A; const A: i32 = B; const B: i32 = C + 1;",
				"const B: i32 = C + 1; const C: i32 = A; const A: i32 = B;",
			] {
				let case = TestCase::new(source);
				case.diagnostics()
					.assert_codes(&[DiagnosticCode::CyclicConstant]);
				// Reported at the first-defined member, which starts the loop.
				let first = &source[6..7];
				assert_eq!(
					case.sema.diagnostics[0].message,
					format!(
						"cycle detected when evaluating constant `{first}`"
					),
					"{source}"
				);
				assert_eq!(
					case.sema.diagnostics[0].labels.len(),
					4,
					"{source}"
				);
			}
		}

		#[test]
		fn an_operator_call_is_not_a_constant() {
			let case = TestCase::new(
				"struct V();
					impl V: PartialEq { func eq(&self: Self, &other: Self) -> Bool { True } }
					const X: V = V();
					const Y: Bool = X == X;",
			);
			// `X` has a value; `Y` calls `eq`.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::NotConstEvaluatable]);
		}

		#[test]
		fn a_struct_is_constructed_by_calling_its_name() {
			let case = TestCase::new(
				"struct Meters(a: u32);
					struct Point(x: i32, y: i32);
					struct Line(from: Point, to: Point);
					const M: Meters = Meters(5);
					const P: Point = Point{ y = 2, x = 1 };
					const x: i32 = 3;
					const Q: Point = Point{ x, y = -x };
					const L: Line = Line(Point(0, 0), P);",
			);
			case.diagnostics().assert_none();
			// Arguments keep their written order; the value is in declaration
			// order.
			assert_eq!(shape(&case, "P"), "(Point y=2:i32 x=1:i32):Point");
			assert_eq!(shape(&case, "Q"), "(Point x:i32 (- x:i32):i32):Point");
			assert_eq!(
				shape(&case, "L"),
				"(Line (Point 0:i32 0:i32):Point P:Point):Line"
			);
			// A struct is its fields' numbers, nested ones flattened.
			let i32s = |values: &[i32]| -> ConstValue {
				values
					.iter()
					.map(|&value| ConstScalar::i32(value))
					.collect()
			};
			assert_eq!(*value(&case, "M"), [ConstScalar::u32(5)]);
			assert_eq!(value(&case, "P"), i32s(&[1, 2]));
			assert_eq!(value(&case, "Q"), i32s(&[3, -3]));
			assert_eq!(value(&case, "L"), i32s(&[0, 0, 1, 2]));
		}

		#[test]
		fn a_construction_gives_every_field_once() {
			use DiagnosticCode::*;
			for (initializer, code) in [
				("const P: Point = Point(1);", ArgumentCountMismatch),
				("const P: Point = Point(1, 2, 3);", ArgumentCountMismatch),
				("const P: Point = Point(1, True);", TypeMistmatch),
				("const P: Point = Point{ x = 1 };", MissingArguments),
				(
					"const P: Point = Point{ x = 1, y = 2, z = 3 };",
					UnknownParameterName,
				),
				(
					"const P: Point = Point{ x = 1, x = 2, y = 3 };",
					DuplicateNamedArgument,
				),
				(
					"const P: Point = Point::<T = u8>(1, 2);",
					UnknownParameterName,
				),
				("const P: Point = Point;", StructUsedAsValue),
			] {
				let case = TestCase::new(&format!(
					"struct Point(x: i32, y: i32);
						{initializer}"
				));
				// Reported once: the value is poisoned, not evaluated again.
				case.diagnostics().assert_codes(&[code]);
			}
		}

		#[test]
		fn a_generic_struct_takes_its_arguments_from_the_expected_type() {
			let case = TestCase::new(
				"struct Wrapper<T>(a: T);
					struct Pair<A, B>(first: A, second: B);
					const W: Wrapper<u32> = Wrapper(5);
					const P: Pair<u8, i64> = Pair{ second = -1, first = 2 };
					const N: Pair<Wrapper<u8>, u8> = Pair(Wrapper(1), 2);",
			);
			case.diagnostics().assert_none();
			assert_eq!(shape(&case, "W"), "(Wrapper 5:u32):Wrapper<u32>");
			// A field's type is the declared one with the arguments in it.
			assert_eq!(
				shape(&case, "P"),
				"(Pair second=(- 1:i64):i64 first=2:u8):Pair<u8, i64>"
			);
			assert_eq!(
				shape(&case, "N"),
				"(Pair (Wrapper 1:u8):Wrapper<u8> 2:u8):Pair<Wrapper<u8>, u8>"
			);
			assert_eq!(*value(&case, "W"), [ConstScalar::u32(5)]);
			assert_eq!(
				*value(&case, "P"),
				[ConstScalar::u8(2), ConstScalar::i64(-1)]
			);
			assert_eq!(
				*value(&case, "N"),
				[ConstScalar::u8(1), ConstScalar::u8(2)]
			);
		}

		#[test]
		fn a_written_argument_is_used_and_a_written_placeholder_is_taken_from_the_expected_type()
		 {
			let case = TestCase::new(
				"struct Wrapper<T>(a: T);
					struct Pair<A, B>(first: A, second: B);
					const W: Wrapper<u32> = Wrapper::<T = u32>(5);
					const P: Pair<u8, u16> = Pair::<B = u16>(1, 2);
					const N: Wrapper<Pair<u16, u8>> = Wrapper::<T = Pair<_, u8>>(Pair(1, 2));
					const M: u8 = 7;
					const L: Pair<u8, u8> = Pair(M, 1);",
			);
			case.diagnostics().assert_none();
			assert_eq!(shape(&case, "W"), "(Wrapper 5:u32):Wrapper<u32>");
			assert_eq!(shape(&case, "P"), "(Pair 1:u8 2:u16):Pair<u8, u16>");
			// A `_` inside a written argument is filled the same way.
			assert_eq!(
				shape(&case, "N"),
				"(Wrapper (Pair 1:u16 2:u8):Pair<u16, u8>):Wrapper<Pair<u16, u8>>"
			);
			assert_eq!(shape(&case, "L"), "(Pair M:u8 1:u8):Pair<u8, u8>");
			assert_eq!(
				*value(&case, "P"),
				[ConstScalar::u8(1), ConstScalar::u16(2)]
			);
		}

		#[test]
		fn a_generic_construction_is_checked_against_its_arguments() {
			use DiagnosticCode::*;
			for (initializer, codes) in [
				// A field is checked against its substituted type.
				(
					"const W: Wrapper<u8> = Wrapper(300);",
					&[ConstantOutOfRange][..],
				),
				// Written arguments make the type, which must be the expected.
				(
					"const W: Wrapper<u64> = Wrapper::<T = u32>(5);",
					&[TypeMistmatch],
				),
				// Nothing gives `T`: one report, not a mismatch as well.
				("const W: u32 = Wrapper(5);", &[TypeAnnotationRequired]),
				// A comparison's operands expect nothing, and a literal alone
				// has no type. The right side expects the left's, which is
				// reported already.
				(
					"const C: Bool = Wrapper(1) == Wrapper(2);",
					&[TypeAnnotationRequired],
				),
				// The right side takes the left's type, so `1` is a `u8`.
				(
					"const M: u8 = 1; const C: Bool = Wrapper(M) == Wrapper(1);",
					&[TraitBoundViolation],
				),
				// Learned from `M` on both sides: what fails is the operator,
				// which `Wrapper<u8>` does not implement, not the type.
				(
					"const M: u8 = 1; const C: Bool = Wrapper(M) == Wrapper(M);",
					&[TraitBoundViolation],
				),
				// A written argument is held to its parameter's bounds.
				(
					"const B: u32 = Bounded::<T = Unit>(Unit());",
					&[TypeMistmatch, TraitBoundViolation],
				),
				// So is one taken from the expected type: the construction
				// proves its own instantiation, as the annotation does.
				(
					"const B: Bounded<Unit> = Bounded::<T = _>(Unit());",
					&[TraitBoundViolation, TraitBoundViolation],
				),
			] {
				let case = TestCase::new(&format!(
					"struct Wrapper<T>(a: T);
						struct Pair<A, B>(first: A, second: B);
						struct Bounded<T: Add>(a: T);
						struct Unit();
						{initializer}"
				));
				case.diagnostics().assert_codes(codes);
			}
		}

		#[test]
		fn a_tuple_is_its_elements_in_order() {
			let case = TestCase::new(
				"struct Wrapper<T>(a: T);
					const T: (u8, u16) = (1, 2);
					const U: () = ();
					const O: (Bool,) = (True,);
					const N: ((u8, Bool), u8) = ((1, True), 2);
					const W: Wrapper<(u8, Bool)> = Wrapper((1, True));",
			);
			case.diagnostics().assert_none();
			assert_eq!(shape(&case, "T"), "(1:u8, 2:u16):(u8, u16)");
			assert_eq!(shape(&case, "U"), "():()");
			assert_eq!(shape(&case, "O"), "True:Bool");
			assert_eq!(
				shape(&case, "W"),
				"(Wrapper (1:u8, True:Bool):(u8, Bool)):Wrapper<(u8, Bool)>"
			);
			assert_eq!(
				*value(&case, "T"),
				[ConstScalar::u8(1), ConstScalar::u16(2)]
			);
			assert_eq!(*value(&case, "U"), []);
			assert_eq!(*value(&case, "O"), [ConstScalar::bool(true)]);
			// Nested tuples are flattened.
			assert_eq!(
				*value(&case, "N"),
				[
					ConstScalar::u8(1),
					ConstScalar::bool(true),
					ConstScalar::u8(2)
				]
			);
			assert_eq!(
				*value(&case, "W"),
				[ConstScalar::u8(1), ConstScalar::bool(true)]
			);
		}

		#[test]
		fn a_tuple_of_literals_takes_its_type_from_context() {
			use DiagnosticCode::*;
			for (initializer, codes) in [
				("const T: (u8, u16) = (1, 2, 3);", &[TypeMistmatch][..]),
				(
					"const T: (u8, u16) = (256, 2);",
					&[ConstantOutOfRange],
				),
				// Each element is held to its own position's type.
				("const T: (u8, Bool) = (1, 2);", &[TypeMistmatch]),
				(
					"const C: Bool = (1, 2) == (3, 4);",
					&[ComparisonTypeAnnotationRequired],
				),
				// `(1, 2)` waits for `(M, M)` to give `T`; what fails is the
				// operator, which `Same<(u8, u8)>` does not implement.
				(
					"const M: u8 = 1;
					const C: Bool = Same((1, 2), (M, M)) == Same((M, M), (M, M));",
					&[TraitBoundViolation],
				),
			] {
				let case = TestCase::new(&format!(
					"struct Same<T>(a: T, b: T);
						{initializer}"
				));
				case.diagnostics().assert_codes(codes);
			}
		}

		#[test]
		fn a_struct_is_constructed_only_where_every_field_is_accessible() {
			let case = TestCase::new(
				"mod shapes {
						pub struct Pair(pub a: i32, b: i32);
						pub struct Point(pub x: i32, y: i32);
						pub struct Open(pub a: i32);
						const INSIDE: Pair = Pair(1, 2);
					}
					const A: shapes::Pair = shapes::Pair(1, 2);
					const B: shapes::Point = shapes::Point(1, 2);
					const C: shapes::Open = shapes::Open(1);",
			);
			// Inside `shapes` every field is visible; outside, one report per
			// construction, whatever number of fields is private.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::PrivateItem,
				DiagnosticCode::PrivateItem,
			]);
			let messages: Vec<_> = case
				.sema
				.diagnostics
				.iter()
				.map(|diagnostic| diagnostic.message.as_str())
				.collect();
			assert_eq!(
				messages,
				[
					"the constructor of struct `Pair` is private",
					"the constructor of struct `Point` is private",
				]
			);
		}

		#[test]
		fn a_use_imports_a_struct_whose_constructor_it_cannot() {
			let case = TestCase::new(
				"mod shapes {
						pub struct Point(pub x: i32, y: i32);
					}
					use shapes::Point;
					pub use shapes::Point as Exported;
					const P: Point = Point(1, 2);",
			);
			// The type is imported, the constructor installed inaccessible: the
			// `use`s are fine, the construction is not.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::PrivateItem]);
			assert_eq!(
				case.sema.diagnostics[0].message,
				"the constructor of struct `Point` is private"
			);
		}

		#[test]
		fn a_use_of_nothing_accessible_is_reported_once() {
			let case = TestCase::new(
				"mod hidden {
						struct Secret();
					}
					use hidden::Secret;
					const S: hidden::Secret = hidden::Secret();",
			);
			// Neither of `Secret`'s namespaces is visible: the `use` reports it
			// once. The constant's path reports the type and the constructor,
			// each where it is written.
			let messages: Vec<_> = case
				.sema
				.diagnostics
				.iter()
				.map(|diagnostic| diagnostic.message.as_str())
				.collect();
			assert_eq!(
				messages,
				[
					"struct `Secret` is private",
					"struct `Secret` is private",
					"struct `Secret` is private",
				]
			);
		}

		#[test]
		fn a_pub_memory_or_global_is_reachable_from_outside_its_module() {
			let case = TestCase::new(
				"mod inner {
						pub memory heap: u32;
						pub global G: u32 = 0;
						pub global mut M: u32 = 0;
					}
					use inner::heap;
					use inner::G;
					use inner::M;",
			);
			case.diagnostics().assert_none();
		}

		#[test]
		fn a_private_memory_or_global_is_hidden_outside_its_module() {
			let case = TestCase::new(
				"mod inner {
						memory heap: u32;
						global G: u32 = 0;
					}
					use inner::heap;
					use inner::G;",
			);
			let messages: Vec<_> = case
				.sema
				.diagnostics
				.iter()
				.map(|diagnostic| diagnostic.message.as_str())
				.collect();
			assert_eq!(
				messages,
				["memory `heap` is private", "global `G` is private"]
			);
		}

		#[test]
		fn a_constant_of_a_struct_containing_itself_is_not_evaluated() {
			let case = TestCase::new(
				"struct Selfish(s: Selfish);
					const S: Selfish = Selfish(S);",
			);
			// Reported on the struct, and only there.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::RecursiveTypeWithoutIndirection,
			]);
			assert_eq!(state(&case, "S"), &ConstValueState::Poisoned);
		}

		#[test]
		fn a_variant_without_a_value_counts_on_from_the_one_before_it() {
			let case = TestCase::new(
				"const BASE: i16 = 10;
					enum E(value: i16) { A = BASE * 2, B, C = -2, D, F }
					const X: E = E::B;",
			);
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "E::A"), ConstScalar::i16(20));
			assert_eq!(scalar(&case, "E::B"), ConstScalar::i16(21));
			assert_eq!(scalar(&case, "E::C"), ConstScalar::i16(-2));
			assert_eq!(scalar(&case, "E::D"), ConstScalar::i16(-1));
			assert_eq!(scalar(&case, "E::F"), ConstScalar::i16(0));
			// A value of an enum is held in its repr.
			assert_eq!(scalar(&case, "X"), ConstScalar::i16(21));
			// A written value is checked against the repr; an implicit one is
			// the previous variant's, plus one.
			assert_eq!(shape(&case, "E::A"), "(* BASE:i16 2:i16):i16");
			assert_eq!(shape(&case, "E::B"), "(next A):i16");
		}

		#[test]
		fn the_core_ordering_has_its_written_values() {
			let case = TestCase::new("");
			case.diagnostics().assert_none();
			assert_eq!(scalar(&case, "Ordering::Less"), ConstScalar::i8(-1));
			assert_eq!(scalar(&case, "Ordering::Equal"), ConstScalar::i8(0));
			assert_eq!(scalar(&case, "Ordering::Greater"), ConstScalar::i8(1));
		}

		#[test]
		fn the_first_variant_needs_a_value_to_count_from() {
			let case = TestCase::new("enum E(value: u8) { A, B, C = 1, D }");
			// Reported once, at `A`; `B` counts on from it and is silent.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::EnumVariantRequiresExplicitValue,
			]);
			assert_eq!(state(&case, "E::A"), &ConstValueState::Poisoned);
			assert_eq!(state(&case, "E::B"), &ConstValueState::Poisoned);
			assert_eq!(scalar(&case, "E::D"), ConstScalar::u8(2));
		}

		#[test]
		fn variants_of_an_enum_without_a_repr_are_not_checked_again() {
			let case = TestCase::new(
				"enum E { A, B = 1, C = 1 }
					const X: E = E::B;",
			);
			// No repr: no anchor error, no duplicate, nothing on `X`.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::MissingEnumRepr]);
			assert_eq!(state(&case, "E::B"), &ConstValueState::Poisoned);
			assert_eq!(state(&case, "X"), &ConstValueState::Poisoned);
		}

		#[test]
		fn counting_past_the_repr_is_reported_once_at_the_variant() {
			let case = TestCase::new("enum E(value: u8) { A = 255, B, C }");
			// `B` owns the overflow; `C` reads a failed value and is silent.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::ConstEvaluationFailed]);
			let diagnostic = &case.sema.diagnostics[0];
			assert_eq!(diagnostic.message, "evaluation of constant `B` failed");
			let source = "enum E(value: u8) { A = 255, B, C }";
			assert_eq!(&source[diagnostic.labels[0].range.clone()], "B");
			assert_eq!(state(&case, "E::C"), &ConstValueState::Poisoned);
		}

		#[test]
		fn variants_sharing_a_value_are_reported_once_per_value() {
			let source = "enum E(value: i32) { F = 7, A = 1, B = 0, C, D = 1, G = 7, H = 2 }";
			let case = TestCase::new(source);
			case.diagnostics().assert_codes(&[
				DiagnosticCode::EnumDuplicateValue,
				DiagnosticCode::EnumDuplicateValue,
			]);
			// In source order of each set's first variant: `F` before `A`.
			let labels = |at: usize| -> Vec<&str> {
				case.sema.diagnostics[at].labels[1..]
					.iter()
					.map(|label| &source[label.range.clone()])
					.collect()
			};
			assert_eq!(
				case.sema.diagnostics[0].message,
				"multiple variants of this enum have the same value `7`"
			);
			assert_eq!(labels(0), ["7", "7"]);
			// An implicit value is labelled at its variant's name.
			assert_eq!(
				case.sema.diagnostics[1].message,
				"multiple variants of this enum have the same value `1`"
			);
			assert_eq!(labels(1), ["1", "C", "1"]);
		}
	}

	mod assumption_context {
		use super::*;
		use crate::tir::clauses::Readiness;
		use crate::tir::types::Substitution;

		fn memberships(
			signatures: &Semantics,
			frame: GenericFrameIdx,
		) -> (Readiness, Vec<(TypeIndex, TraitIdx)>) {
			let tables = signatures.clause_tables();
			// What construction published.
			let env = signatures.assumption_envs.written(frame);
			(
				tables.assumptions_readiness(env),
				tables
					.assumed_traits(env)
					.map(|(subject, trait_ref)| {
						(subject, trait_ref.trait_index)
					})
					.collect(),
			)
		}

		fn projection(
			case: &mut TestCase,
			base: TypeIndex,
			trait_name: &str,
			member_name: &str,
		) -> TypeIndex {
			let trait_index = case.trait_index(trait_name);
			let name = case.strings.get(member_name).unwrap();
			let assoc_type_index = case.sema.decls.traits
				[usize::from(trait_index)]
			.members
			.iter()
			.find_map(|member| match member.kind {
				MemberKind::AssociatedType(index)
					if case.sema.decls.name(index).inner == name =>
				{
					Some(index)
				}
				_ => None,
			})
			.unwrap();
			case.sema.types.intern_projection(assoc_type_index, base)
		}

		#[test]
		fn scopes_preserve_outer_parameters_and_exclude_siblings() {
			let case = TestCase::core(indoc! {"
				pub trait Call { type Args; type Result; } pub trait Function: Call {}
				trait Outer {}
				trait Local {}
				trait Other {}
				struct Host<T>();
				impl<T: Outer> Host<T> {
					func own<T: Local>() {}
					func sibling<U: Other>() {}
					func plain() {}
				}
				func unrelated<V: Other>() {}
				type u8;
				type u32;
				enum Bool(value: u8) { False = 0, True = 1 }
				struct Char(value: u32);
			"});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let outer = case.trait_index("Outer");
			let local = case.trait_index("Local");
			let other = case.trait_index("Other");
			let outer_frame =
				case.sema.inherent_impls[0].as_ref().unwrap().generic_params;
			let outer_param =
				case.sema.generic_frames.param_types(outer_frame)[0];
			for (name, own_trait) in [
				("own", Some(local)),
				("sibling", Some(other)),
				("plain", None),
				("unrelated", Some(other)),
			] {
				let name_symbol = case.strings.get(name).unwrap();
				let index = case
					.sema
					.decls
					.functions
					.iter()
					.position(|function| {
						case.sema.decls.item(function.loc).name.inner
							== name_symbol
					})
					.unwrap();
				let frame = case.sema.functions[index].generic_params;
				let own_param = own_trait
					.map(|_| case.sema.generic_frames.param_types(frame)[0]);
				let (readiness, actual) = memberships(&case.sema, frame);
				assert_eq!(readiness, Readiness::Ready);
				let mut expected = Vec::new();
				if let (Some(subject), Some(trait_index)) =
					(own_param, own_trait)
				{
					expected.push((subject, trait_index));
				}
				if name != "unrelated" {
					expected.push((outer_param, outer));
				}
				assert_eq!(actual, expected, "{name}");
				if name == "own" {
					assert_ne!(own_param.unwrap(), outer_param);
				}
			}
			let (readiness, facts) =
				memberships(&case.sema, GenericFrameIdx::ROOT);
			assert_eq!(readiness, Readiness::Ready);
			assert!(facts.is_empty());
		}

		#[test]
		fn inherited_and_nested_clauses_keep_subjects_and_provenance() {
			let mut case = TestCase::new(indoc! {"
				trait Leaf {}
				trait Inner: Leaf { type Value; }
				trait Outer { type Item; type Other; }
				trait Base: Outer::{ Item: Inner::{ Value == i32 } } {}
				trait Final: Base {}
				func f<T: Final + Outer::{ Other: Leaf }>() {}
			"});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let frame = case.function_signature("f").generic_params;
			let base = case.sema.generic_frames.param_types(frame)[0];
			let item = projection(&mut case, base, "Outer", "Item");
			let value = projection(&mut case, item, "Inner", "Value");
			let other = projection(&mut case, base, "Outer", "Other");
			let expected = [
				(base, case.trait_index("Final")),
				(base, case.trait_index("Base")),
				(base, case.trait_index("Outer")),
				(item, case.trait_index("Inner")),
				(item, case.trait_index("Leaf")),
				(other, case.trait_index("Leaf")),
			];
			let (readiness, traits) = memberships(&case.sema, frame);
			assert_eq!(readiness, Readiness::Ready);
			assert_eq!(traits.len(), expected.len());
			for membership in &expected {
				assert!(traits.contains(membership));
			}
			let clauses = case.sema.assumption_envs.assumed(frame);
			// Each clause names the written bound that states it, whether
			// written here or inherited from a supertrait's declaration.
			for clause in case
				.sema
				.clauses
				.traits(clauses.range())
				.collect::<Vec<_>>()
			{
				assert_eq!(
					case.sema.source_clauses.trait_index(clause.source),
					clause.trait_index
				);
			}
			let equalities = case
				.sema
				.clauses
				.equalities(clauses.resolved())
				.collect::<Vec<_>>();
			assert_eq!(equalities.len(), 1);
			assert_eq!(equalities[0].projection, value);
			assert_eq!(equalities[0].value, TypeIndex::I32);
			assert!(
				matches!(case.sema.source_clauses.binding(equalities[0].source).kind,
				BindingRequirement::Equals(_, value) if value.inner == TypeIndex::I32)
			);
		}

		#[test]
		fn associated_declaration_clauses_read_self_through_nested_requirements()
		 {
			let mut case = TestCase::new(indoc! {"
				trait Deep { type Output; }
				trait Inner { type Value; }
				trait Outer { type Item: Inner::{ Value: Deep::{ Output == Self } }; }
				func f<T: Outer>() {}
			"});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let frame = case.function_signature("f").generic_params;
			let base = case.sema.generic_frames.param_types(frame)[0];
			let item = projection(&mut case, base, "Outer", "Item");
			let value = projection(&mut case, item, "Inner", "Value");
			let output = projection(&mut case, value, "Deep", "Output");
			let inner = case.trait_index("Inner");
			let deep = case.trait_index("Deep");
			let outer_frame = case.sema.traits
				[usize::from(case.trait_index("Outer"))]
			.generic_params;
			let tables = case.sema.clause_tables();
			let types = &case.sema.types;
			let mut sources = tables.declarations_of(
				types,
				case.sema.assumption_envs.normalized(frame),
				item,
				128,
			);
			assert_eq!(sources.readiness, Readiness::Ready);
			// `Item`'s declaration first, read with `Self` as `T`.
			let source = sources.next().unwrap();
			let context = source.context.unwrap();
			assert_eq!(context.frame, outer_frame);
			assert_eq!(context.receiver, base);
			let traits = tables
				.clauses
				.traits(source.clauses.range())
				.collect::<Vec<_>>();
			assert_eq!(traits.len(), 2);
			assert!(
				source.names(
					types,
					tables.generic_frames,
					traits[0].subject,
					item
				) && traits[0].trait_index == inner
			);
			assert!(
				source.names(
					types,
					tables.generic_frames,
					traits[1].subject,
					value
				) && traits[1].trait_index == deep
			);
			let equalities = tables
				.clauses
				.equalities(source.clauses.resolved())
				.collect::<Vec<_>>();
			assert_eq!(equalities.len(), 1);
			assert!(source.names(
				types,
				tables.generic_frames,
				equalities[0].projection,
				output
			));
			let written = equalities[0].value;
			// Then the frame of the parameter at the path's root: `f`'s.
			assert!(sources.next().unwrap().context.is_none());
			assert!(sources.next().is_none());
			let value = case.sema.types.substitute(
				written,
				Substitution {
					frames: &case.sema.generic_frames,
					frame: context.frame,
					args: &[context.receiver],
				},
			);
			assert_eq!(value, base);
		}

		#[test]
		fn implicit_trait_self_comes_first_and_is_no_clause() {
			let case = TestCase::new("trait Parent {} trait Child: Parent {}");
			assert!(case.sema.diagnostics.is_empty());
			let child = case.trait_index("Child");
			let parent = case.trait_index("Parent");
			let frame = case.sema.traits[usize::from(child)].generic_params;
			let subject = case.sema.generic_frames.param_types(frame)[0];
			let (readiness, facts) = memberships(&case.sema, frame);
			assert_eq!(readiness, Readiness::Ready);
			assert_eq!(facts, [(subject, child), (subject, parent)]);
			let clauses = case.sema.assumption_envs.requirements(frame);
			let traits = case
				.sema
				.clauses
				.traits(clauses.range())
				.collect::<Vec<_>>();
			assert_eq!(traits.len(), 1);
			assert_eq!(traits[0].trait_index, parent);
		}

		#[test]
		fn equality_alternatives_and_conflicts_both_keep_their_values() {
			let mut case = TestCase::new(indoc! {"
				trait Value { type Item; }
				func ambiguous<T: Value::{ Item == U } + Value::{ Item == V }, U, V>() {}
				func conflicting<T: Value::{ Item == i32 } + Value::{ Item == u32 }>() {}
			"});
			assert_eq!(case.sema.diagnostics.len(), 1);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::DuplicateAssocTypeBinding.code())
			);
			for (name, values) in [
				("ambiguous", None),
				("conflicting", Some([TypeIndex::I32, TypeIndex::U32])),
			] {
				let frame = case.function_signature(name).generic_params;
				let base = case.sema.generic_frames.param_types(frame)[0];
				let expected_subject =
					projection(&mut case, base, "Value", "Item");
				let expected_values = values.map_or_else(
					|| {
						case.sema.generic_frames.param_types(frame)[1..]
							.to_vec()
					},
					|values| values.to_vec(),
				);
				let clauses = case.sema.assumption_envs.requirements(frame);
				let equalities = case
					.sema
					.clauses
					.equalities(clauses.resolved())
					.collect::<Vec<_>>();
				assert!(
					equalities
						.iter()
						.all(|clause| clause.projection == expected_subject)
				);
				assert_eq!(
					equalities
						.iter()
						.map(|clause| clause.value)
						.collect::<Vec<_>>(),
					expected_values,
					"{name}"
				);
				assert_ne!(equalities[0].source, equalities[1].source);
			}
		}

		#[test]
		fn readiness_includes_unvisited_siblings_and_updates_on_publication() {
			with_pending_core_signatures(
				"trait A {} trait B {} func f<T: A, U: B>() {} pub trait Call { type Args; type Result; } pub trait Function: Call {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
				|sema, builder| {
					let query = SignatureQuery::Function(FunctionIdx::new(0));
					let _ = builder.ensure_signature(
						sema,
						QueryInfo {
							query,
							requested_at: None,
						},
					);
					let frame = sema.functions[0].generic_params;
					let env = sema.assumption_envs.written(frame);
					let clauses = sema.assumption_envs.get(env).clauses;
					*sema.assumption_envs.clauses_mut(env) =
						PublishedClauses::Provisional(clauses.range());
					let (readiness, facts) = memberships(sema, frame);
					assert_eq!(readiness, Readiness::Pending);
					assert_eq!(facts[0].1, TraitIdx::new(0));
					*sema.assumption_envs.clauses_mut(env) = clauses;
					assert_eq!(
						sema.clause_tables().assumptions_readiness(
							sema.assumption_envs.written(frame)
						),
						Readiness::Ready
					);
				},
			);
		}

		#[test]
		fn declaration_reading_preserves_pending_without_forcing_queries() {
			with_pending_core_signatures(
				"trait Inner {} trait Outer { type Item: Inner; } func f<T: Outer>() {} pub trait Call { type Args; type Result; } pub trait Function: Call {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
				|sema, builder| {
					let query = SignatureQuery::Function(FunctionIdx::new(0));
					let _ = builder.ensure_signature(
						sema,
						QueryInfo {
							query,
							requested_at: None,
						},
					);
					let frame = sema.functions[0].generic_params;
					let base = sema.generic_frames.param_types(frame)[0];
					let declaration = match sema.decls.traits[1].members[0].kind
					{
						MemberKind::AssociatedType(index) => index,
						_ => unreachable!(),
					};
					let item = sema.types.intern_projection(declaration, base);
					assert!(sema.aliases[usize::from(declaration)].is_none());
					{
						let mut traits = sema.clause_tables().declared_traits(
							&sema.types,
							sema.assumption_envs.written(frame),
							item,
							128,
						);
						assert_eq!(traits.readiness, Readiness::Pending);
						assert!(traits.next().is_none());
					}
					assert!(sema.aliases[usize::from(declaration)].is_none());
					let reference = SourceSpan::new(
						sema.decls.file_id(sema.decls.traits[1].loc),
						TextSpan::from(0..1),
					);
					builder
						.ensure_assoc_type_bounds(sema, declaration, reference)
						.unwrap();
					assert_eq!(
						sema.clause_tables()
							.declared_traits(
								&sema.types,
								sema.assumption_envs.written(frame),
								item,
								128
							)
							.readiness,
						Readiness::Ready
					);
					let declared = sema.aliases[usize::from(declaration)]
						.as_mut()
						.expect("published");
					declared.clauses = declared.clauses.provisional();
					let tables = sema.clause_tables();
					let traits = tables.declared_traits(
						&sema.types,
						sema.assumption_envs.written(frame),
						item,
						128,
					);
					assert_eq!(traits.readiness, Readiness::Pending);
					assert_eq!(
						traits.map(|t| t.trait_index).collect::<Vec<_>>(),
						[TraitIdx::new(0)]
					);
					assert_eq!(
						tables
							.declared_traits(
								&sema.types,
								sema.assumption_envs.written(frame),
								item,
								0
							)
							.readiness,
						Readiness::Overflowed
					);
				},
			);
		}

		#[test]
		fn recursive_declarations_are_read_along_finite_subject_paths() {
			let mut case = TestCase::core(
				"trait Node { type Next: Node; } func f<T: Node>() {} pub trait Call { type Args; type Result; } pub trait Function: Call {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
			);
			assert!(case.sema.diagnostics.is_empty());
			let frame = case.function_signature("f").generic_params;
			let base = case.sema.generic_frames.param_types(frame)[0];
			let next = projection(&mut case, base, "Node", "Next");
			let next_next = projection(&mut case, next, "Node", "Next");
			let (readiness, facts) = memberships(&case.sema, frame);
			assert_eq!(readiness, Readiness::Ready);
			assert_eq!(facts.len(), 1);
			let tables = case.sema.clause_tables();
			for subject in [next, next_next] {
				let traits = tables.declared_traits(
					&case.sema.types,
					case.sema.assumption_envs.normalized(frame),
					subject,
					128,
				);
				assert_eq!(traits.readiness, Readiness::Ready);
				assert_eq!(
					traits.map(|t| t.trait_index).collect::<Vec<_>>(),
					[TraitIdx::new(0)]
				);
			}
			assert_eq!(
				tables
					.declared_traits(
						&case.sema.types,
						case.sema.assumption_envs.normalized(frame),
						next_next,
						1
					)
					.readiness,
				Readiness::Overflowed
			);
		}
	}

	/// Stops before the signature sweep so tests can exercise demand order.
	pub(in crate::tir) fn with_pending_signatures(
		source: &str,
		check: impl FnOnce(&mut Semantics, &mut SemanticsBuilder<'_>),
	) {
		let mut strings = Keyword::create_interner();
		let graph = tests::source_graph(source, &mut strings);
		pending_signatures(graph, &mut strings, check);
	}

	/// `with_pending_signatures`, playing the core itself.
	pub(in crate::tir) fn with_pending_core_signatures(
		source: &str,
		check: impl FnOnce(&mut Semantics, &mut SemanticsBuilder<'_>),
	) {
		let mut strings = Keyword::create_interner();
		let graph = tests::core_source_graph(source, &mut strings);
		pending_signatures(graph, &mut strings, check);
	}

	fn pending_signatures(
		graph: vfs::CompilationUnit,
		strings: &mut StringInterner,
		check: impl FnOnce(&mut Semantics, &mut SemanticsBuilder<'_>),
	) {
		DiagnosticView::new(
			"parse",
			&graph.collect_parser_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		DiagnosticView::new(
			"link",
			&graph.collect_linker_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		let mut diagnostics = Vec::new();
		let mut resolutions = NameResolutions::default();
		let (decls, ast_nodes) = Declarations::build(
			&graph.packages,
			&graph.asts,
			&graph.files,
			strings,
			&mut diagnostics,
			&mut resolutions,
			graph.core_package,
			graph.root_package,
		);
		let dispatch = ImplDispatch::build(
			&mut diagnostics,
			&mut resolutions,
			strings,
			&decls,
			&ast_nodes,
			&graph.asts,
		);
		DiagnosticView::new("prescan/dispatch", &diagnostics, &graph.files)
			.assert_none();
		let mut sema =
			Semantics::new(decls, dispatch, diagnostics, resolutions, strings);
		check(
			&mut sema,
			&mut SemanticsBuilder::new(
				&graph.files,
				&graph.asts,
				strings,
				&ast_nodes,
			),
		);
	}

	/// Builds every signature, then selects the impl that supplies `name` for
	/// `receiver`: the trait's declaration, the impl's provider and a span.
	fn selected_provider(
		sema: &mut Semantics,
		builder: &mut SemanticsBuilder<'_>,
		receiver: TypeIndex,
		name: &str,
	) -> (AliasIdx, AliasIdx, SourceSpan) {
		use crate::tir::members::{
			MemberLookup, TraitImplLookup, TraitMemberSelection,
		};
		builder.build(sema);
		let file_id = sema.decls.namespaces.file_id(
			sema.decls
				.namespaces
				.package_scope(sema.decls.root_package)
				.into(),
		);
		let reference = SourceSpan::new(file_id, TextSpan::from(0..1));
		let name = builder.strings.get(name).unwrap();
		let MemberLookup::Found(member) = sema.resolve_applicable_member(
			builder.strings,
			AssumptionEnvIdx::ROOT,
			sema.decls.namespaces.package_scope(sema.decls.root_package),
			receiver,
			name,
		) else {
			panic!("expected one associated type");
		};
		let member = member.type_declaration().unwrap();
		let declaration = member.assoc_type_index;
		let trait_index = member.trait_index;
		let Some(TraitImplLookup::Concrete { impl_index, .. }) = sema
			.find_trait_impl_query(
				builder.strings,
				AssumptionEnvIdx::ROOT,
				receiver,
				trait_index,
			)
			.unwrap()
		else {
			panic!("expected an impl override")
		};
		let projection = sema.project_assoc_type(receiver, member);
		assert!(
			sema.types.projection(projection).is_some_and(|projection| projection.declaration == declaration)
		);
		let selection = sema.decls.select_trait_member(
			impl_index,
			MemberKind::AssociatedType(declaration),
		);
		let TraitMemberSelection::Impl(MemberKind::AssociatedType(provider)) =
			selection
		else {
			panic!("expected an impl associated-type value")
		};
		assert_ne!(declaration, provider);
		assert!(matches!(
			builder.ast_entry(SignatureQuery::Alias(declaration)).node,
			AstNodeRef::TraitAssocType { .. }
		));
		(declaration, provider, reference)
	}

	/// The bounds written on `subject` among `frame`'s clauses, in written
	/// order: the bounds the clauses about it, or a path over it, came from.
	pub(in crate::tir) fn written_bounds(
		types: &TypeInterner,
		assumption_envs: &AssumptionEnvArena,
		clauses: &ClauseArena,
		frame: GenericFrameIdx,
		subject: TypeIndex,
	) -> Vec<SourceClauseId> {
		let over_subject = |mut ty: TypeIndex| loop {
			if ty == subject {
				return true;
			}
			match types.projection(ty) {
				Some(Projection { base, .. }) => ty = base,
				None => return false,
			}
		};
		let requirements = assumption_envs.requirements(frame);
		let traits = clauses
			.traits(requirements.range())
			.filter(|clause| over_subject(clause.subject))
			.map(|clause| clause.origin);
		let equalities = clauses
			.equalities(requirements.resolved())
			.filter(|clause| over_subject(clause.projection))
			.map(|clause| clause.origin);
		let mut origins: Vec<SourceClauseId> =
			traits.chain(equalities).collect();
		origins.sort_by_key(|&id| u32::from(id));
		origins.dedup();
		origins
	}

	/// Parses `source` as a single-file binary over the embedded core.
	pub(in crate::tir) fn source_graph(
		source: &str,
		strings: &mut StringInterner,
	) -> vfs::CompilationUnit {
		let graph = recovered_source_graph(source, strings);
		// Lowering and signature checks only see their own diagnostics;
		// parser and linker errors stay on the graph for the caller. A test
		// source must never hide one behind recovery, so check here.
		DiagnosticView::new(
			"parse",
			&graph.collect_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		graph
	}

	/// [`source_graph`], keeping whatever the parser reported and recovered
	/// from, for a test about how checking treats what recovery kept.
	pub(in crate::tir) fn recovered_source_graph(
		source: &str,
		strings: &mut StringInterner,
	) -> vfs::CompilationUnit {
		let mut builder = vfs::CompilationUnitBuilder::new(strings);
		builder.load_core();
		let root_id = builder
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
		builder.build(root_id)
	}

	/// Parses `source` as a single-file binary playing the core's own role
	/// (`set_core`, as a `"type": "core"` package does), for a test about
	/// what only the core declares: it declares its own primitives
	/// (`type u8;`), lang items (`Bool`, `Char`) and traits.
	pub(in crate::tir) fn core_source_graph(
		source: &str,
		strings: &mut StringInterner,
	) -> vfs::CompilationUnit {
		let mut builder = vfs::CompilationUnitBuilder::new(strings);
		let root_id = builder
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
		builder.set_core(root_id);
		let graph = builder.build(root_id);
		// Same parser/linker guard as `source_graph`.
		DiagnosticView::new(
			"parse",
			&graph.collect_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		graph
	}

	/// A live, fully swept `Semantics`, with the files and the interner it
	/// was checked from. `TestCase::core` plays the core itself, and the
	/// `checked` constructors first assert the source parses and links
	/// cleanly.
	struct TestCase {
		files: Files,
		strings: StringInterner,
		sema: Semantics,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			Self::from_graph(graph, strings)
		}

		fn core(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = core_source_graph(source, &mut strings);
			Self::from_graph(graph, strings)
		}

		/// The shipped core, every file of it, as the compilation's root.
		fn embedded_core() -> Self {
			let mut strings = Keyword::create_interner();
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			let core = builder.load_core();
			let graph = builder.build(core);
			Self::from_graph(graph, strings)
		}

		fn checked(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			assert_graph_clean(&graph);
			Self::from_graph(graph, strings)
		}

		fn checked_core(source: &str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = core_source_graph(source, &mut strings);
			assert_graph_clean(&graph);
			Self::from_graph(graph, strings)
		}

		fn from_graph(
			graph: vfs::CompilationUnit,
			mut strings: StringInterner,
		) -> Self {
			let mut sema = crate::tir::check(&graph, &mut strings);
			// The body checker does not cover every form the core's
			// function bodies use yet; what it does not cover is reported as
			// unsupported, which these tests do not concern.
			sema.diagnostics.retain(|diagnostic| {
				diagnostic.code.as_deref()
					!= Some(DiagnosticCode::Unsupported.code())
			});
			Self {
				files: graph.files,
				strings,
				sema,
			}
		}

		/// Resolves `name` as a type-position path from the root namespace —
		/// the same mechanism a written bound or type actually uses to mean
		/// "this name" — `path` is `::`-separated, so a nested item (`mod
		/// inner; ... inner::Foo`) can be named too, not just a root-level
		/// one. A linear scan over `decls.traits`/`.aliases` would find
		/// *an* item with that spelling anywhere in the whole compilation,
		/// not necessarily the one this namespace's rules would actually
		/// pick, so path resolution is what decides the `DeclKind` here, same
		/// as production code. Diagnostics from the lookup itself are
		/// discarded — a path a test asks for is always expected to resolve
		/// cleanly, so any diagnostic here would only ever be a bug in the
		/// test, not something worth asserting on.
		fn resolve(&self, path: &str) -> DeclKind {
			self.resolve_loc(path).symbol_kind(&self.sema.decls)
		}

		/// The paths of every row named `name`, any package's, as the
		/// formatter prints them, sorted.
		fn item_paths(&self, name: &str) -> Vec<String> {
			let symbol = self.strings.get(name).expect("a fixture name");
			let decls = &self.sema.decls;
			let formatter = self.sema.definition_formatter(&self.strings);
			let mut paths: Vec<_> = (decls.namespaces.keys())
				.filter(|&loc| decls.item(loc).name.inner == symbol)
				.filter_map(|loc| self.sema.item_path(loc))
				.map(|path| formatter.path(&path))
				.collect();
			paths.sort();
			paths
		}

		/// The inherent impls written at the root of the tested package, in
		/// source order; core's come before them.
		fn root_inherent_impls(
			&self,
		) -> impl Iterator<Item = InherentImplIdx> + '_ {
			let root = self
				.sema
				.decls
				.namespaces
				.package_scope(self.sema.decls.root_package);
			(self.sema.decls.inherent_impls.iter().enumerate())
				.filter(move |(_, decl)| decl.namespace == root)
				.map(|(index, _)| InherentImplIdx::new(index as u32))
		}

		/// The declaration [`Self::resolve`] finds, as its row.
		fn resolve_loc(&self, path: &str) -> ItemLoc {
			let root = self
				.sema
				.decls
				.namespaces
				.package_scope(self.sema.decls.root_package);
			let file_id = self.sema.decls.namespaces.file_id(root.into());

			let segments: Box<[ast::PathSegment]> = path
				.split("::")
				.map(|segment| {
					ast::PathSegment::new(Spanned {
						inner: self
							.strings
							.get(segment)
							.expect("already interned from source"),
						span: TextSpan::empty_at(TextOffset::ZERO),
					})
				})
				.collect();
			let mut scratch = Vec::new();
			let mut resolutions = NameResolutions::default();
			let target = PathResolver::new(
				&mut scratch,
				&mut resolutions,
				&self.strings,
				&self.sema.decls,
				&[],
			)
			.resolve_path(file_id, root, &segments);
			target.loc().unwrap_or_else(|| {
				panic!("expected `{path}` to resolve: {scratch:?}")
			})
		}

		fn trait_index(&self, path: &str) -> TraitIdx {
			let DeclKind::Trait(trait_index) = self.resolve(path) else {
				panic!("expected `{path}` to be a trait");
			};
			trait_index
		}

		/// The written clause excludes the implicit `Self: ThisTrait` bound.
		fn trait_supertraits(&self, path: &str) -> Vec<&SourceClause> {
			let frame = self.sema.traits[usize::from(self.trait_index(path))]
				.generic_params;
			let subject = self.sema.generic_frames.param_types(frame)[0];
			written_bounds(
				&self.sema.types,
				&self.sema.assumption_envs,
				&self.sema.clauses,
				frame,
				subject,
			)
			.into_iter()
			.map(|id| self.sema.source_clauses.get(id))
			.collect()
		}

		fn typeset_index(&self, path: &str) -> TypesetIdx {
			let DeclKind::TypeSet(typeset_index) = self.resolve(path) else {
				panic!("expected `{path}` to be a typeset");
			};
			typeset_index
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new(
				"signature",
				&self.sema.diagnostics,
				&self.files,
			)
		}

		fn typeset_signature(&self, path: &str) -> &TypeSetSignature {
			&self.sema.typesets[usize::from(self.typeset_index(path))]
		}

		/// The `TraitIndex` of `path`'s compiler-generated backing trait —
		/// what a `T: <path>` bound actually resolves to.
		fn typeset_trait_index(&self, path: &str) -> TraitIdx {
			self.sema.decls.typesets[usize::from(self.typeset_index(path))]
				.trait_index
		}

		/// See `trait_supertraits` — only the written clause.
		fn typeset_supertraits(&self, path: &str) -> Vec<&SourceClause> {
			let frame = self.sema.traits
				[usize::from(self.typeset_trait_index(path))]
			.generic_params;
			let subject = self.sema.generic_frames.param_types(frame)[0];
			written_bounds(
				&self.sema.types,
				&self.sema.assumption_envs,
				&self.sema.clauses,
				frame,
				subject,
			)
			.into_iter()
			.map(|id| self.sema.source_clauses.get(id))
			.collect()
		}

		/// `name` is looked up directly against the trait's own member
		/// bindings rather than through `resolve` — `Trait::Assoc` isn't a
		/// resolvable path yet.
		fn assoc_type_signature(
			&self,
			trait_path: &str,
			name: &str,
		) -> &AliasSignature {
			let trait_index = self.trait_index(trait_path);
			let symbol = self
				.strings
				.get(name)
				.expect("already interned from source");
			let trait_decl = &self.sema.decls.traits[usize::from(trait_index)];
			let &member_index =
				trait_decl.bindings.get(&symbol).unwrap_or_else(|| {
					panic!(
						"expected `{trait_path}` to have an associated type `{name}`"
					)
				});
			let member = &trait_decl.members[usize::from(member_index)];
			let MemberKind::AssociatedType(index) = member.kind else {
				panic!("expected `{name}` to be an associated type");
			};
			self.sema
				.alias(index)
				.expect("trait associated type signature is resolved")
		}

		/// Same reasoning as `assoc_type_signature` — trait members aren't
		/// path-resolvable yet, so this looks the member up directly
		/// against the trait's own bindings.
		fn trait_function_signature(
			&self,
			trait_path: &str,
			name: &str,
		) -> &FunctionSignature {
			let trait_index = self.trait_index(trait_path);
			let symbol = self
				.strings
				.get(name)
				.expect("already interned from source");
			let trait_decl = &self.sema.decls.traits[usize::from(trait_index)];
			let &member_index =
				trait_decl.bindings.get(&symbol).unwrap_or_else(|| {
					panic!(
						"expected `{trait_path}` to have a function `{name}`"
					)
				});
			let member = &trait_decl.members[usize::from(member_index)];
			let (MemberKind::Function(index) | MemberKind::Method(index)) =
				member.kind
			else {
				panic!("expected `{name}` to be a function");
			};
			&self.sema.functions[usize::from(index)]
		}

		fn trait_const_signature(
			&self,
			trait_path: &str,
			name: &str,
		) -> &ConstantSignature {
			let trait_index = self.trait_index(trait_path);
			let symbol = self
				.strings
				.get(name)
				.expect("already interned from source");
			let trait_decl = &self.sema.decls.traits[usize::from(trait_index)];
			let &member_index =
				trait_decl.bindings.get(&symbol).unwrap_or_else(|| {
					panic!("expected `{trait_path}` to have a const `{name}`")
				});
			let member = &trait_decl.members[usize::from(member_index)];
			let MemberKind::Constant(index) = member.kind else {
				panic!("expected `{name}` to be a const");
			};
			&self.sema.constants[usize::from(index)]
		}

		fn trait_impl_index(
			&self,
			struct_path: &str,
			trait_path: &str,
		) -> TraitImplIdx {
			let trait_index = self.trait_index(trait_path);
			let target = ImplTarget::Struct(self.struct_index(struct_path));
			self.sema
				.impl_dispatch
				.trait_candidates(target)
				.iter()
				.find(|&&(index, _)| index == trait_index)
				.expect("trait is implemented for the struct")
				.1
		}

		fn trait_impl_member(
			&self,
			struct_path: &str,
			trait_path: &str,
			name: &str,
		) -> MemberKind {
			let impl_index = self.trait_impl_index(struct_path, trait_path);
			let symbol = self.strings.get(name).unwrap();
			let definition =
				&self.sema.decls.trait_impls[usize::from(impl_index)];
			let &index = definition.bindings.get(&symbol).unwrap();
			definition.members[usize::from(index)].kind
		}

		fn trait_impl_function_signature(
			&self,
			struct_path: &str,
			trait_path: &str,
			name: &str,
		) -> &FunctionSignature {
			let (MemberKind::Function(index) | MemberKind::Method(index)) =
				self.trait_impl_member(struct_path, trait_path, name)
			else {
				panic!("expected a function");
			};
			&self.sema.functions[usize::from(index)]
		}

		fn trait_impl_const_signature(
			&self,
			struct_path: &str,
			trait_path: &str,
			name: &str,
		) -> &ConstantSignature {
			let MemberKind::Constant(index) =
				self.trait_impl_member(struct_path, trait_path, name)
			else {
				panic!("expected a constant");
			};
			&self.sema.constants[usize::from(index)]
		}

		/// The `InherentImplIdx` of `struct_path`'s own (single, in these
		/// tests) inherent `impl` block, found the same way dispatch itself
		/// would at a method call site.
		fn inherent_impl_index(&self, struct_path: &str) -> InherentImplIdx {
			let target = ImplTarget::Struct(self.struct_index(struct_path));
			self.sema.impl_dispatch.inherent_candidates(target)[0]
		}

		fn inherent_function_signature(
			&self,
			struct_path: &str,
			name: &str,
		) -> &FunctionSignature {
			let impl_index = self.inherent_impl_index(struct_path);
			let symbol = self
				.strings
				.get(name)
				.expect("already interned from source");
			let impl_decl =
				&self.sema.decls.inherent_impls[usize::from(impl_index)];
			let &member_index =
				impl_decl.bindings.get(&symbol).unwrap_or_else(|| {
					panic!(
						"expected `{struct_path}` to have a function `{name}`"
					)
				});
			let member = &impl_decl.members[usize::from(member_index)];
			let (MemberKind::Function(index) | MemberKind::Method(index)) =
				member.kind
			else {
				panic!("expected `{name}` to be a function");
			};
			&self.sema.functions[usize::from(index)]
		}

		fn inherent_const_signature(
			&self,
			struct_path: &str,
			name: &str,
		) -> &ConstantSignature {
			let impl_index = self.inherent_impl_index(struct_path);
			let symbol = self
				.strings
				.get(name)
				.expect("already interned from source");
			let impl_decl =
				&self.sema.decls.inherent_impls[usize::from(impl_index)];
			let &member_index =
				impl_decl.bindings.get(&symbol).unwrap_or_else(|| {
					panic!("expected `{struct_path}` to have a const `{name}`")
				});
			let member = &impl_decl.members[usize::from(member_index)];
			let MemberKind::Constant(index) = member.kind else {
				panic!("expected `{name}` to be a const");
			};
			&self.sema.constants[usize::from(index)]
		}

		/// The trait and the projection `ty` is, if it is one.
		fn projection(&self, ty: TypeIndex) -> Option<(TraitIdx, Projection)> {
			let projection = self.sema.types.projection(ty)?;
			Some((
				self.sema.decls.alias_trait(projection.declaration),
				projection,
			))
		}

		fn type_alias(&self, path: &str) -> &AliasSignature {
			let DeclKind::TypeAlias(index) = self.resolve(path) else {
				panic!("expected `{path}` to be a type alias");
			};
			self.sema.alias(index).expect("every alias is resolved")
		}

		fn alias_target(&self, path: &str) -> TypeIndex {
			self.type_alias(path)
				.value
				.expect("a free alias has a value")
		}

		/// The field types of the struct at `path`, as written.
		fn field_types(&self, path: &str) -> &[TypeIndex] {
			self.sema
				.types
				.list(self.struct_signature(path).field_types)
		}

		fn struct_signature(&self, path: &str) -> &StructSignature {
			&self.sema.structs[usize::from(self.struct_index(path))]
		}

		fn struct_index(&self, path: &str) -> StructIdx {
			let DeclKind::Struct(struct_index) = self.resolve(path) else {
				panic!("expected `{path}` to be a struct");
			};
			struct_index
		}

		fn enum_signature(&self, path: &str) -> &EnumSignature {
			let DeclKind::Enum(enum_index) = self.resolve(path) else {
				panic!("expected `{path}` to be an enum");
			};
			&self.sema.enums[usize::from(enum_index)]
		}

		fn constant_signature(&self, path: &str) -> &ConstantSignature {
			let DeclKind::Const(index) = self.resolve(path) else {
				panic!("expected `{path}` to be a constant");
			};
			&self.sema.constants[usize::from(index)]
		}

		/// What `ty` means once normalized under `frame`'s assumptions.
		/// Signatures store types as written, so a test that asserts on the
		/// meaning of a projection normalizes it here instead of reading the
		/// stored index.
		fn normalized(
			&mut self,
			frame: GenericFrameIdx,
			ty: TypeIndex,
		) -> TypeIndex {
			self.sema
				.normalize(
					&self.strings,
					self.sema.assumption_envs.normalized(frame),
					ty,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				)
				.unwrap_or_else(|error| {
					panic!("expected {ty:?} to normalize, got {error:?}")
				})
		}

		/// Parameter `index` of the function at `path`, normalized in that
		/// function's own scope.
		fn normalized_param(&mut self, path: &str, index: usize) -> TypeIndex {
			let frame = self.function_signature(path).generic_params;
			let ty = self.param_types(path)[index];
			self.normalized(frame, ty)
		}

		/// Like `normalized_param`, but the answer itself: a parameter whose
		/// projection has no value is `Err(SolverError::Poisoned)`.
		fn try_normalized_param(
			&mut self,
			path: &str,
			index: usize,
		) -> Result<TypeIndex, SolverError> {
			let frame = self.function_signature(path).generic_params;
			let ty = self.param_types(path)[index];
			self.sema.normalize(
				&self.strings,
				self.sema.assumption_envs.normalized(frame),
				ty,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			)
		}

		/// The parameter exactly as written, with its projections unreduced.
		fn is_projection_param(&self, path: &str, index: usize) -> bool {
			matches!(
				self.sema.types.resolve(self.param_types(path)[index]),
				Type::Alias { .. }
			)
		}

		/// The return type of the function at `path`, normalized in its scope.
		fn normalized_return(&mut self, path: &str) -> TypeIndex {
			let signature = self.function_signature(path);
			let (frame, ty) = (signature.generic_params, signature.return_type);
			self.normalized(frame, ty)
		}

		/// The parameter types of the function at `path`, as written.
		fn param_types(&self, path: &str) -> &[TypeIndex] {
			self.sema
				.types
				.list(self.function_signature(path).param_types)
		}

		fn function_signature(&self, path: &str) -> &FunctionSignature {
			let DeclKind::Function(index) = self.resolve(path) else {
				panic!("expected `{path}` to be a function");
			};
			&self.sema.functions[usize::from(index)]
		}

		/// The one-hop declared bounds on generic parameter `param_index` of
		/// whichever item owns `frame` — bounds no longer live on the
		/// signature struct itself, see `Semantics::assumption_envs`.
		fn declared_clauses(
			&self,
			frame: GenericFrameIdx,
			param_index: u32,
		) -> Vec<&SourceClause> {
			let subject = self.sema.generic_frames.param_types(frame)
				[param_index as usize];
			written_bounds(
				&self.sema.types,
				&self.sema.assumption_envs,
				&self.sema.clauses,
				frame,
				subject,
			)
			.into_iter()
			.map(|id| self.sema.source_clauses.get(id))
			.collect()
		}

		fn param_count(&self, frame: GenericFrameIdx) -> usize {
			self.sema.generic_frames.params(frame).len()
		}
	}

	#[test]
	fn unbounded_params_resolve_with_no_diagnostics() {
		let case = TestCase::new("type A<T, U> = T;");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.type_alias("A").generic_params;
		assert_eq!(case.param_count(frame), 2);
		assert!((0..2).all(|i| case.declared_clauses(frame, i).is_empty()));
	}

	/// A slot's type left out is `_`: nothing infers it in a signature, so
	/// it is reported at the name, once, and the slot has the error type.
	#[test]
	fn a_signature_slot_without_a_type_is_reported_at_its_name() {
		for (source, name) in [
			("func f(i32) {}", "i32"),
			("func f(a: u32, mut b) {}", "b"),
			("struct S(); impl S { func m(self) {} }", "self"),
			("struct P(x: u32, y);", "y"),
			("enum E(value) { A = 0 }", "value"),
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::InferOutsideBody]);
			let label = &case.sema.diagnostics[0].labels[0];
			assert_eq!(&source[label.range.clone()], name, "{source}");
		}
		let case = TestCase::new("func f(a: u32, b) -> u32 { a }");
		assert_eq!(
			case.sema
				.types
				.list(case.function_signature("f").param_types),
			[TypeIndex::U32, TypeIndex::ERROR]
		);
	}

	/// A slot whose name the parser reported missing is not reported again
	/// for its type.
	#[test]
	fn a_slot_missing_its_name_and_its_type_is_reported_once() {
		let mut strings = Keyword::create_interner();
		let graph = recovered_source_graph("func f(_) {}", &mut strings);
		let case = TestCase::from_graph(graph, strings);
		case.diagnostics().assert_none();
	}

	#[test]
	fn written_infer_in_an_alias_is_reported_at_its_own_span_once() {
		let source = "type B = A; type A = _;";
		let case = TestCase::new(source);

		assert_eq!(case.alias_target("A"), TypeIndex::ERROR);
		assert_eq!(case.alias_target("B"), TypeIndex::ERROR);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(
			diagnostic.code.as_deref(),
			Some(DiagnosticCode::InferOutsideBody.code())
		);
		assert_eq!(
			diagnostic.message,
			"type inference is only available inside a body"
		);
		assert_eq!(diagnostic.labels.len(), 1);
		assert_eq!(&source[diagnostic.labels[0].range.clone()], "_");
		assert_eq!(diagnostic.labels[0].message, "the type must be written");
	}

	#[test]
	fn function_type_ignores_parameter_names_for_identity() {
		let case = TestCase::new(indoc! {"
			type Named = func(x: i32, y: Bool) -> i32;
			type Unnamed = func(i32, Bool) -> i32;
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let named = case.alias_target("Named");
		assert_eq!(named, case.alias_target("Unnamed"));
		assert!(matches!(
			case.sema.types.resolve(named),
			Type::TypedFuncref { param, result }
				if *result == TypeIndex::I32
					&& matches!(
						case.sema.types.resolve(*param),
						Type::Tuple { elements }
							if case.sema.types.list(*elements) == [TypeIndex::I32, TypeIndex::BOOL]
					)
		));
	}

	#[test]
	fn a_function_type_takes_one_parameter_type() {
		let case = TestCase::new(indoc! {"
			type List = func(i32, Bool) -> i32;
			type Tupled = func((i32, Bool)) -> i32;
			type Single = func(i32);
			type Grouped = func((i32));
			type OneTuple = func((i32,));
			type TrailingComma = func(i32,);
			type Empty = func();
		"});
		case.diagnostics().assert_none();
		let target = |name| case.alias_target(name);
		assert_eq!(target("List"), target("Tupled"));
		assert_eq!(target("Single"), target("Grouped"));
		assert_eq!(target("Single"), target("TrailingComma"));
		// There is no tuple of one.
		assert_eq!(target("Single"), target("OneTuple"));

		let formatter = case.sema.type_formatter(&case.strings);
		for (name, written) in [
			("List", "func(i32, Bool) -> i32"),
			("Single", "func(i32) -> ()"),
			("Empty", "func() -> ()"),
		] {
			assert_eq!(formatter.display_type(target(name)), written);
		}
	}

	#[test]
	fn nested_function_type_uses_generic_scope_and_defaults_to_unit() {
		let case =
			TestCase::new("type Callback<T: StackValue> = func(T) -> func();");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let alias = case.type_alias("Callback");
		let Type::TypedFuncref { param, result } =
			case.sema.types.resolve(alias.value.unwrap())
		else {
			panic!("expected outer function type");
		};
		assert_eq!(
			*param,
			case.sema.generic_frames.param_types(alias.generic_params)[0]
		);
		assert!(matches!(
			case.sema.types.resolve(*result),
			Type::TypedFuncref { param, result }
				if *param == TypeIndex::UNIT && *result == TypeIndex::UNIT
		));
	}

	#[test]
	fn function_type_placeholders_are_reported_in_source_order() {
		let source = "type Callback = func((_, _)) -> _;";
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			3,
			"{:?}",
			case.sema.diagnostics
		);
		let mut last_start = 0;
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(
				diagnostic.code.as_deref(),
				Some(DiagnosticCode::InferOutsideBody.code())
			);
			assert_eq!(diagnostic.labels.len(), 1);
			let range = &diagnostic.labels[0].range;
			assert_eq!(&source[range.clone()], "_");
			assert!(range.start >= last_start);
			last_start = range.end;
		}
		let Type::TypedFuncref { param, result } =
			case.sema.types.resolve(case.alias_target("Callback"))
		else {
			panic!("expected function type");
		};
		assert_eq!(*result, TypeIndex::ERROR);
		assert!(matches!(
			case.sema.types.resolve(*param),
			Type::Tuple { elements }
				if case.sema.types.list(*elements) == [TypeIndex::ERROR, TypeIndex::ERROR]
		));
	}

	#[test]
	fn user_aliases_are_rejected_as_impl_targets_without_dispatch() {
		let case = TestCase::core(indoc! {"
			trait Tr {}
			impl Alias: Tr {}
			impl Alias {}
			type Alias = S;
			struct S();
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		assert!(
			case.sema
				.diagnostics
				.iter()
				.all(|diagnostic| diagnostic.code.as_deref()
					== Some(DiagnosticCode::InvalidImplTarget.code()))
		);
		assert_eq!(
			case.sema.trait_impls.len(),
			case.sema.decls.trait_impls.len()
		);
		assert_eq!(
			case.sema.inherent_impls.len(),
			case.sema.decls.inherent_impls.len()
		);
		let trait_header = case.sema.trait_impls[0].as_ref().unwrap();
		let inherent_header = case.sema.inherent_impls[0].as_ref().unwrap();
		assert_eq!(
			case.sema
				.impl_dispatch
				.trait_header(TraitImplIdx::new(0))
				.trait_decl
				.unwrap()
				.inner,
			case.trait_index("Tr"),
		);
		assert_eq!(trait_header.target, TypeIndex::ERROR);
		assert_eq!(inherent_header.target, trait_header.target);
		assert!(case.sema.impl_dispatch.is_empty());
	}

	/// A package's root is a namespace, not a type or a trait: naming it
	/// where one is expected says what it is, by every name it has (`core`,
	/// `package`, `super` at the root, a `use` alias).
	#[test]
	fn a_package_root_where_a_type_or_trait_is_expected_says_it_is_a_package() {
		let case = TestCase::new(indoc! {"
			use core as s;
			mod m {
			    pub type Up = super;
			}
			func g<T: core + StackValue>(x: T) {}
			impl package {}
			impl u32: core {}
			type A = s;
			func f() -> u32 { package::<T = u8>::f() }
			func k() -> s::u32 { 0 }
		"});
		let diagnostics = case.diagnostics();
		for message in [
			"expected type, found package `super`",
			"expected type, found package `s`",
			"expected trait, found package `core`",
			"cannot use package as an impl target",
			"type arguments are not allowed on package `package`",
		] {
			diagnostics.assert_error_saying(message);
		}
		diagnostics.assert_codes(&[
			DiagnosticCode::InvalidImplTarget,
			DiagnosticCode::NotATraitBound,
			DiagnosticCode::NotAType,
			DiagnosticCode::NotATraitBound,
			DiagnosticCode::NotAType,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
	}

	#[test]
	fn intrinsic_primitive_can_be_an_impl_target() {
		let case = TestCase::core(indoc! {"
			type u32;
			trait Tr {}
			impl u32: Tr {}
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.impl_dispatch.trait_candidates(ImplTarget::U32),
			&[(case.trait_index("Tr"), TraitImplIdx::new(0))],
		);
	}

	#[test]
	fn never_and_unit_are_written_types() {
		let case = TestCase::new("func f(a: !, b: ()) -> ! { loop {} }");
		case.diagnostics().assert_none();
		let signature = case.function_signature("f");
		assert_eq!(
			case.sema.types.list(signature.param_types),
			[TypeIndex::NEVER, TypeIndex::UNIT]
		);
		assert_eq!(signature.return_type, TypeIndex::NEVER);
	}

	#[test]
	fn impl_type_parameter_does_not_resolve_to_a_same_named_struct() {
		let case = TestCase::core(indoc! {"
			struct T();
			trait Tr {}
			impl<T> T: Tr {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});
		assert!(case.sema.impl_dispatch.is_empty());
		assert_eq!(
			case.sema
				.diagnostics
				.iter()
				.filter(|diagnostic| diagnostic.code.as_deref()
					== Some(DiagnosticCode::InvalidImplTarget.code()))
				.count(),
			1,
			"{:?}",
			case.sema.diagnostics,
		);
	}

	#[test]
	fn typeset_member_alias_is_rejected_without_a_synthetic_impl() {
		let case = TestCase::core(indoc! {"
			type u32;
			type Alias = u32;
			typeset Int { Alias }
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::InvalidImplTarget.code()),
		);
		assert!(case.sema.impl_dispatch.is_empty());
	}

	#[test]
	fn impl_dispatch_rejects_duplicate_trait_for_same_constructor() {
		let case = TestCase::core(indoc! {"
			trait Tr {}
			struct S();
			impl S: Tr {}
			impl S: Tr {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});
		let target = ImplTarget::from_type(
			case.sema
				.types
				.resolve(case.sema.trait_impls[0].as_ref().unwrap().target),
		)
		.unwrap();
		assert_eq!(case.sema.impl_dispatch.trait_candidates(target).len(), 1);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateTraitImpl.code())
		);
	}

	#[test]
	fn impl_dispatch_does_not_index_invalid_targets() {
		let case = TestCase::core(indoc! {"
			impl<T> T {}
			impl Missing {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});
		assert!(case.sema.impl_dispatch.is_empty());
		assert_eq!(
			case.sema
				.diagnostics
				.iter()
				.filter(|d| d.code.as_deref()
					== Some(DiagnosticCode::InvalidImplTarget.code()))
				.count(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn impl_header_resolves_generic_bounds() {
		let case = TestCase::core(indoc! {"
			trait Bound {}
			struct S();
			impl<T: Bound> S {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let header = case.sema.inherent_impls[0].as_ref().unwrap();
		assert_eq!(case.param_count(header.generic_params), 1);
		let bounds = case.declared_clauses(header.generic_params, 0);
		assert_eq!(bounds.len(), 1);
		assert_eq!(bounds[0].trait_index, case.trait_index("Bound"));
	}

	#[test]
	fn trait_impl_header_keeps_target_when_trait_path_is_not_a_trait() {
		let case = TestCase::core(indoc! {"
			struct S();
			impl S: S {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotATraitBound.code())
		);
		let header = case.sema.trait_impls[0].as_ref().unwrap();
		assert!(
			case.sema
				.impl_dispatch
				.trait_header(TraitImplIdx::new(0))
				.trait_decl
				.is_none()
		);
		assert!(matches!(
			case.sema.types.resolve(header.target),
			Type::Struct { .. }
		));
	}

	#[test]
	fn function_parameter_placeholders_get_separate_diagnostics() {
		let source = "func f(x: (_, _)) { }";
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(
				diagnostic.code.as_deref(),
				Some(DiagnosticCode::InferOutsideBody.code())
			);
			assert_eq!(
				diagnostic.message,
				"type inference is only available inside a body"
			);
			assert_eq!(diagnostic.labels.len(), 1);
			assert_eq!(&source[diagnostic.labels[0].range.clone()], "_");
			assert_eq!(
				diagnostic.labels[0].message,
				"the type must be written"
			);
		}
		assert_ne!(
			case.sema.diagnostics[0].labels[0].range,
			case.sema.diagnostics[1].labels[0].range
		);
	}

	#[test]
	fn return_type_placeholders_get_separate_diagnostics() {
		let source = "func f() -> (_, _) { }";
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(
				diagnostic.message,
				"type inference is only available inside a body"
			);
			assert_eq!(diagnostic.labels.len(), 1);
			assert_eq!(&source[diagnostic.labels[0].range.clone()], "_");
			assert_eq!(
				diagnostic.labels[0].message,
				"the type must be written"
			);
		}
		assert_ne!(
			case.sema.diagnostics[0].labels[0].range,
			case.sema.diagnostics[1].labels[0].range
		);
		let return_type = case.function_signature("f").return_type;
		assert!(matches!(
			case.sema.types.resolve(return_type),
			Type::Tuple { elements }
				if case.sema.types.list(*elements) == [TypeIndex::ERROR, TypeIndex::ERROR]
		));
	}

	#[test]
	fn tuple_struct_placeholders_get_separate_diagnostics() {
		let case = TestCase::new("struct Pair(a: _, b: _);");

		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(
				diagnostic.message,
				"type inference is only available inside a body"
			);
		}
	}

	#[test]
	fn duplicate_param_name_is_reported_but_both_entries_survive() {
		let case = TestCase::new("type A<T, T> = T;");

		assert_eq!(
			case.param_count(case.type_alias("A").generic_params),
			2,
			"a duplicate name isn't dropped"
		);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateGenericParam.code())
		);
	}

	#[test]
	fn three_unique_params_report_nothing() {
		// Regression test for the exact bug this slice's `resolve_generic_params`
		// was written to avoid: checking the *post-push* vec for a match
		// always finds the entry just pushed, spuriously flagging every
		// single param as its own "duplicate".
		let case = TestCase::new("type A<X, Y, Z> = X;");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn a_bound_naming_a_real_trait_resolves() {
		let case = TestCase::new(indoc! {"
			trait Addable { }
			type A<T: Addable> = T;
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.type_alias("A").generic_params;
		assert_eq!(case.declared_clauses(frame, 0).len(), 1);
	}

	#[test]
	fn a_bound_naming_a_non_trait_is_rejected() {
		let case = TestCase::new(indoc! {"
			struct NotATrait( x: i32 );
			type A<T: NotATrait> = T;
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotATraitBound.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"expected trait, found struct `NotATrait`"
		);
	}

	#[test]
	fn a_bound_naming_nothing_is_reported_by_path_resolution_itself() {
		let case = TestCase::new("type A<T: DoesNotExist> = T;");

		let frame = case.type_alias("A").generic_params;
		assert_eq!(case.declared_clauses(frame, 0).len(), 0);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::UndeclaredIdentifier.code())
		);
	}

	#[test]
	fn type_aliases_to_primitives_resolve_to_the_primitive() {
		let case = TestCase::new(indoc! {"

			type A = i32;
			type B = Bool;
			type C = Char;
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.alias_target("A"), TypeIndex::I32);
		assert_eq!(case.alias_target("B"), TypeIndex::BOOL);
		assert_eq!(case.alias_target("C"), TypeIndex::CHAR);
	}

	#[test]
	fn a_type_alias_cycle_is_reported_once_and_both_sides_become_error() {
		let case = TestCase::new(indoc! {"
			type A = B;
			type B = A;
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::CyclicTypeAlias.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"cycle detected when expanding type alias `A`"
		);
		assert_eq!(
			case.alias_target("A"),
			TypeIndex::ERROR,
			"A's own target degrades to Error since it's reached through the cycle"
		);
		assert_eq!(
			case.alias_target("B"),
			TypeIndex::ERROR,
			"B must still finish, not get stuck, even though it's only reached transitively"
		);
	}

	#[test]
	fn each_cycle_label_names_the_item_its_reference_requires() {
		let source = "type A = C;\ntype B = A;\ntype C = B;\n";
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicTypeAlias]);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(
			diagnostic.message,
			"cycle detected when expanding type alias `A`"
		);
		let mut labels: Vec<_> = diagnostic
			.labels
			.iter()
			.map(|label| {
				(
					label.range.start,
					&source[label.range.clone()],
					label.message.as_str(),
					label.style
						== codespan_reporting::diagnostic::LabelStyle::Primary,
				)
			})
			.collect();
		labels.sort_by_key(|&(start, ..)| start);
		let labels: Vec<_> = labels
			.into_iter()
			.map(|(_, text, message, primary)| (text, message, primary))
			.collect();
		// The cycle runs A -> C -> B -> A, against source order.
		assert_eq!(
			labels,
			[
				("C", "...which requires expanding type alias `C`...", false),
				(
					"A",
					"...which again requires expanding type alias `A`, completing the cycle",
					true
				),
				("B", "...which requires expanding type alias `B`...", false),
			]
		);
	}

	#[test]
	fn a_real_supertrait_resolves() {
		let case = TestCase::new(indoc! {"
			trait Y { }
			trait X: Y { }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let bounds = case.trait_supertraits("X");
		assert_eq!(bounds.len(), 1);
		assert_eq!(bounds[0].trait_index, case.trait_index("Y"));
	}

	#[test]
	fn a_supertrait_cycle_is_reported_once_and_both_sides_still_finish() {
		let case = TestCase::new(indoc! {"
			trait A: B { }
			trait B: A { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::CyclicTraitBounds.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"cycle detected when computing the supertraits of `A`"
		);
		assert_eq!(
			case.trait_supertraits("A")[0].trait_index,
			case.trait_index("B"),
			"the direct bound is still recorded even though the deeper cycle was cut"
		);
		assert_eq!(
			case.trait_supertraits("B")[0].trait_index,
			case.trait_index("A"),
			"B must still finish, not get stuck, even though it's only reached transitively"
		);
	}

	#[test]
	fn a_supertrait_cycle_via_two_different_bounds_is_reported_once() {
		// Regression test for the double-report bug this session's
		// `ComputeState::CycleReported` fix closes: `A` stays `InProgress`
		// for its whole bound list, so both `B` and `C` independently
		// re-discover it — without the fix, each would report its own
		// cycle diagnostic for what's really one finding.
		let case = TestCase::new(indoc! {"
			trait A: B + C { }
			trait B: A { }
			trait C: A { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::CyclicTraitBounds.code())
		);
	}

	#[test]
	fn a_direct_self_supertrait_reports_a_supertrait_cycle() {
		let case = TestCase::new("trait D: D {}");

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::CyclicTraitBounds.code())
		);
	}

	#[test]
	fn a_nested_self_bound_reports_an_implied_bounds_cycle_once() {
		let source = indoc! {"
			trait Outer { type Item; }
			trait D: Outer::{ Item: D + D } {}
		"};
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::CyclicTraitBounds.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"cycle detected when computing the implied bounds of `D`"
		);
		assert_eq!(
			&source[case.sema.diagnostics[0].labels[0].range.clone()],
			"D"
		);
	}

	#[test]
	fn a_struct_with_primitive_fields_resolves() {
		let case = TestCase::new(indoc! {"
			struct Point( x: i32, y: i32 );
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let field_types = case.field_types("Point");
		assert_eq!(field_types.len(), 2);
		assert_eq!(field_types[0], TypeIndex::I32);
		assert_eq!(field_types[1], TypeIndex::I32);
	}

	#[test]
	fn a_tuple_struct_resolves() {
		let case = TestCase::new(indoc! {"
			struct Pair(a: i32, b: i32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.field_types("Pair").len(), 2);
	}

	#[test]
	fn a_struct_referencing_another_struct_resolves() {
		let case = TestCase::new(indoc! {"
			struct Inner( );
			struct Outer( inner: Inner );
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn a_struct_reference_with_a_satisfying_type_argument_resolves() {
		let case = TestCase::new(indoc! {"
			struct Wrapper<T>( value: T );
			struct S();
			struct Holder( w: Wrapper<S> );
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let field_ty = case.field_types("Holder")[0];
		let Type::Struct {
			struct_index,
			type_args: args,
		} = case.sema.types.resolve(field_ty)
		else {
			panic!("expected a Struct type");
		};
		assert_eq!(*struct_index, case.struct_index("Wrapper"));
		assert_eq!(args.len(), 1);
		let Type::Struct {
			struct_index: arg_struct_index,
			..
		} = case.sema.types.resolve(case.sema.types.list(*args)[0])
		else {
			panic!("expected the argument to resolve to `S`");
		};
		assert_eq!(*arg_struct_index, case.struct_index("S"));
	}

	#[test]
	fn a_forward_reference_to_a_generic_struct_resolves() {
		let case = TestCase::new(indoc! {"
			struct Holder( w: Wrapper<S> );
			struct Wrapper<T>( value: T );
			struct S();
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let field_ty = case.field_types("Holder")[0];
		let Type::Struct {
			struct_index,
			type_args: args,
		} = case.sema.types.resolve(field_ty)
		else {
			panic!("expected a Struct type");
		};
		assert_eq!(*struct_index, case.struct_index("Wrapper"));
		assert_eq!(args.len(), 1);
	}

	#[test]
	fn a_trait_used_as_a_type_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			trait Bound {}
			struct Holder( w: Bound );
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotAType.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"expected type, found trait `Bound`"
		);
	}

	#[test]
	fn a_struct_reference_with_too_few_type_arguments_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			struct Wrapper<A, B>( a: A, b: B );
			struct S();
			struct Holder( w: Wrapper<S> );
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TypeArgumentCountMismatch.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"struct `Wrapper` takes 2 generic arguments but 1 generic argument was supplied"
		);
		let field_ty = case.field_types("Holder")[0];
		let Type::Struct {
			type_args: args, ..
		} = case.sema.types.resolve(field_ty)
		else {
			panic!("expected a Struct type");
		};
		assert_eq!(
			case.sema.types.list(*args),
			[TypeIndex::ERROR, TypeIndex::ERROR]
		);
	}

	#[test]
	fn a_struct_reference_with_too_many_type_arguments_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			struct Wrapper<T>( value: T );
			struct S();
			struct Holder( w: Wrapper<S, S> );
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TypeArgumentCountMismatch.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"struct `Wrapper` takes 1 generic argument but 2 generic arguments were supplied"
		);
	}

	#[test]
	fn type_arguments_on_a_struct_without_generics_are_diagnosed() {
		// A struct without generics has no parameter frame of its own; the
		// report reads its (empty) parameter list from `ROOT`.
		let case = TestCase::new(indoc! {"
			struct S();
			struct Holder( s: S<S> );
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentCountMismatch]);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"struct `S` takes 0 generic arguments but 1 generic argument was supplied"
		);
	}

	#[test]
	fn type_arguments_on_an_alias_are_counted() {
		// A primitive is a bodiless alias, so both go through the alias's
		// own parameter count; the written target is kept.
		let case = TestCase::new(indoc! {"
			type Byte = u8;
			type Pair<T> = (T, T);
			func f(a: Byte<u8>, b: u8<u8>, c: Pair) {}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeArgumentCountMismatch,
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentCountMismatch,
		]);
		let params = &case.param_types("f");
		assert_eq!(params[0], TypeIndex::U8);
		assert_eq!(params[1], TypeIndex::U8);
		let Type::Tuple { elements } = case.sema.types.resolve(params[2])
		else {
			panic!("expected the alias's tuple");
		};
		assert_eq!(
			case.sema.types.list(*elements),
			[TypeIndex::ERROR, TypeIndex::ERROR]
		);
	}

	#[test]
	fn wide_type_argument_count_errors_keep_the_expected_slots() {
		let case = TestCase::new(indoc! {"
			struct Wide<A, B, C, D, E, F>();
			type Alias<A, B, C, D, E, F> = (A, B, C, D, E, F);
			func bad(
				short: Wide<u32>,
				long: Wide<u8, u16, u32, u64, i8, i16, i32>,
				alias: Alias<u32>,
			) {}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeArgumentCountMismatch,
			DiagnosticCode::TypeArgumentCountMismatch,
			DiagnosticCode::TypeArgumentCountMismatch,
		]);
		for &ty in &case.param_types("bad")[..2] {
			let Type::Struct { type_args, .. } = *case.sema.types.resolve(ty)
			else {
				panic!("a count error preserves the struct");
			};
			assert_eq!(case.sema.types.list(type_args), [TypeIndex::ERROR; 6]);
		}
		let Type::Tuple { elements } =
			*case.sema.types.resolve(case.param_types("bad")[2])
		else {
			panic!("a count error preserves the alias's tuple");
		};
		assert_eq!(case.sema.types.list(elements), [TypeIndex::ERROR; 6]);
	}

	#[test]
	fn a_generic_alias_substitutes_its_arguments() {
		let case = TestCase::new(indoc! {"
			type Pair<T> = (T, T);
			func f(x: Pair<u8>) {}
		"});
		case.diagnostics().assert_none();
		let param = case.param_types("f")[0];
		let Type::Tuple { elements } = case.sema.types.resolve(param) else {
			panic!("expected the alias's tuple");
		};
		assert_eq!(
			case.sema.types.list(*elements),
			[TypeIndex::U8, TypeIndex::U8]
		);
	}

	#[test]
	fn a_generic_alias_checks_its_parameter_bounds() {
		let case = TestCase::new(indoc! {"
			trait Tr {}
			type Same<T: Tr> = T;
			func f(x: Same<u8>) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	#[test]
	fn type_arguments_do_not_change_what_a_type_parameter_shadows() {
		// `T` names the parameter with or without arguments, never the
		// struct it shadows; the arguments are reported and dropped.
		let case = TestCase::new(indoc! {"
			struct T();
			func f<T: StackValue>(x: T<u8>) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"type arguments are not allowed on type parameter `T`"
		);
		let param = case.param_types("f")[0];
		assert!(matches!(
			case.sema.types.resolve(param),
			Type::GenericParam { .. }
		));
	}

	/// An associated type declares no generic parameters, so arguments on
	/// one are reported in both spellings, and what is written inside them
	/// is still resolved.
	#[test]
	fn type_arguments_on_an_associated_type_are_diagnosed() {
		for path in ["T::Item<u8>", "<T as Iterable>::Item<u8>"] {
			let case = TestCase::new(&format!(
				"trait Iterable {{ type Item; }} func f<T: Iterable>(x: {path}) {{}} "
			));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
			assert_eq!(
				case.sema.diagnostics[0].message,
				"type arguments are not allowed on associated type `Item`"
			);
		}
		let case = TestCase::new(
			"trait Iterable { type Item; } func f<T: Iterable>(x: T::Item<Missing>) {} ",
		);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
	}

	/// Type arguments on a parameter or a trait's `Self` point back at its
	/// declaration: the parameter's name, the trait's for its `Self`.
	#[test]
	fn type_arguments_on_a_parameter_point_at_its_declaration() {
		let call = "";
		for (source, declared, name) in [
			("func f<T: StackValue>(x: T<u8>) {}", "f<T", "T"),
			(
				"trait Tr: StackValue { func g(x: Self<u8>); }",
				"trait Tr",
				"Tr",
			),
		] {
			let source = format!("{source} {call}");
			let case = TestCase::new(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
			// `declared` ends with the declared name.
			let end = source.find(declared).unwrap() + declared.len();
			let label = case.sema.diagnostics[0]
				.labels
				.iter()
				.find(|label| label.message.contains("defined here"))
				.expect("the report points at the declaration");
			assert_eq!(label.range, end - name.len()..end, "{source}");
		}
	}

	/// An impl's `Self` already names the target with its arguments, so
	/// arguments on it are their own error: it shows what `Self` is, and
	/// for a struct suggests writing the struct's name instead.
	#[test]
	fn type_arguments_on_an_impls_self_are_their_own_error() {
		let call = "";
		for (source, target, shown, note) in [
			(
				"struct X<T>(); impl<T> X<T> { func f(x: Self<u8, T>) {} }",
				"X<T> {",
				"`Self` is `X<T>` in this impl",
				true,
			),
			(
				"trait Tr: StackValue { func f(x: Self); } impl u8: Tr { func f(x: Self<u8>) {} }",
				"u8: Tr {",
				"`Self` is `u8` in this impl",
				false,
			),
		] {
			let source = format!("{source} {call}");
			let case = TestCase::new(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
			let diagnostic = &case.sema.diagnostics[0];
			let args = source.find("Self<").unwrap() + "Self<".len();
			assert_eq!(diagnostic.labels[0].range.start, args, "{source}");
			let label = diagnostic
				.labels
				.iter()
				.find(|label| label.message == shown)
				.expect("the report shows what `Self` is");
			assert_eq!(
				label.range.start,
				source.find(target).unwrap(),
				"{source}"
			);
			assert_eq!(
				diagnostic.notes.iter().any(|note| note.contains("`X`")),
				note,
				"{source}"
			);
		}
	}

	#[test]
	fn type_arguments_on_self_are_diagnosed() {
		let case = TestCase::new(indoc! {"
			trait Tr: StackValue { func g(x: Self<u8>); }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"type arguments are not allowed on self type `Self`"
		);
	}

	#[test]
	fn a_type_parameter_with_arguments_still_selects_its_members() {
		let case = TestCase::new(indoc! {"
			trait Tr { type A: StackValue; }
			func f<T: Tr>(x: T<u8>::A) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
		assert!(case.is_projection_param("f", 0));
	}

	#[test]
	fn type_arguments_on_a_module_segment_are_diagnosed() {
		// The walker reports a namespace it passes through; the rest of the
		// path still resolves.
		let case = TestCase::new(indoc! {"
			mod m { pub struct S(); }
			func f(x: m<u8>::S) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"type arguments are not allowed on module `m`"
		);
		let param = case.param_types("f")[0];
		assert!(matches!(
			case.sema.types.resolve(param),
			Type::Struct { struct_index, .. }
				if *struct_index == case.struct_index("m::S")
		));
	}

	#[test]
	fn a_struct_reference_with_a_bound_violating_type_argument_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			trait Bound {}
			struct Wrapper<T: Bound>( value: T );
			struct S();
			struct Holder( w: Wrapper<S> );
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"the trait bound `S: Bound` is not satisfied"
		);
		// The violation is diagnosed; the written type is kept, not rewritten.
		let field_ty = case.field_types("Holder")[0];
		let Type::Struct {
			type_args: args, ..
		} = case.sema.types.resolve(field_ty)
		else {
			panic!("expected a Struct type");
		};
		assert!(matches!(
			case.sema.types.resolve(case.sema.types.list(*args)[0]),
			Type::Struct { struct_index, .. } if *struct_index == case.struct_index("S")
		));
	}

	#[test]
	fn a_struct_reference_with_a_bound_satisfying_type_argument_resolves() {
		let case = TestCase::new(indoc! {"
			trait Bound {}
			struct Wrapper<T: Bound>( value: T );
			struct S();
			impl S: Bound {}
			struct Holder( w: Wrapper<S> );
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let field_ty = case.field_types("Holder")[0];
		let Type::Struct {
			type_args: args, ..
		} = case.sema.types.resolve(field_ty)
		else {
			panic!("expected a Struct type");
		};
		let Type::Struct {
			struct_index: arg_struct_index,
			..
		} = case.sema.types.resolve(case.sema.types.list(*args)[0])
		else {
			panic!("expected the argument to resolve to `S`");
		};
		assert_eq!(*arg_struct_index, case.struct_index("S"));
	}

	#[test]
	fn a_function_with_primitive_params_and_return_resolves() {
		let case = TestCase::new(indoc! {"
			func add(a: i32, b: i32) -> Bool { True }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let signature = case.function_signature("add");
		assert_eq!(case.sema.types.list(signature.param_types).len(), 2);
		assert_eq!(
			case.sema.types.list(signature.param_types)[0],
			TypeIndex::I32
		);
		assert_eq!(
			case.sema.types.list(signature.param_types)[1],
			TypeIndex::I32
		);
		assert_eq!(signature.return_type, TypeIndex::BOOL);
	}

	#[test]
	fn a_function_with_no_return_type_defaults_to_unit() {
		let case = TestCase::new("func f() { }");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.function_signature("f").return_type, TypeIndex::UNIT);
	}

	#[test]
	fn a_generic_function_param_resolves_to_its_type_param() {
		let case =
			TestCase::new("func identity<T: StackValue>(x: T) -> T { x }");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let signature = case.function_signature("identity");
		assert_eq!(case.param_count(signature.generic_params), 1);
		assert_eq!(
			case.sema.types.list(signature.param_types)[0],
			signature.return_type
		);
	}

	#[test]
	fn duplicate_function_param_name_is_reported_but_both_entries_survive() {
		let case = TestCase::new(indoc! {"
			func f(x: i32, x: i32) { }
		"});

		assert_eq!(case.param_types("f").len(), 2);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateParameter.code())
		);
	}

	#[test]
	fn a_bodiless_function_declaration_resolves_like_a_function() {
		let case = TestCase::new(indoc! {"
			func imported(x: i32) -> i32;
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let signature = case.function_signature("imported");
		assert_eq!(
			case.sema.types.list(signature.param_types)[0],
			TypeIndex::I32
		);
		assert_eq!(signature.return_type, TypeIndex::I32);
	}

	#[test]
	fn function_implementations_keep_distinct_sources() {
		let case = TestCase::new(indoc! {r#"
			use core::trap as stop;
			func trap() -> i32 { 42 }
			func missing();
			import "env" as host { func trap() -> i32; }
			trait Requirement: StackValue {
				func required(self: Self);
				func provided(self: Self) {}
			}
		"#});
		case.diagnostics().assert_none();
		let implementation = |name| {
			let DeclKind::Function(index) = case.resolve(name) else {
				panic!("expected a function")
			};
			&case.sema.function_implementations[usize::from(index)]
		};
		assert!(matches!(
			implementation("trap"),
			FunctionImplementation::Defined(_)
		));
		assert!(matches!(
			implementation("core::trap"),
			FunctionImplementation::Intrinsic(Intrinsic::Trap)
		));
		assert!(std::ptr::eq(
			implementation("stop"),
			implementation("core::trap")
		));
		assert!(matches!(
			implementation("missing"),
			FunctionImplementation::Declaration
		));
		let FunctionImplementation::Imported(import) =
			implementation("host::trap")
		else {
			panic!("the host function must stay an import")
		};
		assert_eq!(
			case.strings.resolve(
				case.sema.decls.imports[usize::from(*import)]
					.external_name
					.inner
			),
			Some("env")
		);
		for (index, function) in case.sema.decls.functions.iter().enumerate() {
			match case
				.strings
				.resolve(case.sema.decls.item(function.loc).name.inner)
				.unwrap()
			{
				"required" => assert!(matches!(
					case.sema.function_implementations[index],
					FunctionImplementation::Declaration
				)),
				"provided" => assert!(matches!(
					case.sema.function_implementations[index],
					FunctionImplementation::Defined(_)
				)),
				_ => {}
			}
		}
	}

	#[test]
	fn only_marked_core_functions_are_intrinsics() {
		let case = TestCase::core(indoc! {"
			pub trait StackValue { type Repr; }
			pub trait Call { type Args; type Result; }
			pub trait Function: Call {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
			mod operations {
				#[intrinsic]
				pub func trap() -> !;
			}
			func f32_sqrt();
		"});
		case.diagnostics().assert_none();
		let DeclKind::Function(trap) = case.resolve("operations::trap") else {
			panic!("expected the provided function")
		};
		assert!(matches!(
			case.sema.function_implementations[usize::from(trap)],
			FunctionImplementation::Intrinsic(Intrinsic::Trap)
		));
		let DeclKind::Function(ordinary) = case.resolve("f32_sqrt") else {
			panic!("expected the ordinary declaration")
		};
		assert!(matches!(
			case.sema.function_implementations[usize::from(ordinary)],
			FunctionImplementation::Declaration
		));
	}

	#[test]
	fn crate_contract_declarations_keep_signatures_without_bodies() {
		let case = TestCase::new(indoc! {"
			package const LIMIT: i32;
			package type Native;
		"});
		case.diagnostics().assert_no_errors();
		let DeclKind::PackageConst(const_param) = case.resolve("LIMIT") else {
			panic!("LIMIT should resolve as a package constant")
		};
		let DeclKind::PackageType(type_param) = case.resolve("Native") else {
			panic!("Native should resolve as a package type")
		};
		let pkg_frame = case.sema.package_frame(case.sema.decls.root_package);
		assert_ne!(pkg_frame, GenericFrameIdx::ROOT);
		let const_decl =
			&case.sema.decls.package_params[usize::from(const_param)];
		let type_decl =
			&case.sema.decls.package_params[usize::from(type_param)];
		assert!(matches!(
			case.sema.generic_frames.param_kind(pkg_frame, const_decl.index),
			ParamKind::Const { ty } if ty == TypeIndex::I32
		));
		assert!(matches!(
			case.sema
				.generic_frames
				.param_kind(pkg_frame, type_decl.index),
			ParamKind::Type
		));
	}

	/// A package's constant is generic over the package's parameters: inside
	/// it, where they are not known, an untyped one has no value.
	#[test]
	fn a_package_constant_has_no_value_where_its_parameters_are_not_known() {
		let case = TestCase::new(indoc! {"
			pub package type M: Memory::{ Size == u32 };
			const PAGE: int = 4;
			const TYPED: u32 = 4;
			func page() -> u32 { PAGE }
			func typed() -> u32 { TYPED }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
		case.diagnostics().assert_error_saying(
			"constant `PAGE` cannot be represented as `u32`",
		);
	}

	/// An item in a package with parameters is written with its own
	/// arguments: the package's are its context, not its parameters.
	#[test]
	fn an_item_of_a_package_with_parameters_is_written_with_its_own_arguments()
	{
		let case = TestCase::new(indoc! {"
			pub package type M: Memory::{ Size == u32 };
			trait Count { const N: int; }
			struct Buf(x: u32);
			struct Wrap<T>(x: T);
			func f(b: Buf) -> u32 { b }
			func g(w: Wrap<u8>) -> u32 { w }
			func h<C: Count>() -> u32 { C::N }
		"});
		case.diagnostics().assert_error_labeled("found `Buf`");
		case.diagnostics().assert_error_labeled("found `Wrap<u8>`");
		case.diagnostics()
			.assert_error_saying("constant `<C as Count>::N` cannot be");
	}

	#[test]
	fn package_params_work_across_modules_bounds_items_and_bodies() {
		let case = TestCase::new(indoc! {"
			mod params {
				pub package type M: Memory::{ Size == u32 };
				pub package const CAP: u32;
			}
			use params::{CAP, M};

			struct Fixed<const N: u32>();
			struct Buf(ptr: M::*[u8; CAP]);
			struct Wrap<T>(val: T, ptr: M::*u8, fixed: Fixed<CAP>);
			type Ptr = M::*u8;
			const LEN: u32 = CAP;
			global G: u32 = CAP;
			memory heap: u32;
			enum Flag(value: u8) { On = 0 }

			impl Flag {
				func on() -> Self { Flag::On }
			}

			trait Reader: StackValue {
				func read(self: Self) -> M::*[u8; CAP];
			}

			impl Buf: Reader {
				func read(self: Self) -> M::*[u8; CAP] {
					local Buf(ptr) = self;
					ptr
				}
			}

			impl Buf {
				func cap() -> u32 {
					CAP
				}
			}

			func shadow<M: StackValue>(x: M) -> M { x }
			func use_buf(b: Buf, w: Wrap<Ptr>) -> (M::Size, Flag) {
				local _ = G;
				local _ = heap;
				local _ = LEN;
				local _ = b.read();
				local _ = Buf::cap();
				local _ = Flag::on();
				local Wrap(_, w_ptr, _) = w;
				local _ = w_ptr;
				(shadow::<M = u32>(0), Flag::On)
			}
		"});
		case.diagnostics().assert_no_errors();

		let pkg_frame = case.sema.package_frame(case.sema.decls.root_package);
		assert_ne!(pkg_frame, GenericFrameIdx::ROOT);
		assert_eq!(case.sema.generic_frames.params(pkg_frame).len(), 2);

		let DeclKind::Struct(buf_idx) = case.resolve("Buf") else {
			panic!("expected Buf struct");
		};
		assert_eq!(
			case.sema.structs[usize::from(buf_idx)].generic_params,
			pkg_frame
		);

		let DeclKind::Struct(wrap_idx) = case.resolve("Wrap") else {
			panic!("expected Wrap struct");
		};
		let wrap_frame =
			case.sema.structs[usize::from(wrap_idx)].generic_params;
		assert_eq!(
			case.sema.generic_frames.parent(wrap_frame),
			Some(pkg_frame)
		);
	}

	#[test]
	fn package_params_are_module_scoped_and_checked() {
		let case = TestCase::new(indoc! {"
			mod inner {
				pub package type M;
				pub package const C: f32;
			}
			func bad(x: M) {}
			export bad;
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::InvalidConstParamType,
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::CannotExportItem,
		]);
	}

	#[test]
	fn a_constant_typed_by_a_sibling_parameters_member_resolves() {
		// The shorthand selects `Size` from `M: Memory`, published before
		// constant types are resolved, and reaches the same answer as
		// `<M as Memory>::Size`: only "not supported yet", which this
		// harness drops (`from_graph`). Resolving it before panicked.
		for source in [
			"func f<M: Memory, const N: M::Size>() {}",
			"func f<M: Memory, const N: <M as Memory>::Size>() {}",
		] {
			TestCase::checked(source).diagnostics().assert_none();
		}
	}

	#[test]
	fn package_type_non_trait_bound_and_cross_param_where_clause() {
		let case = TestCase::new(indoc! {"
			trait Pair {
				type Other;
			}
			package type A: Pair::{ Other == B };
			package type B;
			package type Bad: u32;
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::NotATraitBound]);
	}

	fn manifest_case(files: &[(&str, &str)]) -> TestCase {
		let mut strings = Keyword::create_interner();
		let workspace = vfs::VirtualFileSource::new(
			files
				.iter()
				.map(|(path, source)| {
					(vfs::AbsolutePath::new(*path), source.to_string())
				})
				.collect(),
		);
		let graph = vfs::open_manifest(
			vfs::AbsolutePath::new("/app"),
			&workspace,
			&mut strings,
		)
		.unwrap();
		TestCase::from_graph(graph, strings)
	}

	#[test]
	fn package_instance_valid_arguments_and_slot_ordering() {
		let case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/dep/main.wx",
				indoc! {"
					mod params {
						pub package type M: Memory::{ Size == u32 };
						pub package const CAP: u32;
					}
					package const OFF: i32;
					package const CHECKED: Bool;
				"},
			),
			(
				"/app/main.wx",
				indoc! {"
					memory heap: u32;
					const LIMIT: u32 = 64;
					use package(\"dep\")::<CHECKED = True,
						OFF = -4,
						CAP = LIMIT,
						M = heap,> as dep;
				"},
			),
		]);
		case.diagnostics().assert_no_errors();

		let DeclKind::PackageInstance(inst) = case.resolve("dep") else {
			panic!("expected PackageInstance for dep");
		};
		let args = case
			.sema
			.types
			.list(case.sema.package_instance_args[usize::from(inst)]);
		assert_eq!(args.len(), 4);
		let DeclKind::Memory(heap_idx) = case.resolve("heap") else {
			panic!("expected heap memory");
		};
		assert!(matches!(
			case.sema.types.resolve(args[0]),
			Type::Memory { memory_index, .. } if *memory_index == heap_idx
		));
		assert!(matches!(
			case.sema.types.resolve(args[1]),
			Type::ConstRef { .. }
		));
		assert_eq!(
			*case.sema.types.resolve(args[2]),
			Type::value((-4i32 as u32) as u64)
		);
		assert!(matches!(
			case.sema.types.resolve(args[3]),
			Type::ConstRef { .. }
		));
	}

	#[test]
	fn package_instance_nested_through_enclosing_package_params() {
		let case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "mid": { "type": "local", "path": "../mid" } }
				}"#,
			),
			(
				"/mid/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "leaf": { "type": "local", "path": "../leaf" } }
				}"#,
			),
			("/leaf/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/leaf/main.wx",
				indoc! {"
					package type M: Memory::{ Size == u32 };
					package const CAP: u32;
				"},
			),
			(
				"/mid/main.wx",
				indoc! {"
					package type OuterM: Memory::{ Size == u32 };
					package const OUTER_CAP: u32;
					use package(\"leaf\")::<M = OuterM,
						CAP = OUTER_CAP,> as leaf;
				"},
			),
			(
				"/app/main.wx",
				indoc! {"
					memory heap: u32;
					use package(\"mid\")::<OuterM = heap,
						OUTER_CAP = 128,> as mid;
				"},
			),
		]);
		case.diagnostics().assert_no_errors();
	}

	#[test]
	fn package_instance_unparameterized_with_or_without_empty_block() {
		let case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "plain": { "type": "local", "path": "../plain" } }
				}"#,
			),
			("/plain/wx.json", r#"{ "entry": "main.wx" }"#),
			("/plain/main.wx", "pub func f() {}"),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"plain\") as a;
					use package(\"plain\")::<> as b;
					use package(\"plain\")::<X = u32> as c;
				"},
			),
		]);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnknownParameterName]);
	}

	#[test]
	fn package_instance_missing_unknown_duplicate_kind_and_constraint_errors() {
		let dep_files = [
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/dep/main.wx",
				indoc! {"
					package type M: Memory;
					package const CAP: u32;
				"},
			),
		];

		// Missing all arguments (`use package("dep") as dep;`).
		let missing = manifest_case(&[
			dep_files[0],
			dep_files[1],
			dep_files[2],
			("/app/main.wx", r#"use package("dep") as dep;"#),
		]);
		missing
			.diagnostics()
			.assert_codes(&[DiagnosticCode::MissingArguments]);

		// Unknown + duplicate.
		let dup_unknown = manifest_case(&[
			dep_files[0],
			dep_files[1],
			dep_files[2],
			(
				"/app/main.wx",
				indoc! {"
					memory heap: u32;
					use package(\"dep\")::<M = heap,
						M = heap,
						NOPE = u32,
						CAP = 8,> as dep;
				"},
			),
		]);
		dup_unknown.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateNamedArgument,
			DiagnosticCode::UnknownParameterName,
		]);

		// Kind mismatches (const for type, type for const).
		let kind_mismatch = manifest_case(&[
			dep_files[0],
			dep_files[1],
			dep_files[2],
			(
				"/app/main.wx",
				indoc! {"
					use package(\"dep\")::<M = 4,
						CAP = u32,> as dep;
				"},
			),
		]);
		kind_mismatch.diagnostics().assert_codes(&[
			DiagnosticCode::GenericArgumentKind,
			DiagnosticCode::GenericArgumentKind,
		]);
	}

	#[test]
	fn package_instance_invalid_supplied_arguments_are_not_missing() {
		let source =
			"use package(\"dep\")::<M = 4, CAP = 300, CAP = 8> as dep;";
		let case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", "package type M; package const CAP: u8;"),
			("/app/main.wx", source),
		]);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateNamedArgument,
			DiagnosticCode::GenericArgumentKind,
			DiagnosticCode::ConstantOutOfRange,
		]);
		let DeclKind::PackageInstance(instance) = case.resolve("dep") else {
			panic!("expected a package instance");
		};
		let args = case
			.sema
			.types
			.list(case.sema.package_instance_args[usize::from(instance)]);
		// Invalid first arguments still occupy their slots; a later
		// duplicate cannot replace one with a valid value.
		assert_eq!(args, [TypeIndex::ERROR; 2]);
	}

	#[test]
	fn package_instance_bound_and_constant_type_failures() {
		let dep_files = [
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/dep/main.wx",
				indoc! {"
					package type M: Memory::{ Size == u32 };
					package const CAP: u8;
				"},
			),
		];

		// Trait bound violation + constant out of range.
		let bad_trait = manifest_case(&[
			dep_files[0],
			dep_files[1],
			dep_files[2],
			(
				"/app/main.wx",
				indoc! {"
					use package(\"dep\")::<M = u32,
						CAP = 300,> as dep;
				"},
			),
		]);
		bad_trait.diagnostics().assert_codes(&[
			DiagnosticCode::ConstantOutOfRange,
			DiagnosticCode::TraitBoundViolation,
		]);

		// Associated-type equality mismatch (`mem64` has Size = u64, not u32)
		// + wrong constant type (`i64` instead of `u8`).
		let bad_assoc = manifest_case(&[
			dep_files[0],
			dep_files[1],
			dep_files[2],
			(
				"/app/main.wx",
				indoc! {"
					memory mem64: u64;
					const BIG: i64 = 1;
					use package(\"dep\")::<M = mem64,
						CAP = BIG,> as dep;
				"},
			),
		]);
		bad_assoc.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::AssocTypeEqualityMismatch,
		]);
	}

	#[test]
	fn package_instance_argument_cycles_are_detected() {
		let base = [
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": {
						"a": { "type": "local", "path": "../a" },
						"b": { "type": "local", "path": "../b" }
					}
				}"#,
			),
			("/a/wx.json", r#"{ "entry": "main.wx" }"#),
			("/b/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/a/main.wx",
				indoc! {"
					package type T;
					pub struct Foo();
				"},
			),
			(
				"/b/main.wx",
				indoc! {"
					package type U;
					pub struct Bar();
				"},
			),
		];

		// Self-cycle: `use package("a")::<T = a::Foo> as a;`.
		let self_cycle = manifest_case(&[
			base[0],
			base[1],
			base[2],
			base[3],
			base[4],
			("/app/main.wx", r#"use package("a")::<T = a::Foo> as a;"#),
		]);
		self_cycle
			.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicPackageInstance]);

		// Mutual cycle: `a` depends on `b::Bar` and `b` depends on `a::Foo`.
		let mutual_cycle = manifest_case(&[
			base[0],
			base[1],
			base[2],
			base[3],
			base[4],
			(
				"/app/main.wx",
				indoc! {"
					use package(\"a\")::<T = b::Bar> as a;
					use package(\"b\")::<U = a::Foo> as b;
				"},
			),
		]);
		mutual_cycle
			.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicPackageInstance]);

		// Constant argument cycle between instances.
		let const_cycle = manifest_case(&[
			base[0],
			base[1],
			base[2],
			(
				"/a/main.wx",
				indoc! {"
					package const N: u32;
					pub const X: u32 = 1;
				"},
			),
			(
				"/b/main.wx",
				indoc! {"
					package const M: u32;
					pub const Y: u32 = 2;
				"},
			),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"a\")::<N = b::Y> as a;
					use package(\"b\")::<M = a::X> as b;
				"},
			),
		]);
		const_cycle
			.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicPackageInstance]);
	}

	#[test]
	fn use_package_root_imports_and_diagnostics() {
		// Alias, direct path, group, glob, and re-export of a parameterless dependency.
		let case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "math": { "type": "local", "path": "../math" } }
				}"#,
			),
			("/math/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/math/main.wx",
				indoc! {"
					pub const ONE: i32 = 1;
					pub const TWO: i32 = 2;
					pub func add(a: i32, b: i32) -> i32 { a + b }
				"},
			),
			(
				"/app/main.wx",
				indoc! {"
					pub use package(\"math\") as m;
					use package(\"math\")::add as plus;
					use package(\"math\")::{ONE, TWO};
					mod all {
						pub use package(\"math\")::*;
					}

					pub func run() -> i32 {
						m::add(plus(ONE, TWO), all::ONE)
					}
				"},
			),
		]);
		case.diagnostics().assert_no_errors();

		// Unknown dependency key reports UnknownPackage without cascading errors.
		let unknown = manifest_case(&[
			("/app/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"missing\") as m;
					use package(\"missing\")::Foo;
				"},
			),
		]);
		unknown.diagnostics().assert_codes(&[
			DiagnosticCode::UnknownPackage,
			DiagnosticCode::UnknownPackage,
		]);

		// Parameterized package without arguments reports missing parameter.
		let missing_param = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", "pub package type T: StackValue;\n"),
			("/app/main.wx", "use package(\"dep\") as dep;\n"),
		]);
		missing_param
			.diagnostics()
			.assert_codes(&[DiagnosticCode::MissingArguments]);
	}

	#[test]
	fn package_parameter_defaults_and_cycles() {
		// All-defaulted package can be named without `::<...>`, partially
		// overridden, and shares applicative identity with explicit defaults.
		let case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/dep/main.wx",
				indoc! {"
					pub package type A: StackValue = u32;
					pub package type B: StackValue = A;
					pub package const N: u32 = 8;
					pub struct Boxed(pub value: B);
				"},
			),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"dep\") as d1;
					use package(\"dep\")::<A = u32, B = u32, N = 8> as d2;
					use package(\"dep\")::<A = i64> as d3;

					func same(x: d1::Boxed) -> d2::Boxed { x }
					func wider(x: d3::Boxed) -> i64 { x.value }
					func n() -> u32 { d1::N + d3::N }
				"},
			),
		]);
		case.diagnostics().assert_no_errors();

		// Cyclic defaults are reported as CyclicPackageInstance.
		let cyclic = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			(
				"/dep/main.wx",
				indoc! {"
					pub package type A = B;
					pub package type B = A;
				"},
			),
			("/app/main.wx", "use package(\"dep\") as d;\n"),
		]);
		cyclic.diagnostics().assert_codes(&[
			DiagnosticCode::CyclicPackageInstance,
			DiagnosticCode::CyclicPackageInstance,
		]);

		// Out-of-range constant default is reported at the declaration.
		let bad_const = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", "pub package const N: u8 = 300;\n"),
			("/app/main.wx", "use package(\"dep\") as d;\n"),
		]);
		bad_const
			.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstantOutOfRange]);
	}

	#[test]
	fn package_instance_cross_package_substitution_and_applicative_identity() {
		let dep_src = indoc! {"
			pub package type M: Memory::{ Size == u32 };
			pub package const CAP: u32;
			pub use package as me;

			pub type Ptr = M::*u8;
			pub type Fixed = M::*[u8; CAP];
			pub struct Buf(pub ptr: M::*[u8; CAP]);
			pub struct Wrap<T>(pub val: T, pub ptr: M::*u8);
			pub enum Flag(pub value: u8) { On = 0 }
			pub const LEN: u32 = CAP;
			pub global G: u32 = CAP;
			pub memory scratch: u32;

			pub func make(p: M::*[u8; CAP]) -> Buf {
				Buf(p)
			}
			pub func id<T: StackValue>(x: T) -> T { x }

			impl Buf {
				pub func get(self: Self) -> M::*[u8; CAP] {
					local Buf(ptr) = self;
					ptr
				}
			}
		"};

		let ok_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", dep_src),
			(
				"/app/main.wx",
				indoc! {"
					memory heap1: u32;
					memory heap2: u32;

					use package(\"dep\")::<M = heap1, CAP = 16> as a;
					use package(\"dep\")::<M = heap1, CAP = 16> as a2;
					use package(\"dep\")::<M = heap2, CAP = 32> as b;

					func accept_a(x: a::Buf) -> heap1::*[u8; 16] {
						x.get()
					}

					func exercise(
						p1: a::Fixed,
						p2: heap1::*u8,
						flag: a::Flag,
					) -> (heap1::*[u8; 16], u32, u8) {
						local buf: a::Buf = a::make(p1);
						local buf_alias: a2::Buf = buf;
						local buf_me: a::me::Buf = buf_alias;
						local a::Buf(inner_ptr) = buf_me;
						local p2: a::Ptr = p2;
						local inner_ptr: heap1::*[u8; a::CAP] = inner_ptr;
						local w: a::Wrap<u32> = a::Wrap::<T = u32>(a::CAP, p2);
						local a::Flag(raw) = flag;
						local _ = a::G;
						local _ = a::scratch;
						local _ = b::scratch;
						(accept_a(a::make(inner_ptr)), a::id::<T = u32>(w.val) + a::LEN, raw)
					}
				"},
			),
		]);
		ok_case.diagnostics().assert_no_errors();

		// Distinct instances produce distinct types (`a::Buf != b::Buf`,
		// `a::Flag != b::Flag`).
		let mismatch_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", dep_src),
			(
				"/app/main.wx",
				indoc! {"
					memory heap1: u32;
					memory heap2: u32;

					use package(\"dep\")::<M = heap1, CAP = 16> as a;
					use package(\"dep\")::<M = heap2, CAP = 32> as b;

					func bad(x: b::Buf, f: b::Flag) {
						local _: a::Buf = x;
						local _: a::Flag = f;
					}
				"},
			),
		]);
		mismatch_case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	#[test]
	fn package_instance_nominal_arguments_are_normalized() {
		fn case(app: &str) -> TestCase {
			manifest_case(&[
				(
					"/app/wx.json",
					r#"{ "entry": "main.wx", "dependencies": {
						"dep": { "type": "local", "path": "../dep" }
					} }"#,
				),
				("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
				(
					"/dep/main.wx",
					indoc! {"
						package const N: u32;
						pub enum Flag(value: u8) { On = 1 }
						pub memory heap: u32;
						pub global state: u32 = N;
					"},
				),
				("/app/main.wx", app),
			])
		}

		let mut equal = case(indoc! {"
			const FOUR: u32 = 2 + 2;
			use package(\"dep\")::<N = 4> as a;
			use package(\"dep\")::<N = FOUR> as b;
			func literal(x: (a::Flag, a::heap, a::state)) {}
			func named(x: (b::Flag, b::heap, b::state)) {}
			func convert(x: a::Flag, p: a::heap::*u8, g: a::state)
				-> (b::Flag, b::heap::*u8, b::state) {
				local _: b::Flag = a::Flag::On;
				(x, p, g)
			}
		"});
		equal.diagnostics().assert_no_errors();

		let signature = equal.function_signature("named");
		let frame = signature.generic_params;
		let written = equal.sema.types.list(signature.param_types)[0];
		let signature = equal.function_signature("literal");
		let expected = equal.sema.types.list(signature.param_types)[0];
		let env = equal.sema.assumption_envs.normalized(frame);
		assert_ne!(written, expected);
		// Looking only at the head must not normalize captured arguments.
		assert_eq!(
			equal.sema.normalize(
				&equal.strings,
				env,
				written,
				NormalizationDepth::Shallow,
				RewriteMode::TypesAndValues,
			),
			Ok(written)
		);
		// Early checks preserve named constants until values may be read.
		assert_eq!(
			equal.sema.normalize(
				&equal.strings,
				env,
				written,
				NormalizationDepth::Deep,
				RewriteMode::Types,
			),
			Ok(written)
		);
		assert_eq!(
			equal.sema.normalize(
				&equal.strings,
				env,
				written,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			),
			Ok(expected)
		);

		let distinct = case(indoc! {"
			const FIVE: u32 = 2 + 3;
			use package(\"dep\")::<N = 4> as a;
			use package(\"dep\")::<N = FIVE> as b;
			func bad(x: a::Flag, p: a::heap::*u8, g: a::state) {
				local _: b::Flag = x;
				local _: b::heap::*u8 = p;
				local _: b::state = g;
			}
		"});
		distinct.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	#[test]
	fn package_instance_diamond_and_transitive_reexport_substitution() {
		let leaf_src = indoc! {"
			pub package type T: StackValue;
			pub struct Box(pub value: T);
			pub func unwrap(b: Box) -> T { local Box(value) = b; value }
		"};
		let mid_src = indoc! {"
			package type X: StackValue;
			use package(\"leaf\")::<T = X> as leaf;
			pub use leaf::Box as MidBox;
			pub use leaf::unwrap as mid_unwrap;
		"};

		let ok_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": {
						"mid": { "type": "local", "path": "../mid" },
						"leaf": { "type": "local", "path": "../leaf" }
					}
				}"#,
			),
			(
				"/mid/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "leaf": { "type": "local", "path": "../leaf" } }
				}"#,
			),
			("/leaf/wx.json", r#"{ "entry": "main.wx" }"#),
			("/leaf/main.wx", leaf_src),
			("/mid/main.wx", mid_src),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"mid\")::<X = u32> as mid;
					use package(\"leaf\")::<T = u32> as direct;

					func diamond() -> u32 {
						local b1: mid::MidBox = direct::Box(42);
						local b2: direct::Box = mid::MidBox(10);
						direct::unwrap(b1) + mid::mid_unwrap(b2)
					}
				"},
			),
		]);
		ok_case.diagnostics().assert_no_errors();

		let mismatch_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": {
						"mid": { "type": "local", "path": "../mid" },
						"leaf": { "type": "local", "path": "../leaf" }
					}
				}"#,
			),
			(
				"/mid/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "leaf": { "type": "local", "path": "../leaf" } }
				}"#,
			),
			("/leaf/wx.json", r#"{ "entry": "main.wx" }"#),
			("/leaf/main.wx", leaf_src),
			("/mid/main.wx", mid_src),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"mid\")::<X = u32> as mid;
					use package(\"leaf\")::<T = i64> as other;

					func bad(x: other::Box) {
						local _: mid::MidBox = x;
					}
				"},
			),
		]);
		mismatch_case
			.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	#[test]
	fn package_instance_applied_trait_bounds_distinguish_instances() {
		let dep_src = indoc! {"
			pub package type M: Memory::{ Size == u32 };
			pub trait Reader: StackValue {
				func read(self: Self) -> M::*u8;
			}
			pub struct Buf(pub ptr: M::*u8);
			impl Buf: Reader {
				func read(self: Self) -> M::*u8 { local Buf(ptr) = self; ptr }
			}
		"};

		let ok_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", dep_src),
			(
				"/app/main.wx",
				indoc! {"
					memory heap1: u32;
					memory heap2: u32;

					use package(\"dep\")::<M = heap1> as a;
					use package(\"dep\")::<M = heap2> as b;

					func use_a<T: a::Reader>(x: T) -> heap1::*u8 {
						x.read()
					}

					func run(p: heap1::*u8) -> heap1::*u8 {
						local buf: a::Buf = a::Buf(p);
						use_a::<T = a::Buf>(buf)
					}
				"},
			),
		]);
		ok_case.diagnostics().assert_no_errors();

		// `b::Buf` implements `b::Reader`, not `a::Reader`.
		let bad_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", dep_src),
			(
				"/app/main.wx",
				indoc! {"
					memory heap1: u32;
					memory heap2: u32;

					use package(\"dep\")::<M = heap1> as a;
					use package(\"dep\")::<M = heap2> as b;

					func use_a<T: a::Reader>(x: T) -> heap1::*u8 {
						x.read()
					}

					func bad(p: heap2::*u8) -> heap1::*u8 {
						local buf: b::Buf = b::Buf(p);
						use_a::<T = b::Buf>(buf)
					}
				"},
			),
		]);
		bad_case
			.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	#[test]
	fn package_instance_impl_of_instantiated_trait_and_foreign_target() {
		let dep_src = indoc! {"
			pub package type T: StackValue;
			pub trait Pass: StackValue {
				func pass(self: Self, x: T) -> T;
			}
			impl i32: Pass {
				func pass(self: Self, x: T) -> T { x }
			}
		"};

		let ok_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", dep_src),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"dep\")::<T = u32> as a;
					use package(\"dep\")::<T = i64> as b;

					struct Local();
					impl Local: a::Pass {
						func pass(self: Self, x: u32) -> u32 { x }
					}

					func call_a<X: a::Pass>(x: X) -> u32 {
						x.pass(1)
					}
					func call_b<X: b::Pass>(x: X) -> i64 {
						x.pass(2)
					}

					func run() -> (u32, i64, u32, i64) {
						local r1: u32 = <i32 as a::Pass>::pass(0, 10);
						local r2: i64 = <i32 as b::Pass>::pass(0, 20);
						local r3: u32 = call_a::<X = Local>(Local());
						local r4: i64 = call_b::<X = i32>(0);
						(r1, r2, r3, r4)
					}
				"},
			),
		]);
		ok_case.diagnostics().assert_no_errors();

		// `Local` implements `a::Pass`, not `b::Pass`, and `Bad` has a wrong
		// signature for `a::Pass`.
		let bad_case = manifest_case(&[
			(
				"/app/wx.json",
				r#"{
					"entry": "main.wx",
					"dependencies": { "dep": { "type": "local", "path": "../dep" } }
				}"#,
			),
			("/dep/wx.json", r#"{ "entry": "main.wx" }"#),
			("/dep/main.wx", dep_src),
			(
				"/app/main.wx",
				indoc! {"
					use package(\"dep\")::<T = u32> as a;
					use package(\"dep\")::<T = i64> as b;

					struct Local();
					impl Local: a::Pass {
						func pass(self: Self, x: u32) -> u32 { x }
					}

					struct Bad();
					impl Bad: a::Pass {
						func pass(self: Self, x: i64) -> i64 { x }
					}

					func call_b<X: b::Pass>(x: X) -> i64 {
						x.pass(2)
					}

					func wrong() -> i64 {
						call_b::<X = Local>(Local())
					}
				"},
			),
		]);
		bad_case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplSignatureMismatch,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn a_non_intrinsic_type_alias_without_a_body_is_diagnosed() {
		let case = TestCase::new("type X;");

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::MissingItemBody.code())
		);
		assert_eq!(case.alias_target("X"), TypeIndex::ERROR);
	}

	/// A free function has no `Self`, so its `self` is reported once, where
	/// it is written, and its type (`Self`, when written alone) is not
	/// resolved again.
	#[test]
	fn self_in_a_free_function_is_reported_once() {
		for source in ["func f(self: Self); ", "func f(mut self: Self); "] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::SelfParamPosition]);
		}
	}

	/// A parameter is written like a struct field: a lone identifier is its
	/// type, never a name without one.
	#[test]
	fn a_lone_identifier_parameter_is_its_type() {
		for source in [
			"func f(a: x) { } ",
			"func f(a: x); ",
			"trait Foo: StackValue { func get(self: Self, a: x) -> Self; } ",
			"struct S(); impl S { func get(self: Self, a: x) -> Self { self } } ",
		] {
			let case = TestCase::new(source);
			let diagnostics = case.diagnostics();
			diagnostics.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
			diagnostics.assert_error_saying("cannot find `x` in this scope");
		}
	}

	#[test]
	fn free_constants_resolve_forward_annotations_in_their_own_namespace() {
		let source = indoc! {"
			const VALUE: Local = 0;
			type Local = i32;
			mod nested {
				pub const VALUE: Local = False;
				type Local = Bool;
			}
		"};
		let case = TestCase::new(source);
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.constant_signature("VALUE").ty, TypeIndex::I32);
		assert_eq!(
			case.constant_signature("nested::VALUE").ty,
			TypeIndex::BOOL
		);
		with_pending_signatures(source, |sema, builder| {
			builder.build(sema);
			for index in 0..sema.decls.constants.len() {
				let query = SignatureQuery::Const(ConstIdx::new(index as u32));
				assert!(matches!(
					builder.signature_location(query),
					SignatureLocation::Constant(found) if usize::from(found) == index
				));
			}
		});
	}

	#[test]
	fn free_constants_require_explicit_non_inferred_annotations() {
		let case = TestCase::new(indoc! {"
			const MISSING = 0;
			const INFERRED: _ = 0;
		"});
		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::MissingConstantType.code())
		);
		assert_eq!(
			case.sema.diagnostics[1].code.as_deref(),
			Some(DiagnosticCode::InferOutsideBody.code())
		);
		assert_eq!(case.constant_signature("MISSING").ty, TypeIndex::ERROR);
		assert_eq!(case.constant_signature("INFERRED").ty, TypeIndex::ERROR);
	}

	#[test]
	fn free_constant_annotations_normalize_projections_and_check_bounds() {
		let mut case = TestCase::new(indoc! {"
			const VALUE: Need<S::Item> = Need();
			trait Marker {}
			impl i32: Marker {}
			struct Need<T: Marker>();
			trait Container { type Item; }
			struct S();
			impl S: Container { type Item = i32; }
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		// Stored as written (`Need<S::Item>`), meaning `Need<i32>`.
		let written = case.constant_signature("VALUE").ty;
		let ty = case.normalized(GenericFrameIdx::ROOT, written);
		let Type::Struct {
			struct_index,
			type_args,
		} = case.sema.types.resolve(ty)
		else {
			panic!("expected Need<i32>");
		};
		assert_eq!(*struct_index, case.struct_index("Need"));
		assert_eq!(case.sema.types.list(*type_args), [TypeIndex::I32]);
	}

	#[test]
	fn free_constant_annotations_recover_from_failed_generic_requirements() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			struct Need<T: Marker>();
			const VALUE: Need<i32> = Need();
		"});
		// Once at the annotation, and once at the construction, which proves
		// its own instantiation as every use does.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		// The violation is diagnosed; the written `Need<i32>` is kept.
		let Type::Struct { type_args, .. } =
			case.sema.types.resolve(case.constant_signature("VALUE").ty)
		else {
			panic!("expected Need<i32>");
		};
		assert_eq!(case.sema.types.list(*type_args), [TypeIndex::I32]);
	}

	#[test]
	fn enum_types_resolve_forward_paths_in_all_signature_positions() {
		let case = TestCase::new(indoc! {"
			func f(x: colors::Color) -> Alias { loop {} }
			const FIRST: Alias = colors::Color::Red;
			struct Paint( color: Alias );
			type Alias = colors::Color;
			mod colors { pub enum Color(value: i32) { Red = 0, Green } }
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Enum(enum_index) = case.resolve("colors::Color") else {
			panic!("expected Color to be an enum");
		};
		let signature = case.function_signature("f");
		let ty = case.sema.types.list(signature.param_types)[0];
		assert!(
			matches!(case.sema.types.resolve(ty), Type::Enum { enum_index: found, .. } if *found == enum_index)
		);
		assert_ne!(ty, TypeIndex::I32);
		assert_eq!(signature.return_type, ty);
		assert_eq!(case.constant_signature("FIRST").ty, ty);
		assert_eq!(case.field_types("Paint"), [ty]);
		assert_eq!(case.alias_target("Alias"), ty);
		assert_eq!(case.enum_signature("colors::Color").repr, TypeIndex::I32);
	}

	/// An intrinsic type alias is a primitive, not an alias with an empty
	/// parameter list: its arguments are not allowed, and it keeps its type.
	/// A memory takes none either.
	#[test]
	fn builtin_and_memory_types_reject_type_arguments() {
		let mut case = TestCase::new(indoc! {"
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			func f(x: u8<u8>, y: heap<u8>) {}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
		let [builtin, memory] = &case.sema.diagnostics[..] else {
			unreachable!()
		};
		assert_eq!(
			builtin.message,
			"type arguments are not allowed on type alias `u8`"
		);
		assert_eq!(
			memory.message,
			"type arguments are not allowed on memory `heap`"
		);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U8);
	}

	/// An enum never declares parameters, so arguments on it are not
	/// allowed at all: the report marks the arguments, the name, and the
	/// enum's declaration.
	#[test]
	fn enum_types_reject_generic_arguments() {
		let source = indoc! {"
			func f(x: Color<i32>, y: nested::Color<i32, i32>) {}
			enum Color(value: i32) { Red = 0 }
			mod nested { pub enum Color(value: i32) { Red = 0 } }
		"};
		let case = TestCase::new(source);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
		for (diagnostic, path, args, plural) in [
			(&case.sema.diagnostics[0], "Color", "i32", ""),
			(&case.sema.diagnostics[1], "nested::Color", "i32, i32", "s"),
		] {
			assert_eq!(
				diagnostic.message,
				"type arguments are not allowed on enum `Color`"
			);
			let [arguments, name, declaration] = &diagnostic.labels[..] else {
				panic!("expected three labels: {:?}", diagnostic.labels);
			};
			assert_eq!(&source[arguments.range.clone()], args);
			assert_eq!(
				arguments.message,
				format!("type argument{plural} not allowed")
			);
			assert_eq!(&source[name.range.clone()], "Color");
			assert_eq!(name.message, "not allowed on enum `Color`");
			let DeclKind::Enum(index) = case.resolve(path) else {
				panic!("expected an enum");
			};
			let definition = &case.sema.decls.enums[usize::from(index)];
			assert_eq!(
				declaration.file_id,
				case.sema.decls.file_id(definition.loc)
			);
			assert_eq!(
				declaration.range,
				core::ops::Range::<usize>::from(
					case.sema.decls.item(definition.loc).name.span
				)
			);
			assert_eq!(declaration.message, "enum `Color` defined here");
		}
	}

	#[test]
	fn enum_type_identity_does_not_force_its_representation_query() {
		with_pending_signatures(
			indoc! {"
			func f(x: Color) -> Color {}
			enum Color(value: i32) { Red }
		"},
			|sema, builder| {
				let function_index = sema
					.decls
					.functions
					.iter()
					.position(|decl| {
						builder
							.strings
							.resolve(sema.decls.item(decl.loc).name.inner)
							== Some("f")
					})
					.unwrap();
				let enum_index = sema
					.decls
					.enums
					.iter()
					.position(|decl| {
						builder
							.strings
							.resolve(sema.decls.item(decl.loc).name.inner)
							== Some("Color")
					})
					.unwrap();
				let function = SignatureQuery::Function(FunctionIdx::new(
					function_index as u32,
				));
				let enumeration =
					SignatureQuery::Enum(EnumIdx::new(enum_index as u32));
				let _ = builder.ensure_signature(
					sema,
					QueryInfo {
						query: function,
						requested_at: None,
					},
				);
				assert!(matches!(
					builder.query_state[&enumeration].state,
					QueryState::Pending
				));
				assert!(matches!(
					sema.types.resolve(
						sema.types
							.list(sema.functions[function_index].param_types)
							[0]
					),
					Type::Enum { .. }
				));
				let _ = builder.ensure_signature(
					sema,
					QueryInfo {
						query: enumeration,
						requested_at: None,
					},
				);
				assert_eq!(sema.enums[enum_index].repr, TypeIndex::I32);
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
				builder.build(sema);
			},
		);
	}

	#[test]
	fn an_enum_repr_is_a_field_that_cannot_be_mut() {
		// A name and `pub` are a struct field's, and mean the same here.
		let case = TestCase::new(
			"enum A(value: i8) { X = 0 } pub enum C(pub value: i8) { X = 0 }",
		);
		case.diagnostics().assert_none();

		// The repr is still read, so the enum keeps its type.
		let case = TestCase::new("enum E(mut value: i8) { X = 0 }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::MutableEnumRepr]);
		assert_eq!(case.sema.enums.last().unwrap().repr, TypeIndex::I8);
	}

	#[test]
	fn an_enum_repr_of_several_fields_is_not_supported_yet() {
		// `TestCase` drops E2085, which is the claim here.
		let mut strings = Keyword::create_interner();
		let graph = source_graph(
			"enum Direction(dx: i8, dy: i8) { Up = 0 }",
			&mut strings,
		);
		let sema = crate::tir::check(&graph, &mut strings);
		DiagnosticView::new("signature", &sema.diagnostics, &graph.files)
			.assert_error_saying("an enum's repr of several fields");
	}

	#[test]
	fn enum_type_references_preserve_identity_when_the_representation_is_invalid()
	 {
		for (declaration, code) in [
			("enum Color { Red }", DiagnosticCode::MissingEnumRepr),
			(
				"enum Color(value: Color) { Red }",
				DiagnosticCode::EnumReprNotInteger,
			),
			(
				"type Repr = Color; enum Color(value: Repr) { Red }",
				DiagnosticCode::EnumReprNotInteger,
			),
		] {
			let case = TestCase::new(&format!(
				"func f(x: Color) -> Color {{ loop {{}} }} {declaration} "
			));
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(code.code())
			);
			let signature = case.function_signature("f");
			assert!(matches!(
				case.sema
					.types
					.resolve(case.sema.types.list(signature.param_types)[0]),
				Type::Enum { .. }
			));
			assert_eq!(
				case.sema.types.list(signature.param_types)[0],
				signature.return_type
			);
			assert_eq!(case.enum_signature("Color").repr, TypeIndex::ERROR);
		}
	}

	#[test]
	fn an_enum_repr_resolves_to_the_named_integer_type() {
		let case = TestCase::new(indoc! {"
			enum Color(value: i32) { Red = 0, Green, Blue }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.enum_signature("Color").repr, TypeIndex::I32);
	}

	/// A variant is a constant whose type is its enum, declared at the root
	/// type scope like a free constant.
	#[test]
	fn an_enum_variant_is_a_constant_of_its_enum() {
		let mut case = TestCase::new(indoc! {"
			enum Color(value: i32) { Red = 0, Green = 4 }
		"});
		case.diagnostics().assert_none();
		let DeclKind::Enum(enum_index) = case.resolve("Color") else {
			panic!("`Color` is an enum");
		};
		let color = case.sema.types.intern_enum(enum_index, &[]);
		for path in ["Color::Red", "Color::Green"] {
			let DeclKind::EnumVariant(const_index) = case.resolve(path) else {
				panic!("`{path}` is an enum variant");
			};
			let signature = &case.sema.constants[usize::from(const_index)];
			assert_eq!(
				(signature.ty, signature.generic_params),
				(color, GenericFrameIdx::ROOT),
				"{path}"
			);
		}
	}

	#[test]
	fn an_enum_without_a_repr_is_diagnosed() {
		let case = TestCase::new("enum Color { Red, Green, Blue }");

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::MissingEnumRepr.code())
		);
		assert_eq!(case.enum_signature("Color").repr, TypeIndex::ERROR);
	}

	#[test]
	fn an_enum_with_a_non_integer_repr_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			enum Color(value: Bool) { Red, Green, Blue }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::EnumReprNotInteger.code())
		);
		let diagnostic = &case.sema.diagnostics[0];
		assert!(
			diagnostic.message.contains("`Integer` typeset"),
			"the repr error should name the core `Integer` typeset: {diagnostic:#?}"
		);
		let integer = case
			.sema
			.decls
			.intrinsics
			.integer
			.expect("`Integer` is recorded");
		let definition = &case.sema.decls.typesets[usize::from(integer)];
		let declaration = diagnostic
			.labels
			.iter()
			.find(|label| label.message.contains("declared here"))
			.unwrap_or_else(|| {
				panic!(
					"expected a label at the `Integer` definition: {diagnostic:#?}"
				)
			});
		assert_eq!(
			declaration.file_id,
			case.sema.decls.file_id(definition.loc)
		);
		assert_eq!(
			declaration.range,
			usize::from(case.sema.decls.item(definition.loc).name.span.start)
				..usize::from(
					case.sema.decls.item(definition.loc).name.span.end
				)
		);
		assert_eq!(case.enum_signature("Color").repr, TypeIndex::ERROR);
	}

	#[test]
	fn an_unbounded_trait_associated_type_resolves_with_no_bounds() {
		let case = TestCase::new("trait Container { type Item; }");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert!(
			case.assoc_type_signature("Container", "Item")
				.bounds
				.is_empty()
		);
	}

	#[test]
	fn associated_type_defaults_apply_without_hiding_impl_overrides() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item = i32; }
			struct Defaulted();
			struct Overridden();
			impl Defaulted: Container {}
			impl Overridden: Container { type Item = u32; }
			func inherited(x: Defaulted::Item) {}
			func overridden(x: Overridden::Item) {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("inherited", 0), TypeIndex::I32);
		assert_eq!(case.normalized_param("overridden", 0), TypeIndex::U32);
	}

	#[test]
	fn associated_type_defaults_substitute_self_and_resolve_other_members() {
		let mut case = TestCase::new(indoc! {"
			trait Container {
				type SelfType = Self;
				type Item: StackValue = Self::Other;
				type Other;
			}
			struct Wrapper<T>();
			impl<T: StackValue> Wrapper<T>: Container { type Other = T; }
			func self_type(x: <Wrapper<i32> as Container>::SelfType) {}
			func item(x: <Wrapper<i32> as Container>::Item) {}
			func abstract_item<T: Container>(x: T::Item) {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("item", 0), TypeIndex::I32);
		let self_type = case.normalized_param("self_type", 0);
		assert!(matches!(
			case.sema.types.resolve(self_type),
			Type::Struct { type_args, .. } if case.sema.types.list(*type_args) == [TypeIndex::I32]
		));
		// Under its own bounds `T::Item` has no concrete value: it stays abstract.
		let abstract_item = case.normalized_param("abstract_item", 0);
		assert!(matches!(
			case.sema.types.resolve(abstract_item),
			Type::Alias { .. }
		));
	}

	#[test]
	fn bounded_associated_type_default_resolves_forward_type() {
		let mut case = TestCase::new(indoc! {"
			trait Marker {}
			trait Container { type Item: Marker = Later; }
			struct Later();
			struct Wrapper();
			impl Later: Marker {}
			impl Wrapper: Container {}
			func f(x: Wrapper::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let item = case.normalized_param("f", 0);
		assert!(matches!(
			case.sema.types.resolve(item),
			Type::Struct { struct_index, .. }
				if *struct_index == case.struct_index("Later")
		));
	}

	#[test]
	fn associated_type_default_cycle_is_diagnosed() {
		// The default means something only in an impl that inherits it, so the
		// impl owns the loop: reported once, at the impl, whether or not any
		// use reaches it. The use's type is kept as written and fails silently.
		const IMPL: &str = "impl Wrapper: Container {} ";
		for uses in [
			"",
			"func f(x: Wrapper::Item) {}",
			"func f(x: Wrapper::Item, y: Wrapper::Item) {}",
		] {
			let source = format!(
				"
			trait Container {{ type Item = Self::Item; }}
			struct Wrapper();
			{uses}
			{IMPL}
		"
			);
			let mut case = TestCase::new(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
			let target = {
				let start = source.find(IMPL).unwrap() + "impl ".len();
				start..start + "Wrapper".len()
			};
			assert_eq!(
				case.sema.diagnostics[0].labels[0].range, target,
				"{source}"
			);
			if uses.is_empty() {
				continue;
			}
			let signature = case.function_signature("f");
			let (frame, written) = (
				signature.generic_params,
				case.sema.types.list(signature.param_types)[0],
			);
			assert!(matches!(
				case.sema.types.resolve(written),
				Type::Alias { .. }
			));
			assert!(matches!(
				case.sema.normalize(
					&case.strings,
					case.sema.assumption_envs.normalized(frame),
					written,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues
				),
				Err(SolverError::Poisoned)
			));
		}
	}

	#[test]
	fn a_loop_through_an_equality_is_a_tautology_across_judgements() {
		// `V::B`'s value reaches `<W as Tr>::A as Tr2>::B`, which the declared
		// bound equates with `V::B` again. The loop passes through an equality,
		// so it restates itself and the projection stays abstract: no error,
		// although judging `V::B` reaches `V::B` again.
		const DECLS: &str = "
			trait Tr { type A: Tr2::{ B == <V as Tr2>::B }; }
			trait Tr2 { type B: StackValue; }
			struct W();
			struct V();
		";
		const VALUE: &str =
			"impl V: Tr2 { type B = <<W as Tr>::A as Tr2>::B; }";
		const OTHER: &str = "impl W: Tr { type A = V; }";
		const USE: &str = "func f(x: <V as Tr2>::B) {}";
		for items in [
			[OTHER, VALUE, ""],
			[VALUE, OTHER, ""],
			[USE, VALUE, OTHER],
			[VALUE, OTHER, USE],
		] {
			let source = format!("{DECLS}{}", items.join("\n"));
			let case = TestCase::new(&source);
			case.diagnostics().assert_none();
			assert!(
				case.sema.solver.verdicts.values().all(|value| !matches!(
					value,
					Verdict::Poisoned
						| Verdict::Overflowed
						| Verdict::Cyclic(_)
						| Verdict::Infinite
				)),
				"{source}"
			);
		}
	}

	#[test]
	fn a_type_with_no_parameter_is_normalized_once_for_every_scope() {
		// `P::Item` means `Q` whatever `f` and `g` assume, so both scopes'
		// requests are one, under the root.
		let mut case = TestCase::new(indoc! {"
                trait Container { type Item; }
                struct Q();
                struct P();
                impl P: Container { type Item = Q; }
                func f<T: Container>(x: P::Item) {}
                func g<U: Container::{ Item == Q }>(x: P::Item) {}
            "});
		case.diagnostics().assert_none();
		let q = case.normalized_param("f", 0);
		assert_eq!(case.normalized_param("g", 0), q);
		let projection = case.param_types("f")[0];
		assert_eq!(
			case.sema
				.types
				.list(case.function_signature("g").param_types)[0],
			projection
		);
		let entries = case
			.sema
			.solver
			.normalized
			.keys()
			.filter(|normalization| normalization.ty == projection)
			.count();
		// One per set of facts, not per scope: building the bodies reads
		// equalities and definitions, the checks read values as well.
		assert_eq!(entries, 2);
	}

	#[test]
	fn an_answer_given_while_unwinding_a_loop_is_not_cached() {
		// `T::A`'s value restates `T::A`, so normalizing `x` rolls back to its
		// frame. `W::B` is reached while unwinding and answers unreduced: that
		// answer holds only while the loop is open. From the top it is `u32`.
		let mut case = TestCase::new(
			"
				trait Tr { type A: StackValue; }
				trait Tr2 { type B; }
				struct W();
				impl W: Tr2 { type B = u32; }
				func f<T: Tr::{ A == (<T as Tr>::A, <W as Tr2>::B) }>(
					x: <T as Tr>::A,
					y: <W as Tr2>::B,
				) {}
			",
		);
		case.diagnostics().assert_none();
		let written = case.param_types("f")[0];
		assert_eq!(case.normalized_param("f", 0), written);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::U32);
	}

	#[test]
	fn a_nested_answer_that_read_no_open_frame_is_cached() {
		// The base `T::A` is normalized inside the outer projection's frame and
		// reads none of it, so its answer is cached for later requests.
		let case = TestCase::new(
			"
				trait Tr { type A: Tr + StackValue; }
				func f<T: Tr::{ A == V }, V: Tr + StackValue>(x: <<T as Tr>::A as Tr>::A) {}
			",
		);
		case.diagnostics().assert_none();
		let written = case.param_types("f")[0];
		let Some(Projection { base, .. }) = case.sema.types.projection(written)
		else {
			panic!("the parameter is a projection");
		};
		assert!(
			case.sema
				.solver
				.normalized
				.keys()
				.any(|normalization| normalization.ty == base)
		);
	}

	#[test]
	fn a_loop_entered_in_the_impls_own_scope_is_owned_by_its_first_value() {
		// The method's parameter is normalized in the impl's own scope, the scope
		// the values are judged in, so the same projection repeats across
		// judgements. The loop is still read from its owner.
		for method in [
			"func by_first(x: Self::First) {}",
			"func by_second(x: Self::Second) {}",
		] {
			let source = format!(
				"
			trait Pair {{ type First; type Second; }}
			struct Example();
			impl Example {{ }}
			impl Example: Pair {{
			    {method}
			    type First = Self::Second;
			    type Second = Self::First;
			}}
		"
			);
			let case = TestCase::new(&source);
			let first_value = {
				let from = source.find("type First =").unwrap();
				let start = from + source[from..].find("Self::Second").unwrap();
				start..start + "Self::Second".len()
			};
			let cycles: Vec<_> = case
				.sema
				.diagnostics
				.iter()
				.filter(|diagnostic| {
					diagnostic.code.as_deref()
						== Some(DiagnosticCode::CyclicAssociatedType.code())
				})
				.collect();
			assert_eq!(
				cycles.len(),
				1,
				"{source}\n{:?}",
				case.sema.diagnostics
			);
			assert_eq!(cycles[0].labels[0].range, first_value, "{source}");
		}
	}

	#[test]
	fn a_default_is_judged_per_impl() {
		// The same default loops in one impl and not in another: only the impl
		// that closes the loop reports it.
		let mut case = TestCase::new(indoc! {"
			trait Pair { type First = Self::Second; type Second; }
			struct Fine();
			struct Looping();
			impl Fine: Pair { type Second = i32; }
			impl Looping: Pair { type Second = Self::First; }
			func f(x: Fine::First) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
	}

	#[test]
	fn trait_impl_assoc_type_resolves_to_its_provided_value() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = i32; }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);

		let container = case.trait_index("Container");
		let target = ImplTarget::Struct(case.struct_index("Wrapper"));
		let &(_, impl_index) = case
			.sema
			.impl_dispatch
			.trait_candidates(target)
			.iter()
			.find(|&&(trait_index, _)| trait_index == container)
			.expect("Container is implemented for Wrapper");

		let impl_decl = &case.sema.decls.trait_impls[usize::from(impl_index)];
		let item_symbol = case
			.strings
			.get("Item")
			.expect("already interned from source");
		let &member_index = impl_decl
			.bindings
			.get(&item_symbol)
			.expect("impl provides `Item`");
		let MemberKind::AssociatedType(assoc_type_index) =
			impl_decl.members[usize::from(member_index)].kind
		else {
			panic!("expected `Item` to be an associated type");
		};

		let signature = case
			.sema
			.alias(assoc_type_index)
			.expect("impl's associated type value is resolved");
		assert_eq!(signature.value, Some(TypeIndex::I32));
		assert!(signature.bounds.is_empty());
	}

	#[test]
	fn concrete_member_lookup_preserves_value_overrides_and_defaults() {
		use crate::tir::members::{
			ApplicableMember, MemberLookup, TraitMemberSelection,
		};
		with_pending_core_signatures(
			indoc! {"
			trait Container { func overridden() {} func inherited() {} }
			struct Wrapper();
			impl Wrapper: Container { func overridden() {} type Extra = (); }
		pub trait Call { type Args; type Result; } pub trait Function: Call {}
		type u8;
		type u32;
		enum Bool(value: u8) { False = 0, True = 1 }
		struct Char(value: u32);
		"},
			|sema, builder| {
				builder.build(sema);
				let receiver = sema.types.intern_struct(StructIdx::new(0), &[]);
				let trait_index = TraitIdx::new(0);
				// The written impl, after its trait's members' synthetic ones.
				let impl_index = builder
					.entries
					.iter()
					.find_map(|entry| match entry.node {
						AstNodeRef::TraitImplBlock { block_index, .. } => {
							Some(block_index)
						}
						_ => None,
					})
					.unwrap();
				let file = sema.decls.file_id(sema.decls.traits[0].loc);
				let reference = SourceSpan::new(file, TextSpan::from(0..1));
				// Each name is written at a site of its own.
				for (at, name, overridden) in
					[(0, "overridden", true), (1, "inherited", false)]
				{
					let reference =
						SourceSpan::new(file, TextSpan::from(at..at + 1));
					let name = builder.strings.get(name).unwrap();
					let key = name;
					let MemberLookup::Found(member) = sema
						.resolve_applicable_member(
							builder.strings,
							AssumptionEnvIdx::ROOT,
							sema.decls
								.namespaces
								.package_scope(sema.decls.root_package),
							receiver,
							key,
						)
					else {
						panic!("expected value member")
					};
					let ApplicableMember::TraitImplMember {
						trait_index: actual_trait,
						impl_index: actual_impl,
						declaration,
						..
					} = member
					else {
						panic!("expected a concrete trait member")
					};
					assert_eq!(actual_trait, trait_index);
					assert_eq!(actual_impl, impl_index);
					let selection =
						sema.decls.select_trait_member(impl_index, declaration);
					let MemberKind::Function(actual) = selection.kind() else {
						panic!("expected function")
					};
					let expected = if overridden {
						let decl =
							&sema.decls.trait_impls[usize::from(impl_index)];
						assert!(matches!(
							selection,
							TraitMemberSelection::Impl(_)
						));
						decl.members[usize::from(decl.bindings[&key])].kind
					} else {
						let decl = &sema.decls.traits[0];
						assert!(matches!(
							selection,
							TraitMemberSelection::TraitDeclaration(_)
						));
						decl.members[usize::from(decl.bindings[&key])].kind
					};
					assert!(
						matches!(expected, MemberKind::Function(index) if index == actual)
					);
					let qualified = sema
						.resolve_trait_qualified_value(
							builder.strings,
							&mut Vec::new(),
							GenericFrameIdx::ROOT,
							receiver,
							trait_index,
							TypeList::EMPTY,
							Spanned {
								inner: name,
								span: reference.span,
							},
							reference.file_id,
						)
						.unwrap();
					assert!(
						matches!(qualified.selected_kind(&sema.decls), MemberKind::Function(index) if index == actual)
					);
					// The selected definition is what the written name means.
					assert_eq!(
						sema.resolutions.get(Site::Name(reference)),
						Some(Reference::Member(MemberKind::Function(actual)))
					);
				}
				// No declaration exists for this impl member, so it must not
				// become a projection with a provider index as its identity.
				assert!(matches!(
					sema.resolve_applicable_member(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						sema.decls
							.namespaces
							.package_scope(sema.decls.root_package),
						receiver,
						builder.strings.get("Extra").unwrap()
					),
					MemberLookup::NotFound
				));
				// Conformance reports it as no member of the trait.
				assert_eq!(
					sema.diagnostics
						.iter()
						.map(|diagnostic| diagnostic.code.as_deref())
						.collect::<Vec<_>>(),
					[Some(DiagnosticCode::NotATraitMember.code())]
				);
				let missing = builder.strings.get("Extra").unwrap();
				assert!(
					sema.resolve_trait_qualified_value(
						builder.strings,
						&mut Vec::new(),
						GenericFrameIdx::ROOT,
						receiver,
						trait_index,
						TypeList::EMPTY,
						Spanned {
							inner: missing,
							span: reference.span
						},
						reference.file_id,
					)
					.is_err()
				);
				assert_eq!(
					sema.diagnostics.last().unwrap().message,
					"`Extra` is not a member of trait `Container`"
				);
			},
		);
	}

	#[test]
	fn a_missing_impl_value_is_a_projection_without_a_value_reported_only_as_missing()
	 {
		for path in ["<Wrapper as Container>::Item", "Wrapper::Item"] {
			let mut case = TestCase::new(&format!(
				"
				trait Container {{ type Item; }}
				struct Wrapper();
				impl Wrapper: Container {{}}
				func f(x: {path}) {{}}
				func g(x: {path}) {{}}
			"
			));
			// The impl omits `Item`; reporting that belongs to impl conformance,
			// so neither the signatures nor the normalizer say anything more.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::IncompleteTraitImpl]);
			for name in ["f", "g"] {
				let signature = case.function_signature(name);
				let (frame, written) = (
					signature.generic_params,
					case.sema.types.list(signature.param_types)[0],
				);
				assert!(matches!(
					case.sema.types.resolve(written),
					Type::Alias { .. }
				));
				assert_eq!(
					case.sema.normalize(
						&case.strings,
						case.sema.assumption_envs.normalized(frame),
						written,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues
					),
					Err(SolverError::Poisoned)
				);
			}
		}
	}

	#[test]
	fn a_member_of_a_projection_with_no_value_needs_its_own_declaration() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container {}
			func f(x: <Wrapper>::Item::Next) {}
		"});
		// Selecting `Next` off the projection reads `Item`'s declared bounds,
		// which name no `Next`; the projection is not reduced to find one.
		// The impl leaving `Item` out is conformance's own report.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::IncompleteTraitImpl,
			DiagnosticCode::NotATraitMember,
		]);
		assert_eq!(case.param_types("f")[0], TypeIndex::ERROR);
	}

	#[test]
	fn memory_declaration_registers_a_synthetic_impl_with_a_checked_size() {
		let case = TestCase::core(indoc! {"
			type u32;
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);

		let DeclKind::Memory(memory_index) = case.resolve("heap") else {
			panic!("expected `heap` to be a memory");
		};

		let memory_trait = case.trait_index("Memory");
		let candidates = case
			.sema
			.impl_dispatch
			.trait_candidates(ImplTarget::Memory(memory_index));
		assert_eq!(candidates.len(), 1);
		assert_eq!(candidates[0].0, memory_trait);

		let memory_decl = &case.sema.decls.memories[usize::from(memory_index)];
		let size_signature = case
			.sema
			.alias(memory_decl.size_assoc_type_index)
			.expect("memory's Size value is resolved");
		assert_eq!(size_signature.value, Some(TypeIndex::U32));
	}

	#[test]
	fn memory_size_violating_pointer_size_is_diagnosed() {
		let case = TestCase::core(indoc! {"
			type u32;
			
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: Bool;
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);

		let DeclKind::Memory(memory_index) = case.resolve("heap") else {
			panic!("expected `heap` to be a memory");
		};
		let memory_decl = &case.sema.decls.memories[usize::from(memory_index)];
		let size_signature = case
			.sema
			.alias(memory_decl.size_assoc_type_index)
			.expect("memory's Size value is resolved");
		// The violation is diagnosed; the written `Bool` is kept.
		assert_eq!(size_signature.value, Some(TypeIndex::BOOL));
	}

	/// A failing typeset membership is one report: its supertraits are part of
	/// the typeset's contract, so they are not independently reported.
	#[test]
	fn memory_size_violating_a_typeset_reports_only_the_typeset_bound() {
		let case = TestCase::core(indoc! {"
			type u32;
			type u8;
			trait Add {}
			trait Div {}
			impl u32: Add {}
			impl u32: Div {}
			typeset PointerSize: Add + Div { u32 }
			trait Memory { type Size: PointerSize; }
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
			memory heap: Bool;
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		let message = &case.sema.diagnostics[0].message;
		assert!(
			message.contains("PointerSize"),
			"expected the typeset itself to be reported, got {message}"
		);
	}

	/// One report per written bound: a bound that lists two traits reports
	/// both when the type satisfies neither.
	#[test]
	fn a_bound_listing_two_traits_reports_each_written_bound() {
		let case = TestCase::core(indoc! {"
			type u32;
			type u8;
			trait Add {}
			trait Div {}
			trait Memory { type Size: Add + Div; }
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
			memory heap: Bool;
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		assert!(case.sema.diagnostics.iter().all(|d| d.code.as_deref()
			== Some(DiagnosticCode::TraitBoundViolation.code())));
	}

	#[test]
	fn global_declaration_registers_a_synthetic_impl_with_its_value_type() {
		let case = TestCase::core(indoc! {"
			type u32;
			trait Global { type Value; }
			global counter: u32 = 0;
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);

		let DeclKind::Global(global_index) = case.resolve("counter") else {
			panic!("expected `counter` to be a global");
		};

		let global_trait = case.trait_index("Global");
		let candidates = case
			.sema
			.impl_dispatch
			.trait_candidates(ImplTarget::Global(global_index));
		assert_eq!(candidates.len(), 1);
		assert_eq!(candidates[0].0, global_trait);

		let global_decl = &case.sema.decls.globals[usize::from(global_index)];
		assert!(global_decl.mut_trait_impl_index.is_none());
		let value_signature = case
			.sema
			.alias(global_decl.value_assoc_type_index)
			.expect("global's Value is resolved");
		assert_eq!(value_signature.value, Some(TypeIndex::U32));
	}

	#[test]
	fn mutable_global_also_registers_a_global_mut_impl() {
		let case = TestCase::core(indoc! {"
			type u32;
			trait Global { type Value; }
			trait GlobalMut: Global {}
			global mut counter: u32 = 0;
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);

		let DeclKind::Global(global_index) = case.resolve("counter") else {
			panic!("expected `counter` to be a global");
		};
		let global_mut_trait = case.trait_index("GlobalMut");
		let candidates = case
			.sema
			.impl_dispatch
			.trait_candidates(ImplTarget::Global(global_index));
		assert!(
			candidates.iter().any(|&(t, _)| t == global_mut_trait),
			"expected a `GlobalMut` impl to be registered too"
		);
	}

	#[test]
	fn global_without_a_type_annotation_is_diagnosed_and_falls_back_to_error() {
		let case = TestCase::new(indoc! {"
			trait Global { type Value; }
			global counter = 0;
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::MissingGlobalType.code())
		);

		let DeclKind::Global(global_index) = case.resolve("counter") else {
			panic!("expected `counter` to be a global");
		};
		let global_decl = &case.sema.decls.globals[usize::from(global_index)];
		let value_signature = case
			.sema
			.alias(global_decl.value_assoc_type_index)
			.expect("global's Value is resolved, even poisoned");
		assert_eq!(value_signature.value, Some(TypeIndex::ERROR));
	}

	#[test]
	fn imported_memory_registers_a_synthetic_impl_with_a_checked_size() {
		let case = TestCase::core(indoc! {r#"
			type u32;
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			import "env" as host {
				memory shared: u32;
			}
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"#});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Memory(memory_index) = case.resolve("host::shared")
		else {
			panic!("expected `host::shared` to be a memory");
		};
		let memory_trait = case.trait_index("Memory");
		let candidates = case
			.sema
			.impl_dispatch
			.trait_candidates(ImplTarget::Memory(memory_index));
		assert_eq!(candidates.len(), 1);
		assert_eq!(candidates[0].0, memory_trait);
		let memory_decl = &case.sema.decls.memories[usize::from(memory_index)];
		let size_signature = case
			.sema
			.alias(memory_decl.size_assoc_type_index)
			.expect("memory's Size value is resolved");
		assert_eq!(size_signature.value, Some(TypeIndex::U32));
	}

	#[test]
	fn import_signatures_resolve_sibling_memories_before_outer_bindings() {
		let mut case = TestCase::new(indoc! {r#"
			memory io: u64;
			import "host" as host {
				use super::*;
				func report(bytes: io::*[u8]) -> io::Size;
				global cursor: io::*u8;
				memory io: u32;
			}
			func expected(bytes: host::io::*[u8]) {}
			func cursor() -> host::io::*u8 { host::cursor.get() }
		"#});
		case.diagnostics().assert_none();
		assert_eq!(
			case.normalized_param("host::report", 0),
			case.normalized_param("expected", 0)
		);
		assert_eq!(case.normalized_return("host::report"), TypeIndex::U32);
	}

	#[test]
	fn import_signatures_resolve_an_earlier_sibling_memory() {
		let case = TestCase::new(indoc! {r#"
			import "host" as host {
				memory io: u32;
				func report(bytes: io::*[u8]);
			}
			func forward(bytes: host::io::*[u8]) { host::report(bytes); }
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_block_named_use_coexists_with_a_parent_glob() {
		let case = TestCase::new(indoc! {r#"
			struct Packet(value: u8);
			import "host" as host {
				use super::Packet;
				func send(packet: Packet);
			}
			use host::*;
			func forward(packet: Packet) { send(packet); }
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_block_grouped_uses_resolve_aliases() {
		let case = TestCase::new(indoc! {r#"
			struct Packet(value: u8);
			type Width = u32;
			import "host" as host {
				func send(packet: Message, size: Width);
				use super::{Packet as Message, Width};
			}
			func forward(packet: Packet) { host::send(packet, 1); }
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_block_glob_coexists_with_a_named_parent_import() {
		let case = TestCase::new(indoc! {r#"
			struct Packet(value: u8);
			import "host" as host {
				use super::*;
				func send(packet: Packet);
			}
			use host::send;
			func forward(packet: Packet) { send(packet); }
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_block_private_glob_is_not_reexported() {
		let case = TestCase::new(indoc! {r#"
			mod types { pub struct Message(); }
			import "host" as host { use super::types::*; }
			mod client { use super::host::*; func wrong(packet: Message) {} }
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::UndeclaredIdentifier);
	}

	#[test]
	fn import_block_private_alias_cannot_be_named_from_outside() {
		let case = TestCase::new(indoc! {r#"
			struct Packet();
			import "host" as host { use super::Packet as Message; func send(packet: Message); }
			func wrong(packet: host::Message) {}
		"#});
		case.diagnostics().assert_error(DiagnosticCode::PrivateItem);
	}

	#[test]
	fn import_block_named_reexport_exposes_a_public_type() {
		let case = TestCase::new(indoc! {r#"
			pub struct Packet(pub value: u8);
			import "host" as host { pub use super::Packet; }
			func round_trip(packet: host::Packet) -> Packet { packet }
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_block_grouped_reexports_preserve_aliases() {
		let case = TestCase::new(indoc! {r#"
			pub struct Packet(pub value: u8);
			pub type Width = u32;
			import "host" as host { pub use super::{Packet as Message, Width}; }
			func round_trip(packet: host::Message, width: host::Width) -> (Packet, u32) {
				(packet, width)
			}
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_block_public_glob_is_visible_to_a_client() {
		let case = TestCase::new(indoc! {r#"
			mod types { pub struct Packet(pub value: u8); }
			import "host" as host { pub use super::types::*; }
			mod client {
				use super::host::*;
				func round_trip(packet: Packet) -> super::types::Packet { packet }
			}
		"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn import_blocks_cannot_reexport_private_items() {
		let case = TestCase::new(indoc! {r#"
			struct Packet(pub value: u8);
			import "host" as host { pub use super::Packet; func send(packet: Packet); }
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::PrivateReexport);
	}

	#[test]
	fn import_block_private_glob_cycles_are_rejected() {
		let case = TestCase::new(indoc! {r#"
			use host::*;
			import "host" as host { use super::*; func send(); }
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::CyclicImport);
	}

	#[test]
	fn import_block_private_glob_cycles_are_rejected_when_the_parent_use_is_later()
	 {
		let case = TestCase::new(indoc! {r#"
			import "host" as host { use super::*; func send(); }
			use host::*;
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::CyclicImport);
	}

	#[test]
	fn import_block_public_glob_does_not_bypass_cycle_checks() {
		let case = TestCase::new(indoc! {r#"
			use host::*;
			import "host" as host { pub use super::*; func send(); }
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::CyclicImport);
	}

	#[test]
	fn import_signatures_reach_enclosing_types_through_scope_qualifiers() {
		let mut case = TestCase::new(indoc! {r#"
			struct Root();
			mod api {
				type Width = u32;
				struct Packet(value: u8);
				import "host" as host {
					func send(bytes: io::*[super::Packet], root: super::super::Root) -> io::Size;
					memory io: super::Width;
				}
				func forward(bytes: host::io::*[Packet], root: package::Root) -> u32 {
					host::send(bytes, root)
				}
			}
		"#});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_return("api::host::send"), TypeIndex::U32);
	}

	#[test]
	fn import_signatures_do_not_implicitly_inherit_enclosing_types() {
		let case = TestCase::new(indoc! {r#"
			struct Packet();
			import "host" as host { func send(packet: Packet); }
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::UndeclaredIdentifier);
	}

	#[test]
	fn import_signatures_do_not_make_siblings_visible_outside_the_block() {
		let case = TestCase::new(indoc! {r#"
			import "host" as host { memory io: u32; }
			func wrong(bytes: io::*[u8]) {}
		"#});
		case.diagnostics()
			.assert_error(DiagnosticCode::UndeclaredIdentifier);
	}

	#[test]
	fn imported_global_registers_a_synthetic_impl_with_its_value_type() {
		let case = TestCase::core(indoc! {r#"
			type u32;
			trait Global { type Value; }
			import "env" as host {
				global counter: u32;
			}
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"#});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Global(global_index) = case.resolve("host::counter")
		else {
			panic!("expected `host::counter` to be a global");
		};
		let global_trait = case.trait_index("Global");
		let candidates = case
			.sema
			.impl_dispatch
			.trait_candidates(ImplTarget::Global(global_index));
		assert_eq!(candidates.len(), 1);
		assert_eq!(candidates[0].0, global_trait);
		let global_decl = &case.sema.decls.globals[usize::from(global_index)];
		assert!(global_decl.mut_trait_impl_index.is_none());
		let value_signature = case
			.sema
			.alias(global_decl.value_assoc_type_index)
			.expect("global's Value is resolved");
		assert_eq!(value_signature.value, Some(TypeIndex::U32));
	}

	#[test]
	fn imported_mutable_global_also_registers_a_global_mut_impl() {
		let case = TestCase::core(indoc! {r#"
			type u32;
			trait Global { type Value; }
			trait GlobalMut: Global {}
			import "env" as host {
				global mut counter: u32;
			}
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"#});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Global(global_index) = case.resolve("host::counter")
		else {
			panic!("expected `host::counter` to be a global");
		};
		let global_mut_trait = case.trait_index("GlobalMut");
		let candidates = case
			.sema
			.impl_dispatch
			.trait_candidates(ImplTarget::Global(global_index));
		assert!(
			candidates.iter().any(|&(t, _)| t == global_mut_trait),
			"expected a `GlobalMut` impl to be registered too"
		);
	}

	#[test]
	fn imported_function_resolves_its_parameter_and_return_types() {
		let case = TestCase::new(indoc! {r#"
			import "env" as host {
				func log(value: u32) -> u32;
			}
		"#});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Function(function_index) = case.resolve("host::log")
		else {
			panic!("expected `host::log` to be a function");
		};
		let signature = &case.sema.functions[usize::from(function_index)];
		assert_eq!(
			case.sema.types.list(signature.param_types),
			[TypeIndex::U32]
		);
		assert_eq!(signature.return_type, TypeIndex::U32);
	}

	#[test]
	fn pointer_type_resolves_through_its_memory_tag() {
		let case = TestCase::new(indoc! {"
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			func f(x: heap::*u32);
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Function(function_index) = case.resolve("f") else {
			panic!("expected `f` to be a function");
		};
		let DeclKind::Memory(memory_index) = case.resolve("heap") else {
			panic!("expected `heap` to be a memory");
		};
		let signature = &case.sema.functions[usize::from(function_index)];
		let &[param_type] = case.sema.types.list(signature.param_types) else {
			panic!("expected exactly one parameter");
		};
		let Type::Pointer { to, memory } = case.sema.types.resolve(param_type)
		else {
			panic!("expected `x` to resolve to a pointer type");
		};
		assert_eq!(*to, TypeIndex::U32);
		assert!(matches!(
			case.sema.types.resolve(*memory),
			Type::Memory { memory_index: found, .. } if *found == memory_index
		));
	}

	#[test]
	fn pointer_type_without_a_memory_is_diagnosed_with_no_memory_declared() {
		let case = TestCase::new(indoc! {"
			func f(x: *u32);
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::PointerWithoutMemory]);
		let DeclKind::Function(function_index) = case.resolve("f") else {
			panic!("expected `f` to be a function");
		};
		let signature = &case.sema.functions[usize::from(function_index)];
		assert_eq!(
			case.sema.types.list(signature.param_types),
			[TypeIndex::ERROR]
		);
	}

	#[test]
	fn pointer_type_without_a_memory_is_diagnosed_even_with_one_memory() {
		// A sole declared memory is not taken as the default: the memory is
		// always written.
		let case = TestCase::new(indoc! {"
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			func f(x: *u32, y: *[u32], z: *[u32; 2]);
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PointerWithoutMemory,
			DiagnosticCode::PointerWithoutMemory,
			DiagnosticCode::PointerWithoutMemory,
		]);
	}

	#[test]
	fn pointer_type_without_a_memory_is_diagnosed_with_several_memories() {
		let case = TestCase::new(indoc! {"
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			memory heap2: u32;
			func f(x: *u32);
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::PointerWithoutMemory]);
	}

	#[test]
	fn slice_and_array_types_resolve_through_their_memory_tag() {
		let case = TestCase::new(indoc! {"
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			func f(s: heap::*[u32], a: heap::*[u32; 4]);
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Function(function_index) = case.resolve("f") else {
			panic!("expected `f` to be a function");
		};
		let DeclKind::Memory(memory_index) = case.resolve("heap") else {
			panic!("expected `heap` to be a memory");
		};
		let signature = &case.sema.functions[usize::from(function_index)];
		let &[slice_type, array_type] =
			case.sema.types.list(signature.param_types)
		else {
			panic!("expected exactly two parameters");
		};
		let &Type::Pointer { to, memory } = case.sema.types.resolve(slice_type)
		else {
			panic!("expected `s` to resolve to a pointer");
		};
		assert_eq!(
			case.sema.types.resolve(to),
			&Type::Slice { of: TypeIndex::U32 }
		);
		assert!(matches!(
			case.sema.types.resolve(memory),
			Type::Memory { memory_index: found, .. } if *found == memory_index
		));
		let &Type::Pointer { to, memory } = case.sema.types.resolve(array_type)
		else {
			panic!("expected `a` to resolve to a pointer");
		};
		let Type::Array { of, length } = *case.sema.types.resolve(to) else {
			panic!("expected `a` to point at an array");
		};
		assert_eq!(of, TypeIndex::U32);
		assert_eq!(case.sema.types.resolve(length), &Type::value(4));
		assert!(matches!(
			case.sema.types.resolve(memory),
			Type::Memory { memory_index: found, .. } if *found == memory_index
		));
	}

	#[test]
	fn memory_tagged_pointer_resolves_the_explicit_memory_despite_ambiguity() {
		let case = TestCase::new(indoc! {"
			typeset PointerSize { u32 }
			trait Memory { type Size: PointerSize; }
			memory heap: u32;
			memory heap2: u32;
			func f(x: heap2::*u32);
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let DeclKind::Function(function_index) = case.resolve("f") else {
			panic!("expected `f` to be a function");
		};
		let DeclKind::Memory(heap2_index) = case.resolve("heap2") else {
			panic!("expected `heap2` to be a memory");
		};
		let signature = &case.sema.functions[usize::from(function_index)];
		let &[param_type] = case.sema.types.list(signature.param_types) else {
			panic!("expected exactly one parameter");
		};
		let Type::Pointer { memory, .. } = case.sema.types.resolve(param_type)
		else {
			panic!("expected `x` to resolve to a pointer type");
		};
		assert!(matches!(
			case.sema.types.resolve(*memory),
			Type::Memory { memory_index: found, .. } if *found == heap2_index
		));
	}

	#[test]
	fn memory_tag_naming_a_non_memory_preserves_the_pointer() {
		let case = TestCase::new(indoc! {"
            trait Memory {}
            struct Foo();

            func f(x: Foo::*u32) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		// The violation is diagnosed; the written pointer, tag included, is kept.
		let Type::Pointer { to, memory, .. } =
			case.sema.types.resolve(case.param_types("f")[0])
		else {
			panic!("expected a pointer");
		};
		assert_eq!(*to, TypeIndex::U32);
		assert!(matches!(
			case.sema.types.resolve(*memory),
			Type::Struct { struct_index, .. } if *struct_index == case.struct_index("Foo")
		));
	}

	#[test]
	fn memory_tag_accepts_generic_memory_for_pointers_slices_and_arrays() {
		let case = TestCase::new(indoc! {"
            func test<M: Memory>(
                value: M,
                ptr: M::*u8,
                slice: M::*[u8],
                array: M::*[u8; 4],
            ) {}
        "});
		case.diagnostics().assert_none();
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
		let Type::Pointer { to: slice, .. } =
			*case.sema.types.resolve(params[2])
		else {
			panic!("expected a pointer");
		};
		assert_eq!(
			case.sema.types.resolve(slice),
			&Type::Slice { of: TypeIndex::U8 }
		);
		assert_eq!(
			case.sema.types.resolve(params[2]),
			&Type::Pointer {
				to: slice,
				memory: params[0],
			}
		);
		let Type::Pointer { to: array, .. } =
			*case.sema.types.resolve(params[3])
		else {
			panic!("expected a pointer");
		};
		let Type::Array { length, .. } = *case.sema.types.resolve(array) else {
			panic!("expected an array");
		};
		assert_eq!(case.sema.types.resolve(length), &Type::value(4));
		assert_eq!(
			case.sema.types.resolve(params[3]),
			&Type::Pointer {
				to: array,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_requires_a_bound_and_accepts_a_memory_supertrait() {
		let case = TestCase::new(indoc! {"
            trait SpecialMemory: Memory {}

            func unbounded<M: StackValue>(value: M, ptr: M::*u8) {}

            func inherited<M: SpecialMemory>(value: M, ptr: M::*u8) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let params = &case
			.sema
			.types
			.list(case.function_signature("unbounded").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::GenericParam { .. }
		));
		// `M` is not a memory: diagnosed, and the written tag is kept.
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
		let params = &case
			.sema
			.types
			.list(case.function_signature("inherited").param_types);
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_accepts_a_generic_associated_type_bounded_by_memory() {
		let case = TestCase::new(indoc! {"
            trait Container {
                type Mem: Memory;
            }

            func test<T: Container>(value: T::Mem, ptr: T::Mem::*u8) {}
        "});
		case.diagnostics().assert_none();
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::Alias { .. }
		));
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_accepts_self_with_a_memory_supertrait() {
		let case = TestCase::new(indoc! {"
            trait Tagged: Memory {
                func test(value: Self, ptr: Self::*u8);
            }
        "});
		case.diagnostics().assert_none();
		let params = &case
			.sema
			.types
			.list(case.trait_function_signature("Tagged", "test").param_types);
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_accepts_concrete_associated_types() {
		let mut case = TestCase::new(indoc! {"
            memory heap: u32;

            trait Container {
                type Mem: Memory;
            }

            struct Holder();

            impl Holder: Container {
                type Mem = heap;
            }

            func direct(ptr: heap::*u8) {}

            func associated(value: Holder::Mem, ptr: Holder::Mem::*u8) {}
        "});
		case.diagnostics().assert_none();
		let params = &case
			.sema
			.types
			.list(case.function_signature("associated").param_types);
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
		// Written differently, the same memory once normalized.
		let associated = case.normalized_param("associated", 1);
		assert_eq!(case.normalized_param("direct", 0), associated);
	}

	#[test]
	fn a_memory_tag_that_is_no_memory_is_diagnosed_and_kept() {
		let case = TestCase::new(indoc! {"
            struct Heap<M>();

            func unbounded<M>(ptr: Heap<M>::*u8) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		// `Heap<M>` is no memory: diagnosed, tag kept.
		let Type::Pointer { memory, .. } = case.sema.types.resolve(
			case.sema
				.types
				.list(case.function_signature("unbounded").param_types)[0],
		) else {
			panic!("expected a pointer");
		};
		assert!(matches!(
			case.sema.types.resolve(*memory),
			Type::Struct { struct_index, type_args }
				if *struct_index == case.struct_index("Heap") && type_args.len() == 1
		));
	}

	#[test]
	fn memory_tag_accepts_an_alias_to_a_concrete_memory() {
		let case = TestCase::new(indoc! {"

            typeset PointerSize {
                u32,
            }

            trait Memory {
                type Size: PointerSize;
            }

            memory heap: u32;
            type Alias = heap;

            func test(value: Alias, ptr: Alias::*u8) {}
        "});
		case.diagnostics().assert_none();
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::Memory { .. }
		));
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_respects_generic_parameter_shadowing() {
		let case = TestCase::new(indoc! {"

            typeset PointerSize {
                u32,
            }

            trait Memory {
                type Size: PointerSize;
            }

            memory M: u32;

            func test<M: StackValue>(value: M, ptr: M::*u8) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::GenericParam { .. }
		));
		// The parameter `M` shadows the memory `M`, so it must itself be a
		// memory: diagnosed, and the written tag (the parameter) is kept.
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_resolves_trailing_segments_after_a_concrete_memory() {
		let case = TestCase::new(indoc! {"

            typeset PointerSize {
                u32,
            }

            trait Memory {
                type Size: PointerSize;
            }

            memory heap: u32;

            func test(ptr: heap::Missing::*u8) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::NotATraitMember]);
		assert_eq!(
			case.sema.types.resolve(
				case.sema
					.types
					.list(case.function_signature("test").param_types)[0]
			),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: TypeIndex::ERROR,
			}
		);
	}

	#[test]
	fn memory_tag_failure_preserves_a_valid_projection_in_other_positions() {
		let case = TestCase::new(indoc! {"
            trait Memory {}

            trait Container {
                type Mem: StackValue;
            }

            func test<T: Container>(value: T::Mem, ptr: T::Mem::*u8) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::Alias { .. }
		));
		// `T::Mem` is not a memory: diagnosed, and the written tag is kept.
		assert_eq!(
			case.sema.types.resolve(params[1]),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: params[0],
			}
		);
	}

	#[test]
	fn memory_tag_membership_waits_for_associated_equalities() {
		let mut case = TestCase::new(indoc! {"
            memory heap: u32;

            trait Container {
                type Item;
            }

            func test<
                T: Container::{ Item == U::Item::*u8 },
                U: Container::{ Item == heap },
            >(ptr: T::Item) {}
        "});
		case.diagnostics().assert_none();
		// `T::Item` means a pointer tagged with `U::Item`, which `U`'s equality
		// makes `heap`, a memory.
		let DeclKind::Memory(memory_index) = case.resolve("heap") else {
			panic!("expected `heap` to be a memory");
		};
		let memory = case.sema.types.intern_memory(memory_index, &[]);
		let ptr = case.normalized_param("test", 0);
		assert_eq!(
			case.sema.types.resolve(ptr),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory,
			}
		);
	}

	#[test]
	fn memory_tag_deferred_failure_preserves_the_pointer_and_ordinary_subject()
	{
		let mut case = TestCase::new(indoc! {"
            trait Memory {}

            trait Container {
                type Item;
            }

            func test<
                T: Container::{ Item == U::Item::*u8 },
                U: Container::{ Item == u32 },
            >(value: U::Item, ptr: T::Item) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		// `u32` is not a memory here: diagnosed once, at the written tag. The
		// ordinary subject and the pointer both keep their meaning.
		assert_eq!(case.normalized_param("test", 0), TypeIndex::U32);
		let ptr = case.normalized_param("test", 1);
		assert_eq!(
			case.sema.types.resolve(ptr),
			&Type::Pointer {
				to: TypeIndex::U8,
				memory: TypeIndex::U32,
			}
		);
	}

	#[test]
	fn memory_tag_with_a_failed_projection_preserves_the_pointer() {
		let case = TestCase::new(indoc! {"
            trait Container {
                type Item;
            }

            trait Project {
                type Output: Memory;
            }

            func test<
                T: Container::{ Item == <U as Project>::Output },
                U: StackValue,
            >(value: U, ptr: T::Item::*u8) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::GenericParam { .. }
		));
		// `<U as Project>::Output` needs `U: Project`, diagnosed at that path.
		// The tag is kept as written. Its own `Memory` membership holds through
		// `Project::Output: Memory`, so only the one requirement is reported.
		let Type::Pointer { memory, .. } = case.sema.types.resolve(params[1])
		else {
			panic!("expected a pointer");
		};
		assert!(matches!(
			case.sema.types.resolve(*memory),
			Type::Alias { .. }
		));
	}

	#[test]
	fn memory_tag_deferred_projection_failure_preserves_its_surrounding_pointer()
	 {
		let mut case = TestCase::new(indoc! {"
            trait Container {
                type Item;
            }

            trait Project {
                type Output: Memory;
            }

            func test<
                T: Container::{ Item == V::Item::*u8 },
                V: Container::{ Item == <U as Project>::Output },
                U: StackValue,
            >(value: U, ptr: T::Item) {}
        "});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let params = &case
			.sema
			.types
			.list(case.function_signature("test").param_types);
		assert!(matches!(
			case.sema.types.resolve(params[0]),
			Type::GenericParam { .. }
		));
		// `ptr` is written as `T::Item`: a pointer tagged with `V::Item`, which
		// is `<U as Project>::Output`. `U: Project` is unsatisfied and reported
		// once, at that path, but the projection stays abstract, so the pointer
		// keeps its shape.
		assert!(matches!(
			case.sema.types.resolve(params[1]),
			Type::Alias { .. }
		));
		let ptr = case.normalized_param("test", 1);
		let Type::Pointer { to, memory, .. } = case.sema.types.resolve(ptr)
		else {
			panic!("expected a pointer");
		};
		assert_eq!(*to, TypeIndex::U8);
		assert!(matches!(
			case.sema.types.resolve(*memory),
			Type::Alias { .. }
		));
	}

	#[test]
	fn a_trait_associated_type_bound_resolves_to_the_named_traits() {
		let case = TestCase::new(indoc! {"
			trait Bound1 {}
			trait Bound2 {}
			trait Container { type Item: Bound1 + Bound2; }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let bounds = &case.assoc_type_signature("Container", "Item").bounds;
		assert_eq!(bounds.len(), 2);
		assert_eq!(
			case.sema.source_clauses.get(bounds[0]).trait_index,
			case.trait_index("Bound1")
		);
		assert_eq!(
			case.sema.source_clauses.get(bounds[1]).trait_index,
			case.trait_index("Bound2")
		);
	}

	#[test]
	fn an_untyped_self_param_resolves_to_the_traits_own_self() {
		let case = TestCase::new(
			"trait Foo: StackValue { func get(self: Self) -> Self; } ",
		);

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.trait_function_signature("Foo", "get");
		assert_eq!(case.sema.types.list(sig.param_types).len(), 1);
		assert_eq!(
			case.sema.types.list(sig.param_types)[0],
			sig.return_type,
			"`self`'s type and a written `Self` return type should be the \
			 exact same GenericParam"
		);
	}

	#[test]
	fn an_untyped_self_param_resolves_to_the_impls_own_concrete_target() {
		let case = TestCase::new(indoc! {"
			struct S();
			impl S { func get(self: Self) -> Self { self } }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.inherent_function_signature("S", "get");
		assert_eq!(case.sema.types.list(sig.param_types).len(), 1);
		assert_eq!(
			case.sema.types.list(sig.param_types)[0],
			sig.return_type,
			"`self` and a written `Self` return type should both resolve to \
			 the impl's own concrete target"
		);
		assert!(
			matches!(
				case.sema
					.types
					.resolve(case.sema.types.list(sig.param_types)[0]),
				Type::Struct { .. }
			),
			"an inherent impl's `self` is a concrete type, not an abstract \
			 GenericParam"
		);
	}

	#[test]
	fn an_inherent_impl_const_resolves_its_declared_type() {
		let case = TestCase::new(indoc! {"
			struct S();
			impl S { const X: i32 = 0; }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.inherent_const_signature("S", "X");
		assert_eq!(sig.ty, TypeIndex::I32);
	}

	#[test]
	fn trait_impl_methods_and_associated_functions_use_the_concrete_self_type()
	{
		let case = TestCase::new(indoc! {"
			trait Service: StackValue {
				func get(self: Self) -> Self;
				func make(x: Self) -> Self;
			}
			struct S();
			impl S: Service {
				func get(self: Self) -> Self { self }
				func make(x: Self) -> Self { x }
			}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let impl_index = case.trait_impl_index("S", "Service");
		let header = case.sema.trait_impls[usize::from(impl_index)]
			.as_ref()
			.unwrap();
		for name in ["get", "make"] {
			let signature =
				case.trait_impl_function_signature("S", "Service", name);
			assert_eq!(
				case.sema.types.list(signature.param_types),
				[header.target]
			);
			assert_eq!(signature.return_type, header.target);
			assert_eq!(signature.generic_params, header.generic_params);
		}
	}

	#[test]
	fn trait_impl_member_generics_inherit_the_impl_scope_and_allow_shadowing() {
		let case = TestCase::new(indoc! {"
			typeset Number: StackValue { i32 }
			trait Service: StackValue {
				type Item: StackValue;
				func get<U: StackValue>(self: Self, x: Self::Item, y: U) -> Self;
				func shadow<T: StackValue>(self: Self, x: T) -> Self;
				const VALUE: Self::Item;
			}
			struct Wrap<T>();
			impl<T: Number> Wrap<T>: Service {
				type Item = T;
				func get<U: StackValue>(self: Self, x: T, y: U) -> Self { self }
				func shadow<T: StackValue>(self: Self, x: T) -> Self { self }
				const VALUE: T = 0;
			}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let impl_index = case.trait_impl_index("Wrap", "Service");
		let header = case.sema.trait_impls[usize::from(impl_index)]
			.as_ref()
			.unwrap();
		let outer =
			case.sema.generic_frames.param_types(header.generic_params)[0];
		let get = case.trait_impl_function_signature("Wrap", "Service", "get");
		assert_eq!(case.sema.types.list(get.param_types)[0], header.target);
		assert_eq!(case.sema.types.list(get.param_types)[1], outer);
		assert_eq!(
			case.sema.types.list(get.param_types)[2],
			case.sema.generic_frames.param_types(get.generic_params)[0]
		);
		assert_eq!(get.return_type, header.target);
		assert_eq!(
			case.sema.generic_frames.parent(get.generic_params),
			Some(header.generic_params)
		);
		let shadow =
			case.trait_impl_function_signature("Wrap", "Service", "shadow");
		assert_ne!(case.sema.types.list(shadow.param_types)[1], outer);
		assert_eq!(case.sema.types.list(shadow.param_types)[0], header.target);
		assert_eq!(shadow.return_type, header.target);
		assert_eq!(
			case.trait_impl_const_signature("Wrap", "Service", "VALUE")
				.ty,
			outer
		);
	}

	#[test]
	fn trait_impl_member_checks_use_enclosing_and_local_assumptions() {
		let mut case = TestCase::new(indoc! {"
			trait Marker {}
			impl i32: Marker {}
			trait Container { type Item; }
			struct Need<T: Marker>();
			trait Service: StackValue {
				type Item: Marker;
				func get<U: Container::{ Item == i32 }>(self: Self, x: Need<Self::Item>, y: Need<U::Item>);
			}
			struct Wrap<T>();
			impl<T: Marker> Wrap<T>: Service {
				type Item = T;
				func get<U: Container::{ Item == i32 }>(self: Self, x: Need<T>, y: Need<U::Item>) {}
			}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let signature =
			case.trait_impl_function_signature("Wrap", "Service", "get");
		let (frame, written, return_type) = (
			signature.generic_params,
			case.sema.types.list(signature.param_types)[2],
			signature.return_type,
		);
		// Stored as `Need<U::Item>`; under the method's own `Item = i32` that
		// is `Need<i32>`.
		let ty = case.normalized(frame, written);
		let Type::Struct { type_args, .. } = case.sema.types.resolve(ty) else {
			panic!("expected Need<i32>");
		};
		assert_eq!(case.sema.types.list(*type_args), [TypeIndex::I32]);
		assert_eq!(return_type, TypeIndex::UNIT);
	}

	#[test]
	fn trait_impl_methods_complete_checks_from_forward_associated_equalities() {
		let mut case = TestCase::new(indoc! {"
			trait Marker {}
			impl i32: Marker {}
			struct Need<T: Marker>();
			trait Container { type A; type B; }
			trait Service: StackValue {
				func get<U: Container::{ A == Need<U::B>, B == i32 }>(self: Self, x: U::A);
			}
			struct S();
			impl S: Service {
				func get<U: Container::{ A == Need<U::B>, B == i32 }>(self: Self, x: U::A) {}
			}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let signature =
			case.trait_impl_function_signature("S", "Service", "get");
		let (frame, written) = (
			signature.generic_params,
			case.sema.types.list(signature.param_types)[1],
		);
		// `U::A` is `Need<U::B>` and `U::B` is `i32`, in either written order.
		let ty = case.normalized(frame, written);
		let Type::Struct { type_args, .. } = case.sema.types.resolve(ty) else {
			panic!("expected Need<i32>");
		};
		assert_eq!(case.sema.types.list(*type_args), [TypeIndex::I32]);
	}

	#[test]
	fn trait_impl_member_signatures_recover_from_failed_generic_requirements() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			struct Need<T: Marker>();
			trait Service: StackValue { func get(self: Self, x: i32); const VALUE: i32; }
			struct S();
			impl S: Service {
				func get(self: Self, x: Need<i32>) {}
				const VALUE: Need<i32> = Need();
			}
		"});
		// Both annotations, and the construction, which proves its own
		// instantiation as every use does. The types are kept as written, so
		// conformance reports that they are not the trait's.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplSignatureMismatch,
			DiagnosticCode::TraitImplConstTypeMismatch,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		let signature =
			case.trait_impl_function_signature("S", "Service", "get");
		let constant = case.trait_impl_const_signature("S", "Service", "VALUE");
		for ty in [case.sema.types.list(signature.param_types)[1], constant.ty]
		{
			let Type::Struct { type_args, .. } = case.sema.types.resolve(ty)
			else {
				panic!("expected Need<i32>");
			};
			// Each written site reports its own violation; the type is kept.
			assert_eq!(case.sema.types.list(*type_args), [TypeIndex::I32]);
		}
	}

	#[test]
	fn trait_impl_constants_normalize_associated_types_declared_after_them() {
		let mut case = TestCase::new(indoc! {"
			trait Service { type Item; const VALUE: Self::Item; }
			struct S();
			impl S: Service {
				const VALUE: Self::Item = 0;
				type Item = i32;
			}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		// Stored as `Self::Item`, declared after the constant; it means `i32`.
		let written =
			case.trait_impl_const_signature("S", "Service", "VALUE").ty;
		assert_eq!(
			case.normalized(GenericFrameIdx::ROOT, written),
			TypeIndex::I32
		);
	}

	#[test]
	fn impl_constants_require_explicit_type_annotations() {
		let case = TestCase::new(indoc! {"
			trait Service { const VALUE: i32; }
			struct S();
			impl S: Service { const VALUE = 0; }
			impl S { const OTHER = 0; }
		"});
		assert_eq!(
			case.sema.diagnostics.len(),
			2,
			"{:?}",
			case.sema.diagnostics
		);
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(
				diagnostic.code.as_deref(),
				Some(DiagnosticCode::MissingConstantType.code())
			);
		}
		assert_eq!(
			case.trait_impl_const_signature("S", "Service", "VALUE").ty,
			TypeIndex::ERROR
		);
		assert_eq!(
			case.inherent_const_signature("S", "OTHER").ty,
			TypeIndex::ERROR
		);
	}

	#[test]
	fn invalid_trait_impl_member_annotations_are_diagnosed_without_panicking() {
		let case = TestCase::new(indoc! {"
			trait Service: StackValue {
				func get(self: Self, x: i32, y: i32) -> i32;
				const VALUE: i32;
			}
			struct S();
			impl S: Service {
				func get(self: Self, a: x, y: _) -> _ {}
				const VALUE: _ = 0;
			}
		"});
		assert_eq!(
			case.sema.diagnostics.len(),
			4,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema
				.diagnostics
				.iter()
				.filter(|d| d.code.as_deref()
					== Some(DiagnosticCode::UndeclaredIdentifier.code()))
				.count(),
			1,
			"`x` alone is a type"
		);
		assert_eq!(
			case.sema
				.diagnostics
				.iter()
				.filter(|d| d.code.as_deref()
					== Some(DiagnosticCode::InferOutsideBody.code()))
				.count(),
			3
		);
		let signature =
			case.trait_impl_function_signature("S", "Service", "get");
		assert_eq!(
			&case.sema.types.list(signature.param_types)[1..],
			[TypeIndex::ERROR, TypeIndex::ERROR]
		);
		assert_eq!(signature.return_type, TypeIndex::ERROR);
		assert_eq!(
			case.trait_impl_const_signature("S", "Service", "VALUE").ty,
			TypeIndex::ERROR
		);
	}

	#[test]
	fn trait_impl_member_requests_force_the_parent_header() {
		for method_first in [false, true] {
			with_pending_signatures(
				indoc! {"
				trait Service: StackValue { func get(self: Self) -> Self; const VALUE: i32; }
				struct S();
				impl S: Service { func get(self: Self) -> Self { self } const VALUE: i32 = 0; }
			"},
				|sema, builder| {
					let decl =
						sema.decls
							.structs
							.iter()
							.find(|decl| {
								builder.strings.resolve(
									sema.decls.item(decl.loc).name.inner,
								) == Some("S")
							})
							.unwrap()
							.loc;
					let file_id = sema.decls.file_id(decl);
					let member = builder
						.entries
						.iter()
						.find(|entry| {
							if entry.file_id != file_id {
								return false;
							}
							if method_first {
								matches!(
									entry.node,
									AstNodeRef::TraitImplFunction { .. }
								)
							} else {
								matches!(
									entry.node,
									AstNodeRef::TraitImplConstant { .. }
								)
							}
						})
						.unwrap();
					let id = member.node.query();
					let impl_index = usize::from(
						builder
							.entries
							.iter()
							.filter(|entry| entry.file_id == file_id)
							.find_map(|entry| match entry.node {
								AstNodeRef::TraitImplBlock {
									block_index,
									..
								} => Some(block_index),
								_ => None,
							})
							.unwrap(),
					);
					assert!(sema.trait_impls[impl_index].is_none());
					assert!(matches!(
						builder.ensure_signature(
							sema,
							QueryInfo {
								query: id,
								requested_at: None
							}
						),
						SignatureStatus::Available(_)
					));
					assert!(sema.trait_impls[impl_index].is_some());
					for entry in builder.entries {
						let _ = builder.ensure_signature(
							sema,
							QueryInfo {
								query: entry.node.query(),
								requested_at: None,
							},
						);
					}
					assert!(
						sema.diagnostics.is_empty(),
						"{:?}",
						sema.diagnostics
					);
					builder.check_declarations(sema);
				},
			);
		}
	}

	#[test]
	fn a_trait_functions_own_generic_param_is_distinct_from_self() {
		let case = TestCase::new(
			"trait Foo: StackValue { func get<T: StackValue>(self: Self, x: T) -> T; } ",
		);

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.trait_function_signature("Foo", "get");
		assert_eq!(case.sema.types.list(sig.param_types).len(), 2);
		assert_eq!(
			case.sema.types.list(sig.param_types)[1],
			sig.return_type,
			"the param `x: T` and the `-> T` return type should share one GenericParam"
		);
		assert_ne!(
			case.sema.types.list(sig.param_types)[0],
			case.sema.types.list(sig.param_types)[1],
			"`self` (Self) and `x` (T) must resolve to different TypeParams"
		);
	}

	#[test]
	fn associated_type_signatures_keep_definition_indices_when_resolved_out_of_order()
	 {
		let source = indoc! {"
			type i32;
			
			trait Result { type Value; const FLAG: Bool; }
			trait Source { type Value; }
			trait Container {
				type First: Result::{ Value == Self::Second::Value };
				type Second: Source;
				const COUNT: i32;
			}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"};
		let case = TestCase::core(source);
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);

		// Resolving First's bound forces Second before First finishes.
		for (name, expected_trait) in
			[("First", "Result"), ("Second", "Source")]
		{
			let signature = case.assoc_type_signature("Container", name);
			assert_eq!(signature.bounds.len(), 1);
			assert_eq!(
				case.sema
					.source_clauses
					.get(signature.bounds[0])
					.trait_index,
				case.trait_index(expected_trait),
			);
		}
		assert_eq!(case.sema.aliases.len(), case.sema.decls.aliases.len());
		assert_eq!(case.sema.constants.len(), case.sema.decls.constants.len());
		assert_eq!(
			case.trait_const_signature("Result", "FLAG").ty,
			TypeIndex::BOOL
		);
		assert_eq!(
			case.trait_const_signature("Container", "COUNT").ty,
			TypeIndex::I32
		);
		with_pending_core_signatures(source, |sema, builder| {
			builder.build(sema);
			for index in 0..sema.decls.aliases.len() {
				let query = SignatureQuery::Alias(AliasIdx::new(index as u32));
				assert!(matches!(
					builder.signature_location(query),
					SignatureLocation::Alias(found) if usize::from(found) == index
				));
			}
			for index in 0..sema.decls.constants.len() {
				let query = SignatureQuery::Const(ConstIdx::new(index as u32));
				assert!(matches!(
					builder.signature_location(query),
					SignatureLocation::Constant(found) if usize::from(found) == index
				));
			}
		});
	}

	#[test]
	fn a_trait_const_resolves_its_declared_type() {
		let case = TestCase::new("trait Foo { const X: i32; }");

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.trait_const_signature("Foo", "X").ty, TypeIndex::I32);
	}

	#[test]
	fn a_trait_consts_type_can_reference_self() {
		let case = TestCase::new(indoc! {"
			trait Foo: StackValue {
				const X: Self;
				func get(self: Self) -> Self;
			}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.trait_const_signature("Foo", "X").ty,
			case.trait_function_signature("Foo", "get").return_type,
			"`const X: Self` and `func get(self: Self) -> Self` should resolve to \
			 the same GenericParam"
		);
	}

	#[test]
	fn a_trait_associated_type_bound_to_a_non_trait_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			struct S();
			trait Container { type Item: S; }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotATraitBound.code())
		);
		assert!(
			case.assoc_type_signature("Container", "Item")
				.bounds
				.is_empty()
		);
	}

	#[test]
	fn a_where_binding_resolves_an_equals_assoc_type_to_a_concrete_type() {
		let case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			func f<Mem: Memory::{ Size == i32 }>() {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("f").generic_params;
		let bounds = case.declared_clauses(frame, 0);
		assert_eq!(bounds.len(), 1);
		assert_eq!(bounds[0].trait_index, case.trait_index("Memory"));
		assert_eq!(bounds[0].bindings.len(), 1);
		assert!(matches!(
			bounds[0].bindings[0].kind,
			BindingRequirement::Equals(
				_,
				Spanned {
					inner: TypeIndex::I32,
					..
				}
			)
		));
	}

	#[test]
	fn a_where_equality_satisfying_the_declared_bound_is_accepted() {
		let case = TestCase::new(indoc! {"
			trait Small {}
			impl u8: Small {}
			trait Memory { type Size: Small; }
			func f<Mem: Memory::{ Size == u8 }>() {}
		"});

		case.diagnostics().assert_none();
	}

	#[test]
	fn a_where_equality_violating_the_declared_bound_is_reported() {
		// The equality cannot vouch for itself: `Mem::Size: Small` and
		// `Mem::Size = i32` do not make `i32: Small`, which only an impl can.
		let mut case = TestCase::new(indoc! {"
			trait Small {}
			trait Memory { type Size: Small; }
			func f<Mem: Memory::{ Size == i32 }>(x: Mem::Size) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `i32: Small` is not satisfied",
		);
		// The equality is kept as written, and still normalizes.
		let frame = case.function_signature("f").generic_params;
		assert!(matches!(
			case.declared_clauses(frame, 0)[0].bindings[0].kind,
			BindingRequirement::Equals(
				_,
				Spanned {
					inner: TypeIndex::I32,
					..
				}
			)
		));
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
	}

	#[test]
	fn a_where_equality_to_a_parameter_lends_the_declared_bound() {
		// An equality lends `U` the declared bound: every impl of `Memory`
		// proves its `Size: Small`, so whatever `U` is at a use is `Small`.
		let case = TestCase::new(indoc! {"
			trait Small {}
			trait Memory { type Size: Small; }
			func bounded<U: Small, Mem: Memory::{ Size == U }>() {}
			func unbounded<U, Mem: Memory::{ Size == U }>() {}
		"});

		case.diagnostics().assert_none();
	}

	#[test]
	fn a_nested_where_equality_is_checked_against_its_declared_bound() {
		let case = TestCase::new(indoc! {"
			trait Small {}
			trait Memory { type Size: Small; }
			trait Owner { type Mem; }
			func f<O: Owner::{ Mem: Memory::{ Size == i32 } }>() {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `i32: Small` is not satisfied",
		);
	}

	/// As rustc reads `T: Sub<Item = u32>`: a binding names the bound's own
	/// member, or else the one its supertraits declare, as the projection
	/// under the trait that declares it.
	#[test]
	fn a_binding_constrains_a_supertraits_associated_type() {
		let mut case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Derived: Base {}
			trait Further: Derived {}
			func direct<T: Derived::{ Item == u32 }>(x: T::Item) {}
			func transitive<T: Further::{ Item == u32 }>(x: <T as Base>::Item) {}
		"});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("direct", 0), TypeIndex::U32);
		assert_eq!(case.normalized_param("transitive", 0), TypeIndex::U32);
	}

	#[test]
	fn a_binding_on_a_supertraits_associated_type_takes_a_nested_bound() {
		let case = TestCase::new(indoc! {"
			trait Small {}
			trait Base { type Item; }
			trait Derived: Base {}
			func f<T: Derived::{ Item: Small }, U: Small>() {}
			func g<T: Derived::{ Item: Small }>() { f::<T, U = T::Item>(); }
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_traits_own_associated_type_wins_over_a_supertraits() {
		let mut case = TestCase::new(indoc! {"
			trait Base { type Item: StackValue; }
			trait Derived: Base { type Item; }
			func f<T: Derived::{ Item == u32 }>(
				own: <T as Derived>::Item,
				inherited: <T as Base>::Item,
			) {}
		"});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U32);
		assert!(case.is_projection_param("f", 1));
	}

	/// A function holds its name in the type namespace too, but only an
	/// associated type is a binding's target.
	#[test]
	fn a_binding_passes_over_a_function_of_the_same_name() {
		let mut case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Derived: Base { func Item(); }
			func f<T: Derived::{ Item == u32 }>(x: <T as Base>::Item) {}
		"});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U32);
	}

	#[test]
	fn a_supertrait_reached_twice_supplies_one_binding_target() {
		let mut case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Left: Base {}
			trait Right: Base {}
			trait Both: Left + Right {}
			func f<T: Both::{ Item == u32 }>(x: T::Item) {}
		"});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U32);
	}

	#[test]
	fn a_binding_two_supertraits_declare_is_ambiguous() {
		let case = TestCase::new(indoc! {"
			trait Left { type Item; }
			trait Right { type Item; }
			trait Both: Left + Right {}
			func f<T: Both::{ Item == u32 }>() {}
			func spelled<T: Both + Left::{ Item == u32 }>() {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AmbiguousTraitMember]);
		case.diagnostics()
			.assert_error_saying("`Item` is ambiguous between multiple traits");
	}

	/// Both bindings are the projection under `Base`, so they conflict.
	#[test]
	fn a_supertrait_binding_conflicts_with_one_on_the_supertrait() {
		let case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Derived: Base {}
			func f<T: Derived::{ Item == u32 } + Base::{ Item == u64 }>() {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::DuplicateAssocTypeBinding]);
		case.diagnostics().assert_error_saying(
			"`T` requires conflicting bindings for `Base::Item`",
		);
	}

	#[test]
	fn a_binding_no_supertrait_declares_is_not_an_associated_type() {
		let case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Derived: Base {}
			func f<T: Derived::{ Missing == u32 }>() {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::NotATraitMember]);
	}

	/// The lookup does not read a trait still being built; the supertrait
	/// bound that closed the loop reports it, once.
	#[test]
	fn a_binding_in_a_supertrait_cycle_reports_the_cycle_once() {
		let case = TestCase::new(indoc! {"
			trait A: A::{ Item == u32 } {}
		"});
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn an_associated_type_bound_equality_is_checked_against_its_declared_bound()
	{
		let case = TestCase::new(indoc! {"
			trait Small {}
			trait Memory { type Size: Small; }
			trait Owner { type Mem: Memory::{ Size == i32 }; }
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `i32: Small` is not satisfied",
		);
	}

	#[test]
	fn a_where_equality_that_failed_to_resolve_is_not_checked() {
		let case = TestCase::new(indoc! {"
			trait Small {}
			trait Memory { type Size: Small; }
			func f<Mem: Memory::{ Size == Missing }>() {}
		"});

		case.diagnostics()
			.assert_absent(DiagnosticCode::TraitBoundViolation);
		assert_eq!(case.sema.diagnostics.len(), 1);
	}

	#[test]
	fn a_use_proves_the_equalities_its_bound_states() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			impl u64: HasItem { type Item = u8; }
			struct W<T: HasItem::{ Item == Bool }>();
			struct V<T: HasItem::{ Item == u8 }>();
			func f(w: W<u64>, v: V<u64>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics().assert_error_saying(
			"type mismatch resolving `<u64 as HasItem>::Item == Bool`",
		);
	}

	#[test]
	fn an_equality_naming_a_sibling_parameter_takes_its_argument() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			impl u64: HasItem { type Item = u8; }
			struct W<T: HasItem::{ Item == U }, U>();
			func ok(w: W<u64, u8>) {}
			func bad(w: W<u64, Bool>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics().assert_error_saying(
			"type mismatch resolving `<u64 as HasItem>::Item == Bool`",
		);
	}

	#[test]
	fn a_generic_use_proves_an_equality_from_its_own_assumptions() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			struct W<T: HasItem::{ Item == Bool }>();
			func ok<T: HasItem::{ Item == Bool }>(w: W<T>) {}
			func bad<T: HasItem>(w: W<T>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics()
			.assert_error_saying("type mismatch resolving `T::Item == Bool`");
	}

	/// A supertrait equality whose value reads the trait's own member derives
	/// from the trait: without it, only the missing trait is reported.
	#[test]
	fn an_equality_reading_a_missing_trait_is_not_reported_again() {
		let case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Tr: Base::{ Item == Self::Own } { type Own; }
			impl u8: Base { type Item = u8; }
			impl u8: Tr { type Own = u8; }
			impl u16: Base { type Item = u16; }
			struct Needs<T: Tr>();
			func ok(x: Needs<u8>) {}
			func concrete(x: Needs<u16>) {}
			func abstract<U: Base>(x: Needs<U>) {}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics()
			.assert_error_saying("the trait bound `u16: Tr` is not satisfied");
		case.diagnostics()
			.assert_error_saying("the trait bound `U: Tr` is not satisfied");
	}

	#[test]
	fn a_use_proves_a_nested_bound_on_the_projection() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			trait Outer { type Inner; }
			impl u64: HasItem { type Item = u8; }
			impl u8: Outer { type Inner = u64; }
			impl Bool: Outer { type Inner = Bool; }
			struct W<T: Outer::{ Inner: HasItem::{ Item == u8 } }>();
			func ok(w: W<u8>) {}
			func bad(w: W<Bool>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `<Bool as Outer>::Inner: HasItem` is not satisfied",
		);
		let rendered = case.diagnostics().render();
		assert!(
			rendered
				.contains("the trait `HasItem` is not implemented for `Bool`"),
			"{rendered}"
		);
	}

	#[test]
	fn a_member_function_bound_takes_its_impl_arguments() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			impl u64: HasItem { type Item = u8; }
			struct Host<T>();
			impl<T> Host<T> { func f<U: HasItem::{ Item == T }>() {} }
			func ok(x: Host<u8>::f<u64>) {}
			func bad(x: Host<Bool>::f<u64>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics().assert_error_saying(
			"type mismatch resolving `<u64 as HasItem>::Item == Bool`",
		);
	}

	#[test]
	fn a_declared_bound_equality_takes_the_bound_subject_as_self() {
		// `type A: HasItem::{ Item == Self::B }`: checking `A = u64` reads
		// `Self` as `T`, so `Item` must be `T::B`.
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			impl u64: HasItem { type Item = u8; }
			trait Tr { type B; type A: HasItem::{ Item == Self::B }; }
			func ok<T: Tr::{ A == u64, B == u8 }>() {}
			func bad<T: Tr::{ A == u64, B == Bool }>() {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics().assert_error_saying(
			"type mismatch resolving `<u64 as HasItem>::Item == T::B`",
		);
	}

	#[test]
	fn a_where_binding_resolves_a_bound_assoc_type_to_a_trait() {
		let case = TestCase::new(indoc! {"
			trait Unsigned {}
			trait Memory { type Size; }
			func f<Mem: Memory::{ Size: Unsigned }>() {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("f").generic_params;
		let bounds = case.declared_clauses(frame, 0);
		assert_eq!(bounds.len(), 1);
		assert_eq!(bounds[0].bindings.len(), 1);
		let BindingRequirement::Bound(_, rhs_bounds) =
			&bounds[0].bindings[0].kind
		else {
			panic!("expected a `Bound` binding kind");
		};
		assert_eq!(rhs_bounds.len(), 1);
		assert_eq!(
			case.sema.source_clauses.get(rhs_bounds[0]).trait_index,
			case.trait_index("Unsigned")
		);
	}

	#[test]
	fn a_duplicate_where_binding_is_diagnosed_and_only_the_first_is_kept() {
		let case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			func f<Mem: Memory::{ Size == i32, Size == i32 }>() {}
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateAssocTypeBinding.code())
		);
		let frame = case.function_signature("f").generic_params;
		let bounds = case.declared_clauses(frame, 0);
		assert_eq!(bounds[0].bindings.len(), 1);
	}

	#[test]
	fn a_where_binding_naming_an_unknown_associated_type_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			func f<Mem: Memory::{ Nope == i32 }>() {}
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotATraitMember.code())
		);
		let frame = case.function_signature("f").generic_params;
		let bounds = case.declared_clauses(frame, 0);
		assert!(bounds[0].bindings.is_empty());
	}

	#[test]
	fn a_where_binding_may_reference_a_sibling_param_declared_later() {
		let case = TestCase::new(indoc! {"
			trait PointerSize {}
			trait Memory { type Size; }
			func copy<Src: Memory::{ Size == S }, S: PointerSize>() {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("copy").generic_params;
		let bounds = case.declared_clauses(frame, 0);
		let BindingRequirement::Equals(_, ty) = &bounds[0].bindings[0].kind
		else {
			panic!("expected an `Equals` binding kind");
		};
		assert_eq!(ty.inner, case.sema.generic_frames.param_types(frame)[1]);
	}

	#[test]
	fn a_typeset_bound_resolves_to_its_backing_trait() {
		let case = TestCase::new(indoc! {"
			typeset Int { u32, i32 }
			func f<T: Int>() {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("f").generic_params;
		let bounds = case.declared_clauses(frame, 0);
		assert_eq!(bounds.len(), 1);
		assert_eq!(bounds[0].trait_index, case.typeset_trait_index("Int"));
	}

	#[test]
	fn a_typesets_own_clause_becomes_its_backing_traits_supertraits() {
		let case = TestCase::new(indoc! {"
			trait Bound {}
			typeset Int: Bound {}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let supertraits = case.typeset_supertraits("Int");
		assert_eq!(supertraits.len(), 1);
		assert_eq!(supertraits[0].trait_index, case.trait_index("Bound"));
	}

	#[test]
	fn a_typeset_member_registers_a_synthetic_impl() {
		let case = TestCase::core(indoc! {"
			type u32;
			typeset Int { u32 }
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.typeset_signature("Int").members[0], TypeIndex::U32);
		let target =
			ImplTarget::from_type(case.sema.types.resolve(TypeIndex::U32))
				.unwrap();
		let candidates = case.sema.impl_dispatch.trait_candidates(target);
		assert_eq!(candidates.len(), 1);
		assert_eq!(candidates[0].0, case.typeset_trait_index("Int"));
	}

	#[test]
	fn a_typeset_used_before_its_own_declaration_still_sees_its_members() {
		let case = TestCase::core(indoc! {"
			pub trait Call { type Args; type Result; } pub trait Function: Call {}
			func f<T: Int>() {}
			type u32;
			typeset Int { u32 }
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let target =
			ImplTarget::from_type(case.sema.types.resolve(TypeIndex::U32))
				.unwrap();
		assert_eq!(case.sema.impl_dispatch.trait_candidates(target).len(), 1);
	}

	#[test]
	fn duplicate_typeset_members_are_diagnosed() {
		let case = TestCase::core(indoc! {"
			type u32;
			typeset Int { u32, u32 }
			type u8;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateTraitImpl.code())
		);
		let target =
			ImplTarget::from_type(case.sema.types.resolve(TypeIndex::U32))
				.unwrap();
		assert_eq!(case.sema.impl_dispatch.trait_candidates(target).len(), 1);
	}

	#[test]
	fn self_assoc_type_projects_through_the_traits_own_self() {
		let case = TestCase::new(indoc! {"
			trait Global: StackValue {
				type Value: StackValue;
				func get(self: Self) -> Self::Value;
			}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.trait_function_signature("Global", "get");
		let trait_index = case.trait_index("Global");
		match case.projection(sig.return_type) {
			Some((found_trait, Projection { base, .. })) => {
				assert_eq!(found_trait, trait_index);
				assert_eq!(
					base,
					case.sema.types.list(sig.param_types)[0],
					"base should be `self`'s own type — the trait's Self"
				);
			}
			other => panic!("expected a projection, got {other:?}"),
		}
	}

	#[test]
	fn grouped_bracketed_self_type_projects_the_same_as_a_bare_path() {
		let case = TestCase::new(indoc! {"
			trait Global: StackValue {
				type Value: StackValue;
				func get(self: Self) -> <Self>::Value;
			}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.trait_function_signature("Global", "get");
		let trait_index = case.trait_index("Global");
		match case.projection(sig.return_type) {
			Some((found_trait, Projection { base, .. })) => {
				assert_eq!(found_trait, trait_index);
				assert_eq!(base, case.sema.types.list(sig.param_types)[0]);
			}
			other => panic!("expected a projection, got {other:?}"),
		}
	}

	#[test]
	fn qualified_path_disambiguates_between_two_bounds_with_the_same_associated_type()
	 {
		let case = TestCase::new(indoc! {"
			trait A { type X: StackValue; }
			trait B { type X; }
			func f<T: A + B>(x: <T as A>::X) { }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let trait_a = case.trait_index("A");
		match case.projection(case.param_types("f")[0]) {
			Some((trait_index, _)) => {
				assert_eq!(trait_index, trait_a);
			}
			other => panic!("expected a projection, got {other:?}"),
		}
	}

	#[test]
	fn qualified_path_continues_projecting_after_its_first_segment() {
		let case = TestCase::new(indoc! {"
			trait B { type Y: StackValue; }
			trait A { type X: B; }
			func f<T: A>(x: <T as A>::X::Y) { }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let trait_b = case.trait_index("B");
		match case.projection(case.param_types("f")[0]) {
			Some((trait_index, _)) => {
				assert_eq!(trait_index, trait_b);
			}
			other => panic!("expected a projection, got {other:?}"),
		}
	}

	#[test]
	fn qualified_path_naming_a_member_the_trait_does_not_declare_is_diagnosed()
	{
		let case = TestCase::new(indoc! {"
			trait A { type X; }
			func f<T: A>(x: <T as A>::Y) { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotATraitMember.code())
		);
		assert_eq!(case.param_types("f")[0], TypeIndex::ERROR);
	}

	#[test]
	fn qualified_path_naming_a_trait_the_type_param_does_not_have_is_diagnosed()
	{
		let case = TestCase::new(indoc! {"
			trait A { type X: StackValue; }
			trait B {}
			func f<T: B>(x: <T as A>::X) { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);
		// The unsatisfied requirement is diagnosed once, where it was written;
		// the type is kept as written.
		assert!(matches!(
			case.sema.types.resolve(case.param_types("f")[0]),
			Type::Alias { .. }
		));
	}

	#[test]
	fn concrete_projection_paths_normalize_forward_references_and_chains() {
		let mut case = TestCase::new(indoc! {"
			func f(a: < <Wrapper as Container>::Item as Element>::Value,
				b: <Inner as Element>::Value) {}
			trait Container { type Item; }
			trait Element { type Value; }
			struct Wrapper();
			struct Inner();
			impl Wrapper: Container { type Item = Inner; }
			impl Inner: Element { type Value = i32; }
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		// Both paths name items declared after the function, and both mean `i32`.
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::I32);
	}

	/// The suggested spelling of a diagnostic: what its first note puts in
	/// backticks after "qualify the trait".
	fn suggested_spelling(diagnostic: &Diagnostic<FileId>) -> String {
		let note = diagnostic
			.notes
			.iter()
			.find(|note| note.starts_with("qualify the trait: `"))
			.expect("a suggestion note");
		let start = note.find('`').unwrap() + 1;
		let end = note.rfind('`').unwrap();
		note[start..end].to_string()
	}

	#[test]
	fn a_member_of_a_concrete_projection_needs_the_trait_qualified() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; }
			trait Element { type Value; }
			struct Wrapper();
			struct Inner();
			impl Wrapper: Container { type Item = Inner; }
			impl Inner: Element { type Value = i32; }
			func unqualified(a: Wrapper::Item::Value) {}
			func partly(b: <Wrapper as Container>::Item::Value) {}
		"});
		// `Wrapper::Item` is selected from the impl index, but its member
		// `Value` takes the impl's value (`Inner`) to find. The error says so,
		// and says how to write it, as rustc does.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMemberNeedsQualification,
			DiagnosticCode::TypeMemberNeedsQualification,
		]);
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(diagnostic.message, "ambiguous associated type `Value`");
			assert_eq!(
				suggested_spelling(diagnostic),
				"<<Wrapper as Container>::Item as Element>::Value"
			);
		}
		// The unqualified type is lowered to `ERROR` in place.
		for name in ["unqualified", "partly"] {
			assert_eq!(
				case.sema
					.types
					.list(case.function_signature(name).param_types)[0],
				TypeIndex::ERROR
			);
		}
	}

	#[test]
	fn the_suggested_qualification_is_accepted_and_means_the_member() {
		let suggestion = {
			let case = TestCase::new(indoc! {"
				trait Container { type Item; }
				trait Element { type Value; }
				struct Wrapper();
				struct Inner();
				impl Wrapper: Container { type Item = Inner; }
				impl Inner: Element { type Value = i32; }
				func f(a: Wrapper::Item::Value) {}
			"});
			suggested_spelling(&case.sema.diagnostics[0])
		};
		// Writing exactly what the compiler suggested is clean and means `i32`.
		let mut case = TestCase::new(&format!(
			"
			trait Container {{ type Item; }}
			trait Element {{ type Value; }}
			struct Wrapper();
			struct Inner();
			impl Wrapper: Container {{ type Item = Inner; }}
			impl Inner: Element {{ type Value = i32; }}
			func f(a: {suggestion}) {{}}
		"
		));
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
	}

	#[test]
	fn every_trait_that_could_supply_the_member_is_suggested() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; }
			trait Element { type Value; }
			trait Measure { type Value; }
			struct Wrapper();
			struct Inner();
			impl Wrapper: Container { type Item = Inner; }
			impl Inner: Element { type Value = i32; }
			impl Inner: Measure { type Value = i32; }
			func f(a: Wrapper::Item::Value) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
		let notes = &case.sema.diagnostics[0].notes;
		// The value first, then each trait.
		assert_eq!(notes.len(), 3, "{notes:?}");
		assert_eq!(
			notes[0],
			"`<Wrapper as Container>::Item` is `Inner` here: write `Inner::Value`"
		);
		for trait_name in ["Element", "Measure"] {
			assert!(
				notes.iter().any(|note| note.contains(&format!(
					"<<Wrapper as Container>::Item as {trait_name}>::Value"
				))),
				"{notes:?}"
			);
		}
	}

	#[test]
	fn the_suggestion_also_resolves_through_an_abstract_value() {
		// The projection's value is a type parameter, only by way of the impl.
		const DECLARATIONS: &str = "
			trait Container { type Item; }
			trait Element { type Value: StackValue; }
			struct Wrap<X>();
			impl<X: Element> Wrap<X>: Container { type Item = X; }
		";
		let suggestion = {
			let case = TestCase::new(&format!(
				"{DECLARATIONS} func f<Y: Element>(a: Wrap<Y>::Item::Value) {{}}"
			));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
			suggested_spelling(&case.sema.diagnostics[0])
		};
		assert_eq!(
			suggestion,
			"<<Wrap<Y> as Container>::Item as Element>::Value"
		);
		let case = TestCase::new(&format!(
			"{DECLARATIONS} func f<Y: Element>(a: {suggestion}) {{}}"
		));
		case.diagnostics().assert_none();
	}
	#[test]
	fn a_name_no_trait_of_the_value_declares_is_not_suggested() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; }
			trait Other { type Value; }
			struct Wrapper();
			struct Inner();
			impl Wrapper: Container { type Item = Inner; }
			func f(a: Wrapper::Item::Value) {}
		"});
		// `Other` declares `Value`, but `Inner` does not implement it: there is
		// nothing to qualify with, so it is a plain missing member.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::NotATraitMember]);
	}
	#[test]
	fn concrete_projections_normalize_in_compound_signatures() {
		let mut case = TestCase::new(indoc! {"
			trait Memory { type Size; }
			memory heap: u32;
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = i32; }
			type Actual = func((Wrapper::Item, Wrapper::Item), heap::*Wrapper::Item) -> Wrapper::Item;
			type Expected = func((i32, i32), heap::*i32) -> i32;
			func f(a: Actual, b: Expected) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		// Written differently, the same function type once normalized.
		let actual = case.normalized_param("f", 0);
		assert_eq!(actual, case.normalized_param("f", 1));
		assert_ne!(actual, case.param_types("f")[0]);
	}

	/// A loop through two impl values has no single owner: each value is a
	/// written site, each site's well-formedness check walks the whole loop, and
	/// queries do not remember that the loop was already reported. So it is
	/// reported once at each value. This pins exactly that, so a future memo
	/// that reports a loop once shows up as a deliberate change here.
	#[test]
	fn a_loop_through_two_impl_values_is_reported_once_at_the_first() {
		const SOURCE: &str = indoc! {"
			trait Pair { type First; type Second; }
			struct Example();
			impl Example: Pair {
			    type First = Self::Second;
			    type Second = Self::First;
			}
		"};
		let case = TestCase::new(SOURCE);
		// A loop has no root cause, so the definitions own it: the first value
		// checked finds it and reports; the other reads a poisoned value and is
		// silent.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
		let first_value = {
			let from = SOURCE.find("type First").unwrap();
			let start = from + SOURCE[from..].find("Self::Second").unwrap();
			start..start + "Self::Second".len()
		};
		let diagnostic = &case.sema.diagnostics[0];
		// Checking `First`'s value starts the walk at `Second`:
		//   Second -> (its value) First -> (its value) Second, closed.
		assert_eq!(diagnostic.labels[0].range, first_value);
		assert_eq!(
			diagnostic.message,
			"cycle detected when normalizing `<Example as Pair>::Second`"
		);
		let steps: Vec<_> = diagnostic
			.labels
			.iter()
			.skip(1)
			.map(|label| label.message.as_str())
			.collect();
		assert_eq!(steps.len(), 2, "{steps:?}");
		for projection in ["First", "Second"] {
			assert!(
				steps.iter().any(|step| step
					.contains(&format!("`<Example as Pair>::{projection}`"))),
				"{steps:?}"
			);
		}
		// Both verdicts are recorded: the owner's and the derived one.
		let poisoned: Vec<_> = case
			.sema
			.solver
			.verdicts
			.values()
			.filter_map(|value| match value {
				Verdict::Overflowed | Verdict::Cyclic(_) => Some(true),
				Verdict::Poisoned => Some(false),
				_ => None,
			})
			.collect();
		assert_eq!(poisoned.len(), 2, "{poisoned:?}");
		assert_eq!(
			poisoned.iter().filter(|owned| **owned).count(),
			1,
			"{poisoned:?}"
		);
	}

	#[test]
	fn a_loop_through_definitions_is_reported_once_whatever_the_source_order() {
		// A use that comes first in the source, or that enters the loop at
		// another member, must change neither the count nor where it is
		// reported: the verdict is the solver's, owned by the first definition.
		for use_site in [
			"func use_it(x: <Example as Pair>::First) {}",
			"func use_it(x: <Example as Pair>::Second) {}",
		] {
			for (before, after) in [(use_site, ""), ("", use_site)] {
				let source = format!(
					"
				trait Pair {{ type First; type Second; }}
				struct Example();
				{before}
				impl Example: Pair {{
				    type First = Self::Second;
				    type Second = Self::First;
				}}
				{after}
			"
				);
				let case = TestCase::new(&source);
				case.diagnostics()
					.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
				let first_value = {
					let from = source.find("type First").unwrap();
					let start =
						from + source[from..].find("Self::Second").unwrap();
					start..start + "Self::Second".len()
				};
				let diagnostic = &case.sema.diagnostics[0];
				assert_eq!(diagnostic.labels[0].range, first_value, "{source}");
				assert_eq!(
					diagnostic.message,
					"cycle detected when normalizing `<Example as Pair>::Second`",
					"{source}"
				);
			}
		}
	}

	/// An impl target is a written type, checked whole as a parameter's is:
	/// an argument deeper than the solver's budget is reported once.
	#[test]
	fn an_impl_target_is_checked_as_a_written_type() {
		let deep = format!("{}Leaf{}", "Wrap<".repeat(140), ">".repeat(140));
		let case = TestCase::new(&format!(
			"trait Project {{ type Out; }}
			struct Wrap<T>();
			impl<T: Project> Wrap<T>: Project {{ type Out = T::Out; }}
			struct Leaf();
			impl Leaf: Project {{ type Out = i32; }}
			struct H<T>();
			impl H<<{deep} as Project>::Out> {{}}"
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeNormalizationOverflow]);
	}

	#[test]
	fn an_overflowing_value_is_reported_once_and_poisoned() {
		// The value is checked with nothing in flight, so if it runs out of
		// budget there, every reader (which starts deeper) would too. It is a
		// verdict on the definition: reported at the definition, and the readers
		// stay silent.
		const SOURCE: &str = indoc! {"
			trait Project { type Out; }
			struct Wrap<T>();
			impl<T: Project> Wrap<T>: Project { type Out = T::Out; }
			struct Leaf();
			impl Leaf: Project { type Out = i32; }
			impl i32: Project { type Out = <Wrap<Wrap<Wrap<Wrap<Leaf>>>> as Project>::Out; }
			func overflow_reader_first(x: <i32 as Project>::Out) {}
			func overflow_reader_second(x: <i32 as Project>::Out) {}
		"};
		with_pending_signatures(SOURCE, |sema, builder| {
			sema.solver.set_limit_for_test(3);
			builder.build(sema);
			let file_id = sema
				.decls
				.functions
				.iter()
				.find(|decl| {
					builder
						.strings
						.resolve(sema.decls.item(decl.loc).name.inner)
						== Some("overflow_reader_first")
				})
				.unwrap()
				.loc;
			let file_id = sema.decls.file_id(file_id);
			let readers = SOURCE.find("func overflow_reader_first").unwrap();
			let value_start = SOURCE.find("<Wrap<Wrap<").unwrap();
			let value_end = value_start
				+ SOURCE[value_start..].find("::Out;").unwrap()
				+ "::Out".len();
			let overflows: Vec<_> = sema
				.diagnostics
				.iter()
				.filter(|diagnostic| {
					diagnostic.labels[0].file_id == file_id
						&& diagnostic.code.as_deref()
							== Some(
								DiagnosticCode::TypeNormalizationOverflow
									.code(),
							)
				})
				.collect();
			// The value itself reports once (its path's own membership check is
			// a separate site); no reader reports.
			assert_eq!(
				overflows
					.iter()
					.filter(|d| d.labels[0].range == (value_start..value_end))
					.count(),
				1,
				"{overflows:?}"
			);
			assert!(
				overflows.iter().all(|d| d.labels[0].range.end <= readers),
				"{overflows:?}"
			);
			assert!(sema.solver.verdicts.values().any(|value| matches!(
				value,
				Verdict::Poisoned | Verdict::Overflowed | Verdict::Cyclic(_)
			)));
		});
	}

	#[test]
	fn unused_associated_values_are_checked_for_direct_and_mutual_cycles() {
		// A loop through definitions is one error, however many values close it:
		// the first value checked reports it and poisons itself, and the others
		// read a poisoned value (see `notes/tir-check-pass.md`).
		for (definitions, reports) in [
			("type First = Self::First; type Second = i32;", 1),
			("type First = Self::Second; type Second = Self::First;", 1),
			(
				"type First = (Self::Second, Self::Second); type Second = Self::First;",
				1,
			),
		] {
			let case = TestCase::new(&format!(
				"
				trait Pair {{ type First; type Second; }}
				struct Example();
				impl Example: Pair {{ {definitions} }}
				func independent(x: i32) {{}}
			"
			));
			assert_eq!(
				case.sema.diagnostics.len(),
				reports,
				"{:?}",
				case.sema.diagnostics
			);
			for diagnostic in &*case.sema.diagnostics {
				assert_eq!(
					diagnostic.code.as_deref(),
					Some(DiagnosticCode::CyclicAssociatedType.code())
				);
			}
			assert_eq!(
				case.sema
					.types
					.list(case.function_signature("independent").param_types)
					[0],
				TypeIndex::I32
			);
		}
	}

	#[test]
	fn synthetic_values_normalize_and_synthetic_cycles_recover() {
		let mut case = TestCase::new(indoc! {r#"
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = u32; }
			func f(a: heap::Size, b: host::shared::Size) {}
			memory heap: Wrapper::Item;
			global counter: Wrapper::Item = 0;
			import "env" as host { use super::Container; memory shared: super::Wrapper::Item; global counter: super::Wrapper::Item; }
		"#});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U32);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::U32);
		// Each global's value is stored as written (`Wrapper::Item`) and means
		// `u32`.
		let values: Vec<_> = case
			.sema
			.decls
			.globals
			.iter()
			.map(|decl| {
				case.sema
					.alias(decl.value_assoc_type_index)
					.unwrap()
					.value
					.unwrap()
			})
			.collect();
		assert!(!values.is_empty());
		for written in values {
			assert_eq!(
				case.normalized(GenericFrameIdx::ROOT, written),
				TypeIndex::U32
			);
		}
		for declaration in [
			"memory heap: heap::Size;",
			"import \"env\" as host { memory heap: heap::Size; }",
			"import \"env\" as host { memory heap: super::host::heap::Size; }",
		] {
			let case = TestCase::new(declaration);
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::CyclicAssociatedType.code())
			);
		}
	}

	#[test]
	fn head_normalization_exposes_constructor_without_traversing_children() {
		with_pending_core_signatures(
			indoc! {"
			type i32;
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = i32; }
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"},
			|sema, builder| {
				let receiver = sema.types.intern_struct(StructIdx::new(0), &[]);
				let (declaration, provider, reference) =
					selected_provider(sema, builder, receiver, "Item");
				let projection =
					sema.types.intern_projection(declaration, receiver);
				let tuple =
					sema.types.intern_tuple(&[projection, TypeIndex::I32]);
				// A completed stored value can still contain an abstract projection
				// that becomes reducible later. Here it models that result directly.
				sema.aliases[usize::from(provider)] = Some(
					AliasSignature::impl_value(GenericFrameIdx::ROOT, tuple),
				);
				assert_eq!(
					sema.normalize_head(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						projection,
						reference
					),
					tuple
				);
				assert_eq!(
					sema.normalize_head(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						tuple,
						reference
					),
					tuple
				);
				// The stored value contains the projection that reads it: a cycle.
				// Deep normalization returns it and reports nothing; the site that
				// asked owns the report.
				assert!(matches!(
					sema.normalize(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						projection,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues
					),
					Err(SolverError::Cycle(_))
				));
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
				assert_eq!(
					sema.normalize(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						TypeIndex::I32,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues
					),
					Ok(TypeIndex::I32)
				);
			},
		);
	}

	#[test]
	fn normalization_preserves_abstract_and_inference_projections() {
		with_pending_core_signatures(
			"pub trait Call { type Args; type Result; } pub trait Function: Call {} trait Container { type Item; } func f<T>() {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
			|sema, builder| {
				let query = SignatureQuery::Function(FunctionIdx::new(0));
				let _ = builder.ensure_signature(
					sema,
					QueryInfo {
						query,
						requested_at: None,
					},
				);
				let frame = sema.functions[0].generic_params;
				let reference = SourceSpan::new(
					sema.decls.file_id(sema.decls.traits[0].loc),
					TextSpan::from(0..1),
				);
				let declaration = match sema.decls.traits[0].members[0].kind {
					MemberKind::AssociatedType(index) => index,
					_ => unreachable!(),
				};
				let base = sema.generic_frames.param_types(frame)[0];
				let projection =
					sema.types.intern_projection(declaration, base);
				assert_eq!(
					sema.normalize_head(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						projection,
						reference
					),
					projection
				);
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						projection,
						reference
					),
					projection
				);
				let error =
					sema.types.intern_projection(declaration, TypeIndex::ERROR);
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						error,
						reference
					),
					TypeIndex::ERROR
				);
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
			},
		);
	}

	#[test]
	fn deep_normalization_visits_all_supported_children_and_preserves_metadata()
	{
		with_pending_core_signatures(
			indoc! {"
			type i32;
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = i32; }
			func marker() {}
			pub trait Call { type Args; type Result; } pub trait Function: Call {}
			type u8;
			type u32;
			enum Bool(value: u8) { False = 0, True = 1 }
			struct Char(value: u32);
		"},
			|sema, builder| {
				let receiver = sema.types.intern_struct(StructIdx::new(0), &[]);
				let (declaration, _, reference) =
					selected_provider(sema, builder, receiver, "Item");
				let projection =
					sema.types.intern_projection(declaration, receiver);
				let seven = sema.types.intern(Type::value(7));
				let cases = [
					(
						sema.types.intern_tuple(&[projection, TypeIndex::I32]),
						sema.types
							.intern_tuple(&[TypeIndex::I32, TypeIndex::I32]),
					),
					(
						sema.types
							.intern_struct(StructIdx::new(0), &[projection]),
						sema.types.intern_struct(
							StructIdx::new(0),
							&[TypeIndex::I32],
						),
					),
					(
						sema.types.intern_function(
							FunctionIdx::new(0),
							&[projection],
						),
						sema.types.intern_function(
							FunctionIdx::new(0),
							&[TypeIndex::I32],
						),
					),
					(
						sema.types.intern(Type::TypedFuncref {
							param: projection,
							result: projection,
						}),
						sema.types.intern(Type::TypedFuncref {
							param: TypeIndex::I32,
							result: TypeIndex::I32,
						}),
					),
					(
						sema.types.intern(Type::Pointer {
							to: projection,
							memory: projection,
						}),
						sema.types.intern(Type::Pointer {
							to: TypeIndex::I32,
							memory: TypeIndex::I32,
						}),
					),
					(
						sema.types.intern(Type::Array {
							of: projection,
							length: seven,
						}),
						sema.types.intern(Type::Array {
							of: TypeIndex::I32,
							length: seven,
						}),
					),
					(
						sema.types.intern(Type::Slice { of: projection }),
						sema.types.intern(Type::Slice { of: TypeIndex::I32 }),
					),
				];
				for (before, after) in cases {
					assert_eq!(
						sema.normalize_head(
							builder.strings,
							AssumptionEnvIdx::ROOT,
							before,
							reference
						),
						before
					);
					assert_eq!(
						sema.normalize_type(
							builder.strings,
							AssumptionEnvIdx::ROOT,
							before,
							reference
						),
						after
					);
					assert_eq!(
						sema.normalize_type(
							builder.strings,
							AssumptionEnvIdx::ROOT,
							after,
							reference
						),
						after
					);
				}
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
			},
		);
	}

	#[test]
	fn repeated_sibling_projections_are_not_a_cycle() {
		with_pending_core_signatures(
			"type i32; trait Container { type Item; } struct Wrapper(); impl Wrapper: Container { type Item = i32; } type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
			|sema, builder| {
				let receiver = sema.types.intern_struct(StructIdx::new(0), &[]);
				let (declaration, _, reference) =
					selected_provider(sema, builder, receiver, "Item");
				let projection =
					sema.types.intern_projection(declaration, receiver);
				let pair = sema.types.intern_tuple(&[projection, projection]);
				let expected =
					sema.types.intern_tuple(&[TypeIndex::I32, TypeIndex::I32]);
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						pair,
						reference
					),
					expected
				);
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
			},
		);
	}

	#[test]
	fn pointer_metadata_uses_the_normalization_budget_and_cache() {
		let mut case = TestCase::checked("memory heap: u32;");
		case.diagnostics().assert_none();
		let DeclKind::Memory(memory_index) = case.resolve("heap") else {
			unreachable!()
		};
		let memory = case.sema.types.intern_memory(memory_index, &[]);
		let mut pointee = TypeIndex::U8;
		for _ in 0..8 {
			pointee = case.sema.types.intern(Type::Slice { of: pointee });
		}

		case.sema.solver.set_limit_for_test(3);
		assert_eq!(
			case.sema.pointer_metadata_value(
				&case.strings,
				AssumptionEnvIdx::ROOT,
				pointee,
				memory,
			),
			Err(SolverError::Overflow),
		);
		assert!(case.sema.solver.state.frames.is_empty());
		assert!(case.sema.solver.state.blocked_at.is_none());
		assert_eq!(case.sema.solver.state.recursion_budget, 3);

		// Overflow is not cached: retrying with enough budget computes the
		// eight counts. A finished answer then needs no budget to read again.
		case.sema.solver.set_limit_for_test(128);
		let metadata = case
			.sema
			.pointer_metadata_value(
				&case.strings,
				AssumptionEnvIdx::ROOT,
				pointee,
				memory,
			)
			.unwrap();
		assert_eq!(
			crate::tir::solver::metadata_len(&case.sema.types, metadata),
			8
		);
		case.sema.solver.set_limit_for_test(0);
		assert_eq!(
			case.sema.pointer_metadata_value(
				&case.strings,
				AssumptionEnvIdx::ROOT,
				pointee,
				memory,
			),
			Ok(metadata),
		);
		case.diagnostics().assert_none();
	}

	#[test]
	fn normalization_depth_limit_reports_once_and_unwinds() {
		with_pending_signatures(
			"trait Container { type Item; }",
			|sema, builder| {
				let reference = SourceSpan::new(
					sema.decls.file_id(sema.decls.traits[0].loc),
					TextSpan::from(0..1),
				);
				sema.solver.set_limit_for_test(4);
				// A projection at the bottom: a type without one is already normal
				// and spends no budget.
				let mut nested = sema
					.types
					.intern_projection(AliasIdx::new(0), TypeIndex::I32);
				for _ in 0..5 {
					nested = sema.types.intern_tuple(&[nested, TypeIndex::I32]);
				}
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						nested,
						reference,
					),
					TypeIndex::ERROR
				);
				assert_eq!(sema.diagnostics.len(), 1);
				assert_eq!(
					sema.diagnostics[0].code.as_deref(),
					Some(DiagnosticCode::TypeNormalizationOverflow.code())
				);
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						TypeIndex::I32,
						reference
					),
					TypeIndex::I32
				);
			},
		);
	}

	#[test]
	fn distinct_projection_chain_hits_depth_limit_without_exact_repetition() {
		with_pending_core_signatures(
			"pub trait Call { type Args; type Result; } pub trait Function: Call {} trait Container { type Item; } func f<T>() {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
			|sema, builder| {
				let query = SignatureQuery::Function(FunctionIdx::new(0));
				let _ = builder.ensure_signature(
					sema,
					QueryInfo {
						query,
						requested_at: None,
					},
				);
				let frame = sema.functions[0].generic_params;
				let reference = SourceSpan::new(
					sema.decls.file_id(sema.decls.traits[0].loc),
					TextSpan::from(0..1),
				);
				let declaration = match sema.decls.traits[0].members[0].kind {
					MemberKind::AssociatedType(index) => index,
					_ => unreachable!(),
				};
				sema.solver.set_limit_for_test(6);
				let mut nested = sema.generic_frames.param_types(frame)[0];
				for _ in 0..8 {
					nested = sema.types.intern_projection(declaration, nested);
				}
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						nested,
						reference
					),
					TypeIndex::ERROR
				);
				assert_eq!(sema.diagnostics.len(), 1);
				assert_eq!(
					sema.diagnostics[0].code.as_deref(),
					Some(DiagnosticCode::TypeNormalizationOverflow.code())
				);
				sema.solver.set_limit_for_test(128);
				assert_eq!(
					sema.normalize_type(
						builder.strings,
						AssumptionEnvIdx::ROOT,
						nested,
						reference
					),
					nested
				);
				assert_eq!(sema.diagnostics.len(), 1);
			},
		);
	}

	#[test]
	fn failed_projection_receivers_do_not_report_missing_members() {
		for ty in [
			"Missing::Item",
			"<Missing>::Item",
			"<Missing as Container>::Item",
			"<Wrapper as Container>::Item::Next",
		] {
			let case = TestCase::new(&format!(
				"
				trait Container {{ type Item; }}
				struct Wrapper();
				impl Wrapper: Container {{ type Item = Missing; }}
				func f(x: {ty}) {{}}
			"
			));
			// The invalid impl RHS and (where present) the written `Missing`
			// receiver each own an error, with no member-lookup cascades. The
			// last path selects `Next` off a valid projection whose `Item`
			// declares no such member: that is its own, independent error.
			let expected: &[DiagnosticCode] = if ty.ends_with("::Next") {
				&[
					DiagnosticCode::UndeclaredIdentifier,
					DiagnosticCode::NotATraitMember,
				]
			} else {
				&[
					DiagnosticCode::UndeclaredIdentifier,
					DiagnosticCode::UndeclaredIdentifier,
				]
			};
			case.diagnostics().assert_codes(expected);
			assert_eq!(case.param_types("f")[0], TypeIndex::ERROR);
		}
	}

	#[test]
	fn qualified_path_resolves_a_concrete_impls_associated_type() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = i32; }
			func f(x: <Wrapper as Container>::Item) { }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
	}

	#[test]
	fn generic_impl_projection_substitutes_its_own_target_arguments() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper<T>();
			impl<T> Wrapper<T>: Container { type Item = T; }
			func first(x: <Wrapper<i32> as Container>::Item) {}
			func second(x: <Wrapper<u32> as Container>::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("first", 0), TypeIndex::I32);
		assert_eq!(case.normalized_param("second", 0), TypeIndex::U32);
	}

	#[test]
	fn generic_impl_target_matches_nested_and_repeated_arguments() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Inner<T>();
			struct Pair<A, B>();
			impl<T> Pair<Inner<T>, Inner<T>>: Container { type Item = T; }
			func good(x: <Pair<Inner<i32>, Inner<i32>> as Container>::Item) {}
			func bad(x: <Pair<Inner<i32>, Inner<u32>> as Container>::Item) {}
		"});
		assert_eq!(case.normalized_param("good", 0), TypeIndex::I32);
		// Diagnosed below; the written projection is kept and has no value.
		assert!(case.is_projection_param("bad", 0));
		assert_eq!(
			case.try_normalized_param("bad", 0),
			Err(SolverError::Poisoned)
		);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);
	}

	#[test]
	fn generic_impl_requires_its_inferred_arguments_bounds() {
		let mut case = TestCase::new(indoc! {"
			trait Good {}
			trait Container { type Item; }
			struct Yes();
			struct No();
			struct Wrapper<T>();
			impl Yes: Good {}
			impl<T: Good> Wrapper<T>: Container { type Item = i32; }
			func good(x: <Wrapper<Yes> as Container>::Item) {}
			func bad(x: <Wrapper<No> as Container>::Item) {}
		"});
		assert_eq!(case.normalized_param("good", 0), TypeIndex::I32);
		// Diagnosed below; the written projection is kept and has no value.
		assert!(case.is_projection_param("bad", 0));
		assert_eq!(
			case.try_normalized_param("bad", 0),
			Err(SolverError::Poisoned)
		);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);
	}

	#[test]
	fn nested_impl_requirements_reuse_finished_normalizations() {
		// Proving each level's requirements normalizes the level below, which
		// proving that level's own membership already did: read again, not
		// derived again, the chain checks in linear time.
		let chain = (0..24).fold(String::from("Leaf"), |inner, _| {
			format!("Mapped<{inner}, Id>")
		});
		let mut case = TestCase::new(&format!(
			"
			trait Container {{ type Item; }}
			trait Mapper {{ type In; type Out; }}
			struct Leaf();
			struct Id();
			struct Mapped<C, M>();
			impl Leaf: Container {{ type Item = u32; }}
			impl Id: Mapper {{ type In = u32; type Out = u32; }}
			impl<C: Container, M: Mapper::{{ In == C::Item }}>
				Mapped<C, M>: Container
			{{
				type Item = M::Out;
			}}
			func f(x: <{chain} as Container>::Item) {{}}
			"
		));
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U32);
		case.diagnostics().assert_codes(&[]);
	}

	#[test]
	fn generic_impl_bound_checks_descend_through_nested_targets() {
		let mut case = TestCase::new(indoc! {"
			trait Mark {}
			trait Container { type Item; }
			struct Leaf();
			struct Missing();
			struct Wrap<T>();
			impl Leaf: Mark {}
			impl<T: Mark> Wrap<T>: Mark {}
			impl<T: Mark> Wrap<T>: Container { type Item = i32; }
			func good(x: <Wrap<Wrap<Leaf>> as Container>::Item) {}
			func bad(x: <Wrap<Wrap<Missing>> as Container>::Item) {}
		"});
		assert_eq!(case.normalized_param("good", 0), TypeIndex::I32);
		// Diagnosed below; the written projection is kept and has no value.
		assert!(case.is_projection_param("bad", 0));
		assert_eq!(
			case.try_normalized_param("bad", 0),
			Err(SolverError::Poisoned)
		);
		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);
	}

	#[test]
	fn generic_impl_with_undetermined_parameter_does_not_match() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper<T>();
			impl<T> Wrapper<i32>: Container { type Item = T; }
			func f(x: <Wrapper<i32> as Container>::Item) {}
		"});
		// Diagnosed below; the written projection is kept and has no value.
		assert!(case.is_projection_param("f", 0));
		assert_eq!(
			case.try_normalized_param("f", 0),
			Err(SolverError::Poisoned)
		);
		assert!(
			case.sema.diagnostics.iter().any(|d| d.code.as_deref()
				== Some(DiagnosticCode::TraitBoundViolation.code())),
			"{:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn an_impl_with_an_equality_requirement_gives_its_trait_where_it_holds() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			impl u64: HasItem { type Item = u8; }
			impl u16: HasItem { type Item = Bool; }
			trait Show {}
			struct W<T>();
			impl<T: HasItem::{ Item == u8 }> W<T>: Show {}
			struct Need<X: Show>();
			func ok(x: Need<W<u64>>) {}
			func bad(x: Need<W<u16>>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `W<u16>: Show` is not satisfied",
		);
	}

	#[test]
	fn an_inherent_impl_with_an_equality_requirement_applies_where_it_holds() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			impl u64: HasItem { type Item = u8; }
			impl u16: HasItem { type Item = Bool; }
			struct W<T>();
			impl<T: HasItem::{ Item == u8 }> W<T> { func m() {} }
			func ok(x: W<u64>::m) {}
			func bad(x: W<u16>::m) {}
		"});

		// The member is selected by the impl's target; its requirement is
		// then proven at the use.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics().assert_error_saying(
			"type mismatch resolving `<u16 as HasItem>::Item == u8`",
		);
	}

	#[test]
	fn an_impl_requirement_proves_a_nested_bound() {
		let case = TestCase::new(indoc! {"
			trait HasItem { type Item; }
			trait Outer { type Inner; }
			impl u64: HasItem { type Item = u8; }
			impl u8: Outer { type Inner = u64; }
			impl Bool: Outer { type Inner = Bool; }
			trait Show {}
			struct W<T>();
			impl<T: Outer::{ Inner: HasItem::{ Item == u8 } }> W<T>: Show {}
			struct Need<X: Show>();
			func ok(x: Need<W<u8>>) {}
			func bad(x: Need<W<Bool>>) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `W<Bool>: Show` is not satisfied",
		);
	}

	#[test]
	fn an_impl_requirement_that_normalizes_through_its_own_impl_terminates() {
		// Proving `S<u8>: Loop` normalizes `<S<u8> as Loop>::Out`, which
		// selects the same impl and asks the same question again.
		let case = TestCase::new(indoc! {"
			trait Loop { type Out; }
			impl u8: Loop { type Out = u8; }
			struct S<T>();
			impl<T: Loop::{ Out == <S<T> as Loop>::Out }> S<T>: Loop {
				type Out = T;
			}
			func f(x: <S<u8> as Loop>::Out) {}
		"});

		// Once, by the impl, at the requirement that names it again; the use
		// and the header's own `<S<T> as Loop>` stay silent.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
		case.diagnostics().assert_error_saying(
			"cycle detected when normalizing `<S<T> as Loop>::Out`",
		);
	}

	#[test]
	fn an_impl_requirement_loop_is_reported_once_whatever_the_source_order() {
		// The use is checked first; the impl's verdict still owns the loop.
		let case = TestCase::new(indoc! {"
			func f(x: <S<u8> as Loop>::Out) {}
			trait Loop { type Out; }
			impl u8: Loop { type Out = u8; }
			struct S<T>();
			impl<T: Loop::{ Out == <S<T> as Loop>::Out }> S<T>: Loop {
				type Out = T;
			}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
		case.diagnostics().assert_error_saying(
			"cycle detected when normalizing `<S<T> as Loop>::Out`",
		);
	}

	#[test]
	fn a_loop_through_stack_value_repr_is_reported_once() {
		// No definition owns it: the first request to find it reports it, and
		// the use asks the same request again.
		let case = TestCase::new(indoc! {"
			struct A(x: u32, y: <A as StackValue>::Repr);
			func f(a: A) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
		case.diagnostics().assert_error_saying(
			"cycle detected when normalizing `<A as StackValue>::Repr`",
		);
	}

	#[test]
	fn a_repr_loop_reached_inside_another_request_is_reported_once() {
		// `B`'s representation reaches `A`'s loop while its own is in flight.
		let case = TestCase::new(indoc! {"
			struct A(x: u32, y: <A as StackValue>::Repr);
			struct B(a: A);
			func f(b: B) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
	}

	#[test]
	fn a_repr_loop_written_in_a_self_type_is_reported_once() {
		// The written type's own checks find it before the receiver check,
		// which stays silent.
		let case = TestCase::new(indoc! {"
			impl A {
				func m(self: <A as StackValue>::Repr) {}
			}
			struct A(x: u32, y: <A as StackValue>::Repr);
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
	}

	#[test]
	fn an_impl_requirement_naming_a_concrete_instantiation_is_owned_by_the_impl()
	 {
		// Only `S<u8>` loops, but judging the impl's own requirements reaches
		// it, so the impl reports it once.
		let case = TestCase::new(indoc! {"
			trait Loop { type Out; }
			impl u8: Loop { type Out = u8; }
			struct S<T>();
			impl<T: Loop::{ Out == <S<u8> as Loop>::Out }> S<T>: Loop {
				type Out = T;
			}
			func f(x: <S<u8> as Loop>::Out) {}
		"});

		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
	}

	#[test]
	fn an_impl_selected_again_for_other_arguments_is_not_a_loop() {
		let mut case = TestCase::new(indoc! {"
			trait Tr { type X; }
			impl u64: Tr { type X = u8; }
			struct W<T>();
			impl<T: Tr::{ X == u8 }> W<T>: Tr { type X = u8; }
			func f(x: <W<W<u64>> as Tr>::X) {}
		"});

		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U8);
	}

	#[test]
	fn generic_impl_bound_equalities_are_proven_not_assumed() {
		// The impl applies exactly where its equality holds: `Value::Item` is
		// `i32`, `Other::Item` is not.
		let mut case = TestCase::new(indoc! {"
			trait Source { type Item; }
			trait Container { type Item; }
			struct Value();
			struct Other();
			struct Wrapper<T>();
			impl Value: Source { type Item = i32; }
			impl Other: Source { type Item = Bool; }
			impl<T: Source::{ Item == i32 }> Wrapper<T>: Container {
				type Item = i32;
			}
			func f(x: <Wrapper<Value> as Container>::Item) {}
			func g(x: <Wrapper<Other> as Container>::Item) {}
		"});
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		// Diagnosed; the written projection is kept and has no value.
		assert!(case.is_projection_param("g", 0));
		assert_eq!(
			case.try_normalized_param("g", 0),
			Err(SolverError::Poisoned)
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `Wrapper<Other>: Container` is not satisfied",
		);
	}

	#[test]
	fn generic_projection_cycle_appears_only_after_substitution() {
		let mut case = TestCase::new(indoc! {"
			trait Project { type Out; }
			struct Wrap<T>();
			struct End();
			struct Loop();
			impl<T: Project> Wrap<T>: Project { type Out = T::Out; }
			impl End: Project { type Out = i32; }
			impl Loop: Project { type Out = Wrap<Loop>::Out; }
			func finite(x: <Wrap<End> as Project>::Out) {}
			func cyclic(x: <Wrap<Loop> as Project>::Out) {}
		"});
		assert_eq!(case.normalized_param("finite", 0), TypeIndex::I32);
		// The loop exists only once `T := Loop` is substituted, but it passes
		// through `Loop`'s own value, a definition. The definitions are judged
		// first, so `Loop`'s value reports it once and is poisoned; `cyclic`'s
		// parameter then reaches that poisoned value and stays silent.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
		let signature = case.function_signature("cyclic");
		let (frame, written) = (
			signature.generic_params,
			case.sema.types.list(signature.param_types)[0],
		);
		assert!(matches!(
			case.sema.normalize(
				&case.strings,
				case.sema.assumption_envs.normalized(frame),
				written,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues
			),
			Err(SolverError::Poisoned)
		));
	}

	#[test]
	fn qualified_path_naming_a_trait_the_concrete_type_does_not_implement_is_diagnosed()
	 {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper();
			func f(x: <Wrapper as Container>::Item) { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::TraitBoundViolation.code())
		);
		// The unsatisfied requirement is diagnosed once, where it was written;
		// the type is kept as written.
		assert!(matches!(
			case.sema.types.resolve(case.param_types("f")[0]),
			Type::Alias { .. }
		));
	}

	/// Regression test: `TraitAssocType`'s own arm used to resolve at
	/// `GenericFrameIdx::ROOT` instead of forcing the trait header and using its
	/// `self_scope`, the way `TraitFunction`/`TraitConst` already did — so
	/// `Self` silently failed to resolve inside a declared bound's own
	/// `::{ .. }` clause (`type Item: Elem::{ Assoc == Self::Item }`
	/// below). Fixed to mirror its sibling arms exactly.
	#[test]
	fn assoc_type_declared_bound_can_reference_the_traits_own_self() {
		let case = TestCase::new(indoc! {"
			trait Elem { type Assoc; }
			trait Container {
				type Item: Elem::{ Assoc == Self::Item };
			}
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.assoc_type_signature("Container", "Item");
		let bound = case.sema.source_clauses.get(sig.bounds[0]);
		let SourceBinding {
			kind: BindingRequirement::Equals(_, value),
			..
		} = &bound.bindings[0]
		else {
			panic!("expected an `Assoc = ..` binding");
		};

		let container_index = case.trait_index("Container");
		match case.projection(value.inner) {
			Some((trait_index, Projection { base, .. })) => {
				assert_eq!(trait_index, container_index);
				let frame = case.sema.traits[usize::from(container_index)]
					.generic_params;
				assert_eq!(
					base,
					case.sema.generic_frames.param_types(frame)[0],
					"should resolve to the trait's own Self"
				);
			}
			other => panic!("expected a projection, got {other:?}"),
		}
	}

	#[test]
	fn a_bound_generic_params_associated_type_projects_through_the_bound() {
		let case = TestCase::new(indoc! {"
			trait HasSize { type Size: StackValue; }
			func f<T: HasSize>(x: T::Size) -> T::Size { x }
		"});

		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let sig = case.function_signature("f");
		assert_eq!(
			case.sema.types.list(sig.param_types)[0],
			sig.return_type,
			"`x: T::Size` and `-> T::Size` should resolve to the same projection"
		);
		assert!(matches!(
			case.sema.types.resolve(sig.return_type),
			Type::Alias { .. }
		));
	}

	#[test]
	fn a_missing_associated_type_on_a_bound_is_diagnosed() {
		let case = TestCase::new(indoc! {"
			trait Empty {}
			func f<T: Empty>(x: T::Missing) { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::NotATraitMember.code())
		);
		assert_eq!(case.param_types("f")[0], TypeIndex::ERROR);
	}

	#[test]
	fn two_bounds_both_declaring_the_same_associated_type_is_ambiguous() {
		let case = TestCase::new(indoc! {"
			trait A { type X; }
			trait B { type X; }
			func f<T: A + B>(x: T::X) { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::AmbiguousTraitMember.code())
		);
		assert_eq!(case.param_types("f")[0], TypeIndex::ERROR);
	}

	/// Verified against real rustc (`trait B: A<X = u32> {}`, `trait C: A<X
	/// = u64> {}`, `func f<T: B + C>() {}`): rejected immediately with
	/// `E0284`, zero uses of `T` anywhere past the bound list — bound
	/// well-formedness is checked once at declaration, not deferred to
	/// first use. wx matches that here (see `clauses::AssumptionEnv`);
	/// `a_functions_unused_bound_combination_with_conflicting_assoc_type_bindings_is_still_diagnosed`
	/// below re-checks the fully-unused case, which the old
	/// lazy-on-first-projection design let compile silently.
	#[test]
	fn a_functions_own_bound_combination_with_conflicting_assoc_type_bindings_is_diagnosed_eagerly()
	 {
		let case = TestCase::new(indoc! {"
			trait A { type X: StackValue; }
			trait B: A::{ X == u32 } {}
			trait C: A::{ X == u64 } {}
			func f<T: B + C>(x: T::X) { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateAssocTypeBinding.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"`T` requires conflicting bindings for `A::X`"
		);
		// The conflict is a fact about `A::X`'s *value*, not its identity —
		// `T::X` still names a perfectly real item (`A::X`), so it still
		// resolves to a normal projection rather than `TypeIndex::ERROR`.
		// Normalization cannot select either conflicting value, so the
		// existing bound-conflict diagnostic remains the only error.
		let param_ty = case.param_types("f")[0];
		match case.projection(param_ty) {
			Some((trait_index, _)) => {
				assert_eq!(trait_index, case.trait_index("A"));
			}
			other => panic!("expected a projection, got {other:?}"),
		}
	}

	/// Same source as the test above with the parameter dropped — `T` is
	/// never named anywhere past the bound list, so nothing would ever
	/// have demanded its merged closure under the old
	/// lazy-on-first-projection design, and this would have compiled
	/// clean. Verified this is still rejected (`E0284`) in real rustc too;
	/// eager computation in `resolve_generic_params` matches that.
	#[test]
	fn a_functions_unused_bound_combination_with_conflicting_assoc_type_bindings_is_still_diagnosed()
	 {
		let case = TestCase::new(indoc! {"
			trait A { type X; }
			trait B: A::{ X == u32 } {}
			trait C: A::{ X == u64 } {}
			func f<T: B + C>() { }
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateAssocTypeBinding.code())
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"`T` requires conflicting bindings for `A::X`"
		);
	}

	/// Verified against real rustc: `trait D: B + C {}` alone — no use of
	/// `Self::X` anywhere in `D`'s own body — still fails immediately
	/// (`E0284`), same as the function case above. `D`'s own closure is
	/// additionally what every future `T: D` bound would reuse, so it's
	/// computed once, right here, rather than re-merged per use site.
	#[test]
	fn a_traits_own_supertrait_combination_with_conflicting_assoc_type_bindings_is_diagnosed_eagerly()
	 {
		let source = indoc! {"
			trait A { type X; }
			trait B: A::{ X == u32 } {}
			trait C: A::{ X == u64 } {}
			trait D: B + C {}
		"};
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].code.as_deref(),
			Some(DiagnosticCode::DuplicateAssocTypeBinding.code())
		);
		let labels = &case.sema.diagnostics[0].labels;
		assert_eq!(labels.len(), 3);
		assert_eq!(&source[labels[0].range.clone()], "u64");
		assert_eq!(&source[labels[1].range.clone()], "u32");
		assert_eq!(&source[labels[2].range.clone()], "C");
	}

	#[test]
	fn direct_supertrait_conflict_points_to_second_bound() {
		let source = indoc! {"
			trait A { type X; }
			trait D: A::{ X == u32 } + A::{ X == u64 } {}
		"};
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		let labels = &case.sema.diagnostics[0].labels;
		assert_eq!(labels.len(), 3);
		assert_eq!(&source[labels[0].range.clone()], "u64");
		assert_eq!(&source[labels[1].range.clone()], "u32");
		assert_eq!(&source[labels[2].range.clone()], "A::{ X == u64 }");
	}

	#[test]
	fn conflicting_binding_does_not_poison_another_associated_type() {
		let case = TestCase::new(indoc! {"
			trait A { type X; type Y: StackValue; }
			trait B: A::{ X == u32 } {}
			trait C: A::{ X == u64 } {}
			func f<T: B + C>(x: T::Y) {}
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_ne!(case.param_types("f")[0], TypeIndex::ERROR);
	}

	#[test]
	fn nested_bound_conflict_is_still_diagnosed() {
		let source = indoc! {"
			trait Inner { type X; }
			trait Outer { type Item; }
			trait D: Outer::{ Item: Inner::{ X == u32 } } + Outer::{ Item: Inner::{ X == u64 } } + Outer::{ Item: Inner::{ X == u64 } } {}
		"};
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		let labels = &case.sema.diagnostics[0].labels;
		assert_eq!(&source[labels[0].range.clone()], "u64");
		assert_eq!(&source[labels[1].range.clone()], "u32");
	}

	#[test]
	fn conflict_within_one_nested_bound_list_is_diagnosed() {
		let source = indoc! {"
			trait Inner { type X; }
			trait Outer { type Item; }
			trait D: Outer::{ Item: Inner::{ X == u32 } + Inner::{ X == u64 } } {}
		"};
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		let labels = &case.sema.diagnostics[0].labels;
		assert_eq!(&source[labels[0].range.clone()], "u64");
		assert_eq!(&source[labels[1].range.clone()], "u32");
	}

	#[test]
	fn nested_supertrait_conflict_is_diagnosed_with_forward_references() {
		let source = indoc! {"
			trait Inner { type X; }
			trait Outer { type Item; }
			trait D: Outer::{ Item: B + C } {}
			trait B: Inner::{ X == u32 } {}
			trait C: Inner::{ X == u64 } {}
		"};
		let case = TestCase::new(source);

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(
			case.sema.diagnostics[0].message,
			"`Self` requires conflicting bindings for `Inner::X`"
		);
		let labels = &case.sema.diagnostics[0].labels;
		assert_eq!(&source[labels[0].range.clone()], "u64");
		assert_eq!(&source[labels[1].range.clone()], "u32");
		let frame =
			case.sema.traits[usize::from(case.trait_index("D"))].generic_params;
		// Both values stay, so the projection reads as ambiguous.
		assert_eq!(
			equality_values(&case, frame),
			[vec![TypeIndex::U32, TypeIndex::U64]]
		);
	}

	/// The values each projection `frame`'s first parameter assumes is equal
	/// to, one list per projection, in clause order.
	fn equality_values(
		case: &TestCase,
		frame: GenericFrameIdx,
	) -> Vec<Vec<TypeIndex>> {
		let clauses = case.sema.assumption_envs.assumed(frame);
		let mut groups: Vec<(TypeIndex, Vec<TypeIndex>)> = Vec::new();
		for clause in case
			.sema
			.clauses
			.equalities(clauses.resolved())
			.collect::<Vec<_>>()
		{
			match groups
				.iter_mut()
				.find(|(projection, _)| *projection == clause.projection)
			{
				Some((_, values)) => values.push(clause.value),
				None => groups.push((clause.projection, vec![clause.value])),
			}
		}
		groups.into_iter().map(|(_, values)| values).collect()
	}

	#[test]
	fn nested_conflict_survives_outer_equality_in_either_order() {
		let source = indoc! {"
			trait Inner { type X; }
			trait Outer { type Item; }
			trait D: Outer::{ Item: Inner::{ X == u32 } } + Outer::{ Item: Inner::{ X == u64 } } + Outer::{ Item == u32 } {}
			trait E: Outer::{ Item == u32 } + Outer::{ Item: Inner::{ X == u32 } } + Outer::{ Item: Inner::{ X == u64 } } {}
		"};
		let case = TestCase::new(source);

		// Each trait's conflict, then each `Item: Inner` read as `u32: Inner`
		// at its bound.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateAssocTypeBinding,
			DiagnosticCode::DuplicateAssocTypeBinding,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		for trait_name in ["D", "E"] {
			let frame = case.sema.traits
				[usize::from(case.trait_index(trait_name))]
			.generic_params;
			// `Item` keeps its one value; the nested `X` keeps both of its.
			let mut groups = equality_values(&case, frame);
			groups.sort();
			assert_eq!(
				groups,
				[vec![TypeIndex::U32], vec![TypeIndex::U32, TypeIndex::U64]],
				"{trait_name}"
			);
		}
	}

	#[test]
	fn inherited_nested_conflict_is_not_reported_again() {
		let case = TestCase::new(indoc! {"
			trait Inner { type X; }
			trait Outer { type Item; }
			trait D: Outer::{ Item: Inner::{ X == u32 } + Inner::{ X == u64 } } {}
			trait E: D {}
		"});

		assert_eq!(
			case.sema.diagnostics.len(),
			1,
			"{:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn a_bound_an_equality_makes_concrete_is_proved_in_either_order() {
		// `X = u32` makes `X: Mark` read `u32: Mark`, which no impl gives:
		// reported at the bound, so no impl of `D` or `E` is attempted.
		let case = TestCase::new(indoc! {"
			trait Mark {}
			trait A { type X; }
			trait D: A::{ X: Mark } + A::{ X == u32 } {}
			trait E: A::{ X == u32 } + A::{ X: Mark } {}
		"});

		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		for trait_name in ["D", "E"] {
			let frame = case.sema.traits
				[usize::from(case.trait_index(trait_name))]
			.generic_params;
			let clauses = case.sema.assumption_envs.requirements(frame);
			let membership = case
				.sema
				.clauses
				.traits(clauses.range())
				.find(|clause| clause.trait_index == case.trait_index("A"))
				.unwrap();
			let subject = case.sema.generic_frames.param_types(frame)[0];
			let written = written_bounds(
				&case.sema.types,
				&case.sema.assumption_envs,
				&case.sema.clauses,
				frame,
				subject,
			);
			assert_eq!(membership.source, written[0]);
			assert_eq!(equality_values(&case, frame), [vec![TypeIndex::U32]]);
		}
	}
	#[test]
	fn normalization_uses_direct_and_chained_equality_facts() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrapper();
			impl Wrapper: Container { type Item = i32; }
			func direct<T: Container::{ Item == i32 }>(x: T::Item) {}
			func chained<T: Container::{ Item == <Wrapper as Container>::Item }>(x: T::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["direct", "chained"] {
			assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
		}
	}

	#[test]
	fn normalization_rebinds_self_through_multiple_supertraits() {
		let mut case = TestCase::new(indoc! {"
			trait Base { type Item; }
			trait Middle: Base::{ Item == Self } {}
			trait Final: Middle {}
			func f<T: StackValue + Final>(x: T::Item) {}
			func g<U: StackValue + Final>(x: U::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "g"] {
			let frame = case.function_signature(name).generic_params;
			let ty = case.normalized_param(name, 0);
			assert!(ty == case.sema.generic_frames.param_types(frame)[0]);
		}
	}

	#[test]
	fn normalization_reads_nested_constraints_and_deduplicates_memberships() {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item: Inner; }
			func f<T: Outer::{ Item: Inner::{ Value == i32 } }>(x: T::Item::Value) {}
			func g<T: Outer::{ Item: Inner::{ Value == i32 } }>(x: <T::Item as Inner>::Value) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "g"] {
			assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
		}
	}

	#[test]
	fn normalization_reads_nested_constraints_without_a_declared_trait_bound() {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item; }
			func f<T: Outer::{ Item: Inner::{ Value == i32 } }>(x: T::Item::Value) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
	}

	#[test]
	fn normalization_rebinds_self_in_inherited_nested_facts() {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item; }
			trait Middle: Outer::{ Item: Inner::{ Value == Self } } {}
			trait Final: Middle {}
			func f<T: StackValue + Final>(x: T::Item::Value) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("f").generic_params;
		let ty = case.normalized_param("f", 0);
		assert!(ty == case.sema.generic_frames.param_types(frame)[0]);
	}

	#[test]
	fn normalization_rebinds_self_in_associated_declaration_facts() {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item: Inner::{ Value == Self }; }
			func f<T: StackValue + Outer>(x: T::Item::Value) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("f").generic_params;
		let ty = case.normalized_param("f", 0);
		assert!(ty == case.sema.generic_frames.param_types(frame)[0]);
	}

	#[test]
	fn normalization_preserves_nested_facts_when_an_outer_equality_supplies_a_value()
	 {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item; }
			func f<T: Outer::{ Item == U } + Outer::{ Item: Inner::{ Value == i32 } }, U>(x: T::Item::Value) {}
			func g<T: Outer::{ Item: Inner::{ Value == i32 } } + Outer::{ Item == U }, U>(x: <T::Item as Inner>::Value) {}
			func h<T: Outer::{ Item == U } + Outer::{ Item: Inner::{ Value == i32 } }, U>(x: <T::Item>::Value) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "g", "h"] {
			assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
		}
	}

	#[test]
	fn normalization_resolves_sibling_projection_equalities_in_either_order() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			func f<T: Container::{ Item == U::Item }, U: Container::{ Item == i32 }>(x: T::Item) {}
			func g<U: Container::{ Item == i32 }, T: Container::{ Item == U::Item }>(x: T::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "g"] {
			assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
		}
	}

	#[test]
	fn normalization_handles_reciprocal_integer_facts_without_conformance_checks()
	 {
		let mut case = TestCase::new(indoc! {"
			trait UnsignedInt { type Signed: SignedInt::{ Unsigned == Self }; }
			trait SignedInt { type Unsigned: UnsignedInt::{ Signed == Self }; }
			impl u8: UnsignedInt { type Signed = i8; }
			impl i8: SignedInt { type Unsigned = u8; }
			func f<T: StackValue + UnsignedInt>(x: <T::Signed as SignedInt>::Unsigned) {}
			func g<T: StackValue + SignedInt>(x: <T::Unsigned as UnsignedInt>::Signed) {}
			func concrete(x: <u8 as UnsignedInt>::Signed::Unsigned) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "g"] {
			let frame = case.function_signature(name).generic_params;
			let ty = case.normalized_param(name, 0);
			assert!(ty == case.sema.generic_frames.param_types(frame)[0]);
		}
		assert_eq!(case.normalized_param("concrete", 0), TypeIndex::U8);
	}

	#[test]
	fn normalization_blocks_tautological_mutual_and_structural_abstract_equalities()
	 {
		let case = TestCase::new(indoc! {"
			trait Pair { type First: StackValue; type Second: StackValue; }
			func tautology<T: Pair::{ First == T::First }>(x: T::First) {}
			func mutual<T: Pair::{ First == T::Second, Second == T::First }>(x: T::First, y: T::Second) {}
			func structural<T: Pair::{ First == (T::First, T::First) }>(x: T::First) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["tautology", "mutual", "structural"] {
			for &ty in case
				.sema
				.types
				.list(case.function_signature(name).param_types)
			{
				assert!(matches!(
					case.sema.types.resolve(ty),
					Type::Alias { .. }
				));
			}
		}
	}

	#[test]
	fn normalization_leaves_competing_symbolic_equalities_unresolved() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item: StackValue; }
			func f<T: Container::{ Item == U } + Container::{ Item == V }, U: StackValue, V: StackValue>(x: T::Item) {}
			func equivalent<T: Container::{ Item == U::Item } + Container::{ Item == i32 }, U: Container::{ Item == i32 }>(x: T::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "equivalent"] {
			assert!(matches!(
				case.sema.types.resolve(
					case.sema
						.types
						.list(case.function_signature(name).param_types)[0]
				),
				Type::Alias { .. }
			));
		}
	}

	#[test]
	fn normalization_does_not_cache_an_unfinished_assumption_set() {
		with_pending_core_signatures(
			"type i32; trait Container { type Item; } func f<T: Container::{ Item == i32 }>() {} pub trait Call { type Args; type Result; } pub trait Function: Call {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
			|sema, builder| {
				let query = SignatureQuery::Function(FunctionIdx::new(0));
				let _ = builder.ensure_signature(
					sema,
					QueryInfo {
						query,
						requested_at: None,
					},
				);
				let frame = sema.functions[0].generic_params;
				let base = sema.generic_frames.param_types(frame)[0];
				let assoc_type_index =
					match sema.decls.traits[0].members[0].kind {
						MemberKind::AssociatedType(index) => index,
						_ => unreachable!(),
					};
				let projection =
					sema.types.intern_projection(assoc_type_index, base);
				let assumption_env = sema.assumption_envs.written(frame);
				let clauses = sema.assumption_envs.get(assumption_env).clauses;
				*sema.assumption_envs.clauses_mut(assumption_env) =
					PublishedClauses::Provisional(clauses.range());
				assert_eq!(
					sema.normalize(
						builder.strings,
						sema.assumption_envs.written(frame),
						projection,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues
					),
					Err(SolverError::Pending)
				);
				*sema.assumption_envs.clauses_mut(assumption_env) = clauses;
				assert_eq!(
					sema.normalize(
						builder.strings,
						sema.assumption_envs.written(frame),
						projection,
						NormalizationDepth::Deep,
						RewriteMode::TypesAndValues
					),
					Ok(TypeIndex::I32)
				);
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
			},
		);
	}
	#[test]
	fn contextual_equalities_agree_after_self_substitution() {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item: Inner::{ Value == Self }; }
			func f<T: StackValue + Outer::{ Item: Inner::{ Value == T } }>(
				x: T::Item::Value,
			) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		let frame = case.function_signature("f").generic_params;
		let ty = case.normalized_param("f", 0);
		assert!(ty == case.sema.generic_frames.param_types(frame)[0]);
	}

	#[test]
	fn equality_rhs_can_read_a_later_siblings_nested_memberships() {
		let mut case = TestCase::new(indoc! {"
			trait Inner { type Value; }
			trait Outer { type Item; }
			func f<T: Outer::{ Item == U::Item::Value }, U: Outer::{ Item: Inner::{ Value == i32 } }>(x: T::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
	}

	#[test]
	fn mutually_referencing_associated_bound_facts_do_not_require_conformance()
	{
		let case = TestCase::new(indoc! {"
			trait Value { type Item: StackValue; }
			trait Pair {
				type First: Value::{ Item == Self::Second::Item };
				type Second: Value::{ Item == Self::First::Item };
			}
			func f<T: Pair>(x: T::First::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		assert!(matches!(
			case.sema.types.resolve(case.param_types("f")[0]),
			Type::Alias { .. }
		));
	}
	#[test]
	fn normalization_reads_facts_through_multiple_nested_projection_sources() {
		let mut case = TestCase::new(indoc! {"
			trait Leaf { type Value; }
			trait Branch { type Item; }
			trait Outer { type Branch; }
			func f<T: Outer::{ Branch: Branch::{ Item: Leaf::{ Value == i32 } } }>(x: T::Branch::Item::Value) {}
			func g<T: Outer::{ Branch: Branch::{ Item: Leaf::{ Value == i32 } } }>(x: <T::Branch::Item as Leaf>::Value) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for name in ["f", "g"] {
			assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
		}
	}

	#[test]
	fn nested_projection_sources_keep_the_declaring_self_context() {
		let mut case = TestCase::new(indoc! {"
			trait Leaf { type Value; }
			trait Branch { type Item; }
			trait Marked: StackValue + Branch::{ Item: Leaf::{ Value == Self } } {}
			trait Outer { type Branch: Marked; }
			func f<T: Outer>(x: T::Branch::Item::Value, y: T::Branch) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		// Written differently (`T::Branch::Item::Value` and `T::Branch`), the
		// same type once the nested `Value = Self` is read with `Self` rebound.
		let value = case.normalized_param("f", 0);
		assert_eq!(value, case.normalized_param("f", 1));
	}

	#[test]
	fn source_equalities_preserve_projections_inside_compound_types() {
		let mut case = TestCase::new(indoc! {"
			trait Container { type Item; }
			struct Wrap<X>();
			func f<U: Container::{ Item == i32 }, T: Container::{ Item == Wrap<(U::Item, i32)> }>(x: T::Item) {}
			func g<T: Container::{ Item == Wrap<(U::Item, i32)> }, U: Container::{ Item == i32 }>(x: T::Item) {}
		"});
		assert!(
			case.sema.diagnostics.is_empty(),
			"{:?}",
			case.sema.diagnostics
		);
		for (name, t_index, u_index) in [("f", 1, 0), ("g", 0, 1)] {
			let signature = case.function_signature(name);
			let source =
				case.declared_clauses(signature.generic_params, t_index);
			let BindingRequirement::Equals(_, value) =
				source[0].bindings[0].kind
			else {
				panic!("expected equality");
			};
			let types = &case.sema.types;
			let Type::Struct { type_args, .. } = types.resolve(value.inner)
			else {
				panic!("expected Wrap");
			};
			let Type::Tuple { elements } =
				types.resolve(types.list(*type_args)[0])
			else {
				panic!("expected tuple");
			};
			let Some(Projection { base, .. }) =
				types.projection(types.list(*elements)[0])
			else {
				panic!("source must retain U::Item");
			};
			assert!(
				base == case
					.sema
					.generic_frames
					.param_types(signature.generic_params)
					[u_index as usize]
			);
			let (frame, written) = (
				signature.generic_params,
				case.sema.types.list(signature.param_types)[0],
			);
			let normalized = case.normalized(frame, written);
			let types = &case.sema.types;
			let Type::Struct { type_args, .. } = types.resolve(normalized)
			else {
				panic!("expected normalized Wrap");
			};
			let Type::Tuple { elements } =
				types.resolve(types.list(*type_args)[0])
			else {
				panic!("expected normalized tuple");
			};
			assert_eq!(
				case.sema.types.list(*elements),
				&[TypeIndex::I32, TypeIndex::I32]
			);
		}
	}

	#[test]
	fn bound_reservations_survive_invalid_occurrences_and_signature_demands() {
		let mut case = TestCase::new(indoc! {"
			trait Leaf { type Value; }
			trait Outer { type Item; }
			func f<T: i32 + Outer::{ Missing: Leaf, Item: i32 + Leaf::{ Value == Later<U> }, Item: Leaf }, U: Outer>(x: T::Item::Value) {}
			struct Later<X: Outer>();
		"});
		assert_eq!(
			case.sema.diagnostics.len(),
			4,
			"{:?}",
			case.sema.diagnostics
		);
		for (code, count) in [
			(DiagnosticCode::NotATraitBound, 2),
			(DiagnosticCode::NotATraitMember, 1),
			(DiagnosticCode::DuplicateAssocTypeBinding, 1),
		] {
			assert_eq!(
				case.sema
					.diagnostics
					.iter()
					.filter(|d| d.code.as_deref() == Some(code.code()))
					.count(),
				count
			);
		}
		// Stored as `T::Item::Value`; the valid nested facts it reads still
		// mean `Later<U>`.
		let frame = case.function_signature("f").generic_params;
		let ty = case.normalized_param("f", 0);
		let Type::Struct {
			struct_index,
			type_args,
		} = case.sema.types.resolve(ty)
		else {
			panic!("valid nested facts must remain usable");
		};
		assert_eq!(*struct_index, case.struct_index("Later"));
		assert!(
			case.sema.types.list(*type_args)[0]
				== case.sema.generic_frames.param_types(frame)[1]
		);
	}

	/// Regression test: `type_satisfies_trait` (satisfaction.rs) used to
	/// check only an abstract projection's effective trait memberships and
	/// never normalize it, so a projection that reduces to a concrete type
	/// satisfying the trait (here `U::Item` reduces to `i32`, and `i32:
	/// Marker`) was rejected outright. Fixed by falling back to
	/// `normalize_head` the same way `find_trait_impl` (members.rs) does.
	#[test]
	fn satisfaction_normalizes_an_abstract_projection_before_checking_trait_membership()
	 {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			impl i32: Marker {}
			trait Value { type Item; }
			struct Need<X: Marker>();

			func f<U: Value::{ Item == i32 }>(x: Need<U::Item>) {}
		"});
		assert_eq!(
			*case.sema.diagnostics,
			Vec::new(),
			"{:?}",
			case.sema.diagnostics
		);
	}

	/// Regression test: structural impl matching used to normalize only the
	/// receiver's head (`normalize_head`), so a receiver whose *nested* type
	/// argument was an unreduced projection (`Wrap<S::Item>` where
	/// `S::Item` reduces to `i32`) failed to match a concrete impl (`impl
	/// Result for Wrap<i32>`) even though the reduced receiver would match.
	/// Fixed by deep-normalizing the receiver once in
	/// `match_impl_target_and_bounds`, the point every matching caller
	/// converges on.
	#[test]
	fn structural_match_normalizes_nested_receiver_type_arguments() {
		let case = TestCase::new(indoc! {"
			trait Value { type Item; }
			trait Result { type Out; }
			struct Wrap<T>();
			impl Wrap<i32>: Result { type Out = i32; }

			func f<S: Value::{ Item == i32 }>(x: <Wrap<S::Item> as Result>::Out) {}
		"});
		assert_eq!(
			*case.sema.diagnostics,
			Vec::new(),
			"{:?}",
			case.sema.diagnostics
		);
	}

	/// Regression test for a bug in `union_trait_bound`'s merge: a concrete
	/// conflict (`u32` vs `u64`) arriving with a symbolic fact (`V::Item`)
	/// merged in between used to go completely undiagnosed, because the
	/// `Ambiguous`-vs-`Equals` merge case only deduped by value equality
	/// instead of also checking `known_distinct` against every existing
	/// candidate. `add_equality_fact` now runs that check uniformly for
	/// every merge shape, so this and the reordered case below (where the
	/// two concrete facts merge before the symbolic one arrives) both
	/// diagnose the same way regardless of order.
	#[test]
	fn conflicting_equality_is_diagnosed_around_a_symbolic_middle_term() {
		let case = TestCase::new(indoc! {"
			trait A { type Item; }
			trait Value { type Item; }

			func f<V: Value, T: A::{ Item == u32 } + A::{ Item == V::Item } + A::{ Item == u64 }>() {}
		"});
		assert!(
			case.sema.diagnostics.iter().any(|d| d.code.as_deref()
				== Some(DiagnosticCode::DuplicateAssocTypeBinding.code())),
			"expected u32/u64 to still be flagged as conflicting even with a symbolic term between them: {:?}",
			case.sema.diagnostics
		);
	}

	#[test]
	fn conflicting_equality_is_diagnosed_with_symbolic_term_last() {
		let case = TestCase::new(indoc! {"
			trait A { type Item; }
			trait Value { type Item; }

			func f<V: Value, T: A::{ Item == u32 } + A::{ Item == u64 } + A::{ Item == V::Item }>() {}
		"});
		assert!(
			case.sema.diagnostics.iter().any(|d| d.code.as_deref()
				== Some(DiagnosticCode::DuplicateAssocTypeBinding.code())),
			"{:?}",
			case.sema.diagnostics
		);
	}

	mod sweep_complete {
		use super::*;
		use crate::tir::clauses::Readiness;

		#[test]
		fn swept_context_preserves_evidence_for_a_normalized_parameter() {
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U: StackValue>(x: T::Item) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let signature = case.function_signature("f");
			let frame = signature.generic_params;
			let written = case.sema.types.list(signature.param_types)[0];
			let params = case.sema.generic_frames.param_types(frame);
			let (t, u) = (params[0], params[1]);
			// The parameter is stored as `T::Item` and means `U`; the evidence
			// about `T::Item` is kept as written in the written env, and reads
			// `U: Marker` in the normalized one.
			assert!(matches!(
				case.sema.types.resolve(written),
				Type::Alias { .. }
			));
			assert_eq!(case.normalized(frame, written), u);
			let stored = u;
			let item = match case.sema.decls.traits
				[usize::from(case.trait_index("Container"))]
			.members[0]
				.kind
			{
				MemberKind::AssociatedType(index) => index,
				_ => unreachable!(),
			};
			let projection = case.sema.types.intern_projection(item, t);
			assert!(
				memberships(
					&case.sema,
					case.sema.assumption_envs.written(frame)
				)
				.contains(&(projection, case.trait_index("Marker")))
			);
			let normalized = memberships(
				&case.sema,
				case.sema.assumption_envs.normalized(frame),
			);
			assert!(normalized.contains(&(u, case.trait_index("Marker"))));
			assert!(
				!normalized.contains(&(projection, case.trait_index("Marker")))
			);
			let clauses = case.sema.assumption_envs.requirements(frame);
			let equalities = case
				.sema
				.clauses
				.equalities(clauses.resolved())
				.collect::<Vec<_>>();
			assert_eq!(equalities.len(), 1);
			assert_eq!(equalities[0].projection, projection);
			assert_eq!(equalities[0].value, stored);
			let BindingRequirement::Equals(_, source) =
				case.sema.source_clauses.binding(equalities[0].source).kind
			else {
				panic!()
			};
			assert_eq!(source.inner, stored);
		}

		#[test]
		fn successful_deferred_checks_keep_symbolic_source_evidence() {
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<X: Marker>();
                impl i32: Marker {}
                func f<T: Container::{ Item == Need<U::Item> }, U: Container::{ Item == i32 }>(x: T::Item) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let signature = case.function_signature("f");
			let frame = signature.generic_params;
			let written = case.sema.types.list(signature.param_types)[0];
			// `T::Item` means `Need<i32>`...
			let stored = case.normalized(frame, written);
			let Type::Struct { type_args, .. } =
				case.sema.types.resolve(stored)
			else {
				panic!()
			};
			assert_eq!(case.sema.types.list(*type_args), &[TypeIndex::I32]);
			// ...while the stored clause keeps `U::Item` symbolic.
			let clauses = case.sema.assumption_envs.requirements(frame);
			let clause = case
				.sema
				.clauses
				.equalities(clauses.resolved())
				.collect::<Vec<_>>()[0];
			let (raw, source) = (clause.value, clause.source);
			let Type::Struct { type_args, .. } = case.sema.types.resolve(raw)
			else {
				panic!()
			};
			assert!(matches!(
				case.sema.types.resolve(case.sema.types.list(*type_args)[0]),
				Type::Alias { .. }
			));
			let BindingRequirement::Equals(_, value) =
				case.sema.source_clauses.binding(source).kind
			else {
				panic!()
			};
			assert_eq!(value.inner, raw);
		}

		fn memberships(
			registry: &Semantics,
			assumption_context: AssumptionEnvIdx,
		) -> Vec<(TypeIndex, TraitIdx)> {
			let tables = registry.clause_tables();
			assert_eq!(
				tables.assumptions_readiness(assumption_context),
				Readiness::Ready
			);
			tables
				.assumed_traits(assumption_context)
				.map(|(subject, trait_ref)| (subject, trait_ref.trait_index))
				.collect()
		}

		#[test]
		fn method_context_keeps_local_evidence_about_an_outer_parameter() {
			let mut case = TestCase::checked(indoc! {"
                trait Outer: StackValue {}
                trait Marker {}
                trait Container { type Item; }
                struct Host<T>();
                impl<T: Outer> Host<T> {
                    func scoped<U: Container::{ Item == T } + Container::{ Item: Marker }>(self: Self, x: U::Item) {}
                    func plain(self: Self, x: T) {}
                }
                func free() {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let function = |name| {
				case.sema
					.decls
					.functions
					.iter()
					.position(|decl| {
						case.strings
							.resolve(case.sema.decls.item(decl.loc).name.inner)
							== Some(name)
					})
					.unwrap()
			};
			let scoped = function("scoped");
			let plain = function("plain");
			let free = function("free");
			let outer_frame = case.sema.inherent_impls
				[usize::from(case.inherent_impl_index("Host"))]
			.as_ref()
			.unwrap()
			.generic_params;
			let outer = case.sema.generic_frames.param_types(outer_frame)[0];
			let frame = case.sema.functions[scoped].generic_params;
			assert_ne!(
				frame, outer_frame,
				"the normalized parameter's owner is not the body's context"
			);
			// `U::Item` is stored as written and means the outer parameter `T`.
			let written = case
				.sema
				.types
				.list(case.sema.functions[scoped].param_types)[1];
			assert_eq!(case.normalized(frame, written), outer);
			let plain_cx = case.sema.functions[plain].generic_params;
			assert_eq!(
				plain_cx,
				case.sema.inherent_impls
					[usize::from(case.inherent_impl_index("Host"))]
				.as_ref()
				.unwrap()
				.generic_params
			);
			let free_cx = case.sema.functions[free].generic_params;
			assert_eq!(free_cx, GenericFrameIdx::ROOT);
			let local = memberships(
				&case.sema,
				case.sema.assumption_envs.normalized(frame),
			);
			assert!(local.contains(&(outer, case.trait_index("Outer"))));
			assert!(
				local
					.iter()
					.any(|&(_, index)| index == case.trait_index("Marker"))
			);
			assert_eq!(
				memberships(
					&case.sema,
					case.sema.assumption_envs.normalized(plain_cx)
				),
				vec![
					(outer, case.trait_index("Outer")),
					(outer, case.sema.decls.intrinsics.stack_value.unwrap())
				]
			);
			assert!(
				memberships(
					&case.sema,
					case.sema.assumption_envs.normalized(free_cx)
				)
				.is_empty()
			);
		}

		#[test]
		fn trait_body_context_and_instantiated_declaration_bounds_survive_the_sweep()
		 {
			use crate::tir::types::Substitution;
			let mut case = TestCase::checked(indoc! {"
                trait Project { type Output; }
                trait Parent: StackValue {}
                trait Child: Parent {
					type Item: StackValue + Project::{ Output == Self };
                    func provided(self: Self, x: Self::Item) {}
                }
                func user<T: Child>(x: T::Item) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			let index = case
				.sema
				.decls
				.functions
				.iter()
				.position(|decl| {
					case.strings
						.resolve(case.sema.decls.item(decl.loc).name.inner)
						== Some("provided")
				})
				.unwrap();
			let frame = case.sema.functions[index].generic_params;
			let self_frame = case.sema.traits
				[usize::from(case.trait_index("Child"))]
			.generic_params;
			let trait_self =
				case.sema.generic_frames.param_types(self_frame)[0];
			assert_eq!(frame, self_frame);
			assert_eq!(
				case.sema.types.list(case.sema.functions[index].param_types)[0],
				trait_self
			);
			let facts = memberships(
				&case.sema,
				case.sema.assumption_envs.normalized(frame),
			);
			assert!(facts.contains(&(trait_self, case.trait_index("Child"))));
			assert!(facts.contains(&(trait_self, case.trait_index("Parent"))));
			let signature = case.function_signature("user");
			let subject = case.sema.types.list(signature.param_types)[0];
			let receiver = case
				.sema
				.generic_frames
				.param_types(signature.generic_params)[0];
			// `Item`'s declaration states its equality with `Self` read as
			// the receiver.
			let tables = case.sema.clause_tables();
			let sources = tables.declarations_of(
				&case.sema.types,
				case.sema
					.assumption_envs
					.normalized(signature.generic_params),
				subject,
				128,
			);
			assert_eq!(sources.readiness, Readiness::Ready);
			let mut equalities = Vec::new();
			for source in sources {
				for clause in tables
					.clauses
					.equalities(source.clauses.resolved())
					.collect::<Vec<_>>()
				{
					equalities.push((clause.value, source.context.unwrap()));
				}
			}
			assert_eq!(equalities.len(), 1);
			let (value, sema) = equalities[0];
			assert_eq!(sema.receiver, receiver);
			let rhs = case.sema.types.substitute(
				value,
				Substitution {
					frames: &case.sema.generic_frames,
					frame: sema.frame,
					args: &[sema.receiver],
				},
			);
			assert_eq!(rhs, receiver);
		}

		#[test]
		fn satisfaction_overflow_is_diagnosed_when_no_trait_subject_matches() {
			let nested = format!(
				"{}Next == U{}",
				"Next: Node::{ ".repeat(16),
				" }".repeat(16)
			);
			let source = format!(
				"trait Node {{ type Next: Node + StackValue; }} trait Marker {{}} func f<T: Node::{{ {nested} }}, U: Node + StackValue>(x: T{path}) {{}}",
				path = "::Next".repeat(16)
			);
			with_pending_signatures(&source, |sema, builder| {
				builder.build(sema);
				let function = sema
					.decls
					.functions
					.iter()
					.position(|decl| {
						builder
							.strings
							.resolve(sema.decls.item(decl.loc).name.inner)
							== Some("f")
					})
					.unwrap();
				let marker = TraitIdx::new(
					sema.decls
						.traits
						.iter()
						.position(|decl| {
							builder
								.strings
								.resolve(sema.decls.item(decl.loc).name.inner)
								== Some("Marker")
						})
						.unwrap() as u32,
				);
				let frame = sema.functions[function].generic_params;
				let ty =
					sema.types.list(sema.functions[function].param_types)[0];
				sema.solver.set_limit_for_test(8);
				// Overflow is returned as such, never folded into "not a member" or
				// an error type; the site that asked owns the report.
				assert_eq!(
					sema.find_trait_impl_query(
						builder.strings,
						sema.assumption_envs.normalized(frame),
						ty,
						marker
					)
					.map(|found| found.is_some()),
					Err(SolverError::Overflow)
				);
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
				sema.solver.set_limit_for_test(128);
				assert_eq!(
					sema.find_trait_impl_query(
						builder.strings,
						sema.assumption_envs.normalized(frame),
						ty,
						marker
					)
					.map(|found| found.is_some()),
					Ok(false)
				);
				assert!(sema.diagnostics.is_empty());
			});
		}
	}

	/// A member is selected off the receiver as written: from bounds declared
	/// for it, or its head constructor, never through an equality
	/// (`notes/member-selection-and-equalities.md`).
	mod member_selection_on_written_receivers {
		use super::*;

		const PRELUDE: &str = "memory heap: u32;\n\
			trait Tr { type A; }\n\
			trait Tr2 { type Inner: StackValue; const LEN: u32; }\n\
			struct W();\n\
			impl W: Tr2 { type Inner = u8; const LEN: u32 = 4; }\n\
			impl W { func new() -> W { W() } }\n";

		fn case(source: &str) -> TestCase {
			TestCase::new(&format!("{PRELUDE}{source}"))
		}

		#[test]
		fn an_associated_type_is_not_selected_through_an_equality() {
			let case = case("func f<T: Tr::{ A == W }>(x: T::A::Inner) {}");
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
			case.diagnostics()
				.assert_error_saying("`T::A` is `W` here: write `W::Inner`");
		}

		#[test]
		fn an_equality_to_a_parameter_names_the_parameter() {
			let case =
				case("func f<T: Tr::{ A == U }, U: Tr2>(x: T::A::Inner) {}");
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
			case.diagnostics()
				.assert_error_saying("`T::A` is `U` here: write `U::Inner`");
		}

		#[test]
		fn an_associated_constant_is_not_selected_through_an_equality() {
			let case =
				case("func f<T: Tr::{ A == W }>(x: heap::*[u8; T::A::LEN]) {}");
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
			case.diagnostics()
				.assert_error_saying("`T::A` is `W` here: write `W::LEN`");
		}

		#[test]
		fn a_bound_selects_the_member_whatever_the_equality() {
			let mut case = case(
				"func f<T: Tr::{ A == W } + Tr::{ A: Tr2 }>(x: T::A::Inner) {}",
			);
			case.diagnostics().assert_none();
			assert_eq!(case.normalized_param("f", 0), TypeIndex::U8);
		}

		#[test]
		fn a_qualified_path_names_the_trait() {
			let mut case =
				case("func f<T: Tr::{ A == W }>(x: <T::A as Tr2>::Inner) {}");
			case.diagnostics().assert_none();
			assert_eq!(case.normalized_param("f", 0), TypeIndex::U8);
		}

		#[test]
		fn a_projection_with_no_bound_and_no_equality_has_no_help() {
			let case = case("func f<T: Tr>(x: T::A::Inner) {}");
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::NotATraitMember]);
			assert!(
				case.diagnostics().all().iter().all(|d| d
					.notes
					.iter()
					.all(|note| !note.contains("write"))),
				"{}",
				case.diagnostics().render()
			);
		}

		#[test]
		fn a_path_in_a_body_follows_the_same_rule() {
			let case = case(
				"func f<T: Tr::{ A == W }>() { local y: T::A::Inner = 0; }",
			);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
			case.diagnostics()
				.assert_error_saying("`T::A` is `W` here: write `W::Inner`");
		}

		#[test]
		fn an_inherent_function_is_not_selected_through_an_equality() {
			let case = case(
				"func f<T: Tr::{ A == W }>() { local w: W = T::A::new(); }",
			);
			case.diagnostics()
				.assert_error_saying("`T::A` is `W` here: write `W::new`");
		}

		#[test]
		fn a_value_of_the_projection_uses_its_normal_form() {
			let case = case(
				"func f<T: Tr::{ A == W }>(x: T::A) -> W { local y: T::A = W(); y }",
			);
			case.diagnostics().assert_none();
		}
	}

	/// Each frame's env is normalized once every signature exists: its clauses
	/// rewritten by the equalities in scope
	/// (`notes/member-selection-and-equalities.md`, decision 2).
	mod env_normalization {
		use super::*;

		const PRELUDE: &str = "trait Marker {}\n\
			trait Container { type Item; }\n\
			struct Need<X: Marker>();\n";

		fn case(source: &str) -> TestCase {
			TestCase::new(&format!("{PRELUDE}{source}"))
		}

		#[test]
		fn a_declared_bound_reaches_through_an_equality() {
			// Every impl of `Lent` proves its `Item: Marker`, so whatever `U`
			// is at a use is `Marker`: the equality gives it, not requires it.
			case(
				"trait Lent { type Item: Marker; }\n\
				func f<T: Lent::{ Item == U }, U>(x: Need<U>) {}",
			)
			.diagnostics()
			.assert_none();
		}

		#[test]
		fn a_declared_bound_is_still_required_of_a_concrete_value() {
			case(
				"trait Lent { type Item: Marker; }\n\
				func f<T: Lent::{ Item == i32 }>() {}",
			)
			.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		}

		#[test]
		fn a_clause_rewritten_to_a_concrete_type_is_proved_at_its_bound() {
			let source = format!(
				"{PRELUDE}func f<T: Container::{{ Item == i32 }} + Container::{{ Item: Marker }}>() {{}}"
			);
			let case = TestCase::new(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
			case.diagnostics().assert_error_with(
				DiagnosticCode::TraitBoundViolation,
				|diagnostic| {
					let label = &diagnostic.labels[0];
					assert_eq!(
						&source[label.range.clone()],
						"Marker",
						"reported at the bound it rewrites"
					);
				},
			);
		}

		#[test]
		fn a_rewritten_clause_holds_for_the_value() {
			case("func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U>(x: Need<U>) {}")
				.diagnostics()
				.assert_none();
		}

		#[test]
		fn a_member_sees_its_parents_rewritten_facts() {
			case("struct S<T, V>();\n\
				impl<T: Container::{ Item == V } + Container::{ Item: Marker }, V> S<T, V> {\n\
					func n<X: Marker>(x: Need<V>, y: Need<X>) {}\n\
				}")
			.diagnostics()
			.assert_none();
		}

		#[test]
		fn a_rewritten_clause_equal_to_a_written_one_is_silent() {
			case("func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U: Marker>(x: Need<U>) {}")
				.diagnostics()
				.assert_none();
		}

		#[test]
		fn a_body_path_resolves_as_its_signature_path() {
			// Selection reads the clauses as written in a body too, though the
			// body's normalized env states `U: Project`.
			case("trait Project { type Output: StackValue; }\n\
				func f<T: Container::{ Item == U } + Container::{ Item: Project }, U>(x: T::Item::Output) -> T::Item::Output {\n\
					local y: T::Item::Output = x;\n\
					y\n\
				}")
			.diagnostics()
			.assert_none();
		}
	}

	mod contextual_members {
		use super::*;
		use crate::tir::members::{
			ApplicableMember, MemberLookup, TraitImplLookup,
			TraitMemberSelection,
		};

		#[test]
		fn an_equal_subject_supports_only_the_qualified_member() {
			// `Item: Project` is stated of `T::Item`, not of `U`: the
			// unqualified `U::Output` selects nothing, the qualified one names
			// the trait, and checking proves `U: Project` through `Item = U`.
			let case = TestCase::checked(indoc! {"
                trait Project { type Output: StackValue; }
                trait Container { type Item; }
                func f<T: Container::{ Item == U } + Container::{ Item: Project }, U>(x: U::Output, y: <U as Project>::Output) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::NotATraitMember.code())
			);
			let signature = case.function_signature("f");
			assert_eq!(
				case.sema.types.list(signature.param_types)[0],
				TypeIndex::ERROR
			);
			let Some((
				trait_index,
				Projection {
					declaration: assoc_type_index,
					base,
				},
			)) =
				case.projection(case.sema.types.list(signature.param_types)[1])
			else {
				panic!("ordinary projection expected")
			};
			assert_eq!(trait_index, case.trait_index("Project"));
			assert!(
				matches!(case.sema.decls.traits[usize::from(case.trait_index("Project"))].members[0].kind, MemberKind::AssociatedType(index) if index == assoc_type_index)
			);
			assert_eq!(
				base,
				case.sema
					.generic_frames
					.param_types(signature.generic_params)[1]
			);
		}

		#[test]
		fn associated_declaration_bounds_supply_no_members_through_equality() {
			// `Item: Project` belongs to `T::Item`. `Item = U` lends it to `U`
			// in the normalized env, but a path selects through bounds as
			// written, so `U::Output` needs `U: Project` written.
			let case = TestCase::checked(indoc! {"
                trait Project { type Output: StackValue; }
                trait Container { type Item: Project; }
                func f<T: Container::{ Item == U }, U>(x: U::Output) {}
                func g<T: Container::{ Item == U }, U: Project>(x: U::Output) {}
            "});

			case.diagnostics()
				.assert_codes(&[DiagnosticCode::NotATraitMember]);
			assert!(
				matches!(case.projection(case.sema.types.list(case.function_signature("g").param_types)[0]), Some((trait_index, _)) if trait_index == case.trait_index("Project"))
			);
		}

		#[test]
		fn equivalent_traits_are_deduplicated_but_distinct_traits_are_ambiguous()
		 {
			let valid = TestCase::checked(indoc! {"
                trait Project { type Output: StackValue; }
                trait Container { type Item: Project; }
                func f<T: Container::{ Item: Project }>(x: T::Item::Output) {}
            "});
			assert!(
				valid.sema.diagnostics.is_empty(),
				"{:?}",
				valid.sema.diagnostics
			);
			let ambiguous = TestCase::checked(indoc! {"
                trait Left { type Output; }
                trait Right { type Output; }
                trait Container { type Item; }
                func f<T: Container::{ Item: Left + Right }>(x: T::Item::Output) {}
            "});
			assert_eq!(
				ambiguous.sema.diagnostics.len(),
				1,
				"{:?}",
				ambiguous.sema.diagnostics
			);
			assert_eq!(
				ambiguous.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::AmbiguousTraitMember.code())
			);
			assert_eq!(ambiguous.sema.diagnostics[0].notes.len(), 2);
		}

		#[test]
		fn contextual_member_evidence_does_not_escape_to_a_sibling() {
			let case = TestCase::checked(indoc! {"
                trait Project { type Output: StackValue; }
                trait Container { type Item; }
                struct Host<T>();
                impl<T> Host<T> {
                    func scoped<U: Container::{ Item == T } + Container::{ Item: Project }>(x: <T as Project>::Output) {}
                    func sibling(x: T::Output) {}
                }
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::NotATraitMember.code())
			);
			let signature = |name| {
				let name = case.strings.get(name).unwrap();
				let index = case
					.sema
					.decls
					.functions
					.iter()
					.position(|decl| {
						case.sema.decls.item(decl.loc).name.inner == name
					})
					.unwrap();
				&case.sema.functions[index]
			};
			assert_ne!(
				case.sema.types.list(signature("scoped").param_types)[0],
				TypeIndex::ERROR
			);
			assert_eq!(
				case.sema.types.list(signature("sibling").param_types)[0],
				TypeIndex::ERROR
			);
		}

		#[test]
		fn qualified_bindings_can_depend_on_a_later_binding_of_the_same_parameter()
		 {
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type A; type B; }
                trait Project { type Output; }
                struct Need<X: Marker>();
                impl i32: Marker {}
                impl Need<i32>: Project { type Output = i32; }
                func first<T: Container::{ A == <Need< <T as Container>::B> as Project>::Output, B == i32 }>(x: T::A) {}
                func reversed<T: Container::{ B == i32, A == <Need< <T as Container>::B> as Project>::Output }>(x: T::A) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			for name in ["first", "reversed"] {
				assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
			}
		}

		#[test]
		fn direct_member_identity_does_not_require_complete_binding_values() {
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type A; type B; }
                trait Project { type Output; }
                struct Need<X: Marker>();
                impl i32: Marker {}
                impl Need<i32>: Project { type Output = i32; }
                func f<T: Container::{ A == <Need<T::B> as Project>::Output, B == i32 }>(x: T::A) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		}

		#[test]
		fn selection_by_a_written_head_does_not_wait_for_sibling_values() {
			// `Need` is written, so `Project` is selected by its constructor
			// without reading `B`'s value; checking normalizes the rest.
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type A; type B; }
                trait Project { type Output; }
                struct Need<X: Marker>();
                impl i32: Marker {}
                impl Need<i32>: Project { type Output = i32; }
                func first<T: Container::{ A == Need<T::B>::Output, B == i32 }>(x: T::A) {}
                func reversed<T: Container::{ B == i32, A == Need<T::B>::Output }>(x: T::A) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			for name in ["first", "reversed"] {
				assert_eq!(case.normalized_param(name, 0), TypeIndex::I32);
			}
		}

		#[test]
		fn selection_reading_its_own_unfinished_bounds_explains_how_to_qualify()
		{
			// `T::B::Output` is selected while `T`'s clauses are provisional:
			// nothing found yet may still be found once they are final.
			let case = TestCase::checked(indoc! {"
                trait Container { type A; type B; }
                trait Project { type Output; }
                func f<T: Container::{ A == T::B::Output }>(x: T::A) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			let diagnostic = &case.sema.diagnostics[0];
			assert_eq!(
				diagnostic.code.as_deref(),
				Some(DiagnosticCode::TypeMemberNeedsQualification.code())
			);
			assert!(diagnostic.notes[0].contains(" as Trait>::Output"));
		}

		#[test]
		fn pending_member_discovery_is_not_reported_as_a_missing_member() {
			let case = TestCase::checked(indoc! {"
                trait Container { type A; type Item; }
                trait Project { type Output; }
                func f<T: Container::{ A == U::Output, Item == U } + Container::{ Item: Project }, U>(x: T::A) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::TypeMemberNeedsQualification.code())
			);
		}

		#[test]
		fn unqualified_selection_works_after_binding_facts_are_ready() {
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                trait Project { type Output; }
                struct Need<X: Marker>();
                impl i32: Marker {}
                impl Need<i32>: Project { type Output = i32; }
                func f<T: Container::{ Item == i32 }>(x: Need<T::Item>::Output) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		}

		#[test]
		fn sibling_dependent_selection_by_a_written_head_succeeds() {
			let mut case = TestCase::checked(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                trait Project { type Output; }
                struct Need<X: Marker>();
                impl i32: Marker {}
                impl Need<i32>: Project { type Output = i32; }
                func f<T: Container::{ Item == Need<U::Item>::Output }, U: Container::{ Item == i32 }>(x: T::Item) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		}

		#[test]
		fn a_failed_qualified_dependent_binding_reports_one_bound_error() {
			let mut case = TestCase::checked(indoc! {"
                trait Container { type A; type B; }
                trait Project { type Output; }
                struct Need<X>();
                impl Need<i32>: Project { type Output = i32; }
                func f<T: Container::{ A == <Need<T::B> as Project>::Output, B == () }>(x: T::A, y: i32) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::TraitBoundViolation.code())
			);
			// `T::A` is `<Need<T::B> as Project>::Output` with `T::B = ()`, and
			// `Need<()>` has no `Project` impl: the requirement is reported once,
			// at the qualified path; the type is kept and has no value.
			assert!(case.is_projection_param("f", 0));
			assert_eq!(
				case.try_normalized_param("f", 0),
				Err(SolverError::Poisoned)
			);
			assert_eq!(case.param_types("f")[1], TypeIndex::I32);
		}

		#[test]
		fn member_lookup_prefers_a_real_provider_for_a_concrete_equal_subject()
		{
			with_pending_core_signatures(
				indoc! {"
                type i32;
                trait Project { type Output; }
                trait Container { type Item; }
                impl i32: Project { type Output = (); }
                func f<T: Container::{ Item == i32 } + Container::{ Item: Project }>() {}
                pub trait Call { type Args; type Result; } pub trait Function: Call {}
                type u8;
                type u32;
                enum Bool(value: u8) { False = 0, True = 1 }
                struct Char(value: u32);
            "},
				|sema, builder| {
					builder.build(sema);
					let frame = sema.functions[0].generic_params;
					let proof = sema
						.find_trait_impl_query(
							builder.strings,
							sema.assumption_envs.normalized(frame),
							TypeIndex::I32,
							TraitIdx::new(0),
						)
						.unwrap()
						.unwrap();
					assert!(
						matches!(proof, TraitImplLookup::Concrete { impl_index, .. } if impl_index == TraitImplIdx::new(0))
					);
					let key = builder.strings.get("Output").unwrap();
					let MemberLookup::Found(member) = sema
						.resolve_applicable_member(
							builder.strings,
							sema.assumption_envs.normalized(frame),
							sema.decls
								.namespaces
								.package_scope(sema.decls.root_package),
							TypeIndex::I32,
							key,
						)
					else {
						panic!("provider member expected")
					};
					let member = member.type_declaration().unwrap();
					let Some(MemberKind::AssociatedType(output)) =
						sema.decls.declared_trait_member(TraitIdx::new(0), key)
					else {
						panic!("`Project` declares `Output`")
					};
					assert_eq!(member.trait_index, TraitIdx::new(0));
					assert_eq!(member.assoc_type_index, output);
					let ty = sema.project_assoc_type(TypeIndex::I32, member);
					assert_eq!(
						sema.normalize(
							builder.strings,
							sema.assumption_envs.normalized(frame),
							ty,
							NormalizationDepth::Deep,
							RewriteMode::TypesAndValues
						),
						Ok(TypeIndex::UNIT)
					);
					assert!(
						sema.diagnostics.is_empty(),
						"{:?}",
						sema.diagnostics
					);
				},
			);
		}

		#[test]
		fn a_concrete_equal_subject_takes_no_assumed_trait() {
			// `T::Item = i32` and `T::Item: Project` say nothing about `i32`:
			// only an impl gives a concrete type a trait. The clause reads
			// `i32: Project` once normalized, and is proved at its bound.
			let case = TestCase::checked(indoc! {"
                trait Project { type Output; }
                trait Container { type Item; }
                func f<T: Container::{ Item == i32 } + Container::{ Item: Project }>(x: i32::Output, y: <i32 as Project>::Output) {}
            "});
			case.diagnostics().assert_codes(&[
				DiagnosticCode::NotATraitMember,
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
			]);
			case.diagnostics().assert_error_saying(
				"the trait bound `i32: Project` is not satisfied",
			);
		}

		#[test]
		fn member_discovery_respects_the_shared_projection_budget() {
			let nested = format!(
				"{}Next == U{}",
				"Next: Node::{ ".repeat(16),
				" }".repeat(16)
			);
			let source = format!(
				"pub trait Call {{ type Args; type Result; }} pub trait Function: Call {{}} trait Node {{ type Next: Node; }} trait Project {{ type Output; }} func f<T: Node::{{ {nested} }}, U: Node>(x: T{path}) {{}} type u8; type u32; enum Bool(value: u8) {{ False = 0, True = 1 }} struct Char(value: u32);",
				path = "::Next".repeat(16)
			);
			with_pending_core_signatures(&source, |sema, builder| {
				let id = SignatureQuery::Function(FunctionIdx::new(0));
				let _ = builder.ensure_signature(
					sema,
					QueryInfo {
						query: id,
						requested_at: None,
					},
				);
				let frame = sema.functions[0].generic_params;
				let ty = sema.types.list(sema.functions[0].param_types)[0];
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
				sema.solver.set_limit_for_test(8);
				assert!(matches!(
					sema.resolve_applicable_member(
						builder.strings,
						sema.assumption_envs.written(frame),
						sema.decls
							.namespaces
							.package_scope(sema.decls.root_package),
						ty,
						builder.strings.get("Output").unwrap()
					),
					MemberLookup::Stuck(
						crate::tir::solver::SolverError::Overflow
					)
				));
				// A query reports nothing; the site that asked owns the report.
				assert!(sema.diagnostics.is_empty(), "{:?}", sema.diagnostics);
				sema.solver.set_limit_for_test(128);
				assert!(matches!(
					sema.resolve_applicable_member(
						builder.strings,
						sema.assumption_envs.written(frame),
						sema.decls
							.namespaces
							.package_scope(sema.decls.root_package),
						ty,
						builder.strings.get("Output").unwrap()
					),
					MemberLookup::NotFound
				));
				assert!(sema.diagnostics.is_empty());
			});
		}

		#[test]
		fn unrelated_inherent_requirements_do_not_hide_a_trait_member() {
			with_pending_signatures(
				indoc! {"
                trait Marker {}
                trait Project { func selected() {} }
                struct Wrap<X>();
                impl<X: Marker> Wrap<X> { func unrelated() {} }
                impl<X> Wrap<X>: Project {}
                func f<U>(x: Wrap<U>) {}
            "},
				|sema, builder| {
					let index =
						sema.decls
							.functions
							.iter()
							.position(|decl| {
								builder.strings.resolve(
									sema.decls.item(decl.loc).name.inner,
								) == Some("f")
							})
							.unwrap();
					builder.build(sema);
					let signature = &sema.functions[index];
					let frame = signature.generic_params;
					let receiver = sema.types.list(signature.param_types)[0];
					let key = builder.strings.get("selected").unwrap();
					let MemberLookup::Found(member) = sema
						.resolve_applicable_member(
							builder.strings,
							sema.assumption_envs.normalized(frame),
							sema.decls
								.namespaces
								.package_scope(sema.decls.root_package),
							receiver,
							key,
						)
					else {
						panic!("trait member expected")
					};
					let ApplicableMember::TraitImplMember {
						impl_index,
						declaration,
						..
					} = member
					else {
						panic!("expected a concrete trait member")
					};
					let selection =
						sema.decls.select_trait_member(impl_index, declaration);
					assert!(matches!(
						selection,
						TraitMemberSelection::TraitDeclaration(_)
					));
					assert!(
						sema.diagnostics.is_empty(),
						"{:?}",
						sema.diagnostics
					);
				},
			);
		}
	}

	mod stack_values {
		use super::*;

		#[test]
		/// Walking a finite type's fields needs no budget, so a tuple nested
		/// deeper than the limit has a representation.
		fn repr_queries_share_the_normalization_cache() {
			let mut case = TestCase::checked("");
			case.diagnostics().assert_none();
			let mut ty = TypeIndex::F64;
			for _ in 0..8 {
				ty = case.sema.types.intern_tuple(&[TypeIndex::U8, ty]);
			}
			let env = AssumptionEnvIdx::ROOT;
			case.sema.solver.set_limit_for_test(3);
			let repr =
				case.sema.stack_value_repr(&case.strings, env, ty).unwrap();
			assert!(case.sema.solver.state.frames.is_empty());
			assert_eq!(case.sema.solver.state.recursion_budget, 3);
			let projection = case.sema.types.intern_projection(
				case.sema.decls.intrinsics.stack_value_repr.unwrap(),
				ty,
			);
			case.sema.solver.set_limit_for_test(0);
			assert_eq!(
				case.sema.normalize(
					&case.strings,
					env,
					projection,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues
				),
				Ok(repr)
			);
			assert_eq!(
				case.sema.stack_value_repr(&case.strings, env, ty),
				Ok(repr)
			);
			assert!(
				case.sema
					.find_trait_impl_query(
						&case.strings,
						env,
						ty,
						case.sema.decls.intrinsics.stack_value.unwrap()
					)
					.unwrap()
					.is_some()
			);
		}

		#[test]
		fn symbolic_repr_answers_require_evidence_and_stay_in_their_environment()
		 {
			let source = with_stack_value(indoc! {"
				func unknown<T>() {}
				func bounded<T: StackValue>() {}
				func fixed<T: StackValue::{ Repr == i32 }>() {}
			"});
			let mut case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
			let assoc_type_index =
				case.sema.decls.intrinsics.stack_value_repr.unwrap();
			for name in ["unknown", "bounded", "fixed"] {
				let frame = case.function_signature(name).generic_params;
				let env = case.sema.assumption_envs.normalized(frame);
				let ty = case.sema.generic_frames.param_types(frame)[0];
				let projection =
					case.sema.types.intern_projection(assoc_type_index, ty);
				if name == "unknown" {
					assert_eq!(
						case.sema.stack_value_repr(&case.strings, env, ty),
						Err(SolverError::Poisoned)
					);
					assert_eq!(
						case.sema.normalize(
							&case.strings,
							env,
							projection,
							NormalizationDepth::Deep,
							RewriteMode::TypesAndValues
						),
						Err(SolverError::Poisoned)
					);
					continue;
				}
				let repr =
					case.sema.stack_value_repr(&case.strings, env, ty).unwrap();
				if name == "bounded" {
					assert_eq!(repr, projection);
					assert!(case.sema.types.has_param(repr));
					assert!(case.sema.types.has_projection(repr));
				} else {
					assert_eq!(repr, TypeIndex::I32);
				}
				case.sema.solver.set_limit_for_test(0);
				assert_eq!(
					case.sema.stack_value_repr(&case.strings, env, ty),
					Ok(repr)
				);
				case.sema.solver.set_limit_for_test(128);
				// Even a concrete output was derived from this environment's
				// bound. Input flags, not output flags, govern the cache key.
				assert_eq!(
					case.sema.stack_value_repr(
						&case.strings,
						AssumptionEnvIdx::ROOT,
						ty
					),
					Err(SolverError::Poisoned)
				);
			}
			case.diagnostics().assert_none();
		}

		/// The declarations a `StackValue` test builds on, as core writes them,
		/// with `Is<X, R>` stating `<X as StackValue>::Repr == R`.
		fn with_stack_value(source: &str) -> String {
			format!(
				"{}\n{source}",
				indoc! {"
				pub trait Call { type Args; type Result; } pub trait Function: Call {}
				type u8; type i32; type u32; type i64; type u64; type f32; type f64;
				type funcref;
				enum Bool(value: u8) { False = 0, True = 1 }
				struct Char(value: u32);
				trait StackValue {
					type Flat: StackValue::{ Repr == Self::Repr };
					type Repr;
					type CopyOut: StackValue;
				}
				typeset StackScalar { i32, i64, f32, f64, funcref }
				typeset PointerSize: StackValue::{ Flat == Self } { u32 }
				trait Memory { type Size: PointerSize; }
				trait Pointer: StackValue {
					type Memory: Memory;
					type Pointee;
					type Metadata: StackValue;
				}
				trait Global { type Value: StackValue::{ Repr: StackScalar }; }
				memory heap: u32;
				func transmute<
					From: StackValue,
					Into: StackValue::{ Repr == From::Repr },
				>(value: From) -> Into;
				struct Is<X: StackValue::{ Repr == R }, R>();
				struct IsFlat<X: StackValue::{ Flat == F }, F>();
				struct IsCopyOut<X: StackValue::{ CopyOut == C }, C>();
				struct Needs<X: StackValue>();
			"}
			)
		}

		#[test]
		fn a_flat_type_splices_tuples_and_keeps_other_types_whole() {
			let source = with_stack_value(indoc! {"
				struct Point(x: u32, y: u32);
				struct S(x: !);
				func f(
					a: IsFlat<u32, u32>,
					b: IsFlat<(), ()>,
					c: IsFlat<((), u32, (u32, Char)), (u32, u32, Char)>,
					d: IsFlat<((u32, u32), u32), (u32, u32, u32)>,
					e: IsFlat<(Point, ((), ())), Point>,
					f: IsFlat<(u32, ((), !)), (u32, !)>,
					g: IsFlat<(u32, S), (u32, S)>,
					h: IsFlat<heap::*[u8], heap::*[u8]>,
					i: IsFlat<(<heap as Memory>::Size, ()), u32>,
				) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		/// A pointer is the reference a `&mut` parameter borrows through, so
		/// nothing of it goes back; any other value is the borrowed value.
		#[test]
		fn a_copy_out_is_nothing_for_a_pointer_and_the_value_otherwise() {
			let source = with_stack_value(indoc! {"
				struct Point(x: u32, y: u32);
				func f(
					a: IsCopyOut<u32, u32>,
					b: IsCopyOut<(), ()>,
					c: IsCopyOut<Point, Point>,
					d: IsCopyOut<(u32, heap::*u32), (u32, heap::*u32)>,
					e: IsCopyOut<heap::*u32, ()>,
					f: IsCopyOut<heap::*[u8], ()>,
					g: IsCopyOut<<heap as Memory>::Size, u32>,
				) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		/// A parameter may be a pointer or a value: its copy-out is known
		/// only when instantiated, unless a bound says which it is.
		#[test]
		fn an_abstract_copy_out_is_known_by_its_bounds() {
			let source = with_stack_value(indoc! {"
				func unknown<T: StackValue>(a: IsCopyOut<T, T::CopyOut>) {}
				func value<T: StackValue::{ CopyOut == T }>(a: IsCopyOut<T, T>) {}
				func pointer<M: Memory>(a: IsCopyOut<M::*u32, ()>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();

			let source = with_stack_value(indoc! {"
				func f<T: StackValue>(a: IsCopyOut<T, T>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		}

		#[test]
		fn only_a_stack_value_has_a_copy_out() {
			let source = with_stack_value(indoc! {"
				struct HasCopyOut<X: StackValue::{ CopyOut: StackValue }>();
				func f(a: HasCopyOut<[u8]>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		}

		#[test]
		fn a_flat_type_is_held_as_the_value() {
			let source = with_stack_value(indoc! {"
				func into<T: StackValue>(x: T) -> T::Flat { transmute(x) }
				func from<T: StackValue>(x: T::Flat) -> T { transmute(x) }
				func nested(x: ((), u32, (u32, u64))) -> (u32, u32, u64) {
					into(x)
				}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		/// An abstract part flattens whole only when a bound says it is its own
		/// flat type, as `PointerSize` does; otherwise it may be a tuple.
		#[test]
		fn an_abstract_part_flattens_by_its_bounds() {
			let source = with_stack_value(indoc! {"
				func size<M: Memory>(
					a: IsFlat<(M::Size, ((), M::Size)), (M::Size, M::Size)>,
				) {}
				func unknown<T: StackValue>(
					a: IsFlat<(T, (u32, u32)), <(T, u32, u32) as StackValue>::Flat>,
				) {}
				func fixed<
					T: StackValue::{ Flat == (u32, u64), Repr == (i32, i64) },
				>(a: IsFlat<((), T, u32), (u32, u64, u32)>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		/// `Flat` is held as `Self`, so a bound stating another flat type
		/// contradicts `Self`'s `Repr`.
		#[test]
		fn a_flat_type_must_be_held_as_the_value() {
			let source = with_stack_value(indoc! {"
				func f<T: StackValue::{ Flat == (u32, u64) }>() {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		}

		#[test]
		fn only_a_stack_value_has_a_flat_type() {
			let source = with_stack_value(indoc! {"
				struct HasFlat<X: StackValue::{ Flat: StackValue }>();
				func f<T>(a: HasFlat<(u32, [u8])>, b: HasFlat<(T, u32)>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_codes(&[
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
			]);
		}

		#[test]
		fn a_repr_is_the_flattened_parts_in_declaration_order() {
			let source = with_stack_value(indoc! {"
				struct Point(x: u32, y: u32);
				struct Meters(a: u32);
				struct Unit();
				struct Wrap<T>(a: T);
				enum Small(value: u8) { A = 0 }
				func f(
					a: Is<u8, i32>,
					b: Is<Point, (i32, i32)>,
					c: Is<(u8, u8), (i32, i32)>,
					d: Is<Meters, i32>,
					e: Is<(), ()>,
					f: Is<Unit, ()>,
					g: Is<(u64, (), f32), (i64, f32)>,
					h: Is<((u8, u64), u8), (i32, i64, i32)>,
					i: Is<(u8, u64), (i32, i64)>,
					j: Is<heap::*[u8], (i32, i32)>,
					k: Is<heap::*u64, i32>,
					l: Is<func(u32) -> u32, funcref>,
					m: Is<funcref, funcref>,
					n: Is<Small, i32>,
					o: Is<Wrap<u64>, i64>,
					p: Is<(<heap as Memory>::Size), i32>,
				) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		#[test]
		fn a_repr_keeps_declaration_order_rather_than_layout_order() {
			let source = with_stack_value(indoc! {"
				func f(x: Is<(u8, u64), (i64, i32)>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		}

		#[test]
		fn a_type_containing_never_is_held_as_never() {
			let source = with_stack_value(indoc! {"
				struct S(x: !);
				struct Wrap<T>(a: T);
				func f(
					a: Is<!, !>,
					b: Is<(u32, !), !>,
					c: Is<S, !>,
					d: Is<Wrap<(!, u64)>, !>,
				) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		/// `!` is held as itself, not as `()`, so no value of it can be made
		/// from one of another type, nor one of another type from it.
		#[test]
		fn never_is_transmuted_only_into_never() {
			let source = with_stack_value(indoc! {"
				func make(x: ()) -> ! { transmute(x) }
				func from(x: !) -> () { transmute(x) }
				func into(x: !) -> u32 { transmute(x) }
				func same(x: (!, u32)) -> ! { transmute(x) }
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_codes(&[
				DiagnosticCode::AssocTypeEqualityMismatch,
				DiagnosticCode::AssocTypeEqualityMismatch,
				DiagnosticCode::AssocTypeEqualityMismatch,
			]);
		}

		#[test]
		fn a_global_value_is_never_uninhabited() {
			let source = with_stack_value(indoc! {"
				struct Scalar<V: StackValue::{ Repr: StackScalar }>();
				func f(a: Scalar<u32>, b: Scalar<!>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		}

		#[test]
		fn an_abstract_part_must_be_assumed_a_stack_value() {
			let source = with_stack_value(indoc! {"
				struct Wrap<T>(a: T);
				func bounded<T: StackValue>(x: Needs<Wrap<T>>) {}
				func unbounded<T>(x: Needs<Wrap<T>>) {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		}

		#[test]
		fn a_global_of_one_wasm_value_is_accepted() {
			let source = with_stack_value(indoc! {"
				struct Meters(a: u32);
				struct Tagged(a: u64, b: ());
				struct Wrap<T>(a: T);
				enum Small(value: u8) { A = 0 }
				global int: u32 = 0;
				global float: f64 = 0;
				global newtype: Meters = Meters(0);
				global with_empty: Tagged = Tagged(0, ());
				global tuple: (f32, ()) = (0, ());
				global generic: Wrap<u64> = Wrap(0);
				global variant: Small = Small::A;
				global size: <heap as Memory>::Size = 0;
				// No constant of these exists yet, so they are imported: the
				// host gives the value, and the type is checked the same way.
				import \"env\" as env {
					global pointer: heap::*u32;
					global reference: func(u32) -> u32;
					global untyped: funcref;
				}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		#[test]
		fn a_global_of_zero_or_several_wasm_values_is_rejected() {
			let source = with_stack_value(indoc! {"
				struct Pair(a: u32, b: f64);
				struct Unit();
				global pair: Pair = Pair(0, 0);
				global unit: Unit = Unit();
				global empty: () = ();
				global slice: heap::*[u8] = loop {};
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_codes(&[
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
			]);
		}

		#[test]
		fn an_equality_on_a_global_value_must_be_one_wasm_value() {
			let source = with_stack_value(indoc! {"
				func f<G: Global::{ Value == (u32, u32) }>() {}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_error(DiagnosticCode::TraitBoundViolation);
		}

		#[test]
		fn a_generic_repr_reduces_through_its_parts() {
			let source = with_stack_value(indoc! {"
				struct Wrap<T>(a: T);
				struct Pair<A, B>(a: A, b: B);
				struct Header<M: Memory>(len: u32, data: M::*u8);
				func unwrap<T: StackValue>(w: Wrap<T>) -> T {
					transmute(w)
				}
				func nested<T: StackValue>(w: Wrap<Wrap<(T, ())>>) -> T {
					transmute(w)
				}
				func untuple<T: StackValue>(p: Pair<T, u32>) -> (T, u32) {
					transmute(p)
				}
				func header<M: Memory>(h: Header<M>) -> (u32, M::Size) {
					transmute(h)
				}
				func address<M: Memory>(p: M::*u8) -> M::*u64 {
					transmute(p)
				}
				func assumed<T: StackValue::{ Repr == i32 }>(p: (T, u8)) -> (u32, u32) {
					transmute(p)
				}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_none();
		}

		/// An untyped literal gives `T` no type: it must be named.
		#[test]
		fn a_transmuted_literal_needs_its_type_named() {
			let source = with_stack_value(indoc! {"
				func named() -> u32 { transmute::<From = i32>(5) }
				func unnamed() -> u32 { transmute(5) }
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TypeAnnotationRequired]);
		}

		#[test]
		fn a_transmute_needs_one_representation() {
			let source = with_stack_value(indoc! {"
				func swap(x: (u8, u64)) -> (u64, u8) {
					transmute(x)
				}
				func widen(x: u32) -> u64 {
					transmute(x)
				}
				func reorder<T: StackValue>(x: (T, u32)) -> (u32, T) {
					transmute(x)
				}
			"});
			let case = TestCase::checked_core(&source);
			case.diagnostics().assert_codes(&[
				DiagnosticCode::AssocTypeEqualityMismatch,
				DiagnosticCode::AssocTypeEqualityMismatch,
				DiagnosticCode::AssocTypeEqualityMismatch,
			]);
		}
	}

	mod equality_satisfaction {
		use super::*;

		/// A tuple has no impl, so no trait: an assumption about a subject that
		/// means `(i32, i32)` does not make it one, exactly as for a struct.
		#[test]
		fn a_type_no_impl_can_target_takes_no_trait_from_assumptions() {
			for source in [
				"func f<T: Container::{ Item == (i32, i32) } + Container::{ Item: Marker }>(x: Need<(i32, i32)>) {}",
				"struct P(); func f<T: Container::{ Item == P } + Container::{ Item: Marker }>(x: Need<P>) {}",
			] {
				let source = format!(
					"trait Marker {{}} trait Container {{ type Item; }} struct Need<X: Marker>(); {source}"
				);
				let case = TestCase::new(&source);
				// At the bound, which reads a concrete type once normalized,
				// and at the use.
				case.diagnostics().assert_codes(&[
					DiagnosticCode::TraitBoundViolation,
					DiagnosticCode::TraitBoundViolation,
				]);
			}
		}

		/// `V::Item` means `i32`, as `T::Item` does, but `T::Item: Marker` lends
		/// it nothing: what both mean is concrete, and has traits from impls.
		#[test]
		fn an_equal_subject_that_means_a_concrete_type_lends_no_trait() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<X: Marker>();
                func f<
                    T: Container::{ Item == i32 } + Container::{ Item: Marker },
                    V: Container::{ Item == i32 },
                >(x: Need<V::Item>) {}
            "});

			// At the bound, which reads a concrete type once normalized, and
			// at the use.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
			]);
		}

		#[test]
		fn a_projection_out_of_a_concrete_type_takes_no_trait_from_assumptions()
		{
			// `<P as Container>::Item` is `Q`, whatever the scope assumes of a
			// subject equal to it; `Q` is not `Marker`.
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Q();
                struct P();
                impl P: Container { type Item = Q; }
                struct Need<X: Marker>();
                func f<
                    T: Container::{ Item == P::Item } + Container::{ Item: Marker },
                >(x: Need<P::Item>) {}
            "});

			// At the bound, which reads a concrete type once normalized, and
			// at the use.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
			]);
		}

		#[test]
		fn a_projection_reduced_to_a_bounded_parameter_satisfies_requirements()
		{
			let mut case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<T: Marker>();
                func f<T: Container::{ Item == U }, U: Marker>(x: Need<T::Item>) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			// Stored as `Need<T::Item>`; `T::Item = U` and `U: Marker`, so it
			// means `Need<U>` and the bound holds.
			let frame = case.function_signature("f").generic_params;
			let ty = case.normalized_param("f", 0);
			let Type::Struct { type_args, .. } = case.sema.types.resolve(ty)
			else {
				panic!()
			};
			assert_eq!(
				case.sema.types.list(*type_args),
				&[case.sema.generic_frames.param_types(frame)[1]]
			);
		}

		#[test]
		fn an_equal_subject_keeps_projection_evidence_after_normalization() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<T: Marker>();
                func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U>(x: Need<U>) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
		}

		#[test]
		fn generic_impl_requirements_use_evidence_for_the_callers_equal_subject()
		 {
			let mut case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                trait Result { type Output; }
                struct Wrap<T>();
                impl<X: Marker> Wrap<X>: Result { type Output = i32; }
                func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U>(x: <Wrap<T::Item> as Result>::Output) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		}

		#[test]
		fn a_stored_projection_is_checked_in_its_own_context() {
			with_pending_signatures(
				"trait Marker {} trait Container { type Item; } func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U: StackValue>(x: T::Item) {}     ",
				|sema, builder| {
					builder.build(sema);
					let function =
						sema.decls
							.functions
							.iter()
							.position(|decl| {
								builder.strings.resolve(
									sema.decls.item(decl.loc).name.inner,
								) == Some("f")
							})
							.unwrap();
					let marker = TraitIdx::new(
						sema.decls
							.traits
							.iter()
							.position(|decl| {
								builder.strings.resolve(
									sema.decls.item(decl.loc).name.inner,
								) == Some("Marker")
							})
							.unwrap() as u32,
					);
					let signature = &sema.functions[function];
					let frame = signature.generic_params;
					let written = sema.types.list(signature.param_types)[0];
					let u = sema.generic_frames.param_types(frame)[1];
					// The parameter is stored as written, `T::Item`, and under its
					// own context means `U`...
					assert!(matches!(
						sema.types.resolve(written),
						Type::Alias { .. }
					));
					assert_eq!(
						sema.normalize(
							builder.strings,
							sema.assumption_envs.normalized(frame),
							written,
							NormalizationDepth::Deep,
							RewriteMode::TypesAndValues
						),
						Ok(u)
					);
					// ...and either spelling satisfies `Marker` there.
					for ty in [written, u] {
						assert_eq!(
							sema.find_trait_impl_query(
								builder.strings,
								sema.assumption_envs.normalized(frame),
								ty,
								marker
							)
							.map(|found| found.is_some()),
							Ok(true)
						);
					}
					assert!(
						sema.diagnostics.is_empty(),
						"{:?}",
						sema.diagnostics
					);
				},
			);
		}
		#[test]
		fn associated_declaration_bounds_follow_a_written_equality() {
			// `Item = U` gives `U` the declared `Item: Marker`, so `Need<U>`
			// holds with or without `U: Marker` written.
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item: Marker; }
                struct Need<X: Marker>();
                func f<T: Container::{ Item == U }, U>(x: Need<U>) {}
                func g<T: Container::{ Item == U }, U: Marker>(x: Need<U>) {}
            "});

			case.diagnostics().assert_none();
		}

		#[test]
		fn local_evidence_about_an_outer_parameter_does_not_escape() {
			// Alone, `scoped` is fine: its own `Item = T` and `Item: Marker` make
			// `T: Marker` there.
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<X: Marker>();
                struct Host<T>();
                impl<T> Host<T> {
                    func scoped<U: Container::{ Item == T } + Container::{ Item: Marker }>(x: Need<T>) {}
                }
            "});
			case.diagnostics().assert_none();
			// Next to a sibling that has no such evidence, the same source reports
			// exactly the sibling: the local evidence does not escape `scoped`.
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<X: Marker>();
                struct Host<T>();
                impl<T> Host<T> {
                    func scoped<U: Container::{ Item == T } + Container::{ Item: Marker }>(x: Need<T>) {}
                    func sibling(x: Need<T>) {}
                }
            "});
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
			let sibling = case.strings.get("sibling").unwrap();
			let index = case
				.sema
				.decls
				.functions
				.iter()
				.position(|definition| {
					case.sema.decls.item(definition.loc).name.inner == sibling
				})
				.unwrap();
			let diagnostic = &case.sema.diagnostics[0];
			let label = &diagnostic.labels[0];
			let sibling_span = case
				.sema
				.decls
				.item(case.sema.decls.functions[index].loc)
				.name
				.span;
			assert!(
				label.range.start >= usize::from(sibling_span.start),
				"the violation belongs to `sibling`: {diagnostic:?}"
			);
		}
		#[test]
		fn an_impl_requirement_cannot_supply_its_own_proof() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                struct Need<X: Marker>();
                struct Wrap<X>();
                impl<X: Marker> Wrap<X>: Marker {}
                func f<U>(x: Need<Wrap<U>>) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::TraitBoundViolation.code())
			);
		}

		#[test]
		fn ambiguous_equalities_do_not_transfer_membership() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<X: Marker>();
                func f<T: Container::{ Item == U } + Container::{ Item == V } + Container::{ Item: Marker }, U, V>(x: Need<U>, y: Need<V>) {}
            "});
			assert_eq!(
				case.sema
					.diagnostics
					.iter()
					.filter(|d| d.code.as_deref()
						== Some(DiagnosticCode::TraitBoundViolation.code()))
					.count(),
				2,
				"{:?}",
				case.sema.diagnostics
			);
		}

		#[test]
		fn an_assumed_cycle_does_not_invent_a_trait_or_recurse_through_dispatch()
		 {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<X: Marker>();
                func f<T: Container::{ Item == U::Item }, U: Container::{ Item == T::Item }, V: Marker>(x: Need<T::Item>) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::TraitBoundViolation.code())
			);
		}

		#[test]
		fn a_proof_waits_for_final_facts_and_does_not_cache_a_pending_answer() {
			with_pending_core_signatures(
				"trait Marker {} trait Container { type Item; } func f<T: Container::{ Item == U } + Container::{ Item: Marker }, U>(x: T::Item) {} pub trait Call { type Args; type Result; } pub trait Function: Call {} type u8; type u32; enum Bool(value: u8) { False = 0, True = 1 } struct Char(value: u32);",
				|sema, builder| {
					let id = SignatureQuery::Function(FunctionIdx::new(0));
					let _ = builder.ensure_signature(
						sema,
						QueryInfo {
							query: id,
							requested_at: None,
						},
					);
					let frame = sema.functions[0].generic_params;
					// Asked about the written facts, the proof waits for them to be
					// final.
					let ty = sema.generic_frames.param_types(frame)[1];
					let assumption_env = sema.assumption_envs.written(frame);
					let clauses =
						sema.assumption_envs.get(assumption_env).clauses;
					*sema.assumption_envs.clauses_mut(assumption_env) =
						PublishedClauses::Provisional(clauses.range());
					assert_eq!(
						sema.find_trait_impl_query(
							builder.strings,
							sema.assumption_envs.written(frame),
							ty,
							TraitIdx::new(0)
						)
						.map(|found| found.is_some()),
						Err(SolverError::Pending)
					);
					*sema.assumption_envs.clauses_mut(assumption_env) = clauses;
					// Final, the written facts state `T::Item: Marker`, not
					// `U: Marker`: only the normalized env says that.
					assert_eq!(
						sema.find_trait_impl_query(
							builder.strings,
							sema.assumption_envs.written(frame),
							ty,
							TraitIdx::new(0)
						)
						.map(|found| found.is_some()),
						Ok(false)
					);
					assert!(
						sema.diagnostics.is_empty(),
						"{:?}",
						sema.diagnostics
					);
				},
			);
		}

		#[test]
		fn normalizing_reports_an_overflow_at_its_clause_and_carries_on() {
			// A projection at the bottom: a type without one is already normal
			// and spends no budget.
			let nested =
				format!("{}U::Item{}", "Wrap<".repeat(16), ">".repeat(16));
			let source = format!(
				"trait Marker {{}} trait Container {{ type Item; }} struct Wrap<X>(); func f<T: Container::{{ Item == {nested} }} + Container::{{ Item: Marker }}, U: Container>() {{}} pub trait Call {{ type Args; type Result; }} pub trait Function: Call {{}} type u8; type u32; enum Bool(value: u8) {{ False = 0, True = 1 }} struct Char(value: u32);"
			);
			with_pending_core_signatures(&source, |sema, builder| {
				sema.solver.set_limit_for_test(8);
				builder.build(sema);
				assert!(
					sema.diagnostics.iter().any(|diagnostic| {
						diagnostic.code.as_deref()
							== Some(
								DiagnosticCode::TypeNormalizationOverflow
									.code(),
							)
					}),
					"{:?}",
					sema.diagnostics
				);
			});
		}
	}

	mod deferred_checks {
		use super::*;

		#[test]
		fn bounded_equality_rhs_waits_for_all_sibling_facts() {
			let mut case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<T: Marker>();
                impl i32: Marker {}
                func first<T: Container::{ Item == Need<U::Item> }, U: Container::{ Item == i32 }>(x: T::Item) {}
                func reversed<U: Container::{ Item == i32 }, T: Container::{ Item == Need<U::Item> }>(x: T::Item) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			for name in ["first", "reversed"] {
				let ty = case.normalized_param(name, 0);
				let Type::Struct { type_args, .. } =
					case.sema.types.resolve(ty)
				else {
					panic!("Need application expected");
				};
				assert_eq!(case.sema.types.list(*type_args), &[TypeIndex::I32]);
			}
		}

		#[test]
		fn a_failed_check_keeps_the_written_argument_and_unrelated_types() {
			let mut case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<T: Marker>();
                func bad<T: Container::{ Item == Need<U::Item> }, U: Container::{ Item == i32 }>(x: T::Item, y: i32) -> i32 { loop {} }
            "});
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
			let signature = case.function_signature("bad");
			assert_eq!(
				case.sema.types.list(signature.param_types)[1],
				TypeIndex::I32
			);
			assert_eq!(signature.return_type, TypeIndex::I32);
			// `x` is written as `T::Item`, which means `Need<i32>`.
			assert!(case.is_projection_param("bad", 0));
			let x = case.normalized_param("bad", 0);
			let Type::Struct { type_args, .. } = case.sema.types.resolve(x)
			else {
				panic!("Need identity must survive the failed check");
			};
			assert_eq!(case.sema.types.list(*type_args), &[TypeIndex::I32]);
			// The stored fact `Item = Need<U::Item>` is exactly as written; the
			// failed check does not rewrite it.
			let signature = case.function_signature("bad");
			let clauses = case
				.sema
				.assumption_envs
				.requirements(signature.generic_params);
			let clause = case
				.sema
				.clauses
				.equalities(clauses.resolved())
				.collect::<Vec<_>>()[0];
			let Type::Struct { type_args, .. } =
				case.sema.types.resolve(clause.value)
			else {
				panic!()
			};
			assert!(matches!(
				case.sema.types.resolve(case.sema.types.list(*type_args)[0]),
				Type::Alias { .. }
			));
		}
		#[test]
		fn a_failed_check_keeps_nested_tuple_and_function_shapes() {
			let mut case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<T: Marker>();
                func bad<T: Container::{ Item == Need<U::Item> }, U: Container::{ Item == i32 }>(x: (T::Item, i32), y: func(i32) -> T::Item) -> func(T::Item) -> i32 { loop {} }
            "});
			// `Need<i32>` needs `i32: Marker`: reported once, where it is written.
			// Nothing is rewritten, so every shape that mentions `T::Item` still
			// means what it says.
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
			let signature = case.function_signature("bad");
			let (frame, written) = (
				signature.generic_params,
				[
					case.sema.types.list(signature.param_types)[0],
					case.sema.types.list(signature.param_types)[1],
					signature.return_type,
				],
			);
			let actual = written.map(|ty| case.normalized(frame, ty));
			let struct_index = case.struct_index("Need");
			let types = &mut case.sema.types;
			let need = types.intern_struct(struct_index, &[TypeIndex::I32]);
			let expected = [
				types.intern_tuple(&[need, TypeIndex::I32]),
				types.intern(Type::TypedFuncref {
					param: TypeIndex::I32,
					result: need,
				}),
				types.intern(Type::TypedFuncref {
					param: need,
					result: TypeIndex::I32,
				}),
			];
			assert_eq!(actual, expected);
		}
		#[test]
		fn a_recursive_application_reads_its_eventual_parameter_requirements() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                impl i32: Marker {}
                impl i32: Container { type Item = Node<i32>; }
                struct Node<T: Marker + Container::{ Item == Node<i32> }>();
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
		}

		#[test]
		fn eventual_requirements_cannot_be_accepted_from_an_incomplete_list() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                impl i32: Container { type Item = Node<i32>; }
                struct Node<T: Marker + Container::{ Item == Node<i32> }>();
            "});
			// Once per use of `Node<i32>`: the impl's value and the bound's own.
			case.diagnostics().assert_codes(&[
				DiagnosticCode::TraitBoundViolation,
				DiagnosticCode::TraitBoundViolation,
			]);
			case.diagnostics().assert_error_saying(
				"the trait bound `i32: Marker` is not satisfied",
			);
		}

		#[test]
		fn qualified_projection_defers_membership_without_losing_identity() {
			let mut case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                trait Project { type Output; }
                struct Need<T: Marker>();
                impl i32: Marker {}
                impl Need<i32>: Project { type Output = i32; }
                func f<T: Container::{ Item == <Need<U::Item> as Project>::Output }, U: Container::{ Item == i32 }>(x: T::Item) {}
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		}

		#[test]
		fn reentrant_queries_complete_in_their_own_contexts() {
			let case = TestCase::new(indoc! {"
                trait Marker {}
                trait Container { type Item; }
                struct Need<T: Marker>();
                impl i32: Marker {}
                func outer<A: Container::{ Item == Inner<B, C> }, B: Container::{ Item == Need<i32> }, C: Container::{ Item == i32 }>(x: A::Item) {}
                struct Inner<T: Container::{ Item == Need<U::Item> }, U: Container::{ Item == i32 }>();
            "});
			assert!(
				case.sema.diagnostics.is_empty(),
				"{:?}",
				case.sema.diagnostics
			);
		}

		#[test]
		fn an_unsatisfied_qualified_projection_is_reported_once_at_its_source()
		{
			let mut case = TestCase::new(indoc! {"
                trait Container { type Item; }
                trait Project { type Output; }
                struct Plain<T>();
                impl Plain<Bool>: Project { type Output = Bool; }
                func f<T: Container::{ Item == <Plain<U::Item> as Project>::Output }, U: Container::{ Item == i32 }>(x: T::Item) {}
            "});
			assert_eq!(
				case.sema.diagnostics.len(),
				1,
				"{:?}",
				case.sema.diagnostics
			);
			assert_eq!(
				case.sema.diagnostics[0].code.as_deref(),
				Some(DiagnosticCode::TraitBoundViolation.code())
			);
			// `Plain<i32>` has no `Project` impl: reported once at the qualified
			// path. The parameter is kept as written and has no value.
			assert!(case.is_projection_param("f", 0));
			assert_eq!(
				case.try_normalized_param("f", 0),
				Err(SolverError::Poisoned)
			);
		}
	}

	#[test]
	fn nested_exports_resolve_names_in_the_declaring_namespace() {
		let case = TestCase::new(indoc! {"
            func f<T>() {}

            mod left {
                func f() {}

                export f as \"left\"
            }

            mod right {
                func f() {}

                export {
                    f,
                }
            }
        "});
		case.diagnostics().assert_none();
		assert_eq!(case.sema.exports.len(), 2);
		for (external, path) in [("left", "left::f"), ("f", "right::f")] {
			let export =
				case.sema.exports[&case.strings.get(external).unwrap()];
			let DeclKind::Function(index) = case.resolve(path) else {
				panic!("expected a function");
			};
			assert_eq!(export, ExportedItem::Function(index));
		}
	}

	#[test]
	fn exports_reject_ineligible_targets() {
		let case = TestCase::new(indoc! {"
            const C: i32 = 1;
            struct S();
            func generic<T>() {}

            mod nested {
                func f() {}

                export {
                    f,
                }
            }

            export {
                C,
                S,
            }

            export generic
            export missing
        "});
		assert_eq!(
			case.sema
				.diagnostics
				.iter()
				.filter(|d| d.code.as_deref()
					== Some(DiagnosticCode::CannotExportItem.code()))
				.count(),
			// `C`, `S` (a struct's constructor) and `generic`.
			3
		);
		assert_eq!(
			case.sema
				.diagnostics
				.iter()
				.filter(|d| d.code.as_deref()
					== Some(DiagnosticCode::UndeclaredIdentifier.code()))
				.count(),
			// `missing`.
			1
		);
		assert_eq!(
			case.sema.diagnostics.len(),
			4,
			"{:?}",
			case.sema.diagnostics
		);
		assert_eq!(case.sema.exports.len(), 1);
		let DeclKind::Function(index) = case.resolve("nested::f") else {
			panic!("expected a function");
		};
		assert_eq!(
			case.sema.exports[&case.strings.get("f").unwrap()],
			ExportedItem::Function(index)
		);
	}

	#[test]
	fn exports_resolve_import_aliases_and_synthetic_values() {
		let case = TestCase::new(indoc! {"

            typeset PointerSize {
                u32,
            }

            trait Memory {
                type Size: PointerSize;
            }

            trait Global {
                type Value;
            }

            mod inner {
                pub func f() {}
            }

            use inner::f as imported;
            memory heap: u32;
            global counter: u32 = 0;

            export imported as \"run\"

            export {
                heap,
                counter,
            }
        "});
		case.diagnostics().assert_none();
		assert_eq!(case.sema.exports.len(), 3);
		let DeclKind::Function(function) = case.resolve("inner::f") else {
			panic!("expected a function");
		};
		let DeclKind::Memory(memory) = case.resolve("heap") else {
			panic!("expected a memory");
		};
		let DeclKind::Global(global) = case.resolve("counter") else {
			panic!("expected a global");
		};
		assert_eq!(
			case.sema.exports[&case.strings.get("run").unwrap()],
			ExportedItem::Function(function)
		);
		assert_eq!(
			case.sema.exports[&case.strings.get("heap").unwrap()],
			ExportedItem::Memory(memory)
		);
		assert_eq!(
			case.sema.exports[&case.strings.get("counter").unwrap()],
			ExportedItem::Global(global)
		);
	}

	#[test]
	fn only_the_selected_root_contributes_exports() {
		let mut strings = Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		let workspace = vfs::VirtualFileSource::from_relative(HashMap::from([
			(
				"dep.wx".to_string(),
				r#"
                pub use package as core;
                pub trait Call { type Args; type Result; } pub trait Function: Call {}
                pub func f() {}
                export { missing as "run", f as "run" }
                mod nested { export { missing } }
                type u8;
                type u32;
                enum Bool(value: u8) { False = 0, True = 1 }
                struct Char(value: u32);
            "#
				.to_string(),
			),
			(
				"main.wx".to_string(),
				r#"
                use core::f;
                export { f as "run" }
            "#
				.to_string(),
			),
		]));
		let dep = builder
			.load_package(vfs::AbsolutePath::new("/dep.wx"), &workspace)
			.unwrap();
		builder.set_core(dep);
		let root = builder
			.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
			.unwrap();
		let case = TestCase::from_graph(builder.build(root), strings);
		case.diagnostics().assert_none();
		assert_eq!(case.sema.decls.exports.len(), 1);
		let export =
			&case.sema.decls.exports[&case.strings.get("run").unwrap()];
		assert_eq!(export.name.inner, case.strings.get("f").unwrap());
		assert!(
			!case
				.sema
				.decls
				.namespaces
				.symbols(case.sema.decls.namespaces.package_scope(dep).into())
				.bindings
				.contains_key(&case.strings.get("run").unwrap())
		);
	}

	/// Imported declarations reach enclosing types explicitly through `super`,
	/// including when the standard library is a separate package.
	#[test]
	fn an_imported_declaration_resolves_qualified_types_in_the_enclosing_scope()
	{
		let mut strings = Keyword::create_interner();
		let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
		builder.load_core();
		let workspace =
			vfs::VirtualFileSource::from_relative(HashMap::from([(
				"main.wx".to_string(),
				r#"struct S(); import "env" { func f(s: super::S); }"#
					.to_string(),
			)]));
		let root = builder
			.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
			.unwrap();
		let case = TestCase::from_graph(builder.build(root), strings);
		case.diagnostics().assert_none();
	}

	#[test]
	fn export_rejects_non_exportable_declarations() {
		let case = TestCase::new(
			r#"
            struct S();
            trait T {}
            type Alias = S;
            enum E(value: i32) { A = 0 }
            mod inner {}
            export { S, T, Alias, E, i32, inner }
        "#,
		);
		assert_eq!(
			case.sema.diagnostics.len(),
			6,
			"{:?}",
			case.sema.diagnostics
		);
		for diagnostic in &*case.sema.diagnostics {
			assert_eq!(
				diagnostic.code.as_deref(),
				Some(DiagnosticCode::CannotExportItem.code())
			);
		}
	}

	#[test]
	fn type_and_bound_positions_report_wrong_kind_for_constants() {
		let case = TestCase::new(indoc! {"
			const u8: i32 = 1;
			func f() -> u8 { loop {} }
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::NotAType]);
		diagnostics.assert_error_saying("expected type, found constant `u8`");
		diagnostics.assert_error_labeled("`u8` is the constant declared here");

		let case = TestCase::new(indoc! {"
			const T: i32 = 1;
			func f<A: T>() {}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::NotATraitBound]);
		diagnostics.assert_error_saying("expected trait, found constant `T`");
		diagnostics.assert_error_labeled("`T` is the constant declared here");
	}

	#[test]
	fn functions_and_globals_are_their_own_types() {
		let case = TestCase::new(indoc! {"
			trait Global { type Value; }
			global counter: i32 = 0;
			func id<T: StackValue>(x: T) -> T { loop {} }
			func takes(g: counter, f: id<i32>, me: takes) {}
			func bare(f: id) {}
			func applied(g: counter<i32>) {}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeArgumentCountMismatch,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
		let DeclKind::Global(counter) = case.resolve("counter") else {
			panic!("expected `counter` to be a global");
		};
		let function = |path| {
			let DeclKind::Function(index) = case.resolve(path) else {
				panic!("expected `{path}` to be a function");
			};
			index
		};
		let (id, takes) = (function("id"), function("takes"));
		let params = &case
			.sema
			.types
			.list(case.function_signature("takes").param_types);
		assert!(matches!(
			*case.sema.types.resolve(params[0]),
			Type::Global { global_index, .. } if global_index == counter
		));
		let types = &case.sema.types;
		assert!(matches!(
			*types.resolve(params[1]),
			Type::Function { func_index, type_args }
				if func_index == id && types.list(type_args) == [TypeIndex::I32]
		));
		assert!(matches!(
			*types.resolve(params[2]),
			Type::Function { func_index, type_args }
				if func_index == takes && type_args.is_empty()
		));
	}

	/// A free function's type implements `Call` through its synthetic impl:
	/// `Args` is its one parameter type (`()` for none, a tuple for several,
	/// as in `func(..)`), `Result` its return type.
	#[test]
	fn a_function_type_implements_call() {
		let mut case = TestCase::new(indoc! {r#"
			func none() {}
			func one(x: i32) -> Bool { loop {} }
			func many(x: i32, y: Bool) {}
			import "env" as host { func log(x: Bool) -> i32; }
			func nullary(x: <none as Call>::Args, y: none::Result) {}
			func unary(x: <one as Call>::Args, y: one::Result) {}
			func tuple(x: many::Args) {}
			func imported(x: host::log::Args, y: host::log::Result) {}
		"#});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("nullary", 0), TypeIndex::UNIT);
		assert_eq!(case.normalized_param("nullary", 1), TypeIndex::UNIT);
		assert_eq!(case.normalized_param("unary", 0), TypeIndex::I32);
		assert_eq!(case.normalized_param("unary", 1), TypeIndex::BOOL);
		let pair = case
			.sema
			.types
			.intern_tuple(&[TypeIndex::I32, TypeIndex::BOOL]);
		assert_eq!(case.normalized_param("tuple", 0), pair);
		assert_eq!(case.normalized_param("imported", 0), TypeIndex::BOOL);
		assert_eq!(case.normalized_param("imported", 1), TypeIndex::I32);
	}

	/// The impl is generic over the function's own parameters, so a
	/// projection off `id<i32>` substitutes them.
	#[test]
	fn a_generic_function_types_projections_substitute_its_arguments() {
		let mut case = TestCase::new(indoc! {"
			func id<T: StackValue>(x: T) -> T { loop {} }
			func f(x: id<i32>::Args, y: <id<i32> as Call>::Result) {}
		"});
		case.diagnostics().assert_none();
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::I32);
	}

	/// A method is its own type like a free function, and `self` is its
	/// first argument: `Point::at` takes `(Point, i32)`.
	#[test]
	fn a_member_function_type_implements_call_with_self_in_its_args() {
		let mut case = TestCase::new(indoc! {"
			struct Point();
			impl Point {
				func at(self: Self, x: i32) -> Bool { loop {} }
				func origin() -> Point { loop {} }
			}
			func f(a: Point::at::Args, b: Point::at::Result, c: Point::origin::Args) {}
		"});
		case.diagnostics().assert_none();
		let point = case
			.sema
			.types
			.intern_struct(case.struct_index("Point"), &[]);
		let args = case.sema.types.intern_tuple(&[point, TypeIndex::I32]);
		assert_eq!(case.normalized_param("f", 0), args);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::BOOL);
		assert_eq!(case.normalized_param("f", 2), TypeIndex::UNIT);
	}

	/// A member's type takes its parent's parameters ahead of its own, so
	/// `Wrap<i32>::get<bool>` substitutes both.
	#[test]
	fn a_member_function_types_arguments_cover_its_parents_parameters() {
		let mut case = TestCase::new(indoc! {"
			struct Wrap<T>();
			impl<T: StackValue> Wrap<T> {
				func get<U: StackValue>(self: Self, u: U) -> T { loop {} }
			}
			func f(a: Wrap<i32>::get<Bool>::Args, b: Wrap<i32>::get<Bool>::Result) {}
		"});
		case.diagnostics().assert_none();
		let wrap = case
			.sema
			.types
			.intern_struct(case.struct_index("Wrap"), &[TypeIndex::I32]);
		let args = case.sema.types.intern_tuple(&[wrap, TypeIndex::BOOL]);
		assert_eq!(case.normalized_param("f", 0), args);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::I32);
	}

	/// A trait's function is its declaration over `Self`, concrete or not:
	/// `Point::make` and `<Point as Make>::make` are both `make<Point>`, and
	/// normalization never swaps in the impl's member. What it takes and
	/// returns is the declaration's signature with `Self` substituted.
	#[test]
	fn a_trait_function_stays_its_declaration_over_self() {
		let mut case = TestCase::new(indoc! {"
			trait Make: StackValue {
				func make(x: i32) -> Self;
				func fresh() -> Self { loop {} }
			}
			struct Point();
			impl Point: Make { func make(x: i32) -> Point { loop {} } }
			func direct(x: Point::make, y: Point::fresh::Result) {}
			func qualified(
				x: <Point as Make>::make,
				y: <Point as Make>::fresh,
				z: <Point as Make>::make::Args,
			) {}
			func generic<T: StackValue + Make>(x: T::make, y: T::make::Result) {}
		"});
		case.diagnostics().assert_none();
		let declaration = |name| {
			let name = case.strings.get(name).unwrap();
			FunctionIdx::new(
				u32::try_from(
					case.sema
						.decls
						.functions
						.iter()
						.position(|definition| {
							case.sema.decls.item(definition.loc).name.inner
								== name
								&& matches!(
									definition.owner,
									MemberOwner::Trait(_)
								)
						})
						.unwrap(),
				)
				.unwrap(),
			)
		};
		let (make, fresh) = (declaration("make"), declaration("fresh"));
		let point = case
			.sema
			.types
			.intern_struct(case.struct_index("Point"), &[]);
		let make_point = case.sema.types.intern_function(make, &[point]);
		let fresh_point = case.sema.types.intern_function(fresh, &[point]);
		assert_eq!(case.normalized_param("direct", 0), make_point);
		assert_eq!(case.normalized_param("direct", 1), point);
		assert_eq!(case.normalized_param("qualified", 0), make_point);
		assert_eq!(case.normalized_param("qualified", 1), fresh_point);
		assert_eq!(case.normalized_param("qualified", 2), TypeIndex::I32);
		assert_eq!(
			case.sema
				.type_formatter(&case.strings)
				.display_type(make_point),
			"<Point as Make>::make"
		);
		let frame = case.function_signature("generic").generic_params;
		let t = case.sema.generic_frames.param_types(frame)[0];
		let make_t = case.sema.types.intern_function(make, &[t]);
		assert_eq!(case.normalized_param("generic", 0), make_t);
		assert_eq!(case.normalized_param("generic", 1), t);
	}

	/// An associated function's own arguments follow its receiver's:
	/// `Foo<i32>::new<u8>` is `new<i32, u8>`. A trait member's follow `Self`:
	/// `Wrap<i32>::make<u8>` is `make<Wrap<i32>, u8>`.
	#[test]
	fn member_functions_take_their_own_type_arguments_after_the_receivers() {
		let mut case = TestCase::new(indoc! {"
			struct Foo<T>();
			impl<T: StackValue> Foo<T> { func new<U: StackValue>(x: U) -> T { loop {} } }
			trait Make: StackValue { func make<U: StackValue>(x: U) -> Self; }
			struct Wrap<T>();
			impl<T> Wrap<T>: Make { func make<U: StackValue>(x: U) -> Wrap<T> { loop {} } }
			func f(
				a: Foo<i32>::new<u8>::Args,
				b: Foo<i32>::new<u8>::Result,
				c: Wrap<i32>::make<u8>::Args,
				d: <Wrap<i32> as Make>::make<u8>::Result,
			) {}
		"});
		case.diagnostics().assert_none();
		let wrap = case
			.sema
			.types
			.intern_struct(case.struct_index("Wrap"), &[TypeIndex::I32]);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::U8);
		assert_eq!(case.normalized_param("f", 1), TypeIndex::I32);
		assert_eq!(case.normalized_param("f", 2), TypeIndex::U8);
		assert_eq!(case.normalized_param("f", 3), wrap);
	}

	/// As in value lookup, an inherent function wins over a trait's of the
	/// same name; the trait's stays reachable qualified.
	#[test]
	fn an_inherent_function_takes_precedence_over_a_traits_in_a_type() {
		let mut case = TestCase::new(indoc! {"
			trait Make: StackValue { func make() -> Self; }
			struct Point();
			impl Point { func make() -> i32 { loop {} } }
			impl Point: Make { func make() -> Point { loop {} } }
			func f(x: Point::make::Result, y: <Point as Make>::make::Result) {}
		"});
		case.diagnostics().assert_none();
		let point = case
			.sema
			.types
			.intern_struct(case.struct_index("Point"), &[]);
		assert_eq!(case.normalized_param("f", 0), TypeIndex::I32);
		assert_eq!(case.normalized_param("f", 1), point);
	}

	/// Inherent impls of one type constructor are separate sources of
	/// members for it, whatever their targets' arguments, so a name two of
	/// them declare is one duplicate definition, however many tiers the
	/// member is bound in.
	#[test]
	fn a_member_two_inherent_impls_declare_is_one_duplicate() {
		for second in ["func get() {}", "const get: i32 = 0;"] {
			let case = TestCase::new(&format!(
				"pub trait Call {{ type Args; type Result; }} \
					pub trait Function: Call {{}} struct Wrap<T>(); \
					impl Wrap<i32> {{ func get() {{}} }} impl Wrap<u8> {{ {second} }}"
			));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		}
	}

	/// The inherent impl matched for a member's type supplies its leading
	/// arguments, so its bounds on them are checked where it is written.
	#[test]
	fn an_inherent_impls_bounds_apply_to_its_members_type() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			struct Wrap<T>();
			impl<T: Marker> Wrap<T> { func get() {} }
			func f(x: Wrap<i32>::get) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	/// A function and an associated type are both type members, so two
	/// bounds that each declare the name make it ambiguous.
	#[test]
	fn a_function_and_an_associated_type_of_one_name_are_ambiguous() {
		let case = TestCase::new(indoc! {"
			trait A { func f(); }
			trait B { type f; }
			func g<T: A + B>(x: T::f) {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AmbiguousTraitMember]);
	}

	/// `Function` is an ordinary bound: a function type satisfies it, any
	/// other type does not, nor its supertrait `Call`.
	#[test]
	fn only_function_types_satisfy_a_function_bound() {
		let case = TestCase::new(indoc! {"
			struct Callback<F: Function>();
			func handler(x: i32) {}
			func good(c: Callback<handler>) {}
			func bad(c: Callback<i32>) {}
		"});
		// `i32: Function` alone: `Function: Call` is part of the bound's
		// contract, so its failure is not reported separately.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	/// A return type that names the function's own `Result` is a value
	/// defined through itself: one cycle, owned by the synthetic member.
	#[test]
	fn a_function_whose_result_is_its_own_result_is_one_cycle() {
		let case = TestCase::new(indoc! {"
			func f() -> f::Result { loop {} }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicAssociatedType]);
	}

	/// Literal kinds use ordinary paths, including qualified paths. The
	/// resolved kind, rather than special syntax, leaves a constant untyped.
	#[test]
	fn a_literal_kind_is_written_as_a_path() {
		let case = TestCase::new(indoc! {"
			const X: int = 4;
			const Y: core::int = X + 1;
			const C: char = 'x';
			const D: core::char = C;
			trait HasLength { const LEN: int; }
			const TYPED: u8 = Y;
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_literal_kind_name_can_be_shadowed_by_an_ordinary_type() {
		let case = TestCase::new(indoc! {"
			type int = u32;
			type char = u8;
			const X: int = 4;
			const Y: char = 5;
			func f(x: int) -> char { 1 }
		"});
		case.diagnostics().assert_none();
	}

	/// No value of a literal kind exists at runtime, so it is only a
	/// constant's type.
	#[test]
	fn a_literal_kind_is_only_a_constants_type() {
		let case = TestCase::new(indoc! {"
			struct S(x: int);
			type I = char;
			func f(x: int) -> int { x }
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MisplacedLiteralKind,
			DiagnosticCode::MisplacedLiteralKind,
			DiagnosticCode::MisplacedLiteralKind,
			DiagnosticCode::MisplacedLiteralKind,
		]);
	}

	#[test]
	fn a_literal_kind_is_rejected_in_runtime_and_compound_annotations() {
		for source in [
			"func f() { local x: int = 4; }",
			"global X: int = 4;",
			"const X: [int; 2] = [1, 2];",
			"const X: (u8, char) = (1, 'x');",
			"type F = func() -> int;",
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::MisplacedLiteralKind]);
		}
	}

	/// The synthetic impl is the only one: a function is not a path an impl
	/// can be written for.
	#[test]
	fn an_impl_cannot_be_written_for_a_function() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			func f() {}
			impl f: Marker {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::InvalidImplTarget]);
	}

	/// A trait core declares `#[intrinsic]` has only the compiler's impls:
	/// a written one is reported, and implements nothing, so its members
	/// are not checked against the trait.
	#[test]
	fn a_trait_the_compiler_implements_cannot_be_implemented() {
		for (path, name) in [
			("StackValue", "StackValue"),
			("Sized", "Sized"),
			("core::ptr::Pointer", "Pointer"),
			("Slice", "Slice"),
			("Array", "Array"),
			("core::simd::Vector", "Vector"),
			("core::simd::Lane", "Lane"),
			("Memory", "Memory"),
			("Global", "Global"),
			("GlobalMut", "GlobalMut"),
			("Function", "Function"),
		] {
			let case = TestCase::new(&format!(
				"struct S(x: u32); impl S: {path} {{}}"
			));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::CompilerImplementedTrait]);
			case.diagnostics().assert_error_saying(&format!(
				"`{name}` is implemented by the compiler"
			));
		}
	}

	/// The traits the compiler only supplies part of stay open: a callable
	/// struct is a `Call`, and a type asks for `Eq`.
	#[test]
	fn a_trait_the_compiler_supplies_for_some_types_stays_open() {
		let case = TestCase::new(indoc! {"
			struct Counter(n: u32);
			impl Counter: Call {
				type Args = ();
				type Result = u32;
				func call(self: Self, args: Self::Args) -> Self::Result { 1 }
			}
			impl Counter: Eq;
		"});
		case.diagnostics().assert_none();
	}

	/// Core marks every trait the compiler implements `#[intrinsic]`, so the
	/// attribute is where a reader learns which traits are closed.
	#[test]
	fn core_declares_every_trait_the_compiler_implements_intrinsic() {
		let case = TestCase::new("");
		for trait_index in case.sema.decls.intrinsics.compiler_implemented() {
			let trait_index =
				trait_index.expect("core declares every such trait");
			assert!(
				case.sema.decls.traits[usize::from(trait_index)]
					.attributes
					.contains(crate::tir::decls::Attributes::INTRINSIC),
				"`{}` is not `#[intrinsic]`",
				case.strings
					.resolve(case.sema.decls.name(trait_index).inner)
					.unwrap()
			);
		}
	}

	#[test]
	fn an_intrinsic_trait_is_written_only_in_core() {
		let case = TestCase::new("#[intrinsic] trait Closed {}");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::IntrinsicOutsideCore]);
	}

	#[test]
	#[should_panic(
		expected = "core declares `#[intrinsic]` trait `Closed`, which the compiler does not implement"
	)]
	fn an_intrinsic_trait_the_compiler_does_not_implement_is_an_invariant_failure()
	 {
		let mut strings = Keyword::create_interner();
		let graph =
			core_source_graph("#[intrinsic] pub trait Closed {}", &mut strings);
		let _ = crate::tir::check(&graph, &mut strings);
	}

	/// An impl records the declaration it is for: the one its target names,
	/// a core primitive's alias among them, or the function that generated
	/// it.
	#[test]
	fn an_impl_records_the_declaration_it_is_for() {
		let case = TestCase::checked(indoc! {"
			struct Point(x: i32);
			trait Marker {}
			impl Point {}
			impl Point: Marker {}
			impl u8: Marker {}
			func f() {}
		"});
		let sema = &case.sema;
		let point = case.resolve_loc("Point");
		let u8_alias = case.resolve_loc("u8");
		assert_eq!(
			case.root_inherent_impls()
				.map(|index| sema.inherent_impl_target(index))
				.collect::<Vec<_>>(),
			[Some(point)]
		);
		let marker = case.trait_index("Marker");
		let marker_targets: Vec<_> = (0..sema.decls.trait_impls.len())
			.map(|index| TraitImplIdx::new(index as u32))
			.filter(|&index| sema.trait_impl_trait(index) == Some(marker))
			.map(|index| sema.trait_impl_target(index))
			.collect();
		assert_eq!(marker_targets, [Some(point), Some(u8_alias)]);
		let DeclKind::Function(f) = case.resolve("f") else {
			panic!("expected `f` to be a function");
		};
		let call = sema.decls.functions[usize::from(f)]
			.function_impls
			.call_impl_index;
		assert_eq!(sema.trait_impl_target(call), Some(case.resolve_loc("f")));
	}

	/// An impl whose written target names nothing has no declaration;
	/// the failed lookup is what reports it.
	#[test]
	fn an_impl_with_an_unresolved_target_has_none() {
		let case = TestCase::new("impl Missing {}");
		assert_eq!(
			case.root_inherent_impls()
				.map(|index| case.sema.inherent_impl_target(index))
				.collect::<Vec<_>>(),
			[None]
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
	}

	/// A path passes through the modules, the enum and the import block
	/// each item is declared in.
	#[test]
	fn an_item_path_passes_through_modules_enums_and_import_blocks() {
		let case = TestCase::checked(indoc! {r#"
			mod shapes {
			    pub mod flat {
			        pub struct Square(side: i32);
			    }
			    pub enum Kind(value: u8) { Round = 0, Sharp }
			}
			import "host" as host {
			    func log(value: u32);
			}
		"#});
		assert_eq!(case.item_paths("Square"), ["shapes::flat::Square"]);
		assert_eq!(case.item_paths("Sharp"), ["shapes::Kind::Sharp"]);
		assert_eq!(case.item_paths("log"), ["host::log"]);
	}

	/// A member is reached through its trait, or through the declaration its
	/// impl is for: a primitive's alias in core, or the declaration that
	/// generated the impl.
	#[test]
	fn an_item_path_reaches_a_member_through_its_trait_or_impl_target() {
		let case = TestCase::checked(indoc! {"
			mod shapes {
			    pub struct Point(x: i32);
			    impl Point {
			        pub func origin() -> Self { Self(0) }
			    }
			}
			trait Describe {
			    type Summary;
			    func describe() -> u32;
			}
			impl shapes::Point: Describe {
			    type Summary = u32;
			    func describe() -> u32 { 1 }
			}
			impl u8: Describe {
			    type Summary = u8;
			    func describe() -> u32 { 8 }
			}
			func answer() -> u32 { 42 }
		"});
		assert_eq!(case.item_paths("origin"), ["shapes::Point::origin"]);
		assert_eq!(
			case.item_paths("describe"),
			[
				"Describe::describe",
				"shapes::Point::describe",
				"u8::describe"
			]
		);
		assert!(case.item_paths("Args").contains(&"answer::Args".to_owned()));
	}

	/// Without errors every row has a path: core's included, with its
	/// members, generated impls and typesets.
	#[test]
	fn every_row_of_a_checked_package_has_an_item_path() {
		let case = TestCase::checked("func main() {}");
		let decls = &case.sema.decls;
		let unreached: Vec<_> = (decls.namespaces.keys())
			.filter(|&loc| case.sema.item_path(loc).is_none())
			.map(|loc| case.strings.resolve(decls.item(loc).name.inner))
			.collect();
		assert_eq!(unreached, []);
	}

	/// A member of an impl whose target names nothing keeps its row, but no
	/// path names it.
	#[test]
	fn a_member_of_an_unresolved_impl_has_no_item_path() {
		let case = TestCase::new("impl Missing {\n    func lost() {}\n}");
		let lost = case.strings.get("lost").unwrap();
		let function = (case.sema.decls.functions.iter())
			.find(|decl| case.sema.decls.item(decl.loc).name.inner == lost)
			.expect("the member keeps its row");
		assert_eq!(case.sema.item_path(function.loc), None);
	}

	/// An impl is written only for a nominal type: a slice (like an array, a
	/// tuple, a pointer or a function reference) is not a path, and an alias
	/// naming one has no identity to dispatch on.
	#[test]
	fn an_impl_cannot_be_written_for_an_alias_of_a_slice() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			trait Marker {}
			type Bytes = heap::*[u8];
			impl Bytes: Marker {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::InvalidImplTarget]);
	}

	/// `Call` is an ordinary trait a struct can implement, like an operator
	/// trait; `Function` is only ever the synthetic impl of a function item.
	/// Both satisfy a `Call` bound, only the function a `Function` bound.
	#[test]
	fn a_struct_can_implement_call_but_only_functions_are_function() {
		let mut case = TestCase::new(indoc! {"
			struct Adder(value: i32);
			impl Adder: Call {
				type Args = i32;
				type Result = i32;
				func call(self: Self, args: Self::Args) -> Self::Result { loop {} }
			}
			func handler(x: i32) -> i32 { loop {} }
			struct Callable<F: Call>();
			struct Item<F: Function>();
			func callables(a: Callable<Adder>, b: Callable<handler>, c: Adder::Result) {}
			func items(a: Item<handler>, b: Item<Adder>) {}
			func generic<F: Function>(x: F::Args, y: F::Result) {}
		"});
		// `Adder: Call` holds, so only `Adder: Function` fails.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `Adder: Function` is not satisfied",
		);
		assert_eq!(case.normalized_param("callables", 2), TypeIndex::I32);
	}

	/// `Self` in an impl is not a parameter: it names the impl's target and
	/// resolves through the frame every impl owns, even a non-generic one.
	/// A trait's `Self` stays its parameter 0.
	#[test]
	fn impl_self_names_the_target_through_the_impls_own_frame() {
		const SOURCE: &str = indoc! {"
			trait Service: StackValue { func make() -> Self; }
			struct Wrap<T>();
			struct Plain();
			impl<T> Wrap<T> { func get(self: Self) -> Self { loop {} } }
			impl Plain { func get(self: Self) -> Self { loop {} } }
			impl Plain: Service { func make() -> Self { loop {} } }
		"};
		let case = TestCase::new(SOURCE);
		case.diagnostics().assert_none();
		for (path, impl_index) in [
			("Wrap", case.inherent_impl_index("Wrap")),
			("Plain", case.inherent_impl_index("Plain")),
		] {
			let header = case.sema.inherent_impls[usize::from(impl_index)]
				.as_ref()
				.unwrap();
			assert_ne!(header.generic_params, GenericFrameIdx::ROOT, "{path}");
			let get = case.inherent_function_signature(path, "get");
			assert_eq!(get.return_type, header.target, "{path}");
			assert_eq!(get.generic_params, header.generic_params, "{path}");
		}
		let plain = case.sema.inherent_impls
			[usize::from(case.inherent_impl_index("Plain"))]
		.as_ref()
		.unwrap();
		assert!(
			case.sema
				.generic_frames
				.param_types(plain.generic_params)
				.is_empty()
		);
		let make =
			case.trait_impl_function_signature("Plain", "Service", "make");
		let header = case.sema.trait_impls
			[usize::from(case.trait_impl_index("Plain", "Service"))]
		.as_ref()
		.unwrap();
		assert_eq!(make.return_type, header.target);
		// Each written `Self`, in source order: the trait's is its parameter,
		// every impl's names that impl.
		let referents: Vec<_> = SOURCE
			.match_indices("Self")
			.map(|(at, _)| {
				let start = u32::try_from(at).unwrap();
				let span = TextSpan::from(start..start + 4);
				case.sema
					.resolutions
					.iter()
					.find(
						|(site, _)| matches!(site, Site::Name(site) if site.span == span),
					)
					.map(|(_, reference)| reference)
			})
			.collect();
		assert!(matches!(referents[0], Some(Reference::GenericParam { .. })));
		assert_eq!(
			referents[1..],
			[
				// `self: Self` and `-> Self` in each inherent impl.
				Some(Reference::InherentImplSelf(
					case.inherent_impl_index("Wrap")
				)),
				Some(Reference::InherentImplSelf(
					case.inherent_impl_index("Wrap")
				)),
				Some(Reference::InherentImplSelf(
					case.inherent_impl_index("Plain")
				)),
				Some(Reference::InherentImplSelf(
					case.inherent_impl_index("Plain")
				)),
				Some(Reference::TraitImplSelf(
					case.trait_impl_index("Plain", "Service")
				)),
			]
		);
	}

	/// An impl's header is where its target is written, so `Self` names
	/// nothing there yet.
	#[test]
	fn self_is_not_available_in_an_impl_header() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			struct Wrap<T>();
			impl Wrap<Self>: Marker {}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
	}

	/// A method's chain is the impl's frame, then its own: one flat argument
	/// list `[T, U]` instantiates both, and an outer frame alone instantiates
	/// only its own parameters, leaving the nested frame's.
	#[test]
	fn substitution_and_matching_cover_a_methods_whole_chain() {
		let mut case = TestCase::new(indoc! {"
			trait Number {}
			impl i32: Number {}
			struct Wrap<T>();
			impl<T: StackValue + Number> Wrap<T> { func get<U: StackValue>(self: Self, x: T, y: U) -> (T, U) { loop {} } }
			func free<V: StackValue>(v: V) {}
			trait Service: StackValue { func make<W: StackValue>(w: W) -> Self; }
		"});
		case.diagnostics().assert_none();
		let get = case.inherent_function_signature("Wrap", "get");
		let (method, pair) = (get.generic_params, get.return_type);
		let outer = case.sema.inherent_impls
			[usize::from(case.inherent_impl_index("Wrap"))]
		.as_ref()
		.unwrap()
		.generic_params;
		let free = case.function_signature("free").generic_params;
		let make = case
			.trait_function_signature("Service", "make")
			.generic_params;
		let envs = &case.sema.generic_frames;
		let t = envs.param_types(outer)[0];
		let u = envs.param_types(method)[0];

		// Counts: rustc's `parent_count`, and the whole chain's length.
		assert_eq!(envs.parent(method), Some(outer));
		for (env, parent_count, generic_count) in [
			(GenericFrameIdx::ROOT, 0, 0),
			(outer, 0, 1),
			(method, 1, 2),
			(free, 0, 1),
			(make, 1, 2),
		] {
			assert_eq!(envs.parent_count(env), parent_count);
			assert_eq!(envs.generic_count(env), generic_count);
		}

		let types = &mut case.sema.types;
		let (i32_, bool_) = (TypeIndex::I32, TypeIndex::BOOL);
		let full = types.substitute(
			pair,
			Substitution {
				frames: envs,
				frame: method,
				args: &[i32_, bool_],
			},
		);
		assert_eq!(full, types.intern_tuple(&[i32_, bool_]));
		let partial = types.substitute(
			pair,
			Substitution {
				frames: envs,
				frame: outer,
				args: &[i32_],
			},
		);
		assert_eq!(partial, types.intern_tuple(&[i32_, u]));

		// Matching fills the same flat slots; a nested frame's parameter is
		// an ordinary identity.
		let concrete = types.intern_tuple(&[i32_, bool_]);
		assert_eq!(
			types
				.match_impl_target(FrameType::new(method, pair), concrete, envs)
				.as_deref(),
			Some(&[i32_, bool_][..])
		);
		let repeated = types.intern_tuple(&[t, u, t]);
		let consistent = types.intern_tuple(&[i32_, bool_, i32_]);
		let inconsistent = types.intern_tuple(&[i32_, bool_, bool_]);
		assert!(
			types
				.match_impl_target(
					FrameType::new(method, repeated),
					consistent,
					envs
				)
				.is_some()
		);
		assert!(
			types
				.match_impl_target(
					FrameType::new(method, repeated),
					inconsistent,
					envs
				)
				.is_none()
		);
		assert!(
			types
				.match_impl_target(FrameType::new(outer, pair), concrete, envs)
				.is_none()
		);
		let half = types.intern_tuple(&[i32_, u]);
		assert_eq!(
			types
				.match_impl_target(FrameType::new(outer, pair), half, envs)
				.as_deref(),
			Some(&[i32_][..])
		);

		// Bounds are checked in each parameter's own frame: `T: Number`
		// against the outer argument, nothing against `U`.
		let impl_kind = case
			.sema
			.generic_frames
			.enclosing_impl(method)
			.expect("the method is inside an impl");
		let swapped = case.sema.types.intern_tuple(&[bool_, i32_]);
		assert_eq!(
			case.sema
				.types
				.match_impl_target(
					FrameType::new(method, pair),
					concrete,
					&case.sema.generic_frames
				)
				.as_deref(),
			Some(&[i32_, bool_][..])
		);
		assert_eq!(
			case.sema
				.match_impl_target_and_bounds(
					&case.strings,
					AssumptionEnvIdx::ROOT,
					impl_kind,
					FrameType::new(method, pair),
					concrete,
					crate::tir::solver::ImplTraitArgs {
						written: TypeList::EMPTY,
						required: TypeList::EMPTY,
					},
				)
				.map(|args| args.is_some()),
			Ok(true)
		);
		assert_eq!(
			case.sema
				.match_impl_target_and_bounds(
					&case.strings,
					AssumptionEnvIdx::ROOT,
					impl_kind,
					FrameType::new(method, pair),
					swapped,
					crate::tir::solver::ImplTraitArgs {
						written: TypeList::EMPTY,
						required: TypeList::EMPTY,
					},
				)
				.map(|args| args.is_some()),
			Ok(false)
		);
	}

	#[test]
	fn memory_limits_within_the_memorys_size_are_accepted() {
		let case = TestCase::new(indoc! {"
				#[memory_limits{ min_pages = 2, max_pages = 65536 }]
				memory full: u32;
				#[memory_limits{ min_pages = 70000 }]
				memory wide: u64;
				#[memory_limits{ min_pages = 4, max_pages = 4 }]
				memory fixed: u32;
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn memory_limits_beyond_the_memorys_size_or_crossed_are_reported() {
		for (source, message) in [
			(
				"#[memory_limits{ max_pages = 65537 }] memory heap: u32;",
				"`max_pages` must be a number of pages",
			),
			(
				"#[memory_limits{ min_pages = 281474976710657 }] memory heap: u64;",
				"`min_pages` must be a number of pages",
			),
			(
				"#[memory_limits{ min_pages = 3, max_pages = 2 }] memory heap: u32;",
				"the memory's minimum (3 pages) is above its maximum (2 pages)",
			),
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::InvalidMemoryLimits]);
			case.diagnostics().assert_error_saying(message);
		}
	}

	/// `-> &{p} T` records what the result borrows: the parameter's
	/// position and the mode; the result's type is the content, or the
	/// parameter's own without one.
	#[test]
	fn a_borrowed_result_names_one_borrowing_parameter() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			struct Pair(a: u32);
			func shared(x: u32, &p: Pair) -> &{p} u32 { p.a }
			func implied(&p: Pair) -> &{p} { p }
			func exclusive(&mut p: heap::*Pair) -> &mut{p} heap::*Pair { p }
			func weaker(&mut p: heap::*Pair) -> &{p} heap::*Pair { p }
			func owned(&p: Pair) -> u32 { p.a }
			func greeting() -> &{static} heap::*[u8] { \"hi\" }
		"});
		case.diagnostics().assert_none();
		let borrow = |name| case.function_signature(name).result_borrow();
		assert_eq!(
			borrow("greeting"),
			Some(ResultBorrow {
				mode: BorrowMode::Shared,
				origin: ResultOrigin::Static,
			})
		);
		assert_eq!(
			borrow("shared"),
			Some(ResultBorrow {
				mode: BorrowMode::Shared,
				origin: ResultOrigin::Parameter(ParamIdx::new(1)),
			})
		);
		assert_eq!(
			case.function_signature("shared").return_type,
			TypeIndex::U32
		);
		assert_eq!(
			borrow("implied"),
			Some(ResultBorrow {
				mode: BorrowMode::Shared,
				origin: ResultOrigin::Parameter(ParamIdx::new(0)),
			})
		);
		assert_eq!(
			case.function_signature("implied").return_type,
			case.param_types("implied")[0],
		);
		assert_eq!(
			borrow("exclusive"),
			Some(ResultBorrow {
				mode: BorrowMode::Exclusive,
				origin: ResultOrigin::Parameter(ParamIdx::new(0)),
			})
		);
		assert_eq!(
			borrow("weaker"),
			Some(ResultBorrow {
				mode: BorrowMode::Shared,
				origin: ResultOrigin::Parameter(ParamIdx::new(0)),
			})
		);
		assert_eq!(borrow("owned"), None);
	}

	#[test]
	fn a_borrowed_result_rejects_what_it_cannot_borrow() {
		for (source, code, message) in [
			(
				"struct Pair(a: u32); func f(&p: Pair) -> &{q} u32 { p.a }",
				DiagnosticCode::UndeclaredIdentifier,
				"no parameter named `q` for the result to borrow",
			),
			(
				"struct Pair(a: u32); func f(p: Pair) -> &{p} u32 { p.a }",
				DiagnosticCode::OwnershipMismatch,
				"the result borrows `p`, which is not borrowed",
			),
			(
				"memory heap: u32; func f(&p: heap::*u32) -> &mut{p} heap::*u32 { loop {} }",
				DiagnosticCode::OwnershipMismatch,
				"a `&mut` result cannot borrow `p`, which is borrowed shared",
			),
			(
				"struct Pair(a: u32); func f(&p: Pair) -> &{_} u32 { p.a }",
				DiagnosticCode::BorrowEscape,
				"a result cannot borrow an unnamed origin",
			),
			// Every use of static data reaches the same bytes.
			(
				"memory heap: u32; func f() -> &mut{static} heap::*[u8] { loop {} }",
				DiagnosticCode::OwnershipMismatch,
				"a `&mut` result cannot borrow static data",
			),
			// No parameter gives the short form its type.
			(
				"func f() -> &{static} { loop {} }",
				DiagnosticCode::TypeAnnotationRequired,
				"a static result needs its type",
			),
		] {
			let case = TestCase::new(source);
			case.diagnostics().assert_codes(&[code]);
			case.diagnostics().assert_error_saying(message);
		}
	}
}
