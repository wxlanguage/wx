//! Type-relative member resolution: given an already-resolved type
//! (concrete or abstract), find a function/const/associated-type member by
//! name. The companion to `paths.rs`, which only ever resolves *names*
//! through the namespace graph — this module picks up exactly where that
//! one's own doc comment says it has to stop: once a segment names
//! something that doesn't own a namespace, continuing needs impl dispatch
//! (`impls.rs`) or bound projection instead. Implicit discovery of a concrete
//! receiver's trait members is restricted to traits in the lexical namespace;
//! declared bounds and explicitly qualified paths already identify their traits.

use codespan_reporting::diagnostic::Diagnostic;
use string_interner::symbol::SymbolU32;

use crate::ast::{self, Ownership, Spanned, StringInterner};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::symbols::Keyword;
use crate::vfs::FileId;
use smallvec::SmallVec;

use super::body::BodyOwner;
use super::clauses::{AssumptionEnvIdx, Readiness, TraitRef};
use super::decls::{
	AliasIdx, AstNodeRef, ConstIdx, DeclKind, Declarations, Declared, FieldIdx,
	FieldOwner, FunctionIdx, InherentImplIdx, MemberKind, MemberOwner, NameUse,
	Scope, SignatureQuery, TraitIdx, TraitImplIdx,
};
use super::format::TypeFormatter;
use super::impls::ImplTarget;
use super::obligations::{BoundRequirements, TypeObligation};
use super::resolutions::{Definition, Reference, Route, Site};
use super::satisfaction::{TypeArgsNotAllowedOn, report_type_args_not_allowed};
use super::signatures::{
	InferPolicy, LexicalScope, QueryInfo, Semantics, SemanticsBuilder,
	SignatureLocation, SignatureStatus,
};
use super::solver::{Assumption, NormalizationDepth, RewriteMode, SolverError};
use super::types::{
	GenericFrameIdx, GenericFrameOwner, INLINE_GENERIC_ARGS, ImplArgs,
	ImplKind, Projection, Substitution, Type, TypeIndex, TypeInterner,
	TypeList,
};

/// What the final segment of a type-level path may name: a type only (in
/// ordinary type annotations), either a type or a constant (in positional
/// generic arguments `<...>`), or a constant only (in array lengths `[T; N]`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum MemberMode {
	TypeOnly,
	TypeOrConst,
	ConstOnly,
}

impl MemberMode {
	pub(super) fn allows_const(self) -> bool {
		matches!(self, Self::TypeOrConst | Self::ConstOnly)
	}

	pub(super) fn requires_const(self) -> bool {
		self == Self::ConstOnly
	}
}

/// What a path prefix names for member completion.
enum PrefixType {
	Type(TypeIndex),
	/// A generic struct named without its arguments: some instantiation of
	/// the struct, any of its inherent impls'.
	Unapplied(ImplTarget),
}

enum InherentMemberSelection {
	Found(MemberKind, ImplArgs),
	NotFound,
	Cycle,
}

/// What type-relative member applicability found.
pub(super) enum MemberLookup {
	/// A dependency has already failed; the caller must not diagnose absence.
	Error,
	/// The solver could not finish (`SolverError::Overflow` or `Cycle`). Nothing
	/// was reported; the site that wrote the path does that.
	Stuck(SolverError),
	/// Selecting a member needs facts that are not ready yet.
	Pending,
	NotFound,
	Found(ApplicableMember),
	/// Two or more *unrelated* traits each provide this name for this
	/// receiver — inherent-vs-trait precedence never lands here (inherent
	/// always wins outright, checked before any trait candidate at all), so
	/// this only ever holds trait-sourced candidates.
	Ambiguous(Box<[ApplicableMember]>),
}

impl From<SolverError> for MemberLookup {
	fn from(error: SolverError) -> Self {
		match error {
			SolverError::Pending => Self::Pending,
			SolverError::Poisoned => Self::Error,
			fatal @ (SolverError::Overflow | SolverError::Cycle(_)) => {
				Self::Stuck(fatal)
			}
		}
	}
}

/// A resolved trait constant, the declaration a representability clause reads
/// over its subject (`<T as Array>::LEN`).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub(super) struct ConstantTarget {
	pub(super) trait_index: TraitIdx,
	pub(super) constant: ConstIdx,
}

/// A resolved trait-associated type, ready to form a projection on a base.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(serde::Serialize))]
pub(super) struct TypeProjectionTarget {
	pub(super) trait_index: TraitIdx,
	pub(super) assoc_type_index: AliasIdx,
}

impl TypeProjectionTarget {
	pub(super) fn project(
		self,
		types: &mut TypeInterner,
		base: TypeIndex,
	) -> TypeIndex {
		types.intern_projection(self.assoc_type_index, base)
	}
}

/// The members a lookup found; more than one is ambiguous.
type Candidates = SmallVec<[ApplicableMember; 1]>;

/// A member found through impl dispatch or trait bounds. Trait candidates
/// retain the declaration; a concrete impl can provide a different definition.
#[derive(Clone)]
pub(super) enum ApplicableMember {
	/// An inherent impl's member, the impl at `args`, its bounds aside.
	Inherent {
		impl_index: InherentImplIdx,
		kind: MemberKind,
		args: ImplArgs,
	},
	/// The receiver has trait membership through a bound or assumption,
	/// which names the trait's instance.
	AbstractTraitMember {
		trait_ref: TraitRef,
		declaration: MemberKind,
	},
	/// A concrete trait impl applies, at `args`; its member may use the trait
	/// declaration.
	TraitImplMember {
		trait_index: TraitIdx,
		impl_index: TraitImplIdx,
		args: ImplArgs,
		declaration: MemberKind,
	},
}

/// What a member's visibility is read from: an inherent member's own item,
/// a trait member's trait.
#[derive(Clone, Copy)]
pub(super) enum MemberProvider {
	Inherent {
		impl_index: InherentImplIdx,
		kind: MemberKind,
	},
	Trait(TraitIdx),
}

impl ApplicableMember {
	pub(super) fn provider(&self) -> MemberProvider {
		match *self {
			Self::Inherent {
				impl_index, kind, ..
			} => MemberProvider::Inherent { impl_index, kind },
			Self::AbstractTraitMember { trait_ref, .. } => {
				MemberProvider::Trait(trait_ref.trait_index)
			}
			Self::TraitImplMember { trait_index, .. } => {
				MemberProvider::Trait(trait_index)
			}
		}
	}

	/// The trait constant a representability clause can read, for a constant's
	/// member.
	pub(super) fn constant_declaration(&self) -> Option<ConstantTarget> {
		match *self {
			Self::AbstractTraitMember {
				trait_ref,
				declaration: MemberKind::Constant(constant),
			} => Some(ConstantTarget {
				trait_index: trait_ref.trait_index,
				constant,
			}),
			Self::TraitImplMember {
				trait_index,
				declaration: MemberKind::Constant(constant),
				..
			} => Some(ConstantTarget {
				trait_index,
				constant,
			}),
			_ => None,
		}
	}

	/// Only a trait-associated type has a projection declaration.
	pub(super) fn type_declaration(&self) -> Option<TypeProjectionTarget> {
		match *self {
			Self::AbstractTraitMember {
				trait_ref,
				declaration: MemberKind::AssociatedType(assoc_type_index),
			} => Some(TypeProjectionTarget {
				trait_index: trait_ref.trait_index,
				assoc_type_index,
			}),
			Self::TraitImplMember {
				trait_index,
				declaration: MemberKind::AssociatedType(assoc_type_index),
				..
			} => Some(TypeProjectionTarget {
				trait_index,
				assoc_type_index,
			}),
			_ => None,
		}
	}

	/// Returns the definition used for a value member.
	pub(super) fn selected_kind(&self, decls: &Declarations) -> MemberKind {
		match *self {
			Self::Inherent { kind, .. } => kind,
			Self::TraitImplMember {
				impl_index,
				declaration,
				..
			} => decls.select_trait_member(impl_index, declaration).kind(),
			Self::AbstractTraitMember { declaration, .. } => declaration,
		}
	}
}

/// Which definition supplies a member of a concrete trait impl.
#[derive(Clone, Copy)]
pub(super) enum TraitMemberSelection {
	Impl(MemberKind),
	/// The impl omits this member; the trait declaration may supply a default.
	/// A required declaration may still lack a body or value until conformance.
	TraitDeclaration(MemberKind),
}

impl TraitMemberSelection {
	pub(super) fn kind(self) -> MemberKind {
		match self {
			Self::Impl(kind) | Self::TraitDeclaration(kind) => kind,
		}
	}
}

impl Declarations {
	pub(super) fn declared_trait_member(
		&self,
		trait_index: TraitIdx,
		name: SymbolU32,
	) -> Option<MemberKind> {
		let definition = &self.traits[usize::from(trait_index)];
		definition.bindings.get(&name).copied().map(|member_index| {
			definition.members[usize::from(member_index)].kind
		})
	}

	pub(super) fn member_name(&self, declaration: MemberKind) -> SymbolU32 {
		match declaration {
			MemberKind::Function(index) | MemberKind::Method(index) => {
				self.name(index).inner
			}
			MemberKind::Constant(index) => self.name(index).inner,
			MemberKind::AssociatedType(index) => self.name(index).inner,
		}
	}

	/// Selects an impl member or its trait declaration. The caller must pass a
	/// declaration of the trait implemented by `impl_index`; member lookup and
	/// projection resolution establish that relationship before calling here.
	/// Only a member of the declaration's kind provides it: one of another
	/// kind under its name is conformance's to report, and the declaration
	/// is selected as if the impl had omitted it.
	pub(super) fn select_trait_member(
		&self,
		impl_index: TraitImplIdx,
		declaration: MemberKind,
	) -> TraitMemberSelection {
		let name = self.member_name(declaration);
		let impl_decl = &self.trait_impls[usize::from(impl_index)];
		match impl_decl.bindings.get(&name) {
			Some(&index)
				if impl_decl.members[usize::from(index)]
					.kind
					.same_kind(declaration) =>
			{
				TraitMemberSelection::Impl(
					impl_decl.members[usize::from(index)].kind,
				)
			}
			_ => TraitMemberSelection::TraitDeclaration(declaration),
		}
	}
}

/// How `required_trait` applies to a receiver, per `find_trait_impl`.
pub(super) enum TraitImplLookup {
	/// Concrete receiver, with a registered `impl required_trait for
	/// receiver` (`impls.rs`'s dispatch) — `TraitImplIdx` names it, in
	/// case it overrides the member being looked up — and the impl's
	/// arguments for the receiver, flat over its chain.
	Concrete {
		impl_index: TraitImplIdx,
		args: ImplArgs,
	},
	/// Membership supplied by the caller's assumptions, including evidence
	/// on an equivalent subject. No concrete provider was selected; dispatch
	/// remains symbolic until instantiation.
	Abstract,
	/// A trait the compiler answers from the receiver's structure: `StackValue`,
	/// and `Call` for a function reference, whose `Args` and `Result` are its
	/// parameter and result types. No impl provides it.
	Builtin,
}

/// What a call of a function with concrete arguments runs, per
/// `resolve_function`.
pub(super) enum ResolvedFunction {
	/// `function` with `args`, flat: the function itself; the member of the
	/// impl a trait declaration's `Self` selects, with the impl's arguments
	/// and then the call's own; or the trait's default the impl inherits,
	/// with `[Self, own...]`.
	Instance {
		function: FunctionIdx,
		args: SmallVec<[TypeIndex; 4]>,
	},
	/// `Call::call` of a function item: the item's function with its own
	/// arguments, called with the `Args` value as its parameters.
	Item {
		function: FunctionIdx,
		args: SmallVec<[TypeIndex; 4]>,
	},
	/// A function the compiler supplies for `Self` (`Call` of a function
	/// reference, a slice's or an array's `len`;
	/// `IntrinsicDefs::supplies`). No function provides it.
	Builtin { args: SmallVec<[TypeIndex; 4]> },
	/// A trait's declaration whose `Self` is not known here.
	Abstract,
}

impl Semantics {
	/// What `function` with `args` runs, as `resolve_constant` is for a
	/// constant: itself, or, for a trait's declaration (`args` is
	/// `[trait_pkg_args..., Self, own...]`), what the impl its `Self` selects
	/// provides.
	pub(super) fn resolve_function(
		&mut self,
		strings: &StringInterner,
		function: FunctionIdx,
		args: SmallVec<[TypeIndex; 4]>,
	) -> Result<ResolvedFunction, SolverError> {
		let MemberOwner::Trait(trait_index) =
			self.decls.functions[usize::from(function)].owner
		else {
			return Ok(ResolvedFunction::Instance { function, args });
		};
		let trait_pkg = self.decls.package_id(trait_index.loc(&self.decls));
		let pkg_count = self
			.generic_frames
			.generic_count(self.package_frame(trait_pkg));
		let trait_args_slice = &args[..pkg_count];
		let receiver = args[pkg_count];
		let own_args = &args[pkg_count + 1..];
		if self.types.has_param(receiver)
			|| trait_args_slice.iter().any(|&a| self.types.has_param(a))
		{
			return Ok(ResolvedFunction::Abstract);
		}
		let trait_args = if trait_args_slice.is_empty() {
			TypeList::EMPTY
		} else {
			self.types.push_list(trait_args_slice)
		};
		Ok(
			match self.find_applied_trait_impl_query(
				strings,
				AssumptionEnvIdx::ROOT,
				receiver,
				trait_index,
				trait_args,
			)? {
				Some(TraitImplLookup::Concrete {
					impl_index,
					args: impl_args,
				}) => {
					// A function item's `impl Call` is the compiler's: it
					// declares `Args` and `Result`, and the call runs the item.
					if let Type::Function {
						func_index: item,
						type_args,
					} = *self.types.resolve(receiver)
						&& Some(trait_index) == self.decls.intrinsics.call
					{
						return Ok(ResolvedFunction::Item {
							function: item,
							args: self.types.list(type_args).into(),
						});
					}
					match self.decls.select_trait_member(
						impl_index,
						MemberKind::Method(function),
					) {
						TraitMemberSelection::Impl(
							MemberKind::Function(own) | MemberKind::Method(own),
						) => {
							let mut args = impl_args;
							args.extend_from_slice(own_args);
							ResolvedFunction::Instance {
								function: own,
								args,
							}
						}
						_ => ResolvedFunction::Instance { function, args },
					}
				}
				// What the compiler supplies has no function; a default is
				// instantiated with the structural `Self`, as an impl that
				// inherits it would.
				Some(TraitImplLookup::Builtin)
					if self
						.decls
						.intrinsics
						.supplies(trait_index, function) =>
				{
					ResolvedFunction::Builtin { args }
				}
				Some(TraitImplLookup::Builtin) => {
					ResolvedFunction::Instance { function, args }
				}
				Some(TraitImplLookup::Abstract) => ResolvedFunction::Abstract,
				// The unmet bound was reported where the function is named.
				None => return Err(SolverError::Poisoned),
			},
		)
	}

	/// The traits some type of `target`'s may have: those its impls
	/// implement, and those the compiler implements for typed function
	/// references, slices and arrays, vectors and their lanes, for enums
	/// (`Eq` and `PartialEq`), and
	/// `PartialEq` for a target with an `Eq` impl.
	pub(super) fn trait_candidates(
		&self,
		target: ImplTarget,
	) -> impl Iterator<Item = TraitIdx> + use<'_> {
		let intrinsics = &self.decls.intrinsics;
		let written = self.impl_dispatch.trait_candidates(target);
		let callable =
			(target == ImplTarget::TypedFuncref).then_some(intrinsics.call);
		let sequence = matches!(target, ImplTarget::Slice | ImplTarget::Array)
			.then_some([intrinsics.slice, intrinsics.array]);
		let simd = match target {
			ImplTarget::Vector(_) => intrinsics.vector,
			ImplTarget::U8
			| ImplTarget::I8
			| ImplTarget::U16
			| ImplTarget::I16
			| ImplTarget::U32
			| ImplTarget::I32
			| ImplTarget::U64
			| ImplTarget::I64
			| ImplTarget::F32
			| ImplTarget::F64 => intrinsics.lane,
			_ => None,
		};
		let is_enum = matches!(target, ImplTarget::Enum(_));
		let has_eq = written
			.iter()
			.any(|&(trait_index, _)| Some(trait_index) == intrinsics.eq);
		let equality = [
			is_enum.then_some(intrinsics.eq).flatten(),
			(is_enum || has_eq)
				.then_some(intrinsics.partial_eq)
				.flatten(),
		];
		written
			.iter()
			.map(|&(trait_index, _)| trait_index)
			.chain(callable.flatten())
			.chain(sequence.into_iter().flatten().flatten())
			.chain(simd)
			.chain(equality.into_iter().flatten())
	}

	/// The member a type-position `lookup` of `segment` off `current` found,
	/// or `None` once its failure is reported.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn type_member_found(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		current: TypeIndex,
		segment: &ast::PathSegment,
		noun: &'static str,
		lookup: MemberLookup,
	) -> Option<ApplicableMember> {
		let reference = SourceSpan::new(scope.file_id, segment.ident.span);
		let env = self.assumption_envs.written(scope.generic_frame);
		match lookup {
			MemberLookup::Found(member) => return Some(member),
			MemberLookup::Pending => {
				let receiver =
					self.type_formatter_in(strings, env).display_type(current);
				let name = strings.resolve(segment.ident.inner).unwrap();
				self.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::TypeMemberNeedsQualification.code(),
						)
						.with_message(format!(
							"selecting {noun} `{name}` depends on unfinished bounds"
						))
						.with_label(reference.primary_label())
						.with_note(format!(
							"qualify the declaring trait with `<{receiver} as Trait>::{name}`"
						)),
				);
			}
			MemberLookup::Error => {}
			MemberLookup::Stuck(SolverError::Overflow) => {
				self.diagnostics.push(self.overflow_diagnostic(reference));
			}
			MemberLookup::Stuck(SolverError::Cycle(cycle)) => {
				self.diagnostics.push(
					self.cycle_diagnostic(strings, env, &cycle, reference),
				);
			}
			MemberLookup::Stuck(_) => {}
			// No name is written (`T::` unfinished): the parser reported it.
			MemberLookup::NotFound if segment.is_missing() => {}
			// Its value may have the member, which is never selected through
			// it but says how to write the path; finding the value takes
			// equalities and impls, so the declaration check decides what to
			// say.
			MemberLookup::NotFound
				if matches!(
					self.types.resolve(current),
					Type::Alias { .. }
				) =>
			{
				obligations.push(TypeObligation::ProjectionMember {
					frame: scope.generic_frame,
					projection: current,
					name: segment.ident.inner,
					noun,
					reference,
				});
			}
			MemberLookup::NotFound => {
				let diagnostic = report_no_such_type_member(
					scope.file_id,
					strings,
					segment.ident,
					noun,
				);
				self.diagnostics.push(self.trait_scope_help(
					strings,
					env,
					scope.namespace,
					current,
					segment.ident.inner,
					diagnostic,
				));
			}
			MemberLookup::Ambiguous(candidates) => {
				self.diagnostics.push(report_ambiguous_type_member(
					scope.file_id,
					strings,
					&self.decls,
					segment.ident,
					&candidates,
				));
			}
		}
		None
	}

	/// The variant `segment` names when `receiver` is an enum, with the enum's
	/// package arguments, recorded as what the segment refers to. Shared by
	/// type-level (`Alias::A`, `Self::A`) and value-level member lookup.
	pub(super) fn select_enum_variant(
		&mut self,
		file_id: FileId,
		receiver: TypeIndex,
		segment: &ast::PathSegment,
	) -> Option<(ConstIdx, TypeList)> {
		let &Type::Enum {
			enum_index,
			type_args,
		} = self.types.resolve(receiver)
		else {
			return None;
		};
		let decls = &self.decls;
		let variants = decls.enums[usize::from(enum_index)].variants.clone();
		let variant = (usize::from(variants.start)..usize::from(variants.end))
			.map(|index| ConstIdx::new(index as u32))
			.find(|&variant| {
				decls.name(variant).inner == segment.ident.inner
			})?;
		self.resolutions.record(
			Site::Name(SourceSpan::new(file_id, segment.ident.span)),
			Reference::Item {
				item: decls.constants[usize::from(variant)].loc,
				route: Route::Direct,
			},
		);
		Some((variant, type_args))
	}

	/// Build a symbolic projection. Ordinary signature types normalize it;
	/// bound expressions retain it until their assumptions are available.
	pub(super) fn project_assoc_type(
		&mut self,
		base: TypeIndex,
		member: TypeProjectionTarget,
	) -> TypeIndex {
		member.project(&mut self.types, base)
	}

	/// Resolve the trait declaration named by the first segment of a
	/// qualified type path: an associated type, constant, or function. Later
	/// segments use ordinary type-member lookup.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn resolve_trait_qualified_type_member(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		frame: GenericFrameIdx,
		receiver: TypeIndex,
		required_trait: TraitIdx,
		name: Spanned<SymbolU32>,
		file_id: FileId,
	) -> Result<MemberKind, ()> {
		if receiver == TypeIndex::ERROR {
			return Err(());
		}
		let kind = self.resolve_trait_member_declaration(
			strings,
			required_trait,
			name,
			file_id,
		)?;
		self.resolutions.record(
			Site::Name(SourceSpan::new(file_id, name.span)),
			Reference::Member(kind),
		);
		// Naming the member does not need an impl; whether `receiver`
		// implements the trait is the declaration check's question.
		obligations.push(TypeObligation::TraitMembership {
			frame,
			subject: receiver,
			required: required_trait,
			reference: SourceSpan::new(file_id, name.span),
		});
		Ok(kind)
	}

	#[allow(clippy::too_many_arguments)]
	pub(super) fn resolve_trait_qualified_value(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		frame: GenericFrameIdx,
		receiver: TypeIndex,
		required_trait: TraitIdx,
		trait_args: TypeList,
		name: Spanned<SymbolU32>,
		file_id: FileId,
	) -> Result<ApplicableMember, ()> {
		if receiver == TypeIndex::ERROR {
			return Err(());
		}
		let declaration = self.resolve_trait_member_declaration(
			strings,
			required_trait,
			name,
			file_id,
		)?;
		let found = self.find_applied_trait_impl(
			strings,
			obligations,
			frame,
			receiver,
			required_trait,
			trait_args,
			file_id,
			name.span,
		)?;
		let member = match found {
			TraitImplLookup::Concrete { impl_index, args } => {
				ApplicableMember::TraitImplMember {
					trait_index: required_trait,
					impl_index,
					args,
					declaration,
				}
			}
			// A builtin impl has no members of its own: the declaration is
			// what it provides.
			TraitImplLookup::Abstract | TraitImplLookup::Builtin => {
				ApplicableMember::AbstractTraitMember {
					trait_ref: TraitRef {
						trait_index: required_trait,
						args: trait_args,
					},
					declaration,
				}
			}
		};
		self.resolutions.record(
			Site::Name(SourceSpan::new(file_id, name.span)),
			Reference::Member(member.selected_kind(&self.decls)),
		);
		Ok(member)
	}

	/// The trait's own declaration of `name`, with no impl involved. A missing
	/// member is a written-site error reported here.
	fn resolve_trait_member_declaration(
		&mut self,
		strings: &StringInterner,
		required_trait: TraitIdx,
		name: Spanned<SymbolU32>,
		file_id: FileId,
	) -> Result<MemberKind, ()> {
		let trait_decl = &self.decls.traits[usize::from(required_trait)];
		let Some(&member_index) = trait_decl.bindings.get(&name.inner) else {
			// No name is written (`<T as Tr>::` unfinished): the parser
			// reported it.
			if name.inner == Keyword::Error.symbol() {
				return Err(());
			}
			self.diagnostics.push(report_missing_trait_member(
				file_id,
				strings,
				name,
				self.decls.item(trait_decl.loc).name.inner,
			));
			return Err(());
		};
		Ok(trait_decl.members[usize::from(member_index)].kind)
	}

	/// Finds how `required_trait` applies to `receiver`, if at all — a
	/// concrete registered impl, or (for an abstract receiver) membership
	/// in its own implied bounds. Decoupled from looking up any particular
	/// member, so it's exactly as usable wherever else "does `receiver`
	/// have an impl/bound for `required_trait`" needs answering, not only
	/// for qualified member resolution. Not a conformance
	/// check: it doesn't care whether that impl/bound actually provides
	/// everything the trait requires, only whether one exists at all —
	/// completeness is `check_trait_conformance`'s own, separate job.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn find_applied_trait_impl(
		&mut self,
		strings: &StringInterner,
		obligations: &mut Vec<TypeObligation>,
		frame: GenericFrameIdx,
		receiver: TypeIndex,
		required_trait: TraitIdx,
		trait_args: TypeList,
		file_id: FileId,
		span: TextSpan,
	) -> Result<TraitImplLookup, ()> {
		let reference = SourceSpan::new(file_id, span);
		let normalized_env = self.normalize_env(strings, frame);
		match self.find_applied_trait_impl_query(
			strings,
			normalized_env,
			receiver,
			required_trait,
			trait_args,
		) {
			Ok(Some(found)) => Ok(found),
			Ok(None) => {
				let diagnostic = report_type_does_not_implement_trait(
					&self.type_formatter_in(strings, normalized_env),
					file_id,
					span,
					receiver,
					required_trait,
				);
				self.diagnostics.push(diagnostic);
				Err(())
			}
			Err(SolverError::Poisoned) => Err(()),
			Err(SolverError::Overflow) => {
				self.diagnostics.push(self.overflow_diagnostic(reference));
				Err(())
			}
			Err(SolverError::Cycle(cycle)) => {
				self.diagnostics.push(self.cycle_diagnostic(
					strings,
					normalized_env,
					&cycle,
					reference,
				));
				Err(())
			}
			Err(SolverError::Pending) => {
				// A qualified member already has a declaration identity.
				// Membership is checked before the owning query completes.
				obligations.push(TypeObligation::TraitMembership {
					frame,
					subject: receiver,
					required: required_trait,
					reference,
				});
				Ok(TraitImplLookup::Abstract)
			}
		}
	}

	/// An inherent member is selected by its impl's target alone and takes
	/// precedence by name: its impl's bounds are proved where it is used,
	/// never consulted to fall through to a trait's member.
	fn resolve_concrete_member(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		namespace: Scope,
		receiver: TypeIndex,
		target: ImplTarget,
		name: SymbolU32,
	) -> MemberLookup {
		// Only a candidate that declares this name can affect precedence. The
		// dispatch is fixed before bodies, so each is read in place. The
		// receiver is normalized deeply once, for the first such candidate.
		let mut deep_receiver = None;
		for at in 0..self.impl_dispatch.inherent_candidates(target).len() {
			let index = self.impl_dispatch.inherent_candidates(target)[at];
			let impl_decl = &self.decls.inherent_impls[usize::from(index)];
			let Some(&member_index) = impl_decl.bindings.get(&name) else {
				continue;
			};
			let kind = impl_decl.members[usize::from(member_index)].kind;
			let deep = match deep_receiver {
				Some(deep) => deep,
				None => match self.normalize(
					strings,
					assumption_context,
					receiver,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				) {
					Ok(deep) => *deep_receiver.insert(deep),
					Err(error) => return error.into(),
				},
			};
			match self.match_inherent_impl_target(index, deep) {
				Ok(Some(args)) => {
					return MemberLookup::Found(ApplicableMember::Inherent {
						impl_index: index,
						kind,
						args,
					});
				}
				Ok(None) => {}
				Err(error) => return error.into(),
			}
		}
		// Only impls and the compiler's rules give a concrete receiver a
		// trait, so no assumption in scope can add a candidate
		// (`Solver::find_trait_impl_query`).
		let lexical_traits = self.trait_scopes.get(namespace);
		// A trait in scope is its own package's: instances of one package
		// share one namespace (`notes/package-instantiation.md`).
		let traits: SmallVec<[TraitRef; 1]> = self
			.trait_candidates(target)
			.filter(|&trait_index| {
				lexical_traits.contains(&trait_index)
					&& self
						.decls
						.declared_trait_member(trait_index, name)
						.is_some()
			})
			.map(|trait_index| self.own_trait_ref(trait_index))
			.collect();
		self.resolve_trait_member_candidates(
			strings,
			assumption_context,
			receiver,
			name,
			traits,
			Readiness::Ready,
		)
	}

	/// Discover trait declarations from finite scoped evidence, rather than
	/// scanning every trait in the program. Applicability uses the shared proof.
	fn assumed_member_traits(
		&mut self,
		assumption_context: AssumptionEnvIdx,
		name: SymbolU32,
	) -> Result<(Vec<TraitRef>, Readiness), MemberLookup> {
		let tables = self.clause_tables();
		let readiness = tables.assumptions_readiness(assumption_context);
		let mut traits = Vec::new();
		for (_, trait_ref) in tables.assumed_traits(assumption_context) {
			if self.decls.traits[usize::from(trait_ref.trait_index)]
				.bindings
				.contains_key(&name)
				&& !traits.contains(&trait_ref)
			{
				traits.push(trait_ref);
			}
		}
		if readiness == Readiness::Overflowed {
			return Err(MemberLookup::Stuck(SolverError::Overflow));
		}
		Ok((traits, readiness))
	}

	fn resolve_trait_member_candidates(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		name: SymbolU32,
		traits: impl IntoIterator<Item = TraitRef>,
		mut readiness: Readiness,
	) -> MemberLookup {
		let mut candidates = Candidates::new();
		for trait_ref in traits {
			let trait_index = trait_ref.trait_index;
			let Some(declaration) =
				self.decls.declared_trait_member(trait_index, name)
			else {
				continue;
			};
			match self.find_trait_impl_query(
				strings,
				assumption_context,
				receiver,
				trait_index,
			) {
				Ok(Some(TraitImplLookup::Concrete { impl_index, args })) => {
					candidates.push(ApplicableMember::TraitImplMember {
						trait_index,
						impl_index,
						args,
						declaration,
					});
				}
				Ok(Some(
					TraitImplLookup::Abstract | TraitImplLookup::Builtin,
				)) => {
					candidates.push(ApplicableMember::AbstractTraitMember {
						trait_ref,
						declaration,
					});
				}
				Ok(None) => {}
				Err(SolverError::Pending) => {
					readiness = readiness.and(Readiness::Pending)
				}
				Err(error) => return error.into(),
			}
		}
		// Two known declarations already establish ambiguity. Otherwise pending
		// discovery or applicability could change a unique or absent answer.
		if candidates.len() < 2 && readiness == Readiness::Pending {
			MemberLookup::Pending
		} else {
			Self::classify(candidates)
		}
	}

	/// The members named `name` among the traits `bounds` supply.
	pub(super) fn select_declared_member(
		decls: &Declarations,
		traits: impl IntoIterator<Item = TraitRef>,
		name: SymbolU32,
	) -> MemberLookup {
		let mut candidates = Candidates::new();
		for trait_ref in traits {
			// The same trait can be supplied by a declaration and a nested
			// receiver constraint; that does not make its member ambiguous.
			// Two instances of one trait are two traits.
			if candidates.iter().any(|candidate| {
				matches!(candidate, ApplicableMember::AbstractTraitMember { trait_ref: known, .. } if *known == trait_ref)
			}) {
				continue;
			}
			if let Some(declaration) =
				decls.declared_trait_member(trait_ref.trait_index, name)
			{
				candidates.push(ApplicableMember::AbstractTraitMember {
					trait_ref,
					declaration,
				});
			}
		}
		Self::classify(candidates)
	}

	fn classify(mut candidates: Candidates) -> MemberLookup {
		match candidates.len() {
			0 => MemberLookup::NotFound,
			1 => MemberLookup::Found(candidates.remove(0)),
			_ => MemberLookup::Ambiguous(
				candidates.into_vec().into_boxed_slice(),
			),
		}
	}
}

fn report_missing_trait_member(
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
	trait_name: SymbolU32,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	let trait_str = strings.resolve(trait_name).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::NotATraitMember.code())
		.with_message(format!(
			"`{name_str}` is not a member of trait `{trait_str}`"
		))
		.with_label(SourceSpan::new(file_id, name.span).primary_label())
}

pub(super) fn report_member_not_a_type(
	decls: &Declarations,
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
	kind: MemberKind,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	let noun = match kind {
		MemberKind::Constant(_) => "associated constant",
		MemberKind::Function(_) => "associated function",
		MemberKind::Method(_) => "method",
		MemberKind::AssociatedType(_) => "associated type",
	};
	Diagnostic::error()
		.with_code(DiagnosticCode::NotAType.code())
		.with_message(format!("expected type, found {noun} `{name_str}`"))
		.with_label(
			SourceSpan::new(file_id, name.span)
				.primary_label()
				.with_message("not a type"),
		)
		.with_label(
			kind.loc(decls)
				.source_span(&decls.namespaces)
				.secondary_label()
				.with_message(format!(
					"`{name_str}` is the {noun} declared here"
				)),
		)
}

pub(super) fn report_no_such_type_member(
	file_id: FileId,
	strings: &StringInterner,
	name: Spanned<SymbolU32>,
	noun: &str,
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::NotATraitMember.code())
		.with_message(format!(
			"no {noun} named `{name_str}` found for this type"
		))
		.with_label(SourceSpan::new(file_id, name.span).primary_label())
}

/// Inherent members win before trait candidates are gathered, so ambiguous
/// associated-type candidates always have trait declaration identities.
pub(super) fn report_ambiguous_type_member(
	file_id: FileId,
	strings: &StringInterner,
	decls: &Declarations,
	name: Spanned<SymbolU32>,
	candidates: &[ApplicableMember],
) -> Diagnostic<FileId> {
	let name_str = strings.resolve(name.inner).unwrap();
	let mut diagnostic = Diagnostic::error()
		.with_code(DiagnosticCode::AmbiguousTraitMember.code())
		.with_message(format!(
			"`{name_str}` is ambiguous between multiple traits"
		))
		.with_label(SourceSpan::new(file_id, name.span).primary_label());
	for candidate in candidates {
		let trait_index = match candidate {
			ApplicableMember::AbstractTraitMember { trait_ref, .. } => {
				&trait_ref.trait_index
			}
			ApplicableMember::TraitImplMember { trait_index, .. } => {
				trait_index
			}
			ApplicableMember::Inherent { .. } => {
				unreachable!("inherent members cannot be ambiguous")
			}
		};
		let trait_name =
			strings.resolve(decls.name(*trait_index).inner).unwrap();
		diagnostic =
			diagnostic.with_note(format!("provided by trait `{trait_name}`"));
	}
	diagnostic
}

/// Same code and wording as `report_trait_bound_violation`,
/// reported for a recorded bounds check (mirroring rustc's `E0277` for this
/// same case: `the trait bound `Foo: Bar` is not satisfied`) — this is
/// that same condition, just reached with no declared bound clause to
/// point a "required by a bound in `X`" secondary label at, since a
/// qualified path's `as Trait` isn't one.
pub(super) fn report_type_does_not_implement_trait(
	formatter: &TypeFormatter<'_>,
	file_id: FileId,
	span: TextSpan,
	receiver: TypeIndex,
	required_trait: TraitIdx,
) -> Diagnostic<FileId> {
	let receiver_name = formatter.display_type(receiver);
	let trait_name = formatter
		.strings
		.resolve(formatter.sema.decls.name(required_trait).inner)
		.unwrap();
	Diagnostic::error()
		.with_code(DiagnosticCode::TraitBoundViolation.code())
		.with_message(format!(
			"the trait bound `{receiver_name}: {trait_name}` is not satisfied"
		))
		.with_label(
			SourceSpan::new(file_id, span).primary_label().with_message(
				format!(
					"the trait `{trait_name}` is not implemented for `{receiver_name}`"
				),
			),
		)
}

/// How a method call's receiver gives the method its `self`. There is no
/// auto-deref: a method of a pointer's pointee is called on the pointer only
/// when it takes `self` by pointer, and the pointer itself is then `self`.
#[derive(Clone, Copy)]
pub(super) enum ReceiverFit {
	/// As written: a value for a method taking `self` by value, a pointer
	/// for one taking it by a pointer of the same ownership.
	Direct,
	/// An exclusive pointer for a `self: M::&Self` method, given as
	/// `receiver.*.&`: the one conversion. `to` and `memory` are the
	/// pointer's.
	Shared { to: TypeIndex, memory: TypeIndex },
	/// A pointer for a method taking `self` by value.
	ByValueThroughPointer,
	/// A shared pointer for a `self: M::*Self` method.
	SharedForExclusive,
	/// A value for a method taking `self` by pointer. The call's argument
	/// check reports it, as it would any argument of the wrong type.
	ValueForPointer,
}

impl Semantics {
	/// Explain an unsuccessful implicit lookup without making out-of-scope
	/// traits candidates. Keep private traits out of suggestions.
	pub(super) fn trait_scope_help(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		namespace: Scope,
		receiver: TypeIndex,
		name: SymbolU32,
		mut diagnostic: Diagnostic<FileId>,
	) -> Diagnostic<FileId> {
		let resolved = self.types.resolve(receiver);
		if let Some(target) = ImplTarget::from_type(resolved) {
			let lexical_traits = self.trait_scopes.get(namespace);
			for index in self.trait_candidates(target) {
				let loc = self.decls.traits[usize::from(index)].loc;
				if !lexical_traits.contains(&index)
					&& self.decls.declared_trait_member(index, name).is_some()
					&& self.decls.namespaces.is_accessible_from(
						namespace,
						self.decls.scope(loc).into(),
						self.decls.item(loc).visibility,
					) {
					let trait_name =
						strings.resolve(self.decls.name(index).inner).unwrap();
					diagnostic = diagnostic
						.with_label(
							self.decls.declaration_span(loc)
								.secondary_label()
								.with_message(format!("trait `{trait_name}` defines this member")),
						)
						.with_note(format!(
							"trait `{trait_name}` is not in scope; import it or use an explicitly trait-qualified member path",
						));
				}
			}
		}
		// Compiler-answered structural traits (`Sized`, `StackValue`,
		// `Pointer`) are not in `trait_candidates` for concrete receivers;
		// suggest explicit qualification when the requested member matches.
		let intrinsics = &self.decls.intrinsics;
		let structural = [
			(
				intrinsics.sized,
				!matches!(
					resolved,
					Type::Slice { .. }
						| Type::Funcref
						| Type::TypedFuncref { .. }
				),
			),
			(
				intrinsics.stack_value,
				!matches!(resolved, Type::Slice { .. } | Type::Array { .. }),
			),
			(intrinsics.pointer, matches!(resolved, Type::Pointer { .. })),
		];
		for (trait_index, plausible) in structural {
			let Some(trait_index) = trait_index else {
				continue;
			};
			if plausible
				&& self
					.decls
					.declared_trait_member(trait_index, name)
					.is_some()
			{
				let trait_name = strings
					.resolve(self.decls.name(trait_index).inner)
					.unwrap();
				let member_name = strings.resolve(name).unwrap();
				let ty =
					self.type_formatter_in(strings, env).display_type(receiver);
				diagnostic = diagnostic.with_note(format!(
					"`{trait_name}` is a compiler-provided trait; qualify it as `<{ty} as {trait_name}>::{member_name}`",
				));
			}
		}
		diagnostic
	}

	/// The member `name` of `receiver`: `assumption_context` supplies proofs,
	/// while `namespace` restricts implicit concrete trait discovery. Lexical
	/// imports never change impl selection or its solver caches.
	/// This is the shared applicability and ambiguity search. Declaration identity
	/// and implementation selection happen after it completes. It reads
	/// finished signatures only, so it runs once every signature exists: in
	/// bodies, and after the sweep.
	pub(super) fn resolve_applicable_member(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		namespace: Scope,
		receiver: TypeIndex,
		name: SymbolU32,
	) -> MemberLookup {
		if matches!(
			self.types.resolve(receiver),
			Type::GenericParam { .. } | Type::Alias { .. }
		) {
			match self.resolve_bound_member(
				strings,
				assumption_context,
				receiver,
				name,
			) {
				MemberLookup::NotFound => {}
				found => return found,
			}
		}
		let receiver = match self.normalize(
			strings,
			assumption_context,
			receiver,
			NormalizationDepth::Shallow,
			RewriteMode::TypesAndValues,
		) {
			Ok(receiver) => receiver,
			Err(error) => return error.into(),
		};
		if receiver == TypeIndex::ERROR {
			return MemberLookup::Error;
		}
		match ImplTarget::from_type(self.types.resolve(receiver)) {
			Some(target) => self.resolve_concrete_member(
				strings,
				assumption_context,
				namespace,
				receiver,
				target,
				name,
			),
			None => self.resolve_bound_member(
				strings,
				assumption_context,
				receiver,
				name,
			),
		}
	}

	/// The member `name` of `receiver` that a use accepts: the one
	/// `resolve_applicable_member` selects, when the bounds of an inherent
	/// member's impl also hold, which its use would otherwise report.
	fn usable_member(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		namespace: Scope,
		receiver: TypeIndex,
		name: SymbolU32,
	) -> Option<ApplicableMember> {
		let MemberLookup::Found(member) = self.resolve_applicable_member(
			strings,
			assumption_context,
			namespace,
			receiver,
			name,
		) else {
			return None;
		};
		if let ApplicableMember::Inherent {
			impl_index,
			ref args,
			..
		} = member
			&& !matches!(
				self.impl_requirements_hold(
					strings,
					assumption_context,
					ImplKind::Inherent(impl_index),
					args,
				),
				Ok(true)
			) {
			return None;
		}
		Some(member)
	}

	/// The fields and methods a name after `.` can select on a value of
	/// type `receiver` (`Body::operand_ty`) in `owner`'s body, each with
	/// what it would refer to, as the checker would: a struct's fields
	/// accessible here, through one pointer at most (`build_field`), then
	/// the methods the member lookup selects uniquely by that name, that
	/// are accessible here, and that the receiver can give `self`
	/// (`build_method_call`). Fields in declaration order, then methods in
	/// the order their impls and traits declare them.
	///
	/// The names are listed from every impl and trait that could supply
	/// one, and each is kept only when the lookup itself finds it, so
	/// nothing is offered that the checker would reject written there. A
	/// receiver whose type still needs its context (`(5).`) has no members,
	/// and one with parts not inferred (`Layout<_>`) offers only fields:
	/// `select_inherent_with_holes` is the checker's alone so far.
	pub fn member_names(
		&mut self,
		strings: &StringInterner,
		owner: BodyOwner,
		receiver: TypeIndex,
	) -> Vec<(SymbolU32, Definition)> {
		let scope = self.owner_scope(owner);
		let env = self.assumption_envs.normalized(scope.generic_frame);
		let mut found = Vec::new();
		if receiver == TypeIndex::ERROR || self.types.needs_context(receiver) {
			return found;
		}
		// A field is reached through one pointer at most.
		let object = match *self.types.resolve(receiver) {
			Type::Pointer { to, .. } => to,
			_ => receiver,
		};
		let owner = match *self.types.resolve(object) {
			Type::Struct { struct_index, .. } => {
				Some(FieldOwner::Struct(struct_index))
			}
			Type::Enum { enum_index, .. } => Some(FieldOwner::Enum(enum_index)),
			_ => None,
		};
		if let Some(owner) = owner {
			let fields = owner.fields(&self.decls);
			for (at, name) in self.decls.fields.names(fields).iter().enumerate()
			{
				let field = FieldIdx::new(at as u32);
				if let Some(name) = *name
					&& self.decls.fields.lookup(fields, name) == Some(field)
					&& self.field_accessible(owner, field, scope.namespace)
				{
					found.push((name, Definition::Field { owner, field }));
				}
			}
		}
		if self.types.has_infer_var(receiver) {
			return found;
		}
		let receiver = self
			.normalize(
				strings,
				env,
				receiver,
				NormalizationDepth::Deep,
				RewriteMode::Types,
			)
			.unwrap_or(receiver);
		// A method is looked up on a pointer's pointee.
		let path = match *self.types.resolve(receiver) {
			Type::Pointer { to, .. } => to,
			_ => receiver,
		};
		for name in self.member_candidates(strings, env, path) {
			let Some(member) =
				self.usable_member(strings, env, scope.namespace, path, name)
			else {
				continue;
			};
			let MemberKind::Method(method) = member.selected_kind(&self.decls)
			else {
				continue;
			};
			if self.member_accessible(member.provider(), scope.namespace)
				&& matches!(
					self.receiver_fit(receiver, method),
					ReceiverFit::Direct | ReceiverFit::Shared { .. }
				) {
				found.push((
					name,
					Definition::Member(MemberKind::Method(method)),
				));
			}
		}
		found
	}

	/// The inherent impls of `target` that declare `name` and whose target,
	/// with what `receiver` (partly unknown) teaches all their parameters, is
	/// `receiver`: each with the member and the impl's arguments learned.
	/// Reports nothing.
	pub(super) fn inherent_candidates_with_holes(
		&mut self,
		target: ImplTarget,
		receiver: TypeIndex,
		name: SymbolU32,
	) -> Vec<ApplicableMember> {
		let impl_dispatch = &self.impl_dispatch;
		let mut candidates = Vec::new();
		for &impl_index in impl_dispatch.inherent_candidates(target) {
			let impl_decl = &self.decls.inherent_impls[usize::from(impl_index)];
			let Some(&member_index) = impl_decl.bindings.get(&name) else {
				continue;
			};
			let kind = impl_decl.members[usize::from(member_index)].kind;
			let Some(header) = &self.inherent_impls[usize::from(impl_index)]
			else {
				continue;
			};
			let pattern = header.target();
			let count = self.generic_frames.generic_count(pattern.frame());
			let mut slots =
				SmallVec::<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>::from_elem(
					None, count,
				);
			self.types.learn(
				&self.generic_frames,
				&mut slots,
				pattern,
				receiver,
			);
			let Some(args) = slots.into_iter().collect::<Option<ImplArgs>>()
			else {
				continue;
			};
			let instantiated =
				self.types.instantiate(pattern, &self.generic_frames, &args);
			if instantiated == receiver {
				candidates.push(ApplicableMember::Inherent {
					impl_index,
					kind,
					args,
				});
			}
		}
		candidates
	}

	/// The members a path can name after a prefix that names a type,
	/// `prefix` (`Point::`, `Self::`, `T::`), written in `declaration`'s
	/// signature or body, used as `used_as` says (`NameUse::takes_member`),
	/// with what each would refer to: the members the checker's member
	/// lookup selects uniquely by that name (`select_member`) and that are
	/// accessible there. A
	/// generic struct named without its arguments is the struct with them
	/// unknown, as `resolve_value_path` reads it, and offers its inherent
	/// members alone, all `select_inherent_with_holes` selects; arguments
	/// written on the prefix are not read, so `W::<u8>::` offers what
	/// some `W` has.
	pub fn type_member_names(
		&mut self,
		strings: &StringInterner,
		declaration: Definition,
		prefix: Definition,
		used_as: NameUse,
	) -> Vec<(SymbolU32, Definition)> {
		if !matches!(
			used_as,
			NameUse::Value
				| NameUse::Constant
				| NameUse::Pattern
				| NameUse::Type
				| NameUse::TypeArgument
		) {
			return Vec::new();
		}
		let (Some((namespace, env)), Some(prefix)) =
			(self.signature_scope(declaration), self.prefix_type(prefix))
		else {
			return Vec::new();
		};
		let mut found = Vec::new();
		let receiver = match prefix {
			PrefixType::Type(TypeIndex::ERROR) => return found,
			PrefixType::Type(receiver) => receiver,
			PrefixType::Unapplied(target) => {
				let impls = self.impl_dispatch.inherent_candidates(target);
				let members = impls.iter().flat_map(|&impl_index| {
					self.decls.inherent_impls[usize::from(impl_index)]
						.members
						.iter()
						.map(move |member| (impl_index, member.kind))
				});
				for (impl_index, kind) in members {
					let name = self.decls.member_name(kind);
					let declared_once = impls
						.iter()
						.filter(|&&other| {
							self.decls.inherent_impls[usize::from(other)]
								.bindings
								.contains_key(&name)
						})
						.count()
						== 1;
					if declared_once
						&& self.lists_member(namespace, used_as, kind)
						&& self.member_accessible(
							MemberProvider::Inherent { impl_index, kind },
							namespace,
						) {
						found.push((name, Definition::Member(kind)));
					}
				}
				return found;
			}
		};
		let assumption_env = self.normalize_env(strings, env);
		for name in self.member_candidates(strings, assumption_env, receiver) {
			if let Some(member) = self.usable_member(
				strings,
				assumption_env,
				namespace,
				receiver,
				name,
			) && self.member_accessible(member.provider(), namespace)
			{
				let kind = member.selected_kind(&self.decls);
				if self.lists_member(namespace, used_as, kind) {
					found.push((name, Definition::Member(kind)));
				}
			}
		}
		found
	}

	/// What a path ending at `definition` names when no type argument is
	/// written on it: a generic struct is unapplied, its arguments unknown, as
	/// `resolve_value_path` reads it. `None` for what is no type, or one whose
	/// arguments a path cannot leave out (a generic alias).
	fn prefix_type(&mut self, definition: Definition) -> Option<PrefixType> {
		Some(PrefixType::Type(match definition {
			Definition::Item(loc) => match self.declaration_kind(loc) {
				DeclKind::Struct(index) => {
					let params =
						self.structs[usize::from(index)].generic_params;
					let own = self
						.generic_frames
						.own_frame(params, GenericFrameOwner::Struct(index));
					if !self.generic_frames.params(own).is_empty() {
						return Some(PrefixType::Unapplied(
							ImplTarget::Struct(index),
						));
					}
					let pkg_frame = self.generic_frames.package_frame(params);
					let pkg_args =
						self.generic_frames.identity_args(pkg_frame).to_vec();
					self.types.intern_struct(index, &pkg_args)
				}
				DeclKind::Enum(enum_index) => {
					let pkg_frame =
						self.package_frame(self.decls.package_id(loc));
					let pkg_args =
						self.generic_frames.identity_args(pkg_frame).to_vec();
					self.types.intern_enum(enum_index, &pkg_args)
				}
				DeclKind::PackageType(param_index) => {
					let decl =
						&self.decls.package_params[usize::from(param_index)];
					let frame = self.package_frame(decl.package);
					self.generic_frames.param_types(frame)[decl.index as usize]
				}
				DeclKind::TypeAlias(index) => {
					match self.decls.intrinsics.identity_of(index) {
						Some(primitive) => primitive,
						None => {
							let alias = self
								.alias(index)
								.expect("aliases resolve before bodies");
							let own = self.generic_frames.own_frame(
								alias.generic_params,
								GenericFrameOwner::TypeAlias(index),
							);
							if !self.generic_frames.params(own).is_empty() {
								return None;
							}
							alias.value.expect("a free alias has a value")
						}
					}
				}
				_ => return None,
			},
			Definition::GenericParam { frame, index } => {
				self.generic_frames.param_types(frame)[index as usize]
			}
			Definition::InherentImplTarget(index) => self.inherent_impls
				[usize::from(index)]
			.as_ref()?
			.target()
			.in_own_frame(),
			Definition::TraitImplTarget(index) => self.trait_impls
				[usize::from(index)]
			.as_ref()?
			.target()
			.in_own_frame(),
			Definition::Member(MemberKind::AssociatedType(index)) => {
				if !matches!(
					self.decls.aliases[usize::from(index)].owner,
					MemberOwner::InherentImpl(_)
				) {
					return None;
				}
				let alias = self.alias(index)?;
				if self.generic_frames.generic_count(alias.generic_params) != 0
				{
					return None;
				}
				alias.value?
			}
			_ => return None,
		}))
	}

	/// The names of members some impl or trait could supply to
	/// `receiver`, each once, in declaration order: a superset of
	/// what the member lookup finds. For a concrete head, the inherent impls and
	/// the traits with an impl for it (`trait_candidates`); for an
	/// abstract type, the traits its bounds and the scope's assumptions
	/// name. Both, for a projection a shallow normalization makes concrete.
	fn member_candidates(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
	) -> Vec<SymbolU32> {
		let mut traits: Vec<TraitIdx> = Vec::new();
		let mut members: Vec<MemberKind> = Vec::new();
		let normalized = self
			.normalize(
				strings,
				assumption_context,
				receiver,
				NormalizationDepth::Shallow,
				RewriteMode::TypesAndValues,
			)
			.unwrap_or(receiver);
		for ty in [receiver, normalized] {
			if let Some(target) = ImplTarget::from_type(self.types.resolve(ty))
			{
				for &index in self.impl_dispatch.inherent_candidates(target) {
					let impl_decl =
						&self.decls.inherent_impls[usize::from(index)];
					members.extend(
						impl_decl.members.iter().map(|member| member.kind),
					);
				}
				traits.extend(self.trait_candidates(target));
			} else {
				let tables = self.clause_tables();
				traits.extend(
					tables
						.declared_traits(
							&self.types,
							assumption_context,
							ty,
							self.solver.state.recursion_budget,
						)
						.map(|trait_ref| trait_ref.trait_index),
				);
				traits.extend(
					tables
						.assumed_traits(assumption_context)
						.map(|(_, trait_ref)| trait_ref.trait_index),
				);
			}
		}
		let mut seen_traits = Vec::new();
		for trait_index in traits {
			if !seen_traits.contains(&trait_index) {
				seen_traits.push(trait_index);
				members.extend(
					self.decls.traits[usize::from(trait_index)]
						.members
						.iter()
						.map(|member| member.kind),
				);
			}
		}
		let mut names = Vec::new();
		for member in members {
			let name = self.decls.member_name(member);
			if !names.contains(&name) {
				names.push(name);
			}
		}
		names
	}

	/// How `receiver`, normalized, gives `method` its `self`
	/// (`ReceiverFit`). `method` takes `self` first.
	pub(super) fn receiver_fit(
		&self,
		receiver: TypeIndex,
		method: FunctionIdx,
	) -> ReceiverFit {
		let first = self.functions[usize::from(method)]
			.param_types()
			.get(&self.types, 0)
			.as_written();
		let declared = match *self.types.resolve(first) {
			Type::Pointer { ownership, .. } => Some(ownership),
			_ => None,
		};
		let Type::Pointer {
			to,
			memory,
			ownership,
		} = *self.types.resolve(receiver)
		else {
			return match declared {
				Some(_) => ReceiverFit::ValueForPointer,
				None => ReceiverFit::Direct,
			};
		};
		match (ownership, declared) {
			(_, None) => ReceiverFit::ByValueThroughPointer,
			(Ownership::Exclusive, Some(Ownership::Shared)) => {
				ReceiverFit::Shared { to, memory }
			}
			(Ownership::Shared, Some(Ownership::Exclusive)) => {
				ReceiverFit::SharedForExclusive
			}
			_ => ReceiverFit::Direct,
		}
	}

	/// Reports member `name`, `selected` from `provider`, when it is not
	/// visible from `accessor`.
	pub(super) fn check_member_access(
		&mut self,
		strings: &StringInterner,
		provider: MemberProvider,
		selected: MemberKind,
		name: SymbolU32,
		accessor: Scope,
		reference: SourceSpan,
	) {
		if self.member_accessible(provider, accessor) {
			return;
		}
		let noun = match selected {
			MemberKind::Function(_) => "associated function",
			MemberKind::Method(_) => "method",
			MemberKind::Constant(_) => "associated constant",
			MemberKind::AssociatedType(_) => "associated type",
		};
		let name = strings.resolve(name).expect("names are interned");
		self.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::PrivateItem.code())
				.with_message(format!("{noun} `{name}` is private"))
				.with_label(
					reference
						.primary_label()
						.with_message(format!("private {noun}")),
				),
		);
	}

	/// Whether a member from `provider` is visible from `accessor`: an
	/// inherent member by its own visibility, a trait's by the trait's.
	pub(super) fn member_accessible(
		&self,
		provider: MemberProvider,
		accessor: Scope,
	) -> bool {
		let decls = &self.decls;
		let (namespace, visibility) = match provider {
			MemberProvider::Inherent { impl_index, kind } => (
				decls.inherent_impls[usize::from(impl_index)].namespace,
				decls.item(kind.loc(decls)).visibility,
			),
			MemberProvider::Trait(trait_index) => {
				let trait_decl = &decls.traits[usize::from(trait_index)];
				(
					decls.scope(trait_decl.loc),
					decls.item(trait_decl.loc).visibility,
				)
			}
		};
		decls.namespaces.is_accessible_from(
			accessor,
			namespace.into(),
			visibility,
		)
	}

	/// The type of `field` on a value of type `receiver`: a struct or an
	/// enum, or a pointer to one, as a field is reached through one pointer
	/// at most. The field's declared type, with the struct's type arguments
	/// in place of its parameters. `None` for a receiver with no fields.
	pub fn field_type(
		&mut self,
		receiver: TypeIndex,
		field: FieldIdx,
	) -> Option<TypeIndex> {
		let object = match *self.types.resolve(receiver) {
			Type::Pointer { to, .. } => to,
			_ => receiver,
		};
		match *self.types.resolve(object) {
			Type::Struct {
				struct_index,
				type_args,
			} => {
				let declared = self.structs[usize::from(struct_index)]
					.field_types()
					.get(&self.types, usize::from(field));
				let args = self.types.list(type_args).to_vec();
				Some(self.instantiate(declared, &args))
			}
			Type::Enum { enum_index, .. } => Some(
				self.types
					.list(self.enums[usize::from(enum_index)].field_types)
					[usize::from(field)],
			),
			_ => None,
		}
	}

	/// Whether `field` of `owner`, a struct or an enum, is visible from
	/// `accessor`, by its own `pub`.
	pub fn field_accessible(
		&self,
		owner: FieldOwner,
		field: FieldIdx,
		accessor: Scope,
	) -> bool {
		let fields = owner.fields(&self.decls);
		self.decls.namespaces.is_accessible_from(
			accessor,
			self.decls.scope(owner.loc(&self.decls)).into(),
			self.decls.fields.visibility(fields)[usize::from(field)],
		)
	}

	/// Traits supplied by the receiver's own declared bounds, by name only.
	/// `Pending` while an associated declaration along its projection path
	/// has no signature yet (`SemanticsBuilder::declared_bound_member`
	/// forces them first).
	pub(super) fn declared_bound_member(
		&self,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		name: SymbolU32,
	) -> MemberLookup {
		if !matches!(
			self.types.resolve(receiver),
			Type::GenericParam { .. } | Type::Alias { .. }
		) {
			return MemberLookup::NotFound;
		}
		let mut path = receiver;
		while let Some(Projection {
			declaration: assoc_type_index,
			base,
		}) = self.types.projection(path)
		{
			if self.aliases[usize::from(assoc_type_index)].is_none() {
				return MemberLookup::Pending;
			}
			path = base;
		}
		Semantics::select_declared_member(
			&self.decls,
			self.clause_tables().declared_traits(
				&self.types,
				assumption_context,
				receiver,
				self.solver.state.recursion_budget,
			),
			name,
		)
	}

	fn resolve_bound_member(
		&mut self,
		strings: &StringInterner,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		name: SymbolU32,
	) -> MemberLookup {
		// Preserve direct declaration lookup, including known provisional
		// memberships. Equality-based discovery is a fallback when these bounds
		// do not identify the requested name.
		match self.declared_bound_member(assumption_context, receiver, name) {
			MemberLookup::NotFound => {}
			found => return found,
		}
		let (traits, readiness) =
			match self.assumed_member_traits(assumption_context, name) {
				Ok(traits) => traits,
				Err(lookup) => return lookup,
			};
		self.resolve_trait_member_candidates(
			strings,
			assumption_context,
			receiver,
			name,
			traits,
			readiness,
		)
	}
}

impl<'ast> SemanticsBuilder<'ast> {
	/// Selects the trait that supplies a member named by `name` off
	/// `receiver`, for a written type path. Selection reads declarations only:
	/// a parameter's bounds, the assumptions in scope, and the traits that have
	/// an impl for the receiver's type constructor (`ImplDispatch`) and are
	/// lexically in scope. With one
	/// impl per trait per constructor that index names the provider exactly, so
	/// no impl header is read and nothing is matched. Whether the receiver
	/// really implements the selected trait is recorded as a membership check.
	pub(super) fn select_associated_type(
		&mut self,
		sema: &mut Semantics,
		assumption_context: AssumptionEnvIdx,
		namespace: Scope,
		receiver: TypeIndex,
		name: SymbolU32,
		reference: SourceSpan,
	) -> MemberLookup {
		match self.declared_bound_member(
			sema,
			assumption_context,
			receiver,
			name,
			reference,
		) {
			MemberLookup::NotFound => {}
			found => return found,
		}
		// The receiver as written: what it is equal to never selects a member
		// (`notes/member-selection-and-equalities.md`).
		let mut traits = Vec::new();
		let mut readiness = Readiness::Ready;
		if !sema.types.is_abstract(receiver) {
			// A concrete type takes its traits from impls and the compiler's
			// rules, never from assumptions (`Solver::find_trait_impl_query`);
			// one no impl can target has none.
			if let Some(target) =
				ImplTarget::from_type(sema.types.resolve(receiver))
			{
				let lexical_traits = sema.trait_scopes.get(namespace);
				for trait_index in sema.trait_candidates(target) {
					if lexical_traits.contains(&trait_index)
						&& sema
							.decls
							.declared_trait_member(trait_index, name)
							.is_some()
					{
						// A trait in scope is its own package's: instances
						// of one package share one namespace
						// (`notes/package-instantiation.md`).
						traits.push(sema.own_trait_ref(trait_index));
					}
				}
			}
		} else {
			// Evidence in scope names traits regardless of receiver, so each
			// must be shown to apply by assumptions alone. No impl is consulted.
			let scoped;
			(scoped, readiness) =
				match sema.assumed_member_traits(assumption_context, name) {
					Ok(traits) => traits,
					Err(lookup) => return lookup,
				};
			for trait_ref in scoped {
				match sema.states_trait(
					assumption_context,
					receiver,
					trait_ref.trait_index,
				) {
					Ok(Assumption::Holds) => traits.push(trait_ref),
					Ok(Assumption::Unproven) => {}
					Ok(Assumption::Pending) => {
						readiness = readiness.and(Readiness::Pending)
					}
					Err(error) => return error.into(),
				}
			}
		}
		let mut candidates = Candidates::new();
		for trait_ref in traits {
			let declaration = sema
				.decls
				.declared_trait_member(trait_ref.trait_index, name)
				.expect("candidate traits declare the member");
			candidates.push(ApplicableMember::AbstractTraitMember {
				trait_ref,
				declaration,
			});
		}
		// Two known declarations already establish ambiguity. Otherwise unfinished
		// discovery could still change a unique or absent answer.
		if candidates.len() < 2 && readiness == Readiness::Pending {
			MemberLookup::Pending
		} else {
			Semantics::classify(candidates)
		}
	}

	/// Walks `segments` as member lookups off of `current` — a struct
	/// field, associated type, or method, resolved by name rather than
	/// through the namespace graph. Intermediate projections retain their
	/// nested facts. The caller decides whether to normalize the completed type.
	/// Shared by `resolve_type`'s own `Path`
	/// arm (for whatever's left once its namespace prefix is
	/// consumed), its `Grouped` arm (`<T>::Item`, which has no namespace
	/// prefix at all — `current` starts as `T` itself), and its
	/// `QualifiedPath` arm (for whatever's left after the first, trait-
	/// qualified segment).
	pub(super) fn resolve_type_member_path(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		current: TypeIndex,
		segments: &[ast::PathSegment],
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		self.resolve_type_member_path_in(
			sema,
			obligations,
			scope,
			current,
			segments,
			infer_policy,
			MemberMode::TypeOnly,
		)
	}

	/// [`Self::resolve_type_member_path`], with `mode` governing what the last
	/// segment may resolve to (a type, a type or constant, or a constant only).
	#[allow(clippy::too_many_arguments)]
	pub(super) fn resolve_type_member_path_in(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		mut current: TypeIndex,
		segments: &[ast::PathSegment],
		infer_policy: &mut InferPolicy<'_>,
		mode: MemberMode,
	) -> TypeIndex {
		if current == TypeIndex::ERROR {
			return current;
		}
		for (index, segment) in segments.iter().enumerate() {
			let segment_mode = if index + 1 == segments.len() {
				mode
			} else {
				MemberMode::TypeOnly
			};
			// An enum variant reached through an alias or `Self` (`Alias::A`,
			// `Self::A`).
			if let Some((variant, type_args)) =
				sema.select_enum_variant(scope.file_id, current, segment)
			{
				if !segment_mode.allows_const() {
					let loc = sema.decls.constants[usize::from(variant)].loc;
					sema.diagnostics.push(
						super::signatures::report_not_a_type(
							&sema.decls.namespaces,
							scope.file_id,
							self.strings,
							segment.ident,
							loc,
							DeclKind::EnumVariant(variant),
						),
					);
					return TypeIndex::ERROR;
				}
				if segment.type_args.is_some() {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						segment,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						segment,
						TypeArgsNotAllowedOn::Declaration(
							DeclKind::EnumVariant(variant),
						),
					));
					return TypeIndex::ERROR;
				}
				let pkg_args = sema.types.list(type_args).to_vec();
				current = sema.types.intern_const_ref(variant, &pkg_args);
				continue;
			}
			// An inherent member comes first, as in value lookup.
			if let Some(member) = self.select_inherent_type_member(
				sema,
				obligations,
				scope,
				current,
				segment,
				infer_policy,
				segment_mode,
			) {
				if member == TypeIndex::ERROR {
					if let InferPolicy::Infer(infer) = infer_policy {
						infer.bind_to_error(&sema.types, current);
					}
					return member;
				}
				current = member;
				continue;
			}
			let name = segment.ident.inner;
			let reference = SourceSpan::new(scope.file_id, segment.ident.span);
			// Selection matches clauses as written, in a body too.
			let written = sema.assumption_envs.written(scope.generic_frame);
			let lookup = self.select_associated_type(
				sema,
				written,
				scope.namespace,
				current,
				name,
				reference,
			);
			let noun = if segment_mode.requires_const() {
				"associated constant"
			} else {
				"associated type"
			};
			let Some(member) = sema.type_member_found(
				self.strings,
				obligations,
				scope,
				current,
				segment,
				noun,
				lookup,
			) else {
				if let InferPolicy::Infer(infer) = infer_policy {
					infer.bind_to_error(&sema.types, current);
				}
				return TypeIndex::ERROR;
			};
			let ApplicableMember::AbstractTraitMember {
				trait_ref,
				declaration,
			} = member
			else {
				unreachable!(
					"type-position selection reads trait declarations only"
				)
			};
			sema.resolutions
				.record(Site::Name(reference), Reference::Member(declaration));
			let resolved = self.lower_trait_type_member(
				sema,
				obligations,
				scope,
				current,
				trait_ref,
				segment,
				declaration,
				infer_policy,
				segment_mode,
			);
			if resolved == TypeIndex::ERROR {
				if let InferPolicy::Infer(infer) = infer_policy {
					infer.bind_to_error(&sema.types, current);
				}
				return TypeIndex::ERROR;
			}
			// Selection named the trait without matching an impl; that
			// the receiver implements it is the declaration check's question.
			obligations.push(TypeObligation::TraitMembership {
				frame: scope.generic_frame,
				subject: current,
				required: trait_ref.trait_index,
				reference,
			});
			current = resolved;
		}
		current
	}

	/// Lowers a selected trait member (`declaration` of `trait_ref` on
	/// `receiver`) according to `mode`, reporting kind mismatches and
	/// disallowed generic arguments.
	#[allow(clippy::too_many_arguments)]
	pub(super) fn lower_trait_type_member(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		receiver: TypeIndex,
		trait_ref: TraitRef,
		segment: &ast::PathSegment,
		declaration: MemberKind,
		infer_policy: &mut InferPolicy<'_>,
		mode: MemberMode,
	) -> TypeIndex {
		let reference = SourceSpan::new(scope.file_id, segment.ident.span);
		match (declaration, mode) {
			(
				MemberKind::Constant(constant),
				MemberMode::TypeOrConst | MemberMode::ConstOnly,
			) => {
				if segment.type_args.is_some() {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						segment,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						segment,
						TypeArgsNotAllowedOn::Declaration(DeclKind::Const(
							constant,
						)),
					));
					return TypeIndex::ERROR;
				}
				let args = trait_ref.member_args(&sema.types, receiver);
				sema.types.intern_const_ref(constant, &args)
			}
			(MemberKind::Constant(_), MemberMode::TypeOnly) => {
				sema.diagnostics.push(report_member_not_a_type(
					&sema.decls,
					scope.file_id,
					self.strings,
					segment.ident,
					declaration,
				));
				TypeIndex::ERROR
			}
			(MemberKind::AssociatedType(_), MemberMode::ConstOnly) => {
				sema.report_length_not_constant(
					self.strings,
					"associated type",
					segment.ident.inner,
					reference,
				);
				TypeIndex::ERROR
			}
			(
				MemberKind::Function(_) | MemberKind::Method(_),
				MemberMode::ConstOnly,
			) => {
				sema.report_length_not_constant(
					self.strings,
					"function",
					segment.ident.inner,
					reference,
				);
				TypeIndex::ERROR
			}
			(MemberKind::AssociatedType(assoc_type_index), _) => {
				if segment.type_args.is_some() {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						segment,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						segment,
						TypeArgsNotAllowedOn::Declaration(DeclKind::AssocType(
							assoc_type_index,
						)),
					));
					return TypeIndex::ERROR;
				}
				sema.project_assoc_type(
					receiver,
					TypeProjectionTarget {
						trait_index: trait_ref.trait_index,
						assoc_type_index,
					},
				)
			}
			// `<receiver as Trait>::f`: the declaration over `receiver`,
			// whatever impl `receiver` has.
			(
				MemberKind::Function(function) | MemberKind::Method(function),
				_,
			) => {
				let mut type_args =
					trait_ref.member_args(&sema.types, receiver);
				let own = self.member_function_type_args(
					sema,
					obligations,
					scope,
					function,
					&type_args,
					segment,
					infer_policy,
				);
				type_args.extend(own);
				sema.types.intern_function(function, &type_args)
			}
		}
	}

	/// The inherent member `segment` names off a concrete `receiver`: a
	/// function, as its type with the impl's arguments and its own, an alias,
	/// as its value with the impl's arguments substituted, or a constant,
	/// according to `mode`. `None` leaves the name to the trait members;
	/// `ERROR` once a failure is reported.
	#[allow(clippy::too_many_arguments)]
	fn select_inherent_type_member(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		receiver: TypeIndex,
		segment: &ast::PathSegment,
		infer_policy: &mut InferPolicy<'_>,
		mode: MemberMode,
	) -> Option<TypeIndex> {
		let (kind, mut type_args) = match self.select_inherent_member(
			sema,
			obligations,
			scope,
			receiver,
			segment,
		) {
			InherentMemberSelection::Found(kind, args) => (kind, args),
			InherentMemberSelection::Cycle => return Some(TypeIndex::ERROR),
			InherentMemberSelection::NotFound => return None,
		};
		let reference = SourceSpan::new(scope.file_id, segment.ident.span);
		Some(match (kind, mode) {
			(
				MemberKind::Constant(constant),
				MemberMode::TypeOrConst | MemberMode::ConstOnly,
			) => {
				if segment.type_args.is_some() {
					self.resolve_rejected_type_args(
						sema,
						obligations,
						scope,
						segment,
						infer_policy,
					);
					sema.diagnostics.push(report_type_args_not_allowed(
						self.strings,
						&sema.decls,
						self.ast(scope.file_id),
						scope.file_id,
						segment,
						TypeArgsNotAllowedOn::Declaration(DeclKind::Const(
							constant,
						)),
					));
					return Some(TypeIndex::ERROR);
				}
				sema.types.intern_const_ref(constant, &type_args)
			}
			(MemberKind::Constant(_), MemberMode::TypeOnly) => {
				sema.diagnostics.push(report_member_not_a_type(
					&sema.decls,
					scope.file_id,
					self.strings,
					segment.ident,
					kind,
				));
				TypeIndex::ERROR
			}
			(MemberKind::AssociatedType(_), MemberMode::ConstOnly) => {
				sema.report_length_not_constant(
					self.strings,
					"associated type",
					segment.ident.inner,
					reference,
				);
				TypeIndex::ERROR
			}
			(
				MemberKind::Function(_) | MemberKind::Method(_),
				MemberMode::ConstOnly,
			) => {
				sema.report_length_not_constant(
					self.strings,
					"function",
					segment.ident.inner,
					reference,
				);
				TypeIndex::ERROR
			}
			(
				MemberKind::Function(function) | MemberKind::Method(function),
				_,
			) => {
				let own_args = self.member_function_type_args(
					sema,
					obligations,
					scope,
					function,
					&type_args,
					segment,
					infer_policy,
				);
				type_args.extend_from_slice(&own_args);
				sema.types.intern_function(function, &type_args)
			}
			(MemberKind::AssociatedType(alias), _) => self
				.expand_inherent_alias(
					sema,
					obligations,
					scope,
					alias,
					&type_args,
					segment,
					infer_policy,
				),
		})
	}

	/// An inherent alias's value, `impl_args` substituted for its impl's
	/// parameters: expanded where it is named, as a free alias is.
	#[allow(clippy::too_many_arguments)]
	fn expand_inherent_alias(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		alias: AliasIdx,
		impl_args: &[TypeIndex],
		segment: &ast::PathSegment,
		infer_policy: &mut InferPolicy<'_>,
	) -> TypeIndex {
		if segment.type_args.is_some() {
			self.resolve_rejected_type_args(
				sema,
				obligations,
				scope,
				segment,
				infer_policy,
			);
			sema.diagnostics.push(report_type_args_not_allowed(
				self.strings,
				&sema.decls,
				self.ast(scope.file_id),
				scope.file_id,
				segment,
				TypeArgsNotAllowedOn::Declaration(DeclKind::AssocType(alias)),
			));
			return TypeIndex::ERROR;
		}
		let query = SignatureQuery::Alias(alias);
		let reference = SourceSpan::new(scope.file_id, segment.ident.span);
		match self.ensure_signature(
			sema,
			QueryInfo {
				query,
				requested_at: Some(reference),
			},
		) {
			SignatureStatus::Cycle => {
				let diagnostic =
					self.report_cyclic_type_alias(sema, query, reference);
				sema.diagnostics.push(diagnostic);
				TypeIndex::ERROR
			}
			SignatureStatus::CycleReported => TypeIndex::ERROR,
			SignatureStatus::Available(_) => {
				let signature = sema
					.alias(alias)
					.expect("a finished query filled its alias");
				let value =
					signature.value.expect("an inherent alias has a value");
				sema.types.substitute(
					value,
					Substitution {
						frames: &sema.generic_frames,
						frame: signature.generic_params,
						args: impl_args,
					},
				)
			}
		}
	}

	/// The inherent member `segment` names off a concrete `receiver`, with the
	/// arguments of the impl whose target matches the receiver; its bounds on
	/// them are recorded as checks. `NotFound` leaves the name to the trait
	/// members; `Cycle` reports the cycle and stops selection.
	fn select_inherent_member(
		&mut self,
		sema: &mut Semantics,
		obligations: &mut Vec<TypeObligation>,
		scope: LexicalScope,
		receiver: TypeIndex,
		segment: &ast::PathSegment,
	) -> InherentMemberSelection {
		let name = segment.ident.inner;
		let reference = SourceSpan::new(scope.file_id, segment.ident.span);
		// The receiver as written, as for an associated type.
		let Some(target) = ImplTarget::from_type(sema.types.resolve(receiver))
		else {
			return InherentMemberSelection::NotFound;
		};
		let wanted: Vec<_> = sema
			.impl_dispatch
			.inherent_candidates(target)
			.iter()
			.filter_map(|&impl_index| {
				let impl_decl =
					&sema.decls.inherent_impls[usize::from(impl_index)];
				let &member_index = impl_decl.bindings.get(&name)?;
				let kind = impl_decl.members[usize::from(member_index)].kind;
				Some((impl_index, kind))
			})
			.collect();
		for (impl_index, kind) in wanted {
			let query = SignatureQuery::InherentImpl(impl_index);
			match self.ensure_signature(
				sema,
				QueryInfo {
					query,
					requested_at: Some(reference),
				},
			) {
				SignatureStatus::Cycle => {
					let diagnostic =
						self.report_cyclic_type_alias(sema, query, reference);
					sema.diagnostics.push(diagnostic);
					return InherentMemberSelection::Cycle;
				}
				SignatureStatus::CycleReported => {
					return InherentMemberSelection::Cycle;
				}
				SignatureStatus::Available(_) => {}
			}
			let Some(header) = &sema.inherent_impls[usize::from(impl_index)]
			else {
				continue;
			};
			let frame = header.generic_params;
			let Some(impl_args) = sema.types.match_impl_target(
				header.target(),
				receiver,
				&sema.generic_frames,
			) else {
				continue;
			};
			let args = sema
				.generic_args
				.push(impl_args.iter().map(|&ty| (ty, segment.ident.span)));
			sema.record_bounds_check(
				obligations,
				scope.generic_frame,
				BoundRequirements::Frame { frame, args },
				reference,
				GenericFrameOwner::InherentImpl(impl_index),
			);
			sema.resolutions
				.record(Site::Name(reference), Reference::Member(kind));
			sema.check_member_access(
				self.strings,
				MemberProvider::Inherent { impl_index, kind },
				kind,
				name,
				scope.namespace,
				reference,
			);
			return InherentMemberSelection::Found(kind, impl_args);
		}
		InherentMemberSelection::NotFound
	}

	/// `Semantics::declared_bound_member`, after forcing the associated
	/// declarations along `receiver`'s projection path, which a type path
	/// may name before their signatures exist.
	pub(super) fn declared_bound_member(
		&mut self,
		sema: &mut Semantics,
		assumption_context: AssumptionEnvIdx,
		receiver: TypeIndex,
		name: SymbolU32,
		reference: SourceSpan,
	) -> MemberLookup {
		if self
			.prepare_declarations_of(sema, receiver, reference)
			.is_err()
		{
			return MemberLookup::Error;
		}
		sema.declared_bound_member(assumption_context, receiver, name)
	}

	/// Forces a trait declaration's bounds, never an impl provider's value.
	/// The only failure is a cycle, diagnosed here once — `CycleReported`
	/// means another call already did.
	pub(super) fn ensure_assoc_type_bounds(
		&mut self,
		sema: &mut Semantics,
		assoc_type_index: AliasIdx,
		requested_at: SourceSpan,
	) -> Result<(), ()> {
		let query = SignatureQuery::Alias(assoc_type_index);
		assert!(
			matches!(
				self.ast_entry(query).node,
				AstNodeRef::TraitAssocType { .. }
			),
			"bound access requires a trait declaration, not a provider"
		);
		match self.ensure_signature(
			sema,
			QueryInfo {
				query,
				requested_at: Some(requested_at),
			},
		) {
			SignatureStatus::Available(SignatureLocation::Alias(..)) => Ok(()),
			SignatureStatus::Available(_) => unreachable!(
				"a trait associated-type declaration has its own signature query"
			),
			SignatureStatus::Cycle => {
				let diagnostic = self.report_cyclic_assoc_type_bound(
					sema,
					query,
					requested_at,
				);
				sema.diagnostics.push(diagnostic);
				Err(())
			}
			SignatureStatus::CycleReported => Err(()),
		}
	}
}

#[cfg(test)]
mod tests {
	use codespan_reporting::diagnostic::Severity;
	use indoc::indoc;

	use super::*;
	use crate::ast::{ExprId, Expression};
	use crate::diagnostics::TextOffset;
	use crate::tir::body::ScopeIdx;
	use crate::tir::resolutions::Definition;
	use crate::tir::signatures::tests::source_graph;
	use crate::vfs;

	/// A checked source, read as completion reads it.
	struct Case<'s> {
		source: &'s str,
		file: FileId,
		graph: vfs::CompilationUnit,
		strings: StringInterner,
		sema: Semantics,
	}

	impl<'s> Case<'s> {
		fn new(source: &'s str) -> Self {
			let mut strings = Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			let sema = crate::tir::check(&graph, &mut strings);
			let errors: Vec<_> = sema
				.diagnostics
				.iter()
				.filter(|diagnostic| diagnostic.severity >= Severity::Error)
				.collect();
			assert!(errors.is_empty(), "{errors:?}");
			let file = sema.decls.namespaces.file_id(
				sema.decls
					.namespaces
					.package_scope(sema.decls.root_package)
					.into(),
			);
			Self {
				source,
				file,
				graph,
				strings,
				sema,
			}
		}

		/// The body of the function in this file whose block holds
		/// `offset`.
		fn owner_at(&self, offset: TextOffset) -> BodyOwner {
			let decls = &self.sema.decls;
			(0..decls.functions.len())
				.map(|index| FunctionIdx::new(index as u32))
				.filter(|&function| {
					decls.file_id(decls.functions[usize::from(function)].loc)
						== self.file
				})
				.map(BodyOwner::Function)
				.find(|&owner| {
					self.sema.owner_body(owner).is_some_and(|body| {
						let span = body.scope(ScopeIdx::ROOT).span;
						span.start <= offset && offset < span.end
					})
				})
				.unwrap_or_else(|| panic!("no body at {offset}"))
		}

		/// What `member_names` offers after the object of the access
		/// `object.member`, an `ObjectAccess` of the AST.
		fn offered_after(
			&mut self,
			object: ExprId,
		) -> Vec<(SymbolU32, Definition)> {
			let ast = self.graph.ast(self.file);
			let owner = self.owner_at(ast.expr_span(object).start);
			let body = self.sema.owner_body(owner).unwrap();
			let operand = body
				.operand_of(ast, object)
				.expect("the object was checked");
			let receiver = body.operand_ty(operand);
			self.sema.member_names(&self.strings, owner, receiver)
		}

		/// The names offered after the object in the one `written`: what
		/// it starts with, up to its last `.`.
		fn offered(&mut self, written: &str) -> Vec<String> {
			let mut found = self.source.match_indices(written);
			let (start, _) =
				found.next().unwrap_or_else(|| panic!("no `{written}`"));
			assert!(found.next().is_none(), "`{written}` is written twice");
			let dot = written.rfind('.').expect("an access");
			let span = TextSpan::from(start as u32..(start + dot) as u32);
			let ast = self.graph.ast(self.file);
			let object = ast
				.exprs
				.spans
				.iter()
				.enumerate()
				.filter(|&(_, &at)| at == span)
				.map(|(index, _)| ast::ExprId::new(index as u32))
				.next_back()
				.unwrap_or_else(|| {
					panic!("no expression `{}`", &written[..dot])
				});
			self.offered_after(object)
				.into_iter()
				.map(|(name, _)| self.strings.resolve(name).unwrap().to_owned())
				.collect()
		}
	}

	const RECEIVERS: &str = indoc! {"
		memory heap: u32;
		trait Show: StackValue {
		    func show(self: Self) -> u32;
		}
		trait Peek {
		    func peek(self: heap::&Self) -> u32;
		}
		struct Inner(pub mut v: u32);
		impl Inner {
		    pub func get(self: heap::&Self) -> u32 { self.v }
		    pub func set(self: heap::*Self, v: u32) { self.v = v; }
		    pub func double(self: Self) -> u32 { self.v + self.v }
		    pub func make() -> Inner { Inner(0) }
		}
		impl Inner: Show {
		    func show(self: Self) -> u32 { self.v }
		}
		impl Inner: Peek {
		    func peek(self: heap::&Self) -> u32 { self.v }
		}
		struct Outer(inner: Inner, n: u32);
		func generic<T: Show + Peek>(t: T, r: heap::&T) -> u32 {
		    t.show() + r.peek()
		}
		func f(i: Inner, p: heap::*Inner, s: heap::&Inner, o: heap::*Outer) -> u32 {
		    local a = i.v + i.double() + i.show();
		    local b = p.get() + p.v + p.peek();
		    p.set(1);
		    local c = s.get() + s.peek() + o.inner.v + o.n;
		    a + b + c
		}
	"};

	/// Every field and method the checker selected after a `.` is offered
	/// there, as what it referred to.
	#[test]
	fn member_names_agree_with_the_checker() {
		let mut case = Case::new(RECEIVERS);
		let ast = case.graph.ast(case.file);
		let accesses: Vec<_> = ast
			.exprs
			.kinds
			.iter()
			.filter_map(|&expr| match expr {
				Expression::ObjectAccess { object, member } => {
					Some((object, ast.segment(member).ident))
				}
				_ => None,
			})
			.collect();
		let mut checked = 0;
		for (object, member) in accesses {
			let site = Site::Name(SourceSpan::new(case.file, member.span));
			let Some(reference) = case.sema.resolutions.get(site) else {
				continue;
			};
			let offered = case.offered_after(object);
			assert!(
				offered.contains(&(member.inner, reference.definition())),
				"`{}` is not offered at {}",
				case.strings.resolve(member.inner).unwrap(),
				member.span.start,
			);
			checked += 1;
		}
		assert!(checked >= 15, "only {checked} accesses checked");
	}

	/// A value gives `self` by value only; a pointer gives it by pointer,
	/// an exclusive one to either ownership. Fields first, then methods;
	/// a function without `self` is never offered.
	#[test]
	fn a_receiver_is_offered_the_methods_it_can_call() {
		let mut case = Case::new(RECEIVERS);
		assert_eq!(case.offered("i.double"), ["v", "double", "show"]);
		assert_eq!(case.offered("p.get"), ["v", "get", "set", "peek"]);
		assert_eq!(case.offered("s.get"), ["v", "get", "peek"]);
		// A pointer to a struct with no impls: its fields.
		assert_eq!(case.offered("o.inner"), ["inner", "n"]);
		// A place of a struct value, through the pointer `o`: no pointer
		// is left for `self`.
		assert_eq!(case.offered("o.inner.v"), ["v", "double", "show"]);
	}

	/// An abstract receiver is offered what its bounds declare.
	#[test]
	fn an_abstract_receiver_is_offered_its_bounds() {
		let mut case = Case::new(RECEIVERS);
		assert_eq!(case.offered("t.show"), ["show"]);
		assert_eq!(case.offered("r.peek"), ["peek"]);
		// An associated type, by its declared bounds.
		let source = format!(
			"{RECEIVERS}trait Container {{ type Item: Show; }}
			func h<C: Container>(x: C::Item) -> u32 {{ x.show() }}"
		);
		let mut case = Case::new(&source);
		assert_eq!(case.offered("x.show"), ["show"]);
	}

	/// A private field or method is not offered outside its module.
	#[test]
	fn a_private_member_is_not_offered() {
		let mut case = Case::new(indoc! {"
			mod m {
			    pub struct P(pub a: u32, b: u32);
			    impl P {
			        pub func x(self: Self) -> u32 { 0 }
			        func y(self: Self) -> u32 { 0 }
			    }
			}
			func g(q: m::P) -> u32 {
			    q.x()
			}
		"});
		assert_eq!(case.offered("q.x"), ["a", "x"]);
	}

	/// A receiver with no type yet has no members.
	#[test]
	fn a_receiver_without_a_type_is_offered_nothing() {
		let mut case = Case::new("func g() {}\n");
		let owner = case.owner_at(TextOffset::from(
			case.source.find('{').unwrap() as u32 + 1,
		));
		assert!(
			case.sema
				.member_names(&case.strings, owner, TypeIndex::CONST_INT)
				.is_empty()
		);
		assert!(
			case.sema
				.member_names(&case.strings, owner, TypeIndex::ERROR)
				.is_empty()
		);
	}

	const TYPE_PATHS: &str = indoc! {"
		trait Show: StackValue {
		    func show(self: Self) -> u32;
		    func make() -> Self;
		}
		struct P(v: u32);
		impl P {
		    pub const ZERO: u32 = 0;
		    pub func new() -> Self { Self(0) }
		    pub func get(self: Self) -> u32 { Self::ZERO }
		}
		impl P: Show {
		    func show(self: Self) -> u32 { P::get(self) }
		    func make() -> Self { P::new() }
		}
		struct W<T>(value: T);
		impl<T: StackValue> W<T> {
		    pub func wrap(value: T) -> Self { Self(value) }
		}
		enum Kind(value: u8) { A = 0, B }
		impl Kind {
		    pub func of(n: u8) -> Self { Kind::A }
		}
		func f<T: Show>() -> u32 {
		    local p = P::make();
		    local w = W::wrap(P::ZERO);
		    local k = Kind::of(1);
		    T::show(T::make()) + P::show(p)
		}
	"};

	impl Case<'_> {
		/// What `type_member_names` offers as a value after the path
		/// `prefix` written at `offset` resolved to.
		fn offered_after_type(
			&mut self,
			offset: TextOffset,
			prefix: Definition,
		) -> Vec<(SymbolU32, Definition)> {
			let BodyOwner::Function(function) = self.owner_at(offset) else {
				unreachable!("`owner_at` finds functions")
			};
			let declaration = Definition::Item(
				self.sema.decls.functions[usize::from(function)].loc,
			);
			self.sema.type_member_names(
				&self.strings,
				declaration,
				prefix,
				NameUse::Value,
			)
		}
	}

	/// Every member the checker selected after a type in a value path
	/// (`P::new`, `Self::ZERO`, `T::make`, `W::wrap`) is offered there, as
	/// what it referred to.
	#[test]
	fn type_member_names_agree_with_the_checker() {
		let mut case = Case::new(TYPE_PATHS);
		let ast = case.graph.ast(case.file);
		let paths: Vec<_> = ast
			.exprs
			.kinds
			.iter()
			.filter_map(|&expr| match expr {
				Expression::Path(segments) => match *ast.list(segments) {
					[.., prefix, member] => Some((prefix.ident, member.ident)),
					_ => None,
				},
				_ => None,
			})
			.collect();
		let mut checked = 0;
		for (prefix, member) in paths {
			let at = Site::Name(SourceSpan::new(case.file, prefix.span));
			let site = Site::Name(SourceSpan::new(case.file, member.span));
			let Some(Reference::Member(kind)) = case.sema.resolutions.get(site)
			else {
				continue;
			};
			let prefix_reference = case
				.sema
				.resolutions
				.get(at)
				.expect("a member's prefix is resolved");
			let offered = case.offered_after_type(
				prefix.span.start,
				prefix_reference.definition(),
			);
			assert!(
				offered.contains(&(member.inner, Definition::Member(kind))),
				"`{}` is not offered at {}",
				case.strings.resolve(member.inner).unwrap(),
				member.span.start,
			);
			checked += 1;
		}
		assert!(checked >= 9, "only {checked} paths checked");
	}

	/// A concrete type is offered its inherent members and those of the
	/// traits it implements; an abstract one, its bounds'; a generic type
	/// written without its arguments, its inherent members alone.
	#[test]
	fn a_type_is_offered_its_members() {
		let mut case = Case::new(TYPE_PATHS);
		let names = |case: &mut Case<'_>, written: &str| {
			let offset =
				TextOffset::from(case.source.find(written).unwrap() as u32);
			let site = Site::Name(SourceSpan::new(
				case.file,
				TextSpan::new(
					offset,
					offset + written.find(':').unwrap() as u32,
				),
			));
			let prefix = case.sema.resolutions.get(site).unwrap().definition();
			let offered = case.offered_after_type(offset, prefix);
			offered
				.into_iter()
				.map(|(name, _)| {
					case.strings.resolve(name).unwrap().to_string()
				})
				.collect::<Vec<_>>()
		};
		assert_eq!(
			names(&mut case, "P::make"),
			["ZERO", "new", "get", "show", "make"]
		);
		assert_eq!(names(&mut case, "T::show"), ["show", "make"]);
		assert_eq!(names(&mut case, "W::wrap"), ["wrap"]);
		// An enum is `PartialEq` by the compiler's rule.
		assert_eq!(names(&mut case, "Kind::of"), ["of", "eq", "ne"]);
	}

	/// A trait constant as a length is read with the package's arguments
	/// ahead of its `Self`, as everywhere else: `<C as Count>::N` is
	/// `N[M, C]`, however it is written.
	#[test]
	fn a_trait_constant_as_a_length_takes_the_package_arguments() {
		Case::new(indoc! {"
			package type M: Sized;
			memory heap: u32;
			trait Count { const N: u32; }
			func unqualified<C: Count>(p: heap::&[u8; C::N]) {}
			func qualified<C: Count>(p: heap::&[u8; <C as Count>::N]) {}
		"});
	}
}
