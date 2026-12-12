//! Members of a type: paths through one, `Ordering::of(a, b)`, `Self::f`,
//! `T::f`, `W::<u8>::new`, `<T>::f`, and `<T as Trait>::f`, which searches
//! only the trait it names.
//!
//! A member is looked up by name on its receiver type
//! (`resolve_applicable_member`): an inherent impl's first, then the traits the
//! receiver implements. A function the lookup selects is called directly when
//! it is known, an inherent function or the member a concrete trait impl
//! defines, with the impl's arguments leading its own. A trait's declaration,
//! for an abstract receiver or an impl that inherits the default, is called
//! with the receiver as `Self`, and its impl is selected at monomorphization.
//!
//! An inherent member is as visible as it is written; a trait's member is as
//! visible as the trait.

use codespan_reporting::diagnostic::{Diagnostic, Label};
use smallvec::{SmallVec, smallvec};
use string_interner::symbol::SymbolU32;

use super::calls::{Callee, Dispatch};
use super::{Arguments, BodyBuilder};
use crate::ast::{self, Ownership};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::tir::body::{ExprIdx, ExprKind, Place, PlaceKind};
use crate::tir::decls::{
	AliasIdx, ConstIdx, DeclKind, Declared, MemberKind, TraitIdx,
};
use crate::tir::impls::ImplTarget;
use crate::tir::members::{
	ApplicableMember, MemberLookup, MemberMode, MemberProvider, ReceiverFit,
	TraitMemberSelection, report_ambiguous_type_member,
};
use crate::tir::obligations::BoundRequirements;
use crate::tir::resolutions::{Reference, Site};
use crate::tir::satisfaction::{
	TypeArgsNotAllowedOn, report_type_args_not_allowed,
};
use crate::tir::signatures::InferPolicy;
use crate::tir::solver::SolverError;
use crate::tir::types::{
	GenericFrameOwner, INLINE_GENERIC_ARGS, ImplArgs, ImplKind, Substitution,
	Type, TypeIndex, TypeList,
};

/// Where a selected inherent member's impl bounds are proved: recorded at
/// selection, for arguments the receiver determines, or by the call, once
/// arguments learned from a partly unknown receiver are known.
#[derive(Clone, Copy)]
enum InherentBounds {
	AtSelection,
	AtCall,
}

/// A member of a type a path names.
pub(super) struct MemberPath<'s> {
	/// The type the segments before `member` name.
	receiver: TypeIndex,
	member: &'s ast::PathSegment,
	/// The trait a `<T as Trait>::member` root names, the only one searched.
	qualified: Option<(TraitIdx, TypeList)>,
}

impl<'s> MemberPath<'s> {
	pub(super) fn new(
		receiver: TypeIndex,
		member: &'s ast::PathSegment,
	) -> Self {
		Self {
			receiver,
			member,
			qualified: None,
		}
	}
}

/// A path written from a bracketed root, as an expression or a constant
/// argument writes one.
#[derive(Clone, Copy)]
pub(super) enum RootedPath<'s> {
	/// `<T as Trait>::member`.
	Qualified {
		root: ast::QualifiedPathRoot,
		segments: &'s [ast::PathSegment],
	},
	/// `<T>::member`.
	Grouped {
		inner: ast::TypeId,
		segments: &'s [ast::PathSegment],
	},
}

impl<'s> RootedPath<'s> {
	/// `expr`'s, when it is one; `ast` is the tree it is written in.
	pub(super) fn of_expression(
		ast: &'s ast::AST,
		expr: ast::Expression,
	) -> Option<Self> {
		Some(match expr {
			ast::Expression::QualifiedPath { root, segments } => {
				Self::Qualified {
					root: ast.qualified_root(root),
					segments: ast.list(segments),
				}
			}
			ast::Expression::Grouped { inner, segments } => Self::Grouped {
				inner,
				segments: ast.list(segments),
			},
			_ => return None,
		})
	}

	/// `argument`'s, when it is one; `ast` is the tree it is written in.
	pub(super) fn of_constant(
		ast: &'s ast::AST,
		argument: ast::ConstArgument,
	) -> Option<Self> {
		Some(match argument {
			ast::ConstArgument::QualifiedPath { root, segments } => {
				Self::Qualified {
					root: ast.qualified_root(root),
					segments: ast.list(segments),
				}
			}
			ast::ConstArgument::Grouped { inner, segments } => Self::Grouped {
				inner,
				segments: ast.list(segments),
			},
			_ => return None,
		})
	}
}

/// What a member path selects.
pub(super) enum Member {
	/// A function without `self`.
	Function(Callee),
	/// A function taking `self`.
	Method(Callee),
	/// A constant, with its flat type arguments: the impl's, or `Self` for a
	/// trait's declaration (a constant has no parameters of its own). The
	/// bounds of the first `proven` arguments were proven where it was
	/// selected; any remaining frames are inferred from the expected type and
	/// proven at use.
	Constant {
		constant: ConstIdx,
		type_args: SmallVec<[TypeIndex; 4]>,
		proven: usize,
	},
	/// An associated type (inherent or trait), expanded or projected to `ty`,
	/// with its declaration `alias` for diagnostics when used as a value.
	Type { ty: TypeIndex, alias: AliasIdx },
}

impl BodyBuilder<'_, '_> {
	/// `<T as Trait>::member` or `<T>::member`, written at `span`: a member
	/// of the bracketed type, searched only in `Trait` when it is the one
	/// segment after a trait-qualified root.
	pub(super) fn resolve_rooted_path<'s>(
		&mut self,
		path: RootedPath<'s>,
		span: TextSpan,
	) -> Result<MemberPath<'s>, ExprIdx> {
		let path = match path {
			RootedPath::Grouped { inner, segments } => {
				let (member, prefix) = segments.split_last().unwrap();
				let root = self.builder.resolve_type(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					inner,
					&mut InferPolicy::Infer(&mut self.infer),
				);
				let receiver = self.builder.resolve_type_member_path(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					root,
					prefix,
					&mut InferPolicy::Infer(&mut self.infer),
				);
				MemberPath::new(receiver, member)
			}
			RootedPath::Qualified { segments: [], .. } => {
				unreachable!("a qualified path has at least one segment")
			}
			RootedPath::Qualified {
				root,
				segments: [member],
			} => {
				let receiver = self.builder.resolve_type(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					root.self_type,
					&mut InferPolicy::Infer(&mut self.infer),
				);
				let trait_segments = self.ast().list(root.trait_path);
				let qualified = self.sema.resolve_trait_bound_path(
					self.builder.strings,
					self.builder.asts,
					self.scope.file_id,
					self.scope.namespace,
					trait_segments,
				);
				let Some(qualified) = qualified else {
					return Err(self.body.push(
						ExprKind::Error,
						TypeIndex::ERROR,
						span,
					));
				};
				let trait_pkg =
					self.sema.decls.package_id(qualified.loc(&self.sema.decls));
				let trait_args = {
					let composed = self.sema.compose_path_package_args(
						self.scope.namespace,
						trait_segments,
						trait_pkg,
					);
					if composed.is_empty() {
						TypeList::EMPTY
					} else {
						self.sema.types.push_list(&composed)
					}
				};
				return Ok(MemberPath {
					receiver,
					member,
					qualified: Some((qualified, trait_args)),
				});
			}
			// `<T as Trait>::Assoc::member`: the segments before the member
			// name a type, whose member is looked up as any type's is.
			RootedPath::Qualified {
				root,
				segments: [prefix @ .., member],
			} => {
				let receiver = self.builder.resolve_qualified_type_path_in(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					root,
					prefix,
					&mut InferPolicy::Infer(&mut self.infer),
					MemberMode::TypeOnly,
				);
				MemberPath::new(receiver, member)
			}
		};
		Ok(path)
	}

	/// `Type::member` without a call: a function as a value, which needs its
	/// own type arguments written.
	pub(super) fn build_member_value(
		&mut self,
		path: MemberPath<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		match self.select_member(&path) {
			Some(Member::Function(callee) | Member::Method(callee)) => {
				self.build_function_value(callee, path.member, expected, span)
			}
			Some(Member::Constant {
				constant,
				type_args,
				proven,
			}) => self.build_constant(
				constant,
				type_args,
				proven,
				expected,
				path.member,
				span,
			),
			Some(Member::Type { alias, .. }) => {
				self.report_assoc_type_as_value(
					alias,
					path.member.ident.inner,
					SourceSpan::new(self.scope.file_id, path.member.ident.span),
				);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
			None => self.body.push(ExprKind::Error, TypeIndex::ERROR, span),
		}
	}

	fn report_assoc_type_as_value(
		&mut self,
		alias: AliasIdx,
		name: SymbolU32,
		reference: SourceSpan,
	) {
		let name = self.builder.strings.resolve(name).unwrap();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::StructUsedAsValue.code())
				.with_message(format!(
					"expected a value, found associated type `{name}`"
				))
				.with_label(reference.primary_label())
				.with_label(
					alias
						.loc(&self.sema.decls)
						.source_span(&self.sema.decls.namespaces)
						.secondary_label()
						.with_message(format!(
							"`{name}` is the associated type declared here"
						)),
				),
		);
	}

	/// `Type::CONSTANT`: a known constant's value, or a trait's declaration
	/// of it for an abstract receiver or an impl inheriting its default.
	fn build_constant(
		&mut self,
		constant: ConstIdx,
		type_args: SmallVec<[TypeIndex; 4]>,
		proven: usize,
		expected: Option<TypeIndex>,
		member: &ast::PathSegment,
		span: TextSpan,
	) -> ExprIdx {
		let (kind, ty) =
			self.constant_value(constant, type_args, proven, expected, member);
		self.body.push(kind, ty, span)
	}

	/// `Type::CONSTANT` in a pattern: the constant the member selects, as
	/// `ExprKind::Const` or `ExprKind::AbstractConst`, with its type. `None`
	/// when it selects nothing or is not a constant (reported).
	pub(super) fn select_constant(
		&mut self,
		path: MemberPath<'_>,
		expected: Option<TypeIndex>,
	) -> Option<(ExprKind, TypeIndex)> {
		match self.select_member(&path)? {
			Member::Constant {
				constant,
				type_args,
				proven,
			} => Some(self.constant_value(
				constant,
				type_args,
				proven,
				expected,
				path.member,
			)),
			Member::Function(_) | Member::Method(_) => {
				let name =
					self.builder.strings.resolve(path.member.ident.inner);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::InvalidMatchPattern.code())
						.with_message(format!(
							"expected a constant, found function `{}`",
							name.unwrap()
						))
						.with_label(Label::primary(
							self.scope.file_id,
							path.member.ident.span,
						))
						.with_note("a pattern compares with constants"),
				);
				None
			}
			Member::Type { .. } => {
				let name =
					self.builder.strings.resolve(path.member.ident.inner);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::InvalidMatchPattern.code())
						.with_message(format!(
							"expected a constant, found associated type `{}`",
							name.unwrap()
						))
						.with_label(Label::primary(
							self.scope.file_id,
							path.member.ident.span,
						))
						.with_note("a pattern compares with constants"),
				);
				None
			}
		}
	}

	/// A selected constant's node kind and type: the declared type, with the
	/// impl's arguments, or the receiver as `Self`. When `proven` is less than
	/// `type_args.len()`, any unknown impl arguments are learned from
	/// `expected`, settled, and checked against the impl's bounds.
	fn constant_value(
		&mut self,
		constant: ConstIdx,
		mut type_args: SmallVec<[TypeIndex; 4]>,
		proven: usize,
		expected: Option<TypeIndex>,
		member: &ast::PathSegment,
	) -> (ExprKind, TypeIndex) {
		if member.type_args.is_some() {
			self.builder.resolve_rejected_type_args(
				self.sema,
				&mut self.obligations.types,
				self.scope,
				member,
				&mut InferPolicy::Infer(&mut self.infer),
			);
			self.sema.diagnostics.push(report_type_args_not_allowed(
				self.builder.strings,
				&self.sema.decls,
				self.ast(),
				self.scope.file_id,
				member,
				TypeArgsNotAllowedOn::Declaration(DeclKind::Const(constant)),
			));
		}
		let declared = self.sema.constants[usize::from(constant)].ty();
		let frame = declared.frame();
		debug_assert_eq!(
			self.sema.generic_frames.generic_count(frame),
			type_args.len()
		);
		let needs_bounds = proven < type_args.len();
		if needs_bounds {
			let expected = expected.map(|expected| {
				self.infer.resolve(&mut self.sema.types, expected)
			});
			if let Some(expected) = expected
				&& expected != TypeIndex::ERROR
			{
				let expected = self.context().normalized(expected);
				let instantiated = self.instantiate(declared, &type_args);
				let _ = self.infer.unify_from_value(
					&self.sema.types,
					expected,
					instantiated,
				);
			}
			if expected == Some(TypeIndex::ERROR) {
				for arg in &mut type_args {
					self.infer.bind_to_error(&self.sema.types, *arg);
				}
			}
			for arg in &mut type_args {
				*arg = self.infer.resolve(&mut self.sema.types, *arg);
			}
		}
		let ty = self.sema.instantiate(declared, &type_args);
		let ty = self.context().normalized(ty);
		let ty = self.sema.types.collapse_error(ty);
		let owner = self.sema.decls.constants[usize::from(constant)].owner;
		let type_args = self
			.sema
			.generic_args
			.push(type_args.iter().map(|&arg| (arg, member.ident.span)));
		if needs_bounds {
			self.check_frame_bounds(
				frame,
				proven,
				member.ident.span,
				type_args,
			);
		}
		let kind = match Dispatch::of(owner) {
			Dispatch::Direct => ExprKind::Const {
				constant,
				type_args,
			},
			Dispatch::Abstract => ExprKind::AbstractConst {
				constant,
				type_args,
			},
		};
		(kind, ty)
	}

	/// `Type::member(a, b)` or `Type::member({ b, a })`: a call of the
	/// function the member selects. A method is called like any function
	/// here, its receiver the first argument, named `self` in a call by name.
	pub(super) fn build_member_call(
		&mut self,
		path: MemberPath<'_>,
		callee_span: TextSpan,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		match self.select_member(&path) {
			Some(Member::Function(callee) | Member::Method(callee)) => self
				.build_function_call(
					callee,
					path.member,
					None,
					arguments,
					expected,
					span,
				),
			Some(Member::Constant {
				constant,
				type_args,
				proven,
			}) => {
				let callee = self.build_constant(
					constant,
					type_args,
					proven,
					None,
					path.member,
					callee_span,
				);
				self.build_value_call(callee, arguments, span)
			}
			Some(Member::Type { ty, alias }) => {
				if let Some(expr) = self.try_build_type_construction(
					ty,
					path.member,
					arguments,
					expected,
					span,
				) {
					return expr;
				}
				self.report_assoc_type_as_value(
					alias,
					path.member.ident.inner,
					SourceSpan::new(self.scope.file_id, callee_span),
				);
				self.build_unchecked_arguments(arguments);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
			None => {
				self.build_unchecked_arguments(arguments);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
		}
	}

	/// `receiver.method(a, b)` or `receiver.method({ b, a })`: a call of the
	/// method the receiver's type has, the receiver its first argument. A
	/// pointer is not dereferenced: a method of the pointee is found only when
	/// it takes `self` by pointer, as `self: Mem::*Self` does, and the pointer
	/// itself is then `self`. The one conversion is an exclusive pointer
	/// given to a method that takes a shared one, `self: Mem::&Self`, which
	/// is `receiver.*.&`.
	pub(super) fn build_method_call(
		&mut self,
		object: ast::ExprId,
		method: &ast::PathSegment,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let receiver = self.build(object, None);
		let receiver_ty = self.require_known_head(self.body.ty(receiver));
		if receiver_ty == TypeIndex::ERROR {
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		if self.sema.types.needs_context(receiver_ty) {
			self.report_annotation_required(receiver);
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		let receiver_ty = self.context().normalized(receiver_ty);
		let pointee = match *self.sema.types.resolve(receiver_ty) {
			Type::Pointer { to, .. } => {
				let to = self.require_known_head(to);
				if to == TypeIndex::ERROR {
					self.build_unchecked_arguments(arguments);
					return self.body.push(
						ExprKind::Error,
						TypeIndex::ERROR,
						span,
					);
				}
				Some(to)
			}
			_ => None,
		};
		let path = MemberPath::new(pointee.unwrap_or(receiver_ty), method);
		let callee = match self.select_member(&path) {
			Some(Member::Method(callee)) => callee,
			Some(
				Member::Function(_)
				| Member::Constant { .. }
				| Member::Type { .. },
			) => {
				self.report_not_a_method(receiver_ty, method);
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
			None => {
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
		};
		let mut receiver = receiver;
		match self.sema.receiver_fit(receiver_ty, callee.function) {
			ReceiverFit::Direct | ReceiverFit::ValueForPointer => {}
			ReceiverFit::Shared { to, memory } => {
				receiver = self.shared_receiver(receiver, to, memory);
			}
			ReceiverFit::ByValueThroughPointer => {
				self.report_by_value_through_pointer(receiver_ty, method);
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
			ReceiverFit::SharedForExclusive => {
				self.report_shared_receiver(receiver, method);
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
		}
		self.build_function_call(
			callee,
			method,
			Some(receiver),
			arguments,
			expected,
			span,
		)
	}

	/// The member `member` names on `receiver`, recorded as what the
	/// name refers to. `None` when there is none (reported) or the receiver
	/// is already an error.
	pub(super) fn select_member(
		&mut self,
		path: &MemberPath<'_>,
	) -> Option<Member> {
		let MemberPath {
			receiver,
			member,
			qualified,
		} = *path;
		// No name is written (`x.` unfinished): the parser reported it.
		if receiver == TypeIndex::ERROR || member.is_missing() {
			return None;
		}
		let reference = SourceSpan::new(self.scope.file_id, member.ident.span);
		// An enum's variant, through any path naming the enum (`Self::A`, an
		// alias's `E2::A`), as its namespace gives it to `E::A`.
		if qualified.is_none()
			&& let Some((variant, type_args)) = self.sema.select_enum_variant(
				self.scope.file_id,
				receiver,
				member,
			) {
			let type_args =
				SmallVec::from_slice(self.sema.types.list(type_args));
			let proven = type_args.len();
			return Some(Member::Constant {
				constant: variant,
				type_args,
				proven,
			});
		}
		let name = member.ident.inner;
		let mut inherent_bounds = InherentBounds::AtSelection;
		let lookup = match qualified {
			// The named trait alone is searched; that the receiver implements
			// it is checked, and reported, here.
			Some((trait_index, trait_args)) => {
				let found = self.sema.resolve_trait_qualified_value(
					self.builder.strings,
					&mut self.obligations.types,
					self.scope.generic_frame,
					receiver,
					trait_index,
					trait_args,
					member.ident,
					self.scope.file_id,
				);
				match found {
					Ok(found) => MemberLookup::Found(found),
					Err(()) => MemberLookup::Error,
				}
			}
			None if self.sema.types.has_infer_var(receiver) => {
				inherent_bounds = InherentBounds::AtCall;
				MemberLookup::Found(
					self.select_member_with_holes(receiver, name, member)?,
				)
			}
			// A path's projection receiver selects through its declared
			// bounds only, never through its value, as a type path does
			// (`notes/member-selection-and-equalities.md`).
			None if matches!(
				self.sema.types.resolve(receiver),
				Type::Alias { .. }
			) =>
			{
				// Selection matches clauses as written.
				let written =
					self.sema.assumption_envs.written(self.scope.generic_frame);
				match self.sema.declared_bound_member(written, receiver, name) {
					MemberLookup::NotFound => {
						let _ = self.sema.check_projection_member(
							self.builder.strings,
							self.assumption_env,
							receiver,
							name,
							"member",
							reference,
						);
						return None;
					}
					lookup => lookup,
				}
			}
			None => self.sema.resolve_applicable_member(
				self.builder.strings,
				self.assumption_env,
				self.scope.namespace,
				receiver,
				name,
			),
		};
		let found = match lookup {
			MemberLookup::Found(found) => found,
			MemberLookup::Error => return None,
			MemberLookup::Stuck(error) => {
				match error {
					SolverError::Overflow => {
						self.sema
							.diagnostics
							.push(self.sema.overflow_diagnostic(reference));
					}
					SolverError::Cycle(cycle) => {
						self.sema.diagnostics.push(self.sema.cycle_diagnostic(
							self.builder.strings,
							self.assumption_env,
							&cycle,
							reference,
						));
					}
					_ => {}
				}
				return None;
			}
			MemberLookup::Pending => {
				unreachable!("every signature is final when bodies are checked")
			}
			MemberLookup::NotFound => {
				self.report_no_member(receiver, member);
				return None;
			}
			MemberLookup::Ambiguous(candidates) => {
				self.sema.diagnostics.push(report_ambiguous_type_member(
					self.scope.file_id,
					self.builder.strings,
					&self.sema.decls,
					member.ident,
					&candidates,
				));
				return None;
			}
		};
		let selected = found.selected_kind(&self.sema.decls);
		self.sema
			.resolutions
			.record(Site::Name(reference), Reference::Member(selected));
		self.check_member_access(found.provider(), selected, name, member);
		let receiver = self.context().normalized(receiver);
		// The impl's arguments, whether the selection proved them, and the
		// trait's associated-type declaration when the member comes from a
		// trait; a trait's declaration is selected over `[Self]` instead.
		let (kind, impl_args, proven, trait_assoc_decl) = match found {
			ApplicableMember::Inherent {
				impl_index,
				kind,
				args,
			} => match inherent_bounds {
				// Learned from a receiver with arguments still unknown: the
				// call proves the bounds once it knows them.
				InherentBounds::AtCall => (kind, Some(args), false, None),
				// Selected by name alone: the impl's bounds are this use's
				// to prove, for a constant or alias as for a function.
				InherentBounds::AtSelection => {
					let frame = self
						.sema
						.impl_frame(ImplKind::Inherent(impl_index))
						.expect("a selected impl has a header");
					let pushed = self
						.sema
						.generic_args
						.push(args.iter().map(|&ty| (ty, member.ident.span)));
					self.sema.record_bounds_check(
						&mut self.obligations.types,
						self.scope.generic_frame,
						BoundRequirements::Frame {
							frame,
							args: pushed,
						},
						reference,
						GenericFrameOwner::InherentImpl(impl_index),
					);
					(kind, Some(args), true, None)
				}
			},
			ApplicableMember::TraitImplMember {
				impl_index,
				args,
				declaration,
				..
			} => {
				let trait_assoc = match declaration {
					MemberKind::AssociatedType(alias) => Some(alias),
					_ => None,
				};
				match self
					.sema
					.decls
					.select_trait_member(impl_index, declaration)
				{
					TraitMemberSelection::Impl(kind) => {
						(kind, Some(args), true, trait_assoc)
					}
					TraitMemberSelection::TraitDeclaration(declaration) => {
						let header = self.sema.trait_impls
							[usize::from(impl_index)]
						.as_ref()
						.map(|h| (h.generic_params, h.trait_args));
						let leading = match header {
							Some((impl_frame, header_trait_args))
								if !header_trait_args.is_empty() =>
							{
								let subst = Substitution {
									frames: &self.sema.generic_frames,
									frame: impl_frame,
									args: &args,
								};
								let mut leading = ImplArgs::with_capacity(
									header_trait_args.len() + 1,
								);
								for at in 0..header_trait_args.len() {
									let written =
										self.sema.types.list(header_trait_args)
											[at];
									leading.push(
										self.sema
											.types
											.substitute(written, subst),
									);
								}
								leading.push(receiver);
								Some(leading)
							}
							_ => None,
						};
						(declaration, leading, true, trait_assoc)
					}
				}
			}
			ApplicableMember::AbstractTraitMember {
				trait_index,
				declaration,
			} => {
				let trait_assoc = match declaration {
					MemberKind::AssociatedType(alias) => Some(alias),
					_ => None,
				};
				let found_args = qualified
					.and_then(|(q_trait, q_args)| {
						(q_trait == trait_index).then_some(q_args)
					})
					.or_else(|| {
						self.sema
							.assumption_envs
							.chain(self.assumption_env)
							.find_map(|env| {
								self.sema
									.clauses
									.traits(env.clauses.range())
									.find(|c| {
										c.trait_index == trait_index
											&& c.subject == receiver
									})
									.map(|c| c.trait_args)
							})
					});
				let mut leading = match found_args {
					Some(args) => {
						ImplArgs::from_slice(self.sema.types.list(args))
					}
					None => {
						let trait_pkg = self
							.sema
							.decls
							.package_id(trait_index.loc(&self.sema.decls));
						ImplArgs::from_slice(
							self.sema.generic_frames.identity_args(
								self.sema.package_frame(trait_pkg),
							),
						)
					}
				};
				let leading = (!leading.is_empty()).then(|| {
					leading.push(receiver);
					leading
				});
				(declaration, leading, true, trait_assoc)
			}
		};
		let leading = impl_args
			.as_deref()
			.unwrap_or(std::slice::from_ref(&receiver));
		let proven_count = if proven { leading.len() } else { 0 };
		Some(match kind {
			MemberKind::Function(function) => Member::Function(Callee::new(
				self.sema,
				function,
				leading,
				proven_count,
			)),
			MemberKind::Method(function) => Member::Method(Callee::new(
				self.sema,
				function,
				leading,
				proven_count,
			)),
			MemberKind::Constant(constant) => Member::Constant {
				constant,
				type_args: impl_args.unwrap_or_else(|| smallvec![receiver]),
				proven: proven_count,
			},
			MemberKind::AssociatedType(alias) => {
				if !proven {
					let name = self.builder.strings.resolve(name).unwrap();
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::TypeAnnotationRequired.code(),
							)
							.with_message(format!(
								"type arguments are required to select \
								 associated type `{name}`"
							))
							.with_label(
								reference.primary_label().with_message(
									"cannot infer the receiver's type arguments",
								),
							),
					);
					self.infer.bind_to_error(&self.sema.types, receiver);
					return None;
				}
				if member.type_args.is_some() {
					self.builder.resolve_rejected_type_args(
						self.sema,
						&mut self.obligations.types,
						self.scope,
						member,
						&mut InferPolicy::Infer(&mut self.infer),
					);
					self.sema.diagnostics.push(report_type_args_not_allowed(
						self.builder.strings,
						&self.sema.decls,
						self.ast(),
						self.scope.file_id,
						member,
						TypeArgsNotAllowedOn::Declaration(DeclKind::AssocType(
							alias,
						)),
					));
					self.infer.bind_to_error(&self.sema.types, receiver);
					return None;
				}
				let ty = match trait_assoc_decl {
					Some(trait_alias) => {
						self.sema.types.intern_projection(trait_alias, receiver)
					}
					None => {
						let signature = self.sema.alias(alias).expect(
							"every signature is final when bodies are checked",
						);
						let value = signature
							.value
							.expect("an inherent alias has a value");
						self.sema.types.substitute(
							value,
							Substitution {
								frames: &self.sema.generic_frames,
								frame: signature.generic_params,
								args: leading,
							},
						)
					}
				};
				Member::Type { ty, alias }
			}
		})
	}

	/// Selects an inherent or in-scope trait member `name` on `receiver`, a
	/// type whose arguments are partly unknown (`Layout<_>` or `RawPtr<?0, ?1>`).
	/// Because WX allows at most one impl per trait per type constructor, a
	/// trait member can also be selected by the receiver's head alone, unifying
	/// the impl's arguments with the receiver and recording its bounds.
	fn select_member_with_holes(
		&mut self,
		receiver: TypeIndex,
		name: SymbolU32,
		member: &ast::PathSegment,
	) -> Option<ApplicableMember> {
		let Some(target) =
			ImplTarget::from_type(self.sema.types.resolve(receiver))
		else {
			self.report_no_member(receiver, member);
			return None;
		};
		let mut candidates = self
			.sema
			.inherent_candidates_with_holes(target, receiver, name);
		// A type's inherent impls declare a name once between them, so a
		// second candidate is a duplicate already reported.
		if candidates.len() > 1 {
			return None;
		}
		if let Some(found) = candidates.pop() {
			return Some(found);
		}
		// When `receiver` contains `InferVar`s, an inherent impl whose target
		// unifies with `receiver` (e.g. `impl<T> Pair<T, T>` on `Pair<?0, ?1>`
		// or `impl W<u32>` on `W<?0>`) may not have matched via `learn`.
		if self.sema.types.has_infer_var(receiver) {
			let mut inherent = SmallVec::<[_; 2]>::new();
			for &impl_index in
				self.sema.impl_dispatch.inherent_candidates(target)
			{
				let impl_decl =
					&self.sema.decls.inherent_impls[usize::from(impl_index)];
				if let Some(&member_index) = impl_decl.bindings.get(&name) {
					let kind =
						impl_decl.members[usize::from(member_index)].kind;
					inherent.push((impl_index, kind));
				}
			}
			if let [(impl_index, kind)] = inherent[..]
				&& let Some(header) =
					&self.sema.inherent_impls[usize::from(impl_index)]
			{
				let pattern = header.target();
				let frame = pattern.frame();
				let count = self.sema.generic_frames.generic_count(frame);
				let mut args: ImplArgs = self.fill_infer_vars(
					frame,
					member.ident.span,
					&SmallVec::<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>::from_elem(None, count),
				);
				let instantiated = self.instantiate(pattern, &args);
				if self.infer.unify(&self.sema.types, instantiated, receiver) {
					for arg in &mut args {
						*arg = self.infer.resolve(&mut self.sema.types, *arg);
					}
					return Some(ApplicableMember::Inherent {
						impl_index,
						kind,
						args,
					});
				}
			}
		}
		// Trait member by head: coherence guarantees at most one impl per
		// trait per type constructor.
		let lexical_traits = self.sema.trait_scopes.get(self.scope.namespace);
		let mut trait_matches = SmallVec::<[_; 2]>::new();
		for &(trait_index, impl_index) in
			self.sema.impl_dispatch.trait_candidates(target)
		{
			if lexical_traits.contains(&trait_index)
				&& let Some(declaration) =
					self.sema.decls.declared_trait_member(trait_index, name)
			{
				trait_matches.push((trait_index, impl_index, declaration));
			}
		}
		if trait_matches.len() > 1 {
			let candidates: Vec<ApplicableMember> = trait_matches
				.iter()
				.map(|&(trait_index, impl_index, declaration)| {
					ApplicableMember::TraitImplMember {
						trait_index,
						impl_index,
						args: SmallVec::new(),
						declaration,
					}
				})
				.collect();
			self.sema.diagnostics.push(report_ambiguous_type_member(
				self.scope.file_id,
				self.builder.strings,
				&self.sema.decls,
				member.ident,
				&candidates,
			));
			return None;
		}
		if let [(trait_index, impl_index, declaration)] = trait_matches[..]
			&& let Some(header) =
				&self.sema.trait_impls[usize::from(impl_index)]
		{
			let pattern = header.target();
			let frame = pattern.frame();
			let count = self.sema.generic_frames.generic_count(frame);
			let mut impl_args: ImplArgs = self.fill_infer_vars(
				frame,
				member.ident.span,
				&SmallVec::<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>::from_elem(None, count),
			);
			let instantiated = self.instantiate(pattern, &impl_args);
			if self.infer.unify(&self.sema.types, instantiated, receiver) {
				for arg in &mut impl_args {
					*arg = self.infer.resolve(&mut self.sema.types, *arg);
				}
				let reference =
					SourceSpan::new(self.scope.file_id, member.ident.span);
				let args = self
					.sema
					.generic_args
					.push(impl_args.iter().map(|&ty| (ty, member.ident.span)));
				self.sema.record_bounds_check(
					&mut self.obligations.types,
					self.scope.generic_frame,
					BoundRequirements::Frame { frame, args },
					reference,
					GenericFrameOwner::TraitImpl(impl_index),
				);
				return Some(ApplicableMember::TraitImplMember {
					trait_index,
					impl_index,
					args: impl_args,
					declaration,
				});
			}
		}
		self.report_no_member(receiver, member);
		None
	}

	/// Reports a member not visible here (`Semantics::member_accessible`).
	fn check_member_access(
		&mut self,
		provider: MemberProvider,
		selected: MemberKind,
		name: SymbolU32,
		member: &ast::PathSegment,
	) {
		self.sema.check_member_access(
			self.builder.strings,
			provider,
			selected,
			name,
			self.scope.namespace,
			SourceSpan::new(self.scope.file_id, member.ident.span),
		);
	}

	fn report_no_member(
		&mut self,
		receiver: TypeIndex,
		member: &ast::PathSegment,
	) {
		let name = self.builder.strings.resolve(member.ident.inner).unwrap();
		let receiver_name = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(receiver);
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::MethodNotFound.code())
			.with_message(format!(
				"no function or constant named `{name}` found for type \
					 `{receiver_name}`"
			))
			.with_label(Label::primary(self.scope.file_id, member.ident.span));
		self.sema.diagnostics.push(self.sema.trait_scope_help(
			self.builder.strings,
			self.assumption_env,
			self.scope.namespace,
			receiver,
			member.ident.inner,
			diagnostic,
		));
	}
}

impl BodyBuilder<'_, '_> {
	fn report_not_a_method(
		&mut self,
		receiver: TypeIndex,
		method: &ast::PathSegment,
	) {
		let name = self.builder.strings.resolve(method.ident.inner).unwrap();
		let receiver = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(receiver);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::NotAMethod.code())
				.with_message(format!(
					"`{name}` of `{receiver}` does not take `self`, so it is \
					 not a method"
				))
				.with_label(Label::primary(
					self.scope.file_id,
					method.ident.span,
				))
				.with_note(format!(
					"call it through its type: `{receiver}::{name}(..)`"
				)),
		);
	}

	/// The exclusive pointer `receiver` to `to` in `memory`, as a shared one:
	/// `receiver.*.&`.
	pub(super) fn shared_receiver(
		&mut self,
		receiver: ExprIdx,
		to: TypeIndex,
		memory: TypeIndex,
	) -> ExprIdx {
		let span = self.body.span(receiver);
		let place = self.body.push_place(Place {
			kind: PlaceKind::Deref {
				pointer: receiver,
				ownership: Ownership::Exclusive,
			},
			ty: to,
			memory,
			span,
		});
		let ty = self.sema.types.intern(Type::Pointer {
			to,
			memory,
			ownership: Ownership::Shared,
		});
		self.body.push(ExprKind::AddressOf(place), ty, span)
	}

	/// A method that takes `self` by exclusive pointer, called on a shared
	/// one.
	fn report_shared_receiver(
		&mut self,
		receiver: ExprIdx,
		method: &ast::PathSegment,
	) {
		let at = self.context().source_span(receiver);
		let name = self.builder.strings.resolve(method.ident.inner).unwrap();
		let found = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(self.body.ty(receiver));
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TypeMistmatch.code())
				.with_message(format!(
					"`{name}` takes `self` by exclusive pointer, but the \
					 receiver is `{found}`"
				))
				.with_label(at.primary_label().with_message("a shared pointer"))
				.with_label(Label::secondary(
					self.scope.file_id,
					method.ident.span,
				)),
		);
	}

	fn report_by_value_through_pointer(
		&mut self,
		receiver: TypeIndex,
		method: &ast::PathSegment,
	) {
		let name = self.builder.strings.resolve(method.ident.inner).unwrap();
		let receiver = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(receiver);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::MethodNotFound.code())
				.with_message(format!(
					"no method `{name}` takes a `{receiver}` receiver"
				))
				.with_label(Label::primary(
					self.scope.file_id,
					method.ident.span,
				))
				.with_note(
					"this method takes `self` by value, and a pointer is not \
					 dereferenced: read the value with `.*` first",
				),
		);
	}
}
