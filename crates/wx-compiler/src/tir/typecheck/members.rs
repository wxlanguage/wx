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
	ApplicableMember, MemberLookup, ReceiverFit, TraitMemberSelection,
	report_ambiguous_type_member,
};
use crate::tir::obligations::BoundRequirements;
use crate::tir::resolutions::{Reference, Site};
use crate::tir::satisfaction::{
	TypeArgsNotAllowedOn, report_type_args_not_allowed,
};
use crate::tir::signatures::InferPolicy;
use crate::tir::solver::SolverError;
use crate::tir::types::{
	GenericFrameOwner, Substitution, Type, TypeIndex, TypeList,
};

/// What a call's context expects of it.
#[derive(Clone, Copy)]
pub(super) enum Expected {
	/// A type (`INFER` for none).
	Type(TypeIndex),
	/// The call is the receiver of a method call, `f(x).method(..)`, which
	/// expects of it what the method takes as `self`
	/// (`BodyBuilder::receiver_expectation`).
	Receiver(ReceiverOf),
}

impl Expected {
	/// The type expected, without reading a method's: `INFER` for a
	/// receiver.
	pub(super) fn ty(self) -> TypeIndex {
		match self {
			Self::Type(ty) => ty,
			Self::Receiver(_) => TypeIndex::INFER,
		}
	}
}

/// A method call's name and the type expected of the method call.
#[derive(Clone, Copy)]
pub(super) struct ReceiverOf {
	pub(super) method: SymbolU32,
	pub(super) expected: TypeIndex,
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
	/// of the bracketed type. Only one segment may follow a trait-qualified
	/// root.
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
					InferPolicy::Allow,
				);
				let receiver = self.builder.resolve_type_member_path(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					root,
					prefix,
					InferPolicy::Allow,
				);
				MemberPath::new(receiver, member)
			}
			RootedPath::Qualified { root, segments } => {
				let [member] = segments else {
					return Err(self.unsupported(
						span,
						"a path past a trait-qualified member",
					));
				};
				let receiver = self.builder.resolve_type(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					root.self_type,
					InferPolicy::Allow,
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
		};
		Ok(path)
	}

	/// `Type::member` without a call: a function as a value, which needs its
	/// own type arguments written.
	pub(super) fn build_member_value(
		&mut self,
		path: MemberPath<'_>,
		expected: TypeIndex,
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
		expected: TypeIndex,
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
		expected: TypeIndex,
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
		expected: TypeIndex,
		member: &ast::PathSegment,
	) -> (ExprKind, TypeIndex) {
		if !member.type_args.is_empty() {
			self.sema.diagnostics.push(report_type_args_not_allowed(
				self.builder.strings,
				&self.sema.decls,
				self.ast(),
				self.scope.file_id,
				member,
				TypeArgsNotAllowedOn::Declaration(DeclKind::Const(constant)),
			));
		}
		let (declared, frame) = {
			let signature = &self.sema.constants[usize::from(constant)];
			(signature.ty, signature.generic_params)
		};
		debug_assert_eq!(
			self.sema.generic_frames.generic_count(frame),
			type_args.len()
		);
		let needs_bounds = proven < type_args.len();
		if needs_bounds {
			if expected != TypeIndex::INFER && expected != TypeIndex::ERROR {
				let expected = self.context().normalized(expected);
				self.sema.types.learn(
					&self.sema.generic_frames,
					frame,
					&mut type_args,
					declared,
					expected,
				);
			}
			self.settle_uninferred(
				frame,
				member.ident.span,
				expected == TypeIndex::ERROR,
				&mut type_args,
			);
		}
		let ty = self.sema.types.substitute(
			declared,
			Substitution {
				frames: &self.sema.generic_frames,
				frame,
				args: &type_args,
			},
		);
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
		expected: Expected,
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
					TypeIndex::INFER,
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
					expected.ty(),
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

	/// A method call's receiver. A call there learns its type arguments from
	/// what the method expects of it (`receiver_expectation`), since nothing
	/// else gives the receiver an expected type; any other receiver expects
	/// nothing.
	fn build_receiver(
		&mut self,
		object: ast::ExprId,
		receiver_of: ReceiverOf,
	) -> ExprIdx {
		let ast = self.ast();
		let span = ast.expr_span(object);
		match ast.expr(object) {
			ast::Expression::Call { callee, arguments } => self.build_call(
				callee,
				Arguments::of(ast, arguments),
				Expected::Receiver(receiver_of),
				span,
			),
			_ => self.build(object, TypeIndex::INFER),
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
		expected: Expected,
		span: TextSpan,
	) -> ExprIdx {
		// A method call that is itself a receiver expects nothing it can
		// pass on: its method is selected only once its receiver is built.
		let receiver = self.build_receiver(
			object,
			ReceiverOf {
				method: method.ident.inner,
				expected: expected.ty(),
			},
		);
		let receiver_ty = self.body.ty(receiver);
		if self.sema.types.needs_context(receiver_ty) {
			self.report_annotation_required(receiver);
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		let receiver_ty = self.context().normalized(receiver_ty);
		let pointee = match *self.sema.types.resolve(receiver_ty) {
			Type::Pointer { to, .. } => Some(to),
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
		// The impl's arguments, learned from a receiver with arguments still
		// unknown; the call proves its bounds once it knows them.
		let mut learned = None;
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
			None if self.sema.types.has_infer(receiver) => {
				let (found, impl_args) =
					self.select_inherent_with_holes(receiver, name, member)?;
				learned = Some(impl_args);
				MemberLookup::Found(found)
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
		self.sema.resolutions.record(
			Site::Name(reference),
			Reference::Member(found.selected_kind(&self.sema.decls)),
		);
		self.check_member_access(&found, name, member);
		let receiver = self.context().normalized(receiver);
		// The impl's arguments, whether the selection proved them, and the
		// trait's associated-type declaration when the member comes from a
		// trait; a trait's declaration is selected over `[Self]` instead.
		let (kind, impl_args, proven, trait_assoc_decl) = match found {
			ApplicableMember::Inherent { kind, .. }
				if let Some(impl_args) = learned =>
			{
				(kind, Some(impl_args), false, None)
			}
			ApplicableMember::Inherent { impl_index, kind } => {
				let header = self.sema.inherent_impls[usize::from(impl_index)]
					.as_ref()
					.expect("a selected impl has a header");
				let frame = header.generic_params;
				// The lookup matched this impl's target to the receiver.
				let leading = self
					.sema
					.types
					.match_impl_target(
						header.target.inner,
						receiver,
						&self.sema.generic_frames,
						frame,
					)
					.expect("the selected impl's target matches the receiver");
				// Selected by name alone: the impl's bounds are this use's
				// to prove, for a constant or alias as for a function.
				let args = self
					.sema
					.generic_args
					.push(leading.iter().map(|&ty| (ty, member.ident.span)));
				self.sema.record_bounds_check(
					&mut self.obligations.types,
					self.scope.generic_frame,
					BoundRequirements::Frame { frame, args },
					reference,
					GenericFrameOwner::InherentImpl(impl_index),
				);
				(kind, Some(leading), true, None)
			}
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
						(kind, Some(args.into_boxed_slice()), true, trait_assoc)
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
								let raw = self
									.sema
									.types
									.list(header_trait_args)
									.to_vec();
								let subst = Substitution {
									frames: &self.sema.generic_frames,
									frame: impl_frame,
									args: &args,
								};
								let mut v: Vec<TypeIndex> = raw
									.into_iter()
									.map(|ty| {
										self.sema.types.substitute(ty, subst)
									})
									.collect();
								v.push(receiver);
								Some(v.into_boxed_slice())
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
				let trait_args = match found_args {
					Some(args) => args,
					None => {
						let trait_pkg = self
							.sema
							.decls
							.package_id(trait_index.loc(&self.sema.decls));
						let identity = self
							.sema
							.generic_frames
							.identity_args(self.sema.package_frame(trait_pkg))
							.to_vec();
						if identity.is_empty() {
							TypeList::EMPTY
						} else {
							self.sema.types.push_list(&identity)
						}
					}
				};
				let leading = if trait_args.is_empty() {
					None
				} else {
					let mut v: Vec<TypeIndex> =
						self.sema.types.list(trait_args).to_vec();
					v.push(receiver);
					Some(v.into_boxed_slice())
				};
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
				type_args: impl_args.map_or_else(
					|| smallvec![receiver],
					|args| SmallVec::from_slice(&args),
				),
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
					return None;
				}
				if !member.type_args.is_empty() {
					self.builder.report_assoc_type_args(
						self.sema,
						&mut self.obligations.types,
						self.scope,
						member,
						alias,
						InferPolicy::Allow,
					);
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

	/// The inherent member `key` of `receiver`, a type whose arguments are
	/// partly unknown (`Layout<_>`), and the impl's arguments as far as the
	/// receiver gives them. An impl is a candidate when its target, with what
	/// the receiver teaches its parameters, still meets the receiver; its
	/// bounds wait for the call, which learns the rest. Trait members are not
	/// looked up on such a receiver yet.
	fn select_inherent_with_holes(
		&mut self,
		receiver: TypeIndex,
		name: SymbolU32,
		member: &ast::PathSegment,
	) -> Option<(ApplicableMember, Box<[TypeIndex]>)> {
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
		let Some((impl_index, kind, impl_args)) = candidates.pop() else {
			let is_trait_member =
				self.sema.impl_dispatch.trait_candidates(target).iter().any(
					|&(trait_index, _)| {
						self.sema
							.decls
							.declared_trait_member(trait_index, name)
							.is_some()
					},
				);
			if is_trait_member {
				self.report_unsupported(
					member.ident.span,
					"a trait member of a type without its type arguments",
				);
			} else {
				self.report_no_member(receiver, member);
			}
			return None;
		};
		Some((ApplicableMember::Inherent { impl_index, kind }, impl_args))
	}

	/// What a method call expects of its receiver, before the receiver has
	/// settled its type arguments: `shape` is the receiver's type as far as
	/// it knows it (`RawPtr<_, _>`), and the method `receiver_of` names,
	/// found on that shape, learns its arguments from the type expected of
	/// the call (`heap::*u8` against `Mem::*T`) and instantiates its `self`
	/// (`RawPtr<heap, u8>`). Only a hint: the method is selected again, and
	/// reported, once the receiver is built. `INFER` when the shape is known
	/// already or the method is not found on it.
	pub(super) fn receiver_expectation(
		&mut self,
		shape: TypeIndex,
		receiver_of: ReceiverOf,
	) -> TypeIndex {
		let ReceiverOf { method, expected } = receiver_of;
		if !self.sema.types.has_infer(shape)
			|| expected == TypeIndex::INFER
			|| expected == TypeIndex::ERROR
		{
			return TypeIndex::INFER;
		}
		let pointer = match *self.sema.types.resolve(shape) {
			Type::Pointer { to, ownership, .. } => Some((to, ownership)),
			_ => None,
		};
		let selected = pointer.map_or(shape, |(to, _)| to);
		let Some(target) =
			ImplTarget::from_type(self.sema.types.resolve(selected))
		else {
			return TypeIndex::INFER;
		};
		let mut candidates = self
			.sema
			.inherent_candidates_with_holes(target, selected, method);
		// More than one is a duplicate, reported where it is declared.
		if candidates.len() != 1 {
			return TypeIndex::INFER;
		}
		let (_, kind, impl_args) = candidates.pop().unwrap();
		let MemberKind::Method(function) = kind else {
			return TypeIndex::INFER;
		};
		let Callee { mut type_args, .. } =
			Callee::new(self.sema, function, &impl_args, 0);
		let (env, _) = self.function_frames(function);
		let signature = &self.sema.functions[usize::from(function)];
		let (return_type, params) =
			(signature.return_type, signature.param_types);
		let expected = self.context().normalized(expected);
		self.sema.types.learn(
			&self.sema.generic_frames,
			env,
			&mut type_args,
			return_type,
			expected,
		);
		let Some(&declared) = self.sema.types.list(params).first() else {
			return TypeIndex::INFER;
		};
		let hint = self.instantiate(declared, env, &type_args);
		// A receiver's pointer gives a method taking `self` by either kind
		// of pointer (`*` for `&` is `receiver.*.&`), so its own kind is
		// kept: the parts are what the call learns from.
		match (pointer, *self.sema.types.resolve(hint)) {
			(Some((_, ownership)), Type::Pointer { to, memory, .. }) => {
				self.sema.types.intern(Type::Pointer {
					to,
					memory,
					ownership,
				})
			}
			(None, Type::Pointer { .. }) | (Some(_), _) => TypeIndex::INFER,
			(None, _) => hint,
		}
	}

	/// Reports a member not visible here (`Semantics::member_accessible`).
	fn check_member_access(
		&mut self,
		found: &ApplicableMember,
		name: SymbolU32,
		member: &ast::PathSegment,
	) {
		self.sema.check_member_access(
			self.builder.strings,
			found,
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
