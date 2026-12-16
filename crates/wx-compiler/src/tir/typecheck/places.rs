//! Places and assignment: `p.*`, `value.field`, `x[i]`, `place.&`, and
//! `=`/`op=`.
//!
//! A place is a location in linear memory, reached through a pointer: `p.*`,
//! a field of a place, and an element, `x[i]`. Each step of a place goes
//! through at most one pointer: `p.field` is `p.*.field` for a pointer `p`,
//! and `s[i]` is `s.*[i]` for a pointer `s` to a slice or an array.
//! Everything else is a value, even when it names a location (a local, or a
//! field of one), and is assigned through `Assign`; a place is written through
//! `Store`. A global's name is a handle, written through `GlobalMut::set`, so
//! it is never the target of `=`. Reading a place is a `Load`, pushed only
//! where its value is used, so `.&` and the left of `=` take the place
//! itself.

use codespan_reporting::diagnostic::{Diagnostic, Label};
use string_interner::symbol::SymbolU32;

use super::infer::PendingCheck;
use super::{BodyBuilder, SelectedMethod};
use crate::ast::{self, BinaryOp, Spanned};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::symbols::Keyword;
use crate::tir::body::{
	ExprIdx, ExprKind, Operand, Place, PlaceIdx, PlaceKind,
};
use crate::tir::decls::{FieldIdx, FieldOwner, TraitIdx};
use crate::tir::operators::is_primitive_binary;
use crate::tir::resolutions::{Reference, Site};
use crate::tir::solver::SolverError;
use crate::tir::types::{Type, TypeIndex};

/// A field a write would change in place without its `mut`.
#[derive(Clone, Copy)]
struct DeniedField {
	/// The type of the value the field is of: a struct or an enum.
	object_ty: TypeIndex,
	field: FieldIdx,
	/// Where the field's name is written in the write's target.
	name: TextSpan,
}

/// What defines an `op=`.
enum CompoundMethod {
	/// The primitive scalar's operator.
	Primitive,
	/// The operator's method: the selected impl's, or the trait's declaration.
	Method(SelectedMethod),
}

impl BodyBuilder<'_, '_> {
	/// `p.*` or `value.field` where its value is used.
	pub(super) fn build_read(&mut self, expr: ast::ExprId) -> ExprIdx {
		match self.build_operand(expr) {
			Operand::Place(place) => self.load(place),
			Operand::Value(value) => value,
		}
	}

	fn load(&mut self, place: PlaceIdx) -> ExprIdx {
		let Place { ty, span, .. } = *self.body.place(place);
		let ty = self.require_stack_value(ty, span);
		self.body.push(ExprKind::Load(place), ty, span)
	}

	/// `expr` as a place when it is one, else as a value.
	fn build_operand(&mut self, expr: ast::ExprId) -> Operand {
		let ast = self.ast();
		let span = ast.expr_span(expr);
		match ast.expr(expr) {
			// `(p.*).x`: parentheses are a tuple of one, kept a place
			// rather than loaded as a value.
			ast::Expression::Tuple { elements } if elements.len() == 1 => {
				self.build_operand(ast.list(elements)[0])
			}
			ast::Expression::Deref { pointer } => {
				self.build_deref(pointer, span)
			}
			ast::Expression::ObjectAccess { object, member } => {
				self.build_field(object, &ast.segment(member), span)
			}
			ast::Expression::Index { object, index } => {
				self.build_index(object, index, span)
			}
			ast::Expression::Ident(name) => {
				let segment =
					ast::PathSegment::new(Spanned { inner: name, span });
				Operand::Value(self.build_path(&[segment], None, span))
			}
			ast::Expression::Path(segments) => {
				Operand::Value(self.build_path(ast.list(segments), None, span))
			}
			_ => Operand::Value(self.build(expr, None)),
		}
	}

	/// `pointer.*`: the place the pointer points at, in its memory.
	fn build_deref(&mut self, pointer: ast::ExprId, span: TextSpan) -> Operand {
		let pointer = self.build(pointer, None);
		let pointer_ty = self.require_known_head(self.body.ty(pointer));
		match *self.sema.types.resolve(pointer_ty) {
			Type::Pointer { to, memory } => {
				let to = self.require_pointee(to, memory, span);
				if to == TypeIndex::ERROR {
					return Operand::Value(self.body.push(
						ExprKind::Error,
						TypeIndex::ERROR,
						span,
					));
				}
				Operand::Place(self.body.push_place(Place {
					kind: PlaceKind::Deref { pointer, memory },
					ty: to,
					span,
				}))
			}
			Type::Error => Operand::Value(self.body.push(
				ExprKind::Error,
				TypeIndex::ERROR,
				span,
			)),
			_ => {
				let found = self
					.sema
					.type_formatter_in(
						self.builder.strings,
						self.assumption_env,
					)
					.display_type(pointer_ty);
				let at = self.context().source_span(pointer);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::CannotDerefNonPointer.code())
						.with_message(format!(
							"type `{found}` cannot be dereferenced"
						))
						.with_label(
							at.primary_label().with_message("not a pointer"),
						),
				);
				Operand::Value(self.body.push(
					ExprKind::Error,
					TypeIndex::ERROR,
					span,
				))
			}
		}
	}

	/// `object.member`, a struct's field: a place when the object is one,
	/// else a value. An object that is a pointer is gone through once:
	/// `p.field` is `p.*.field`, and a pointer to a pointer has no fields.
	fn build_field(
		&mut self,
		object: ast::ExprId,
		segment: &ast::PathSegment,
		span: TextSpan,
	) -> Operand {
		let member = segment.ident;
		if segment.type_args.is_some() {
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::TypeArgumentsNotAllowed.code())
					.with_message("type arguments are not allowed here")
					.with_label(
						Label::primary(
							self.scope.file_id,
							self.ast().type_args_span(segment),
						)
						.with_message("a field takes no type arguments"),
					),
			);
		}
		let mut object = self.build_operand(object);
		let mut object_ty =
			self.require_known_head(self.body.operand_ty(object));
		if let Type::Pointer { to, memory } =
			*self.sema.types.resolve(object_ty)
		{
			let to = self.require_known_head(to);
			let to = self.require_pointee(to, memory, span);
			if to == TypeIndex::ERROR {
				return Operand::Value(self.body.push(
					ExprKind::Error,
					TypeIndex::ERROR,
					span,
				));
			}
			let pointer = match object {
				Operand::Place(place) => self.load(place),
				Operand::Value(value) => value,
			};
			object = Operand::Place(self.body.push_place(Place {
				kind: PlaceKind::Deref { pointer, memory },
				ty: to,
				span: self.body.span(pointer),
			}));
			object_ty = to;
		}
		let Some((field, ty)) = self.select_field(object_ty, member) else {
			return Operand::Value(self.body.push(
				ExprKind::Error,
				TypeIndex::ERROR,
				span,
			));
		};
		match object {
			Operand::Place(object) => {
				Operand::Place(self.body.push_place(Place {
					kind: PlaceKind::Field {
						object,
						field,
						name: member.span,
					},
					ty,
					span,
				}))
			}
			Operand::Value(object) => Operand::Value(self.body.push(
				ExprKind::FieldAccess {
					object,
					field,
					name: member.span,
				},
				ty,
				span,
			)),
		}
	}

	/// `object[index]`: an element of a slice or an array, as `object.field`
	/// is a field of a struct. A place of a slice or an array is indexed where
	/// it is (`h.data[i]`); an object that is a pointer to one is gone
	/// through once (`s[i]` is `s.*[i]`), and a pointer to that pointer is
	/// not. The element is in its sequence's memory, writable when the
	/// sequence is, and the index is that memory's `Size`.
	fn build_index(
		&mut self,
		object: ast::ExprId,
		index: ast::ExprId,
		span: TextSpan,
	) -> Operand {
		let object_span = self.ast().expr_span(object);
		let object = match self.build_operand(object) {
			Operand::Place(place) => {
				let ty = self.require_known_head(self.body.place(place).ty);
				if ty == TypeIndex::ERROR {
					None
				} else {
					let ty = self.context().normalized(ty);
					match *self.sema.types.resolve(ty) {
						Type::Pointer { .. } => Some(self.load(place)),
						_ => match self.sequence_element(ty, object_span) {
							Ok(Some(element)) => {
								return self.build_element(
									place, element, index, span,
								);
							}
							Ok(None) => {
								self.report_cannot_index(ty, object_span, None);
								None
							}
							Err(()) => None,
						},
					}
				}
			}
			Operand::Value(value) => Some(value),
		};
		let Some((pointer, (to, element, memory))) = object
			.and_then(|pointer| Some((pointer, self.indexed_slice(pointer)?)))
		else {
			self.build(index, Some(TypeIndex::ERROR));
			return Operand::Value(self.body.push(
				ExprKind::Error,
				TypeIndex::ERROR,
				span,
			));
		};
		let sequence = self.body.push_place(Place {
			kind: PlaceKind::Deref { pointer, memory },
			ty: to,
			span: self.body.span(pointer),
		});
		self.build_element(sequence, element, index, span)
	}

	/// `sequence[index]`, `element` the sequence's element type.
	fn build_element(
		&mut self,
		sequence: PlaceIdx,
		element: TypeIndex,
		index: ast::ExprId,
		span: TextSpan,
	) -> Operand {
		let memory = self
			.body
			.place_memory(sequence)
			.expect("indexed sequence is in linear memory");
		let size = self.memory_size(memory);
		let index = self.check(index, size);
		Operand::Place(self.body.push_place(Place {
			kind: PlaceKind::Element {
				object: sequence,
				index,
			},
			ty: element,
			span,
		}))
	}

	/// The slice or array `pointer` points at, its element type, and the
	/// pointer's memory. `None` when it is no pointer to one (reported) or is
	/// already an error.
	fn indexed_slice(
		&mut self,
		pointer: ExprIdx,
	) -> Option<(TypeIndex, TypeIndex, TypeIndex)> {
		let ty = self.require_known_head(self.body.ty(pointer));
		if ty == TypeIndex::ERROR {
			return None;
		}
		if self.sema.types.needs_context(ty) {
			self.report_annotation_required(pointer);
			return None;
		}
		let ty = self.context().normalized(ty);
		let span = self.body.span(pointer);
		let Type::Pointer { to, memory } = *self.sema.types.resolve(ty) else {
			self.report_cannot_index(ty, span, None);
			return None;
		};
		match self.sequence_element(to, span) {
			Ok(Some(element)) => Some((to, element, memory)),
			Ok(None) => {
				self.report_cannot_index(ty, span, Some(to));
				None
			}
			Err(()) => None,
		}
	}

	/// The element type of `ty` (normalized) when it is a slice, an array,
	/// or a type assumed `Slice`; `Ok(None)` when it is none of them, and
	/// `Err` when it is an error or the solver could not say (reported).
	fn sequence_element(
		&mut self,
		ty: TypeIndex,
		span: TextSpan,
	) -> Result<Option<TypeIndex>, ()> {
		match *self.sema.types.resolve(ty) {
			Type::Slice { of } | Type::Array { of, .. } => Ok(Some(of)),
			Type::Error => Err(()),
			Type::GenericParam { .. } | Type::Alias { .. } => {
				let intrinsics = &self.sema.decls.intrinsics;
				let slice = intrinsics.slice.expect("core declares `Slice`");
				let value =
					intrinsics.slice_value.expect("`Slice` declares `Value`");
				if !self.implements(ty, slice, span).ok_or(())? {
					return Ok(None);
				}
				let element = self.sema.types.intern_projection(value, ty);
				Ok(Some(self.context().normalized(element)))
			}
			_ => Ok(None),
		}
	}

	/// E2096 for an object of type `ty` at `span`; `pointee` is what a
	/// pointer object points at, to say when it is one pointer too many.
	fn report_cannot_index(
		&mut self,
		ty: TypeIndex,
		span: TextSpan,
		pointee: Option<TypeIndex>,
	) {
		let found_ty = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(ty);
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::CannotIndex.code())
			.with_message(format!("type `{found_ty}` cannot be indexed"))
			.with_label(
				Label::primary(self.scope.file_id, span).with_message(
					"not a slice or an array, or a pointer to one",
				),
			);
		// A pointer to a pointer to a slice: one step too far.
		if let Some(to) = pointee
			&& let Type::Pointer { to, .. } = *self.sema.types.resolve(to)
			&& matches!(
				self.sema.types.resolve(to),
				Type::Slice { .. } | Type::Array { .. }
			) {
			diagnostic = diagnostic.with_note(
				"an element is reached through one pointer, not two: \
				 dereference the outer one first, as `x.*[i]`",
			);
		}
		self.sema.diagnostics.push(diagnostic);
	}

	/// Whether `ty` has `trait_index` here. `None` when the solver cannot
	/// say (an overflow or a cycle is reported at `span`).
	fn implements(
		&mut self,
		ty: TypeIndex,
		trait_index: TraitIdx,
		span: TextSpan,
	) -> Option<bool> {
		match self.sema.find_trait_impl_query(
			self.builder.strings,
			self.assumption_env,
			ty,
			trait_index,
		) {
			Ok(found) => Some(found.is_some()),
			Err(error) => {
				let site = SourceSpan::new(self.scope.file_id, span);
				match error {
					SolverError::Overflow => {
						self.sema
							.diagnostics
							.push(self.sema.overflow_diagnostic(site));
					}
					SolverError::Cycle(cycle) => {
						let diagnostic = self.sema.cycle_diagnostic(
							self.builder.strings,
							self.assumption_env,
							&cycle,
							site,
						);
						self.sema.diagnostics.push(diagnostic);
					}
					// Its owner reported it.
					SolverError::Poisoned => {}
					SolverError::Pending => unreachable!(
						"every signature is final when bodies are checked"
					),
				}
				None
			}
		}
	}

	/// `ty`, dereferenced through a pointer into `memory` at `span`: itself
	/// when its bytes have a layout, which a `Sized` type has and an unsized
	/// one has over the counts the pointer carries (a slice or an array,
	/// which indexing steps into, or a struct holding one), else `ERROR`,
	/// reported. Only a load needs the value itself to be one.
	fn require_pointee(
		&mut self,
		ty: TypeIndex,
		memory: TypeIndex,
		span: TextSpan,
	) -> TypeIndex {
		if ty == TypeIndex::ERROR {
			return ty;
		}
		let normalized = self.context().normalized(ty);
		if matches!(
			self.sema.types.resolve(normalized),
			Type::Slice { .. } | Type::Array { .. }
		) {
			return ty;
		}
		let site = SourceSpan::new(self.scope.file_id, span);
		match self.has_layout(normalized, memory) {
			Ok(true) => return ty,
			Ok(false) => {
				let found = self
					.sema
					.type_formatter_in(
						self.builder.strings,
						self.assumption_env,
					)
					.display_type(ty);
				let note = if self.sema.types.is_abstract(normalized) {
					format!(
						"`{found}` is not known to be `Sized`; require \
						 `{found}: Sized`"
					)
				} else {
					format!("`{found}` has no size in linear memory")
				};
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::TraitBoundViolation.code())
						.with_message(format!(
							"the trait bound `{found}: Sized` is not satisfied"
						))
						.with_label(site.primary_label().with_message(
							"required to access it in linear memory",
						))
						.with_note(note),
				);
			}
			Err(SolverError::Overflow) => {
				self.sema
					.diagnostics
					.push(self.sema.overflow_diagnostic(site));
			}
			Err(SolverError::Cycle(cycle)) => {
				let diagnostic = self.sema.cycle_diagnostic(
					self.builder.strings,
					self.assumption_env,
					&cycle,
					site,
				);
				self.sema.diagnostics.push(diagnostic);
			}
			Err(SolverError::Poisoned) => {}
			Err(SolverError::Pending) => {
				unreachable!("every signature is final when bodies are checked")
			}
		}
		TypeIndex::ERROR
	}

	/// Whether `ty`'s bytes have a layout through a pointer into `memory`:
	/// it is `Sized`, or the pointer carries counts.
	fn has_layout(
		&mut self,
		ty: TypeIndex,
		memory: TypeIndex,
	) -> Result<bool, SolverError> {
		let strings = &*self.builder.strings;
		if self.sema.is_sized(strings, self.assumption_env, ty)? {
			return Ok(true);
		}
		let metadata = self.sema.pointer_metadata(
			strings,
			self.assumption_env,
			ty,
			memory,
		)?;
		Ok(metadata.is_some_and(|metadata| metadata != TypeIndex::UNIT))
	}

	/// `ty`, made at `span` as a value: itself when it is a `StackValue`, else
	/// `ERROR`, reported.
	pub(super) fn require_stack_value(
		&mut self,
		ty: TypeIndex,
		span: TextSpan,
	) -> TypeIndex {
		let ty = self.infer.resolve(&mut self.sema.types, ty);
		if ty == TypeIndex::ERROR {
			return ty;
		}
		if self.sema.types.has_infer_var(ty) {
			self.pending_checks
				.push(PendingCheck::StackValue { ty, span });
			return ty;
		}
		let site = SourceSpan::new(self.scope.file_id, span);
		match self.sema.check_value_type(
			self.builder.strings,
			self.assumption_env,
			ty,
			site,
		) {
			Ok(()) => return ty,
			Err(SolverError::Overflow) => {
				self.sema
					.diagnostics
					.push(self.sema.overflow_diagnostic(site));
			}
			Err(SolverError::Cycle(cycle)) => {
				let diagnostic = self.sema.cycle_diagnostic(
					self.builder.strings,
					self.assumption_env,
					&cycle,
					site,
				);
				self.sema.diagnostics.push(diagnostic);
			}
			// Its owner reported it.
			Err(SolverError::Poisoned) => {}
			Err(SolverError::Pending) => {
				unreachable!("every signature is final when bodies are checked")
			}
		}
		TypeIndex::ERROR
	}

	/// The field `member` of a value of type `object_ty`, and its type with
	/// the struct's type arguments. Reports and gives `None` when there is no
	/// such field; a private field is reported and still selected.
	fn select_field(
		&mut self,
		object_ty: TypeIndex,
		member: Spanned<SymbolU32>,
	) -> Option<(FieldIdx, TypeIndex)> {
		let object_ty = self.require_known_head(object_ty);
		// No name is written (`x.` unfinished): the parser reported it.
		if object_ty == TypeIndex::ERROR
			|| member.inner == Keyword::Error.symbol()
		{
			return None;
		}
		let name = self.builder.strings.resolve(member.inner).unwrap();
		let owner = match *self.sema.types.resolve(object_ty) {
			Type::Struct { struct_index, .. } => {
				FieldOwner::Struct(struct_index)
			}
			Type::Enum { enum_index, .. } => FieldOwner::Enum(enum_index),
			_ => {
				let found = self
					.sema
					.type_formatter_in(
						self.builder.strings,
						self.assumption_env,
					)
					.display_type(object_ty);
				let mut diagnostic = Diagnostic::error()
					.with_code(DiagnosticCode::UnknownStructField.code())
					.with_message(format!(
						"no field `{name}` on type `{found}`"
					))
					.with_label(Label::primary(
						self.scope.file_id,
						member.span,
					));
				// The object was a pointer to it, gone through once already.
				if matches!(
					self.sema.types.resolve(object_ty),
					Type::Pointer { .. }
				) {
					diagnostic = diagnostic.with_note(
						"a field is reached through one pointer, not two: \
					 dereference the outer one first, as `p.*.field`",
					);
				}
				self.sema.diagnostics.push(diagnostic);
				return None;
			}
		};
		let decls = &self.sema.decls;
		let noun = owner.noun();
		let owner_name = self
			.builder
			.strings
			.resolve(decls.item(owner.loc(decls)).name.inner)
			.unwrap();
		let Some(field) =
			decls.fields.lookup(owner.fields(decls), member.inner)
		else {
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::UnknownStructField.code())
					.with_message(format!(
						"no such field `{name}` in {noun} `{owner_name}`"
					))
					.with_label(Label::primary(
						self.scope.file_id,
						member.span,
					)),
			);
			return None;
		};
		self.sema.resolutions.record(
			Site::Name(SourceSpan::new(self.scope.file_id, member.span)),
			Reference::Field { owner, field },
		);
		if !self
			.sema
			.field_accessible(owner, field, self.scope.namespace)
		{
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::PrivateStructField.code())
					.with_message(format!(
						"field `{name}` of {noun} `{owner_name}` is private"
					))
					.with_label(
						Label::primary(self.scope.file_id, member.span)
							.with_message("private field"),
					),
			);
		}
		let ty = self
			.sema
			.field_type(object_ty, field)
			.expect("a struct's or an enum's field");
		Some((field, self.context().normalized(ty)))
	}

	/// `place.&` or `place.&mut`: a pointer to a place, in its memory. Only a
	/// place has an address; a local or a call's result does not.
	pub(super) fn build_address_of(
		&mut self,
		value: ast::ExprId,
		mode: super::super::ownership::BorrowMode,
		span: TextSpan,
	) -> ExprIdx {
		match self.build_operand(value) {
			Operand::Place(place) => {
				let to = self.body.place(place).ty;
				let memory = self
					.body
					.place_memory(place)
					.expect("address-of operand is a linear-memory place");
				let ty = self.sema.types.intern(Type::Pointer { to, memory });
				self.body
					.push(ExprKind::AddressOf { place, mode }, ty, span)
			}
			Operand::Value(value)
				if self.body.ty(value) == TypeIndex::ERROR =>
			{
				value
			}
			Operand::Value(value) => {
				let at = self.context().source_span(value);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::InvalidAssignmentTarget.code(),
						)
						.with_message("cannot take the address of a value")
						.with_label(at.primary_label().with_message(
							"this is a value, not a location in memory",
						))
						.with_note(
							"`.&` takes the address of a place reached \
							 through a pointer, as `p.*` or `p.*.field`",
						),
				);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
		}
	}

	/// `target = value`.
	pub(super) fn build_assign(
		&mut self,
		target: ast::ExprId,
		value: ast::ExprId,
		span: TextSpan,
	) -> ExprIdx {
		if let ast::Expression::Placeholder = self.ast().expr(target) {
			let value = self.build(value, None);
			let ty = self.body.ty(value);
			if self.sema.types.needs_context(ty) {
				self.report_annotation_required(value);
			}
			return self.body.push(
				ExprKind::Drop { value },
				TypeIndex::UNIT,
				span,
			);
		}
		let operand = self.build_operand(target);
		match operand {
			Operand::Place(place) => {
				self.check_place_writable(place);
				let ty = self.body.place(place).ty;
				let value = self.check(value, ty);
				self.body.push(
					ExprKind::Store { place, value },
					TypeIndex::UNIT,
					span,
				)
			}
			Operand::Value(target) => {
				if !self.check_assignable(target) {
					self.build(value, Some(TypeIndex::ERROR));
					return self.body.push(
						ExprKind::Error,
						TypeIndex::UNIT,
						span,
					);
				}
				let ty = self.body.ty(target);
				let value = self.check(value, ty);
				self.body.push(
					ExprKind::Assign { target, value },
					TypeIndex::UNIT,
					span,
				)
			}
		}
	}

	/// `target op= value`: `target = target op value` with `target` evaluated
	/// once. Both sides have the target's type, as the operator's trait takes
	/// `rhs: Self`.
	pub(super) fn build_compound_assign(
		&mut self,
		op: Spanned<BinaryOp>,
		target: ast::ExprId,
		value: ast::ExprId,
		span: TextSpan,
	) -> ExprIdx {
		let plain = plain_operator(op.inner);
		let operand = self.build_operand(target);
		match operand {
			Operand::Place(place) => {
				self.check_place_writable(place);
				let Place {
					ty,
					span: target_span,
					..
				} = *self.body.place(place);
				let ty = self.require_known_head(ty);
				let value = self.check(value, ty);
				let Some(method) =
					self.compound_method(op, plain, ty, target_span)
				else {
					return self.body.push(
						ExprKind::Error,
						TypeIndex::UNIT,
						span,
					);
				};
				let kind = match method {
					CompoundMethod::Primitive => {
						ExprKind::PrimitiveCompoundStore {
							op: plain,
							place,
							value,
						}
					}
					CompoundMethod::Method(SelectedMethod::Concrete {
						function,
						type_args,
					}) => ExprKind::ConcreteCompoundStore {
						method: function,
						type_args,
						place,
						value,
					},
					CompoundMethod::Method(SelectedMethod::Abstract {
						method,
						type_args,
					}) => ExprKind::AbstractCompoundStore {
						method,
						type_args,
						place,
						value,
					},
				};
				self.body.push(kind, TypeIndex::UNIT, span)
			}
			Operand::Value(target) => {
				if !self.check_assignable(target) {
					self.build(value, Some(TypeIndex::ERROR));
					return self.body.push(
						ExprKind::Error,
						TypeIndex::UNIT,
						span,
					);
				}
				let ty = self.body.ty(target);
				let value = self.check(value, ty);
				let target_span = self.body.span(target);
				let Some(method) =
					self.compound_method(op, plain, ty, target_span)
				else {
					return self.body.push(
						ExprKind::Error,
						TypeIndex::UNIT,
						span,
					);
				};
				let kind = match method {
					CompoundMethod::Primitive => {
						ExprKind::PrimitiveCompoundAssign {
							op: plain,
							target,
							value,
						}
					}
					CompoundMethod::Method(SelectedMethod::Concrete {
						function,
						type_args,
					}) => ExprKind::ConcreteCompoundAssign {
						method: function,
						type_args,
						target,
						value,
					},
					CompoundMethod::Method(SelectedMethod::Abstract {
						method,
						type_args,
					}) => ExprKind::AbstractCompoundAssign {
						method,
						type_args,
						target,
						value,
					},
				};
				self.body.push(kind, TypeIndex::UNIT, span)
			}
		}
	}

	/// What `op=` on a target of type `ty` calls, through `plain`'s trait.
	/// `None` when the type has no impl (reported) or is already an error.
	fn compound_method(
		&mut self,
		op: Spanned<BinaryOp>,
		plain: BinaryOp,
		ty: TypeIndex,
		target_span: TextSpan,
	) -> Option<CompoundMethod> {
		let selected = self.operator_impl(
			ty,
			self.sema.operators.binary(plain),
			target_span,
			op.span,
			op.inner.as_str(),
		)?;
		if is_primitive_binary(plain, ty) {
			return Some(CompoundMethod::Primitive);
		}
		Some(CompoundMethod::Method(self.select_operator_method(
			selected,
			ty,
			target_span,
		)))
	}

	/// Builds a unified [`PlaceIdx`] in `self.body` from any checked expression
	/// (stack local/field, linear-memory `Load`, static data, or temporary).
	pub(super) fn place_from_expr(&mut self, expr: ExprIdx) -> PlaceIdx {
		let ty = self.body.ty(expr);
		let span = self.body.span(expr);
		match self.body.kind(expr) {
			ExprKind::Load(place) | ExprKind::Borrow { place, .. } => place,
			ExprKind::Local(local) => self.body.push_place(Place {
				kind: PlaceKind::Local(local),
				ty,
				span,
			}),
			ExprKind::FieldAccess {
				object,
				field,
				name,
			} => {
				let object_place = self.place_from_expr(object);
				self.body.push_place(Place {
					kind: PlaceKind::Field {
						object: object_place,
						field,
						name,
					},
					ty,
					span,
				})
			}
			ExprKind::Static { .. }
			| ExprKind::String(_)
			| ExprKind::Array { .. }
			| ExprKind::ArrayRepeat { .. } => self.body.push_place(Place {
				kind: PlaceKind::Static(expr),
				ty,
				span,
			}),
			_ => self.body.push_place(Place {
				kind: PlaceKind::Temp(expr),
				ty,
				span,
			}),
		}
	}

	/// Wraps `operand` in an `ExprKind::Borrow { mode, place }` node, reusing
	/// `operand`'s place if it is already a place expression.
	pub(super) fn wrap_borrow(
		&mut self,
		mode: super::super::ownership::BorrowMode,
		operand: ExprIdx,
		span: TextSpan,
	) -> ExprIdx {
		let ty = self.body.ty(operand);
		let place = self.place_from_expr(operand);
		self.body.push(ExprKind::Borrow { mode, place }, ty, span)
	}

	/// Reports what a write to `place` lacks permission for. The write
	/// changes every step up to the pointer the place is reached through:
	/// the pointer must be exclusive and each field on the way `mut`. What
	/// the pointer was read from is only read. Permission flows from the
	/// pointer outward, so only the first step denied from there is
	/// reported: the pointer, or a field at its name.
	fn check_place_writable(&mut self, place: PlaceIdx) {
		if self.body.place(place).ty == TypeIndex::ERROR {
			return;
		}
		let mut denied = None;
		let mut at = place;
		loop {
			let Place { kind, .. } = *self.body.place(at);
			match kind {
				PlaceKind::Field {
					object,
					field,
					name,
				} => {
					let object_ty = self.body.place(object).ty;
					if !self.field_is_mut(object_ty, field) {
						denied = Some(DeniedField {
							object_ty,
							field,
							name,
						});
					}
					at = object;
				}
				PlaceKind::Element { object, .. } => at = object,
				PlaceKind::Deref { .. }
				| PlaceKind::Local(_)
				| PlaceKind::Temp(_)
				| PlaceKind::Static(_) => {
					if let Some(denied) = denied {
						self.report_immutable_field(denied);
					}
					return;
				}
			}
		}
	}

	/// Whether `field` of a value of type `object_ty` may be written in
	/// place: declared `mut`. Any other object has already been reported.
	fn field_is_mut(&self, object_ty: TypeIndex, field: FieldIdx) -> bool {
		let Some(owner) = field_owner(self.sema.types.resolve(object_ty))
		else {
			return true;
		};
		let decls = &self.sema.decls;
		decls.fields.mut_span(owner.fields(decls), field).is_some()
	}

	/// A write that changes a field in place, which is not `mut`.
	fn report_immutable_field(&mut self, denied: DeniedField) {
		let DeniedField {
			object_ty,
			field,
			name: span,
		} = denied;
		let owner = field_owner(self.sema.types.resolve(object_ty))
			.expect("only a struct's or an enum's field is denied");
		let decls = &self.sema.decls;
		let fields = owner.fields(decls);
		let Some(name) = decls.fields.name(fields, field) else {
			return;
		};
		let declared = SourceSpan::new(
			decls.file_id(owner.loc(decls)),
			decls.fields.name_span(fields, field),
		);
		let name = self.builder.strings.resolve(name).unwrap();
		let owner_name = self
			.builder
			.strings
			.resolve(decls.item(owner.loc(decls)).name.inner)
			.unwrap();
		// A repr is never `mut`: its value is one of the variants, so it is
		// changed by assigning one.
		let hint = match owner {
			FieldOwner::Struct(_) => format!("declare it `mut {name}`"),
			FieldOwner::Enum(_) => {
				"a repr cannot be `mut`; assign a variant instead".to_owned()
			}
		};
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::CannotMutateImmutable.code())
				.with_message(format!(
					"cannot assign to immutable field `{name}` of {} \
					 `{owner_name}`",
					owner.noun()
				))
				.with_label(Label::primary(self.scope.file_id, span))
				.with_label(declared.secondary_label().with_message(hint)),
		);
	}

	/// Whether `target`, a value, is something `=` can write: a local or a
	/// field of a local. A target that is not is reported and gives
	/// `false`; one that is but lacks `mut` is reported and gives `true`,
	/// since its type still holds the value to it. The write changes the root
	/// local and every field on the way, so each needs `mut`. Permission
	/// flows from the root outward, so only the first step denied from there
	/// is reported: the local, or a field at its name. A chain that went
	/// through a pointer is a place, not a value, and never gets here.
	fn check_assignable(&mut self, target: ExprIdx) -> bool {
		let span = self.body.span(target);
		let mut denied = None;
		let mut root = target;
		while let ExprKind::FieldAccess {
			object,
			field,
			name,
		} = self.body.kind(root)
		{
			let object_ty = self.body.ty(object);
			if !self.field_is_mut(object_ty, field) {
				denied = Some(DeniedField {
					object_ty,
					field,
					name,
				});
			}
			root = object;
		}
		match self.body.kind(root) {
			ExprKind::Error => true,
			ExprKind::Local(local) => {
				let local = *self.body.local(local);
				let is_exclusive_value_borrow = local.mode
					== super::super::ownership::BindingMode::Borrowed(
						super::super::ownership::BorrowMode::Exclusive,
					)
					&& !matches!(
						self.sema.types.resolve(
							self.body.shallow_resolve_ty(
								&self.sema.types,
								local.ty,
							)
						),
						Type::Pointer { .. }
					);
				// A local written without `mut` or `&mut` is reported by the
				// ownership pass, which knows whether it holds a borrow and
				// so which of the two it needs.
				if (local.mut_span.is_some() || is_exclusive_value_borrow)
					&& let Some(denied) = denied
				{
					self.report_immutable_field(denied);
				}
				true
			}
			// A global is a handle, not a location: it is written through
			// `GlobalMut::set`, never with `=`.
			ExprKind::Global(global) => {
				let name = self.sema.decls.name(global).inner;
				let name = self.builder.strings.resolve(name).unwrap();
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::InvalidAssignmentTarget.code(),
						)
						.with_message(format!(
							"cannot assign to global `{name}`"
						))
						.with_label(
							Label::primary(self.scope.file_id, span)
								.with_message("a global's name is its handle"),
						)
						.with_note(format!(
							"a `global mut` is written with `{name}.set(value)`"
						)),
				);
				false
			}
			_ => {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::InvalidAssignmentTarget.code(),
						)
						.with_message("invalid left-hand side of assignment")
						.with_label(
							Label::primary(self.scope.file_id, span)
								.with_message(
									"cannot assign to this expression",
								),
						),
				);
				false
			}
		}
	}
}

/// The operator `op=` applies: `Add` for `+=`.
fn plain_operator(op: BinaryOp) -> BinaryOp {
	match op {
		BinaryOp::AddAssign => BinaryOp::Add,
		BinaryOp::SubAssign => BinaryOp::Sub,
		BinaryOp::MulAssign => BinaryOp::Mul,
		BinaryOp::DivAssign => BinaryOp::Div,
		BinaryOp::RemAssign => BinaryOp::Rem,
		BinaryOp::BitAndAssign => BinaryOp::BitAnd,
		BinaryOp::BitOrAssign => BinaryOp::BitOr,
		BinaryOp::BitXorAssign => BinaryOp::BitXor,
		BinaryOp::LeftShiftAssign => BinaryOp::LeftShift,
		BinaryOp::RightShiftAssign => BinaryOp::RightShift,
		_ => unreachable!("not a compound assignment"),
	}
}

/// The declaration whose fields a value of type `ty` has: a struct or an
/// enum.
fn field_owner(ty: &Type) -> Option<FieldOwner> {
	match *ty {
		Type::Struct { struct_index, .. } => {
			Some(FieldOwner::Struct(struct_index))
		}
		Type::Enum { enum_index, .. } => Some(FieldOwner::Enum(enum_index)),
		_ => None,
	}
}
