//! Patterns: what a `local` or a match arm takes apart, binds and tests.
//!
//! A pattern is checked against the type it is given (a `local`'s value's, a
//! match's scrutinee's), from the outside in, into the body's pattern arena.
//! What each term is was decided while parsing: a name binds, a literal
//! tests, a qualified path compares with a constant. Destructuring has one
//! child per element or field of its type, in declaration order, whatever was
//! written: what `..` covers, and a field a named pattern leaves out, is a
//! `Wildcard`.
//!
//! A value path never sees locals: `const y` names a constant `y`, and a
//! local of that name only earns a note on the "cannot find" report.
//!
//! The alternatives of a `|` bind the same names. The same name in two
//! alternatives is one local, bound the same way and of the same type in
//! both, so the body of the arm reads one value.
//!
//! A pattern test compares the matched value with a constant, so its type
//! must satisfy `Eq`. Enums answer it structurally because their repr is an
//! `Integer` typeset member. Floats and aggregate values without an `Eq` impl
//! are reported; an aggregate that has one still needs aggregate matching,
//! which is a later checkpoint. Such values can always be bound instead.

use smallvec::{SmallVec, smallvec};
use std::ops::Range;

use codespan_reporting::diagnostic::{Diagnostic, Label};
use string_interner::symbol::SymbolU32;

use super::members::Member;
use super::{BodyBuilder, Integer, ValuePath};
use crate::ast::{self, Keyword, Spanned};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::tir::body::{ExprKind, LocalIdx, PatIdx, PatternKind};
use crate::tir::clauses::AssumptionEnvIdx;
use crate::tir::decls::{
	DeclKind, EnumIdx, FieldIdx, FieldOwner, StructIdx, TraitIdx,
};
use crate::tir::imports::report_private_identifier;
use crate::tir::literals::{
	ExactValue, NotRepresentable, Represented, parse_char_literal,
};
use crate::tir::ownership::BindingMode;
use crate::tir::paths::PathTarget;
use crate::tir::resolutions::{Definition, Reference, Site};
use crate::tir::satisfaction::OmittedTypeArgs;
use crate::tir::signatures::{InferPolicy, Semantics};
use crate::tir::solver::SolverError;
use crate::tir::types::{
	GenericArgs, GenericFrameOwner, INLINE_GENERIC_ARGS, Type, TypeIndex,
};
use crate::vfs::FileId;

/// Validate a positional pattern list and return the element range covered by
/// `..`. Without a rest, every element must be written and the range is empty.
/// `rest` counts written patterns before `..`, not entries in the source list.
/// Callers handle duplicate rests before calling this rule.
pub fn positional_pattern_gap(
	written: usize,
	rest: Option<usize>,
	count: usize,
) -> Option<Range<usize>> {
	let before = rest.unwrap_or(written);
	if before > written
		|| written > count
		|| (rest.is_none() && written != count)
	{
		return None;
	}
	Some(before..count - (written - before))
}

/// How the written list of `Name(...)` reads against the fields of `Name`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub enum FieldListShape {
	/// One pattern for all the fields, as a tuple of them (`P(p)`).
	Whole,
	/// Several patterns for a lone field whose type is a tuple (`W(a, b)`).
	LoneTuple,
	/// Each written pattern, or `..`, for its own field.
	PerField,
}

impl FieldListShape {
	/// `written` patterns, with `..` after the first `rest` of them, against
	/// fields of which `lone_tuple_field` says whether there is exactly one,
	/// of a tuple type.
	pub fn of(
		written: usize,
		rest: Option<usize>,
		lone_tuple_field: bool,
	) -> Self {
		if written == 1 && rest.is_none() {
			Self::Whole
		} else if lone_tuple_field {
			Self::LoneTuple
		} else {
			Self::PerField
		}
	}
}

/// The patterns of a positional list, and how many come before its first `..`.
fn written_positions(
	elements: &[ast::PatternElement],
) -> (usize, Option<usize>) {
	let mut patterns = 0;
	let mut rest = None;
	for element in elements {
		match element {
			ast::PatternElement::Pattern(_) => patterns += 1,
			ast::PatternElement::Rest(_) => {
				rest.get_or_insert(patterns);
			}
		}
	}
	(patterns, rest)
}

/// The state of checking one pattern: where it is written, and the names it
/// has bound.
pub(super) struct PatternContext {
	/// Whether the pattern may test a value. A match arm may; a `local`
	/// always matches, so a test in one is a mistake.
	refutable: bool,
	/// Whether a test in a `local` has already been reported: one mistake is
	/// one report, however many tests the pattern holds.
	reported_refutable: bool,
	/// Every name the pattern binds, in the order it binds them. A name
	/// bound in two alternatives of one `|` is one local, listed once per
	/// alternative that binds it.
	bindings: SmallVec<[LocalIdx; 4]>,
	/// The frames of the pattern being checked, outermost first: the
	/// pattern's own product, then the alternatives of a `|`, then the
	/// alternative being checked.
	frames: SmallVec<[Frame; 4]>,
}

/// One level of the pattern at which names are bound.
struct Frame {
	kind: FrameKind,
	/// Where in the context's `bindings` this frame's names begin.
	start: u32,
}

/// What the names bound in a frame name.
enum FrameKind {
	/// A product: one value taken apart. The names bound in it name
	/// different values, so the same name twice is a mistake.
	Product,
	/// The alternatives of a `|`: one value matched several ways. The
	/// names bound in it name the same value, so the same name in two
	/// alternatives is one local.
	Alternatives,
}

/// One alternative of a `|`: the pattern it checked to, and the names it
/// bound.
struct Alternative {
	/// The pattern it checked to, in the arena.
	pattern: PatIdx,
	/// The names it bound: the range of the context's `bindings` it
	/// covered.
	bound: Range<usize>,
}

impl Alternative {
	/// The names it bound: the bindings it covers.
	fn bindings<'a>(&self, context: &'a PatternContext) -> &'a [LocalIdx] {
		&context.bindings[self.bound.clone()]
	}
}

impl PatternContext {
	/// A `local` statement's pattern, which always matches: it holds no
	/// tests.
	pub(super) fn local() -> Self {
		Self {
			refutable: false,
			reported_refutable: false,
			bindings: SmallVec::new(),
			frames: smallvec![Frame {
				kind: FrameKind::Product,
				start: 0,
			}],
		}
	}

	/// A match arm's pattern.
	pub(super) fn arm() -> Self {
		Self {
			refutable: true,
			reported_refutable: false,
			bindings: SmallVec::new(),
			frames: smallvec![Frame {
				kind: FrameKind::Product,
				start: 0,
			}],
		}
	}

	/// Opens a frame: a product for the pattern or one alternative, the
	/// alternatives of a `|`.
	fn open(&mut self, kind: FrameKind) {
		let start = u32::try_from(self.bindings.len()).unwrap();
		self.frames.push(Frame { kind, start });
	}

	/// Closes the innermost frame, returning the range of `bindings` its
	/// names are in. The range, not a slice: the caller holds it while
	/// more names are bound, and the bindings may move.
	fn close(&mut self) -> Range<usize> {
		let frame = self.frames.pop().unwrap();
		usize::try_from(frame.start).unwrap()..self.bindings.len()
	}

	/// Records a binding in the frame being filled.
	fn record(&mut self, local: LocalIdx) {
		self.bindings.push(local);
	}

	/// The bindings of the frame at `at`. A frame covers what was bound in
	/// it, and in the frames that closed inside it; the frame above it,
	/// still open, is not yet its own.
	fn frame_bindings(&self, at: usize) -> &[LocalIdx] {
		let start = usize::try_from(self.frames[at].start).unwrap();
		let end = self
			.frames
			.get(at + 1)
			.map_or(self.bindings.len(), |above| {
				usize::try_from(above.start).unwrap()
			});
		&self.bindings[start..end]
	}
}

impl BodyBuilder<'_, '_> {
	/// Checks `pattern` against `expected`, declaring its bindings in the
	/// current scope.
	pub(super) fn check_pattern(
		&mut self,
		pattern: ast::PatId,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		let ast = self.ast();
		let span = ast.pattern_span(pattern);
		let expected = match ast.pattern(pattern) {
			ast::Pattern::Wildcard | ast::Pattern::Binding { .. } => {
				self.infer.resolve(&mut self.sema.types, expected)
			}
			_ => self.require_known_head(expected),
		};
		match ast.pattern(pattern) {
			ast::Pattern::Wildcard => {
				self.body
					.push_pattern(PatternKind::Wildcard, expected, span)
			}
			ast::Pattern::Binding { name, .. } => {
				let modifier = ast.pattern_modifier(pattern);
				let mode = BindingMode::from_ast(modifier.borrow());
				self.bind(
					name,
					modifier.mut_span(),
					mode,
					expected,
					span,
					context,
				)
			}
			ast::Pattern::Constant { path } => {
				self.check_value_path(ast.list(path), span, expected, context)
			}
			ast::Pattern::Literal(literal) => {
				self.check_literal(&literal, span, expected, context)
			}
			ast::Pattern::Or(alternatives) => {
				// The alternatives of a `|` bind the same names: the same
				// name in two of them is one local, which they share.
				context.open(FrameKind::Alternatives);
				let mut checked = Vec::with_capacity(alternatives.len());
				for &alternative in ast.list(alternatives) {
					context.open(FrameKind::Product);
					let pattern =
						self.check_pattern(alternative, expected, context);
					let bound = context.close();
					checked.push(Alternative { pattern, bound });
				}
				context.close();
				self.check_alternatives(context, &checked);
				let alternatives = self.body.push_patterns(
					checked.iter().map(|checked| checked.pattern),
				);
				self.body.push_pattern(
					PatternKind::Or(alternatives),
					expected,
					span,
				)
			}
			ast::Pattern::Destructure(destructure) => {
				self.check_destructure(destructure, span, expected, context)
			}
			ast::Pattern::Error => self.error_pattern(span, expected),
		}
	}

	/// Whether this position and subject permit a value test. Failure is
	/// separate from the subject type: callers still build an error pattern
	/// of that type, but do not diagnose its literal/value compatibility.
	/// A local's first test is reported once, without abandoning its siblings.
	fn check_pattern_test(
		&mut self,
		context: &mut PatternContext,
		span: TextSpan,
		expected: TypeIndex,
	) -> Result<(), ()> {
		if context.refutable {
			return self.check_pattern_equality(expected, span);
		}
		if !context.reported_refutable {
			context.reported_refutable = true;
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::RefutablePatternInLocal.code())
					.with_message("a `local` pattern cannot test a value")
					.with_label(
						Label::primary(self.scope.file_id, span)
							.with_message("this tests a value"),
					)
					.with_note(
						"a `local` always matches; test values with `match`",
					),
			);
		}
		Err(())
	}

	/// A constant or literal pattern compares the matched value with a known
	/// value, so the matched type must implement `Eq`. The solver answers for
	/// enums structurally: their repr is an `Integer` typeset member, so every
	/// enum has `Eq` without an explicit impl. Floats only have partial
	/// equality, and an aggregate needs its own `Eq` impl; bind those values
	/// with `_` or a name instead.
	fn check_pattern_equality(
		&mut self,
		ty: TypeIndex,
		span: TextSpan,
	) -> Result<(), ()> {
		if ty == TypeIndex::ERROR {
			return Err(());
		}
		let normalized = self.context().normalized(ty);
		match *self.sema.types.resolve(normalized) {
			// A literal or inference placeholder has its own diagnostic.
			Type::Error
			| Type::ConstInt
			| Type::ConstFloat
			| Type::ConstChar => return Ok(()),
			// Unplaced data has its own diagnostic too.
			Type::Slice { .. } | Type::Array { .. } => return Ok(()),
			_ => {}
		}
		let trait_index = self
			.sema
			.decls
			.intrinsics
			.eq
			.expect("the core must declare the `Eq` trait");
		match self.sema.find_trait_impl_query(
			self.builder.strings,
			self.assumption_env,
			normalized,
			trait_index,
		) {
			Ok(Some(_)) => Ok(()),
			Ok(None) => {
				self.report_pattern_eq_violation(ty, trait_index, span);
				Err(())
			}
			Err(SolverError::Overflow) => {
				let site = SourceSpan::new(self.scope.file_id, span);
				self.sema
					.diagnostics
					.push(self.sema.overflow_diagnostic(site));
				Err(())
			}
			Err(SolverError::Cycle(cycle)) => {
				let site = SourceSpan::new(self.scope.file_id, span);
				let diagnostic = self.sema.cycle_diagnostic(
					self.builder.strings,
					self.assumption_env,
					&cycle,
					site,
				);
				self.sema.diagnostics.push(diagnostic);
				Err(())
			}
			// Another construct owns the error or the answer is not final.
			Err(SolverError::Pending | SolverError::Poisoned) => Ok(()),
		}
	}

	/// Reports that a pattern test's type does not implement `Eq`.
	fn report_pattern_eq_violation(
		&mut self,
		ty: TypeIndex,
		trait_index: TraitIdx,
		span: TextSpan,
	) {
		let name = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(ty)
			.to_string();
		let trait_name = self
			.builder
			.strings
			.resolve(self.sema.decls.name(trait_index).inner)
			.unwrap()
			.to_string();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TraitBoundViolation.code())
				.with_message(format!(
					"the trait bound `{name}: {trait_name}` is not satisfied"
				))
				.with_label(
					Label::primary(self.scope.file_id, span).with_message(
						format!(
							"the trait `{trait_name}` is not implemented for `{name}`"
						),
					),
				)
				.with_note(
					"a `match` value pattern requires type to implement `Eq`",
				),
		);
	}

	/// A binding: a local of the matched part's type.
	fn bind(
		&mut self,
		name: Spanned<SymbolU32>,
		mut_span: Option<TextSpan>,
		mode: BindingMode,
		expected: TypeIndex,
		span: TextSpan,
		context: &mut PatternContext,
	) -> PatIdx {
		// A name bound in a product names a different value each time: the
		// same name twice is a mistake. A name bound in the alternatives of
		// a `|` names the same value, seen two ways: it is one local, bound
		// the same way and of the same type in both.
		let mut product = None;
		let mut alternatives = None;
		for (at, frame) in context.frames.iter().enumerate() {
			match frame.kind {
				FrameKind::Product => {
					if product.is_none() {
						product = self.frame_binding(context, at, name.inner);
					}
				}
				FrameKind::Alternatives => {
					if alternatives.is_none() {
						alternatives =
							self.frame_binding(context, at, name.inner);
					}
				}
			}
		}
		if let Some(first) = product {
			let text = self.builder.strings.resolve(name.inner).unwrap();
			let first_span = self.body.local(first).name.span;
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::DuplicatePatternBinding.code())
					.with_message(format!(
						"`{text}` is bound more than once in the same pattern"
					))
					.with_label(Label::primary(self.scope.file_id, name.span))
					.with_label(
						Label::secondary(self.scope.file_id, first_span)
							.with_message("first bound here"),
					),
			);
		}
		let local = match alternatives {
			Some(local) => {
				// One local, bound in two alternatives: it must be bound the
				// same way, and have the same type, in both.
				let bound = *self.body.local(local);
				if bound.mut_span.is_some() != mut_span.is_some()
					|| bound.mode != mode
				{
					let text =
						self.builder.strings.resolve(name.inner).unwrap();
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::InconsistentPatternBinding
									.code(),
							)
							.with_message(format!(
								"variable `{text}` is bound inconsistently across \
								 alternatives separated by `|`"
							))
							.with_label(
								Label::primary(self.scope.file_id, span)
									.with_message("bound differently here"),
							)
							.with_label(
								Label::secondary(
									self.scope.file_id,
									bound.name.span,
								)
								.with_message("first bound here"),
							),
					);
				}
				if bound.ty != expected
					&& bound.ty != TypeIndex::ERROR
					&& expected != TypeIndex::ERROR
				{
					let diagnostic = self.binding_mismatch(
						bound.ty,
						expected,
						span,
						bound.name.span,
					);
					self.sema.diagnostics.push(diagnostic);
				}
				local
			}
			None => self.declare_local(name, expected, mut_span, mode),
		};
		context.record(local);
		self.body
			.push_pattern(PatternKind::Bind(local), expected, span)
	}

	/// The local a frame binds for a name, if it binds one.
	fn frame_binding(
		&self,
		context: &PatternContext,
		at: usize,
		name: SymbolU32,
	) -> Option<LocalIdx> {
		context
			.frame_bindings(at)
			.iter()
			.copied()
			.find(|&local| self.body.local(local).name.inner == name)
	}

	/// The local an alternative binds for a name, if it binds one.
	fn alternative_binding(
		&self,
		context: &PatternContext,
		alternative: &Alternative,
		name: SymbolU32,
	) -> Option<LocalIdx> {
		alternative
			.bindings(context)
			.iter()
			.copied()
			.find(|&local| self.body.local(local).name.inner == name)
	}

	/// Every alternative of a `|` must bind the same names: a name one of
	/// them binds and another does not is bound only sometimes.
	fn check_alternatives(
		&mut self,
		context: &PatternContext,
		alternatives: &[Alternative],
	) {
		// The names the alternatives bind, and the local each is bound to:
		// the first binding of a name is the one that counts.
		let mut names: Vec<(SymbolU32, LocalIdx)> = Vec::new();
		for alternative in alternatives {
			for local in alternative.bindings(context).iter().copied() {
				let name = self.body.local(local).name.inner;
				if !names.iter().copied().any(|(bound, _)| bound == name) {
					names.push((name, local));
				}
			}
		}
		for (name, local) in names {
			// An alternative that does not bind it: the name is bound only
			// sometimes.
			let mut missing = false;
			for alternative in alternatives {
				if self
					.alternative_binding(context, alternative, name)
					.is_none()
				{
					missing = true;
					break;
				}
			}
			if !missing {
				continue;
			}
			let text = self.builder.strings.resolve(name).unwrap();
			let bound_span = self.body.local(local).name.span;
			let mut diagnostic = Diagnostic::error()
				.with_code(DiagnosticCode::NotBoundInAllAlternatives.code())
				.with_message(format!(
					"variable `{text}` is not bound in all patterns"
				))
				.with_label(
					Label::primary(self.scope.file_id, bound_span)
						.with_message("not bound in all patterns"),
				);
			for alternative in alternatives {
				if self
					.alternative_binding(context, alternative, name)
					.is_none()
				{
					let span = self.body.pattern_span(alternative.pattern);
					diagnostic = diagnostic.with_label(
						Label::secondary(self.scope.file_id, span)
							.with_message(format!(
								"pattern doesn't bind `{text}`"
							)),
					);
				}
			}
			self.sema.diagnostics.push(diagnostic);
		}
	}

	/// A binding of one type in an alternative and another in the next.
	fn binding_mismatch(
		&self,
		expected: TypeIndex,
		found: TypeIndex,
		span: TextSpan,
		first: TextSpan,
	) -> Diagnostic<FileId> {
		let formatter = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env);
		Diagnostic::error()
			.with_code(DiagnosticCode::TypeMistmatch.code())
			.with_message("type mismatch")
			.with_label(Label::primary(self.scope.file_id, span).with_message(
				format!(
					"expected `{}`, found `{}`",
					formatter.display_type(expected),
					formatter.display_type(found)
				),
			))
			.with_label(
				Label::secondary(self.scope.file_id, first).with_message(
					format!(
						"first introduced with type `{}` here",
						formatter.display_type(expected)
					),
				),
			)
			.with_note(
				"in the same arm, a binding must have the same type in all \
				 alternatives",
			)
	}

	/// A tuple or struct pattern, with one child per element or field.
	fn check_destructure(
		&mut self,
		destructure: ast::Destructure,
		span: TextSpan,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		let ast = self.ast();
		match destructure {
			// A tuple of one is its element: `(p,)` and `(p)` are `p`.
			ast::Destructure::Tuple { elements }
				if let [ast::PatternElement::Pattern(pattern)] =
					*ast.list(elements) =>
			{
				self.check_pattern(pattern, expected, context)
			}
			ast::Destructure::Tuple { elements } => {
				self.check_tuple(elements, span, expected, context)
			}
			ast::Destructure::Struct { path, elements } => {
				let Some((owner, ty, types)) =
					self.pattern_owner(ast.list(path), span, expected)
				else {
					return self
						.check_poisoned(elements, span, expected, context);
				};
				let Some(fields) = self
					.check_field_list(elements, owner, &types, span, context)
				else {
					return self.error_pattern(span, expected);
				};
				self.push_fields_pattern(owner, fields, ty, span)
			}
			ast::Destructure::NamedStruct { path, fields, .. } => {
				let Some((owner, ty, types)) =
					self.pattern_owner(ast.list(path), span, expected)
				else {
					for item in ast.list(fields) {
						if let ast::PatternFieldItem::Field(field) = item {
							self.check_field(field, TypeIndex::ERROR, context);
						}
					}
					return self.error_pattern(span, expected);
				};
				let Some(children) =
					self.check_fields(fields, owner, &types, span, context)
				else {
					return self.error_pattern(span, expected);
				};
				let fields = self.fields_value(children, &types, span);
				self.push_fields_pattern(owner, fields, ty, span)
			}
		}
	}

	/// `Name(fields)`, of type `ty`. An enum's fields are its repr, which
	/// matches whatever variant the value is, so a test inside one (a
	/// literal, a constant, alternatives) is reported, and the pattern is
	/// then the error pattern: naming the variant is how a value is tested.
	fn push_fields_pattern(
		&mut self,
		owner: FieldOwner,
		fields: PatIdx,
		ty: TypeIndex,
		span: TextSpan,
	) -> PatIdx {
		if let FieldOwner::Enum(_) = owner
			&& let Some(test) = self.first_test(fields)
		{
			let name = self.owner_name(owner);
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::TestInEnumRepr.code())
					.with_message(format!(
						"the repr of enum `{name}` is matched by a binding or \
						 `_` only"
					))
					.with_label(
						Label::primary(
							self.scope.file_id,
							self.body.pattern_span(test),
						)
						.with_message("this tests a value"),
					)
					.with_note(format!(
						"its value is always one of the variants; to test \
						 which, name the variant: `{name}::Variant`"
					)),
			);
			return self.error_pattern(span, ty);
		}
		self.body
			.push_pattern(PatternKind::Fields { owner, fields }, ty, span)
	}

	/// The first test in `pattern`, which otherwise matches every value.
	fn first_test(&self, pattern: PatIdx) -> Option<PatIdx> {
		match self.body.pattern(pattern) {
			PatternKind::Wildcard
			| PatternKind::Bind(_)
			| PatternKind::Error => None,
			PatternKind::Tuple(children) => self
				.body
				.patterns(children)
				.iter()
				.find_map(|&child| self.first_test(child)),
			PatternKind::Fields { fields, .. } => self.first_test(fields),
			PatternKind::Int(_)
			| PatternKind::Char(_)
			| PatternKind::Constant { .. }
			| PatternKind::AbstractConstant { .. }
			| PatternKind::Or(_) => Some(pattern),
		}
	}

	/// The written name of a struct or an enum, for a diagnostic.
	fn owner_name(&self, owner: FieldOwner) -> &str {
		let decls = &self.sema.decls;
		self.builder
			.strings
			.resolve(decls.item(owner.loc(decls)).name.inner)
			.unwrap()
	}

	/// `(a, b)` against `expected`, with one child per element.
	fn check_tuple(
		&mut self,
		elements: ast::List<ast::PatternElement>,
		span: TextSpan,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		let types: SmallVec<[TypeIndex; 4]> = match *self
			.sema
			.types
			.resolve(expected)
		{
			Type::Tuple { elements } => self.sema.types.list(elements).into(),
			_ => {
				if expected != TypeIndex::ERROR {
					self.report_pattern_mismatch(expected, "a tuple", span);
				}
				return self.check_poisoned(elements, span, expected, context);
			}
		};
		let Some(children) =
			self.check_elements(elements, &types, span, context, None)
		else {
			return self.error_pattern(span, expected);
		};
		let children = self.body.push_patterns(children);
		self.body
			.push_pattern(PatternKind::Tuple(children), expected, span)
	}

	/// `Name(...)`: the written list as one value of the struct's fields, as
	/// a construction gives them. One pattern for several fields (or none)
	/// matches them all as a tuple (`P(p)`); several for a lone field whose
	/// type is a tuple match that tuple (`W(a, b)`); otherwise each gives
	/// one field. `None` when the counts cannot fit (reported).
	fn check_field_list(
		&mut self,
		elements: ast::List<ast::PatternElement>,
		owner: FieldOwner,
		types: &[TypeIndex],
		span: TextSpan,
		context: &mut PatternContext,
	) -> Option<PatIdx> {
		let written = self.ast().list(elements);
		let lone_tuple_field = matches!(
			types,
			&[field] if matches!(self.sema.types.resolve(field), Type::Tuple { .. })
		);
		let (patterns, rest) = written_positions(written);
		match FieldListShape::of(patterns, rest, lone_tuple_field) {
			FieldListShape::Whole => {
				let [ast::PatternElement::Pattern(pattern)] = *written else {
					unreachable!("a whole list is one pattern");
				};
				let ty = self.sema.types.intern_tuple(types);
				Some(self.check_pattern(pattern, ty, context))
			}
			FieldListShape::LoneTuple => {
				Some(self.check_tuple(elements, span, types[0], context))
			}
			FieldListShape::PerField => {
				let children = self.check_elements(
					elements,
					types,
					span,
					context,
					Some(owner),
				)?;
				Some(self.fields_value(children, types, span))
			}
		}
	}

	/// One child per field as the value of them all: the child itself for a
	/// lone field, else a tuple of them.
	fn fields_value(
		&mut self,
		children: Vec<PatIdx>,
		types: &[TypeIndex],
		span: TextSpan,
	) -> PatIdx {
		if let [child] = *children {
			return child;
		}
		let ty = self.sema.types.intern_tuple(types);
		let children = self.body.push_patterns(children);
		self.body
			.push_pattern(PatternKind::Tuple(children), ty, span)
	}

	/// The children of a positional list against `types`, a tuple's elements
	/// or a struct's fields: the written ones before the first `..` take the
	/// first types, those after it the last, and `..` covers what is between.
	/// `None` when the counts cannot fit (reported, every child still checked).
	fn check_elements(
		&mut self,
		elements: ast::List<ast::PatternElement>,
		types: &[TypeIndex],
		span: TextSpan,
		context: &mut PatternContext,
		owner: Option<FieldOwner>,
	) -> Option<Vec<PatIdx>> {
		let mut rest: Option<(usize, TextSpan)> = None;
		let mut written: Vec<ast::PatId> = Vec::new();
		for &item in self.ast().list(elements) {
			match item {
				ast::PatternElement::Pattern(pattern) => written.push(pattern),
				ast::PatternElement::Rest(at) => {
					let at = ast::rest_span(at);
					match rest {
						Some((_, first)) => {
							self.report_duplicate_rest(at, first)
						}
						None => rest = Some((written.len(), at)),
					}
				}
			}
		}
		let count = types.len();
		let Some(gap) = positional_pattern_gap(
			written.len(),
			rest.map(|(at, _)| at),
			count,
		) else {
			self.report_element_count(
				count,
				written.len(),
				rest.is_some(),
				span,
				owner,
			);
			for pattern in written {
				self.check_pattern(pattern, TypeIndex::ERROR, context);
			}
			return None;
		};
		let before = gap.start;
		let after = count - gap.end;
		let mut children = Vec::with_capacity(count);
		for (at, &pattern) in written[..before].iter().enumerate() {
			children.push(self.check_pattern(pattern, types[at], context));
		}
		if let Some((_, rest_span)) = rest {
			for &ty in &types[gap] {
				children.push(self.body.push_pattern(
					PatternKind::Wildcard,
					ty,
					rest_span,
				));
			}
		}
		for (at, &pattern) in written[before..].iter().enumerate() {
			let ty = types[count - after + at];
			children.push(self.check_pattern(pattern, ty, context));
		}
		Some(children)
	}

	/// The children of `Name({ x, y: pat, .. })`, one per field in
	/// declaration order. A field not named is covered by `..`; without one
	/// it is reported and matched as `_`. An owner with a field name the
	/// parser reported missing is not matched by name: its fields are
	/// checked against nothing, and nothing more is reported.
	fn check_fields(
		&mut self,
		fields: ast::List<ast::PatternFieldItem>,
		owner: FieldOwner,
		types: &[TypeIndex],
		span: TextSpan,
		context: &mut PatternContext,
	) -> Option<Vec<PatIdx>> {
		let range = owner.fields(&self.sema.decls);
		if !self.sema.decls.fields.is_fully_named(range) {
			for item in self.ast().list(fields) {
				if let ast::PatternFieldItem::Field(field) = item {
					self.check_field(field, TypeIndex::ERROR, context);
				}
			}
			return None;
		}
		let mut rest: Option<TextSpan> = None;
		let mut given: Vec<Option<(PatIdx, TextSpan)>> =
			vec![None; types.len()];
		for item in self.ast().list(fields) {
			let field = match item {
				ast::PatternFieldItem::Rest(at) => {
					let at = ast::rest_span(*at);
					match rest {
						Some(first) => self.report_duplicate_rest(at, first),
						None => rest = Some(at),
					}
					continue;
				}
				ast::PatternFieldItem::Field(field) => field,
			};
			let name = field.name;
			let Some(index) = self.sema.decls.fields.lookup(range, name.inner)
			else {
				let (noun, owner_name) = (owner.noun(), self.owner_name(owner));
				let field_name =
					self.builder.strings.resolve(name.inner).unwrap();
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::UnknownStructField.code())
						.with_message(format!(
							"no such field `{field_name}` in {noun} \
							 `{owner_name}`"
						))
						.with_label(
							SourceSpan::new(self.scope.file_id, name.span)
								.primary_label(),
						),
				);
				self.check_field(field, TypeIndex::ERROR, context);
				continue;
			};
			self.sema.resolutions.record(
				Site::Name(SourceSpan::new(self.scope.file_id, name.span)),
				Reference::Field {
					owner,
					field: index,
				},
			);
			let at = usize::from(index);
			if let Some((_, first)) = given[at] {
				let field_name =
					self.builder.strings.resolve(name.inner).unwrap();
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::DuplicateStructFieldInit.code(),
						)
						.with_message(format!(
							"field `{field_name}` matched more than once"
						))
						.with_label(Label::primary(
							self.scope.file_id,
							name.span,
						))
						.with_label(
							Label::secondary(self.scope.file_id, first)
								.with_message("first matched here"),
						),
				);
				self.check_field(field, TypeIndex::ERROR, context);
				continue;
			}
			let child = self.check_field(field, types[at], context);
			given[at] = Some((child, name.span));
		}
		if rest.is_none() {
			let missing: Vec<String> = given
				.iter()
				.enumerate()
				.filter(|(_, given)| given.is_none())
				.map(|(at, _)| {
					let name = self.sema.decls.fields.names(range)[at].unwrap();
					format!("`{}`", self.builder.strings.resolve(name).unwrap())
				})
				.collect();
			if !missing.is_empty() {
				let owner_name = self.owner_name(owner);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::MissingStructFields.code())
						.with_message(format!(
							"pattern does not mention field{} {}",
							if missing.len() == 1 { "" } else { "s" },
							missing.join(", ")
						))
						.with_label(Label::primary(self.scope.file_id, span))
						.with_note(format!(
							"write `..` to match the rest of `{owner_name}`"
						)),
				);
			}
		}
		let rest_span = rest.unwrap_or(span);
		let children = given
			.into_iter()
			.zip(types)
			.map(|(given, &ty)| match given {
				Some((child, _)) => child,
				None => {
					self.body.push_pattern(PatternKind::Wildcard, ty, rest_span)
				}
			})
			.collect();
		Some(children)
	}

	/// `[mut] x`, `[mut] x as alias`, or `x = pat` in a named struct pattern,
	/// against the field's type.
	fn check_field(
		&mut self,
		field: &ast::PatternField,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		match field.kind {
			ast::PatternFieldKind::Binding { mut_at, alias } => {
				let binding = alias.unwrap_or(field.name);
				let mut_span = mut_at.map(|start| Keyword::Mut.span_at(start));
				let span = TextSpan::new(field.start(), binding.span.end);
				self.bind(
					binding,
					mut_span,
					BindingMode::Owned,
					expected,
					span,
					context,
				)
			}
			ast::PatternFieldKind::Pattern(pattern) => {
				if let ast::Pattern::Binding { modifier, name } =
					self.ast().pattern(pattern)
				{
					let field_name =
						self.builder.strings.resolve(field.name.inner).unwrap();
					let alias_name =
						self.builder.strings.resolve(name.inner).unwrap();
					let prefix = match modifier {
						ast::ModifierKind::None => "",
						ast::ModifierKind::Mut => "mut ",
						ast::ModifierKind::Shared => "&",
						ast::ModifierKind::Exclusive => "&mut ",
					};
					let pat_span = self.ast().pattern_span(pattern);
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(
								DiagnosticCode::InvalidMatchPattern.code(),
							)
							.with_message(format!(
								"use `{prefix}{field_name} as {alias_name}` \
								 to bind field `{field_name}` under another \
								 name"
							))
							.with_label(Label::primary(
								self.scope.file_id,
								pat_span,
							))
							.with_note(format!(
								"write `{field_name} = const {alias_name}` \
								 to match a constant"
							)),
					);
				}
				self.check_pattern(pattern, expected, context)
			}
		}
	}

	/// The struct or enum a pattern of fields names, its type as matched
	/// (the expected type, which must be that type), and its fields' types.
	/// `None` when the path names neither, or the expected type is not it
	/// (reported).
	fn pattern_owner(
		&mut self,
		path: &[ast::PathSegment],
		span: TextSpan,
		expected: TypeIndex,
	) -> Option<(FieldOwner, TypeIndex, Vec<TypeIndex>)> {
		let segment = path.last().unwrap();
		if let [segment] = path
			&& segment.ident.inner == Keyword::SelfPascal.symbol()
		{
			let Some(target) = self.impl_self_target(segment) else {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::InvalidMatchPattern.code())
						.with_message("`Self` names no struct or enum here")
						.with_label(Label::primary(
							self.scope.file_id,
							segment.ident.span,
						)),
				);
				return None;
			};
			return self.pattern_type_owner(target, segment, span, expected);
		}
		let (struct_index, written) = {
			let walk = match self.resolve_value_path(path) {
				ValuePath::Item(walk) => walk,
				ValuePath::Member(member_path) => {
					return match self.select_member(&member_path) {
						Some(Member::Type { ty, .. }) => {
							self.pattern_type_owner(ty, segment, span, expected)
						}
						Some(_) => {
							self.report_not_a_struct(
								"an associated item",
								span,
							);
							None
						}
						None => None,
					};
				}
			};
			let key = walk.target.loc()?;
			let kind = key.symbol_kind(&self.sema.decls);
			if let DeclKind::Enum(enum_index) = kind {
				if let PathTarget::Inaccessible(key) = walk.target {
					self.sema.diagnostics.push(report_private_identifier(
						&self.sema.decls.namespaces,
						self.builder.strings,
						segment.ident.inner,
						SourceSpan::new(self.scope.file_id, segment.ident.span),
						Some(key),
					));
				}
				return self
					.pattern_enum(enum_index, path, segment, span, expected);
			}
			if matches!(kind, DeclKind::TypeAlias(_) | DeclKind::PackageType(_))
			{
				if let PathTarget::Inaccessible(key) = walk.target {
					self.sema.diagnostics.push(report_private_identifier(
						&self.sema.decls.namespaces,
						self.builder.strings,
						segment.ident.inner,
						SourceSpan::new(self.scope.file_id, segment.ident.span),
						Some(key),
					));
				}
				let instances = crate::tir::paths::collect_package_instances(
					&self.sema.decls,
					self.scope.namespace,
					path,
				);
				let ty = self.builder.resolve_named_type(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					key,
					&instances,
					segment,
					&mut InferPolicy::Infer(&mut self.infer),
					OmittedTypeArgs::Inferred,
				);
				return self.pattern_type_owner(ty, segment, span, expected);
			}
			let DeclKind::Struct(struct_index) = kind else {
				self.report_not_a_struct(&format!("a {}", kind.noun()), span);
				return None;
			};
			if matches!(walk.target, PathTarget::Inaccessible(_))
				|| !self.constructor_accessible(struct_index)
			{
				let diagnostic = self.report_private_constructor(
					struct_index,
					Some(key),
					segment,
				);
				self.sema.diagnostics.push(diagnostic);
			}
			let params =
				self.sema.structs[usize::from(struct_index)].generic_params;
			let own = self
				.sema
				.generic_frames
				.own_frame(params, GenericFrameOwner::Struct(struct_index));
			let pkg_args = self.sema.compose_path_package_args(
				self.scope.namespace,
				path,
				self.sema.decls.package_id(key),
			);
			let own_len = self.sema.generic_frames.params(own).len();
			let mut slots: SmallVec<[Option<TypeIndex>; INLINE_GENERIC_ARGS]> =
				(pkg_args.iter())
					.map(|&arg| Some(arg))
					.chain(std::iter::repeat_n(None, own_len))
					.collect();
			self.write_type_args(
				segment,
				own,
				GenericFrameOwner::Struct(struct_index),
				&mut slots,
			);
			let written: Box<[TypeIndex]> =
				self.fill_infer_vars(params, segment.ident.span, &slots);
			(struct_index, written)
		};
		self.pattern_struct_from_args(struct_index, &written, span, expected)
	}

	fn pattern_type_owner(
		&mut self,
		ty: TypeIndex,
		segment: &ast::PathSegment,
		span: TextSpan,
		expected: TypeIndex,
	) -> Option<(FieldOwner, TypeIndex, Vec<TypeIndex>)> {
		let ty = self.context().normalized(ty);
		match *self.sema.types.resolve(ty) {
			Type::Struct {
				struct_index,
				type_args,
			} => {
				if !self.constructor_accessible(struct_index) {
					let diagnostic = self.report_private_constructor(
						struct_index,
						None,
						segment,
					);
					self.sema.diagnostics.push(diagnostic);
				}
				let written: SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]> =
					self.sema.types.list(type_args).into();
				self.pattern_struct_from_args(
					struct_index,
					&written,
					span,
					expected,
				)
			}
			Type::Enum {
				enum_index,
				type_args,
			} => {
				let pkg_args: SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]> =
					self.sema.types.list(type_args).into();
				self.pattern_enum_from_args(
					enum_index, &pkg_args, segment, span, expected,
				)
			}
			Type::Error => None,
			_ => {
				let rendered = self
					.sema
					.type_formatter_in(
						self.builder.strings,
						self.assumption_env,
					)
					.display_type(ty);
				self.report_not_a_struct(&format!("type `{rendered}`"), span);
				None
			}
		}
	}

	fn pattern_struct_from_args(
		&mut self,
		struct_index: StructIdx,
		written: &[TypeIndex],
		span: TextSpan,
		expected: TypeIndex,
	) -> Option<(FieldOwner, TypeIndex, Vec<TypeIndex>)> {
		let named = self.sema.types.intern_struct(struct_index, written);
		let ty = if expected == TypeIndex::ERROR {
			self.infer.bind_to_error(&self.sema.types, named);
			TypeIndex::ERROR
		} else if self.sema.types.has_infer_var(named)
			|| self.sema.types.has_infer_var(expected)
		{
			let expected_norm = self.try_normalize(expected);
			let named_norm = self.try_normalize(named);
			if self
				.infer
				.unify(&self.sema.types, expected_norm, named_norm)
			{
				self.infer.resolve(&mut self.sema.types, expected_norm)
			} else {
				self.infer.bind_to_error(&self.sema.types, named);
				let expected_disp =
					self.infer.resolve(&mut self.sema.types, expected);
				let named_disp =
					self.infer.resolve(&mut self.sema.types, named);
				let diagnostic =
					self.context().mismatch_at(expected_disp, named_disp, span);
				self.sema.diagnostics.push(diagnostic);
				return None;
			}
		} else if expected == named {
			named
		} else {
			let diagnostic = self.context().mismatch_at(expected, named, span);
			self.sema.diagnostics.push(diagnostic);
			return None;
		};
		let type_args: SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]> =
			match *self.sema.types.resolve(ty) {
				Type::Struct { type_args, .. } => {
					self.sema.types.list(type_args).into()
				}
				_ => smallvec![TypeIndex::ERROR; written.len()],
			};
		let count = self.sema.structs[usize::from(struct_index)]
			.field_types()
			.len();
		let types = (0..count)
			.map(|field| {
				self.context().field_type(struct_index, &type_args, field)
			})
			.collect();
		Some((FieldOwner::Struct(struct_index), ty, types))
	}

	/// `pattern_owner` for an enum: its repr is read, so every field of it
	/// must be visible here (E2054, as for a field access).
	fn pattern_enum(
		&mut self,
		enum_index: EnumIdx,
		path: &[ast::PathSegment],
		segment: &ast::PathSegment,
		span: TextSpan,
		expected: TypeIndex,
	) -> Option<(FieldOwner, TypeIndex, Vec<TypeIndex>)> {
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
						.with_message("an enum takes no type arguments"),
					),
			);
		}
		let pkg_id = self
			.sema
			.decls
			.package_id(self.sema.decls.enums[usize::from(enum_index)].loc);
		let pkg_args = self.sema.compose_path_package_args(
			self.scope.namespace,
			path,
			pkg_id,
		);
		self.pattern_enum_from_args(
			enum_index, &pkg_args, segment, span, expected,
		)
	}

	fn pattern_enum_from_args(
		&mut self,
		enum_index: EnumIdx,
		pkg_args: &[TypeIndex],
		segment: &ast::PathSegment,
		span: TextSpan,
		expected: TypeIndex,
	) -> Option<(FieldOwner, TypeIndex, Vec<TypeIndex>)> {
		let owner = FieldOwner::Enum(enum_index);
		let range = owner.fields(&self.sema.decls);
		let hidden = (0..range.len()).any(|field| {
			!self.sema.field_accessible(
				owner,
				FieldIdx::new(field as u32),
				self.scope.namespace,
			)
		});
		if hidden {
			let name = self.owner_name(owner);
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::PrivateStructField.code())
					.with_message(format!(
						"the repr of enum `{name}` is private"
					))
					.with_label(
						Label::primary(self.scope.file_id, segment.ident.span)
							.with_message("private repr"),
					)
					.with_note(format!(
						"it is read where the enum's module is; make it \
						 `pub` to read it elsewhere: `enum {name}(pub ...)`"
					)),
			);
		}
		let pkg_id = self
			.sema
			.decls
			.package_id(self.sema.decls.enums[usize::from(enum_index)].loc);
		let pkg_frame = self.sema.package_frame(pkg_id);
		let named = self.sema.types.intern_enum(enum_index, pkg_args);
		let ty = if expected == TypeIndex::ERROR || expected == named {
			expected
		} else {
			let diagnostic = self.context().mismatch_at(expected, named, span);
			self.sema.diagnostics.push(diagnostic);
			return None;
		};
		let types = self
			.sema
			.types
			.list(self.sema.enums[usize::from(enum_index)].field_types)
			.to_vec();
		let types = if pkg_args.is_empty() {
			types
		} else {
			types
				.into_iter()
				.map(|t| self.sema.substitute_type(t, pkg_frame, pkg_args))
				.collect()
		};
		Some((owner, ty, types))
	}

	/// A literal, against the type it is compared with. An integer is stored
	/// as its bits in that type.
	fn check_literal(
		&mut self,
		literal: &ast::Literal,
		span: TextSpan,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		if self.check_pattern_test(context, span, expected).is_err() {
			return self.error_pattern(span, expected);
		}
		match *literal {
			ast::Literal::Int(value) => {
				self.check_int(value, false, span, expected)
			}
			ast::Literal::NegInt(value) => {
				self.check_int(value, true, span, expected)
			}
			ast::Literal::Char => {
				let integer = Integer::from_type(expected);
				if expected != TypeIndex::CHAR && integer.is_none() {
					self.report_pattern_mismatch(expected, "a character", span);
					return self.error_pattern(span, expected);
				}
				let source =
					&self.builder.files.get(self.scope.file_id).unwrap().source;
				match parse_char_literal(span.extract_str(source)) {
					Ok(value) => match integer {
						None => self.body.push_pattern(
							PatternKind::Char(value),
							expected,
							span,
						),
						Some(integer)
							if integer
								.contains(i128::from(u32::from(value))) =>
						{
							self.body.push_pattern(
								PatternKind::Int(u64::from(value)),
								expected,
								span,
							)
						}
						Some(_) => {
							let Err(NotRepresentable::Report(diagnostic)) =
								self.sema.check_representable(
									self.builder.strings,
									AssumptionEnvIdx::ROOT,
									expected,
									ExactValue::Char(value),
									Represented::Unnamed,
									SourceSpan::new(self.scope.file_id, span),
								)
							else {
								unreachable!(
									"an integer type holds a character or reports it"
								)
							};
							self.sema.diagnostics.push(diagnostic);
							self.error_pattern(span, expected)
						}
					},
					Err(error) => {
						self.sema.diagnostics.push(error.diagnostic(
							SourceSpan::new(self.scope.file_id, span),
						));
						self.error_pattern(span, expected)
					}
				}
			}
			ast::Literal::Float => {
				self.report_unmatchable_literal(
					span,
					"a float",
					"float equality is partial: `0.1 + 0.2` is not `0.3`, so \
					 a float has no single value to compare with",
				);
				self.error_pattern(span, expected)
			}
			ast::Literal::String => {
				self.report_unmatchable_literal(
					span,
					"a string",
					"a string has no equality to compare with",
				);
				self.error_pattern(span, expected)
			}
		}
	}

	/// An integer literal, against the type it is compared with. `negated` is
	/// the sign: a negative literal reaches one past the maximum, so `-128`
	/// is in range for an `i8` although `128` is not. The value is stored as
	/// its bits in that type.
	fn check_int(
		&mut self,
		magnitude: u64,
		negated: bool,
		span: TextSpan,
		expected: TypeIndex,
	) -> PatIdx {
		let Some(integer) = Integer::from_type(expected) else {
			self.report_pattern_mismatch(expected, "an integer", span);
			return self.error_pattern(span, expected);
		};
		let value = if negated {
			-i128::from(magnitude)
		} else {
			i128::from(magnitude)
		};
		if let Err(NotRepresentable::Report(diagnostic)) =
			self.sema.check_representable(
				self.builder.strings,
				AssumptionEnvIdx::ROOT,
				expected,
				ExactValue::Integer(value),
				Represented::Unnamed,
				SourceSpan::new(self.scope.file_id, span),
			) {
			self.sema.diagnostics.push(diagnostic);
			return self.error_pattern(span, expected);
		}
		let bits = if negated {
			magnitude.wrapping_neg()
		} else {
			magnitude
		};
		self.body.push_pattern(
			PatternKind::Int(bits & integer.mask()),
			expected,
			span,
		)
	}

	/// A value path, which names a constant: a variant, a free constant, or
	/// an associated one. Locals are never looked at.
	fn check_value_path(
		&mut self,
		segments: &[ast::PathSegment],
		span: TextSpan,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		let test = self.check_pattern_test(context, span, expected);
		// Even a rejected test resolves its name: navigation, missing-name
		// reports and notes about locals must survive diagnostic recovery.
		let found = self.resolve_pattern_constant(segments, span, expected);
		let (Ok(()), Some((kind, ty))) = (test, found) else {
			return self.error_pattern(span, expected);
		};
		if ty != TypeIndex::ERROR && ty != expected {
			let diagnostic = self.context().mismatch_at(expected, ty, span);
			self.sema.diagnostics.push(diagnostic);
			return self.error_pattern(span, expected);
		}
		self.body.push_pattern(kind, expected, span)
	}

	/// Resolve a constant independently of whether the surrounding pattern
	/// permits a test or the subject supports equality.
	fn resolve_pattern_constant(
		&mut self,
		segments: &[ast::PathSegment],
		span: TextSpan,
		expected: TypeIndex,
	) -> Option<(PatternKind, TypeIndex)> {
		match self.resolve_value_path(segments) {
			ValuePath::Item(walk) => {
				let Some(key) = walk.target.loc() else {
					self.note_local_not_constant(segments);
					return None;
				};
				let kind = key.symbol_kind(&self.sema.decls);
				if let PathTarget::Inaccessible(_) = walk.target {
					let segment = &segments[walk.stopped_at as usize];
					self.sema.diagnostics.push(report_private_identifier(
						&self.sema.decls.namespaces,
						self.builder.strings,
						segment.ident.inner,
						SourceSpan::new(self.scope.file_id, segment.ident.span),
						Some(key),
					));
				}
				match kind {
					DeclKind::Const(constant)
					| DeclKind::EnumVariant(constant) => {
						let target_pkg = self.sema.decls.package_id(key);
						let pkg_args = self.sema.compose_path_package_args(
							self.scope.namespace,
							segments,
							target_pkg,
						);
						let declared =
							self.sema.constants[usize::from(constant)].ty();
						let ty = self.sema.instantiate(declared, &pkg_args);
						let (ty, type_args) = if pkg_args.is_empty() {
							let env = self
								.sema
								.assumption_envs
								.normalized(declared.frame());
							let ty = self.context().normalized_in(ty, env);
							(ty, GenericArgs::EMPTY)
						} else {
							let ty = self.context().normalized(ty);
							let type_args = self
								.sema
								.generic_args
								.push(pkg_args.iter().map(|&arg| (arg, span)));
							(ty, type_args)
						};
						let kind = PatternKind::Constant {
							constant,
							type_args,
						};
						Some((kind, ty))
					}
					_ => {
						self.sema.diagnostics.push(
							Diagnostic::error()
								.with_code(
									DiagnosticCode::InvalidMatchPattern.code(),
								)
								.with_message(format!(
									"expected a constant, found {} `{}`",
									kind.noun(),
									self.builder
										.strings
										.resolve(
											segments
												.last()
												.unwrap()
												.ident
												.inner
										)
										.unwrap()
								))
								.with_label(Label::primary(
									self.scope.file_id,
									span,
								))
								.with_note("a pattern compares with constants"),
						);
						None
					}
				}
			}
			ValuePath::Member(path) => {
				match self.select_constant(path, Some(expected)) {
					Some((
						ExprKind::Const {
							constant,
							type_args,
						},
						ty,
					)) => Some((
						PatternKind::Constant {
							constant,
							type_args,
						},
						ty,
					)),
					Some((
						ExprKind::AbstractConst {
							constant,
							type_args,
						},
						ty,
					)) => Some((
						PatternKind::AbstractConstant {
							constant,
							type_args,
						},
						ty,
					)),
					_ => None,
				}
			}
		}
	}

	/// After a value path of one name found nothing: when a local of that
	/// name is in scope, a note on the report says why it was not used.
	fn note_local_not_constant(&mut self, segments: &[ast::PathSegment]) {
		let [segment] = segments else { return };
		if self.lookup_local(segment.ident.inner).is_none() {
			return;
		}
		let name = self.builder.strings.resolve(segment.ident.inner).unwrap();
		let note = format!(
			"`{name}` is a local; a pattern compares with constants, and \
			 `{name}` would bind a new one"
		);
		let site = std::ops::Range::from(segment.ident.span);
		if let Some(report) = self.sema.diagnostics.last_mut()
			&& report.labels.iter().any(|label| {
				label.file_id == self.scope.file_id && label.range == site
			}) {
			report.notes.push(note);
		}
	}

	/// The children of a pattern that matched nothing it could take apart,
	/// checked against `ERROR` so their bindings are still declared.
	fn check_poisoned(
		&mut self,
		elements: ast::List<ast::PatternElement>,
		span: TextSpan,
		expected: TypeIndex,
		context: &mut PatternContext,
	) -> PatIdx {
		for item in self.ast().list(elements) {
			if let ast::PatternElement::Pattern(pattern) = *item {
				self.check_pattern(pattern, TypeIndex::ERROR, context);
			}
		}
		self.error_pattern(span, expected)
	}

	fn error_pattern(&mut self, span: TextSpan, expected: TypeIndex) -> PatIdx {
		self.body.push_pattern(PatternKind::Error, expected, span)
	}

	/// A float has no single value to compare with, and a string has no
	/// equality at all, so neither can be matched.
	fn report_unmatchable_literal(
		&mut self,
		span: TextSpan,
		kind: &str,
		note: &str,
	) {
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::UnmatchableLiteral.code())
				.with_message(format!("{kind} cannot be matched"))
				.with_label(Label::primary(self.scope.file_id, span))
				.with_note(note),
		);
	}

	fn report_pattern_mismatch(
		&mut self,
		expected: TypeIndex,
		found: &str,
		span: TextSpan,
	) {
		let expected = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(expected);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TypeMistmatch.code())
				.with_message("type mismatch")
				.with_label(
					Label::primary(self.scope.file_id, span).with_message(
						format!("expected `{expected}`, found {found}"),
					),
				),
		);
	}

	fn report_not_a_struct(&mut self, found: &str, span: TextSpan) {
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::InvalidMatchPattern.code())
				.with_message(format!("expected a struct, found {found}"))
				.with_label(Label::primary(self.scope.file_id, span)),
		);
	}

	fn report_duplicate_rest(&mut self, span: TextSpan, first: TextSpan) {
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::DuplicateRestPattern.code())
				.with_message("`..` can only be used once per pattern")
				.with_label(Label::primary(self.scope.file_id, span))
				.with_label(
					Label::secondary(self.scope.file_id, first)
						.with_message("previously used here"),
				),
		);
	}

	fn report_element_count(
		&mut self,
		count: usize,
		written: usize,
		rest: bool,
		span: TextSpan,
		owner: Option<FieldOwner>,
	) {
		let plural = |n: usize| if n == 1 { "" } else { "s" };
		let (noun, owner) = match owner {
			Some(owner) => (
				"field",
				format!("{} `{}`", owner.noun(), self.owner_name(owner)),
			),
			None => ("element", "the tuple".to_string()),
		};
		let at_least = if rest { "at least " } else { "" };
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::ArgumentCountMismatch.code())
				.with_message(format!(
					"this pattern has {at_least}{written} {noun}{} but \
					 {owner} has {count}",
					plural(written)
				))
				.with_label(
					Label::primary(self.scope.file_id, span).with_message(
						format!("expected {count} {noun}{}", plural(count)),
					),
				),
		);
	}
}

impl Integer {
	/// The bits a value of this type occupies, as a mask over a `u64`.
	pub(super) fn mask(self) -> u64 {
		if self.is_signed() {
			(self.max() << 1) | 1
		} else {
			self.max()
		}
	}
}

impl Semantics {
	/// The names a struct pattern with braces, `Name({ .. })`, can give
	/// after a path that means `owner`, with the field each names, in
	/// declaration order, as the checker matches them (`pattern_owner`,
	/// `check_fields`): a struct's fields or an enum's repr (named directly,
	/// through `Self`, or through an alias). Nothing for an owner with an
	/// unnamed field, which is matched by position only, or for a path naming
	/// neither.
	pub fn pattern_field_names(
		&self,
		owner: Definition,
	) -> Vec<(SymbolU32, Definition)> {
		let Some(owner) = self.field_owner_of(owner) else {
			return Vec::new();
		};
		let fields = owner.fields(&self.decls);
		if !self.decls.fields.is_fully_named(fields) {
			return Vec::new();
		}
		let mut found = Vec::new();
		for (at, name) in self.decls.fields.names(fields).iter().enumerate() {
			let field = FieldIdx::new(at as u32);
			if let Some(name) = *name
				&& self.decls.fields.lookup(fields, name) == Some(field)
			{
				found.push((name, Definition::Field { owner, field }));
			}
		}
		found
	}
}

#[cfg(test)]
mod tests {
	use super::{FieldListShape, positional_pattern_gap};

	#[test]
	fn a_field_list_is_whole_before_it_is_a_lone_tuple() {
		use FieldListShape::*;
		for (written, rest, lone, shape) in [
			(1, None, false, Whole),
			(1, None, true, Whole),
			(0, Some(0), true, LoneTuple),
			(1, Some(1), false, PerField),
			(2, None, true, LoneTuple),
			(2, None, false, PerField),
			(0, None, false, PerField),
		] {
			assert_eq!(FieldListShape::of(written, rest, lone), shape);
		}
	}

	#[test]
	fn positional_gap_covers_exactly_the_omitted_elements() {
		for (written, rest, count, gap) in [
			(0, None, 0, 0..0),
			(3, None, 3, 3..3),
			(0, Some(0), 3, 0..3),
			(2, Some(0), 4, 0..2),
			(2, Some(1), 4, 1..3),
			(2, Some(2), 4, 2..4),
			(3, Some(1), 3, 1..1),
		] {
			assert_eq!(positional_pattern_gap(written, rest, count), Some(gap));
		}
	}

	#[test]
	fn positional_gap_rejects_bad_counts_and_rest_positions() {
		for (written, rest, count) in
			[(2, None, 3), (4, None, 3), (4, Some(1), 3), (2, Some(3), 4)]
		{
			assert_eq!(positional_pattern_gap(written, rest, count), None);
		}
	}
}
