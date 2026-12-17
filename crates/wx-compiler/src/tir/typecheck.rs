//! Expression checking: lowers written expressions into a `Body`, with every
//! node typed. One checker for every expression, whatever owns it: a
//! constant's or global's initializer, or a function's block.
//!
//! Blocks, locals and control flow are in `blocks`, patterns in `patterns`,
//! places and assignment in `places`, function calls in `calls`. A form the
//! checker does not cover yet is reported once (`Unsupported`) and
//! checked as an error node.
//!
//! Operators are checked through their trait (`OperatorTraits`): the trait
//! decides whether the operator applies to a type. The node built for it is a
//! `PrimitiveBinary`/`PrimitiveUnary` on a primitive scalar, and a call of the
//! impl's method (`Call`) or the trait's declaration (`AbstractCall`) otherwise.
//!
//! Untyped literals keep the pseudo-types `Integer`/`Float`/`String` until
//! context gives them one (`coerce`), which rewrites the subtree in place. A
//! string literal becomes a shared byte slice, a shared byte array of its
//! length or a shared core `String`, in the memory its context names.
//!
//! A struct's name is a value only to be called: calling it constructs the
//! struct (`StructConstructor`). It is not a function, and naming it without a call is
//! an error. A generic struct's type arguments are learned within the call,
//! from what is written on its name, the expected type and the fields' values
//! (`TypeInterner::meet`/`learn`); what none of them gives needs an
//! annotation.

mod blocks;
mod calls;
mod decide;
mod exhaustiveness;
mod infer;
mod members;
mod patterns;
mod places;

pub(super) use infer::InferVarOrigin;
pub use infer::InferenceTable;
pub use patterns::{FieldListShape, positional_pattern_gap};

use calls::{CallTarget, Callee, GivenArgument, GivenArguments};
use infer::{InferVarInfo, PendingCheck};
use members::{MemberPath, RootedPath};

use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use codespan_reporting::diagnostic::{Diagnostic, Label};
use string_interner::symbol::SymbolU32;

use super::body::{
	Body, BodyOwner, ElementOrder, ExprIdx, ExprKind, ExprObligation,
	ExprRange, LocalIdx, Obligations, ScopeIdx, ScopeKind, TargetIdx,
	TargetKind,
};
use super::clauses::AssumptionEnvIdx;
use super::decls::{
	ConstIdx, DeclKind, EnumIdx, FunctionIdx, ItemLoc, MemberKind, StructIdx,
	Visibility,
};
use super::imports::report_private_identifier;
use super::literals::{
	ConcreteTypes, ExactValue, Integer, NotRepresentable, Represented,
	allows_unary, parse_char_literal, unescape_string_literal,
};
use super::members::{TraitImplLookup, TraitMemberSelection};
use super::numbers::NumberError;
use super::obligations::{BoundRequirements, TypeObligation};
use super::operators::{
	OperatorMethod, is_comparison, is_primitive_binary, is_primitive_unary,
};
use super::paths::{PathResolver, PathTarget, PathWalk};
use super::resolutions::{Reference, Site};
use super::satisfaction::{
	OmittedTypeArgs, TypeArgsNotAllowedOn, bound_type_args,
	report_type_args_not_allowed,
};
use super::signatures::{
	InferPolicy, LexicalScope, Semantics, SemanticsBuilder,
};
use super::solver::{NormalizationDepth, RewriteMode, SolverError};
use super::types::{
	GenericArgs, GenericFrameIdx, GenericFrameOwner, INLINE_GENERIC_ARGS,
	ImplKind, ParamKind, Type, TypeIndex, learn_slot,
};
use crate::ast::{
	self, AST, ArgumentList, BinaryOp, Keyword, Spanned, StringInterner,
	UnaryOp,
};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextSpan};
use crate::vfs::FileId;

/// A body in the scope it is written in: what is valid on it whatever wrote
/// it. It normalizes, compares, reports, checks usefulness and decides what
/// building left open, and knows nothing about syntax.
pub(super) struct BodyContext<'a> {
	sema: &'a mut Semantics,
	strings: &'a StringInterner,
	body: &'a mut Body,
	/// Where the expressions are written. Its type scope is the root for a
	/// free constant, the impl's or trait's `Self` scope for an associated one,
	/// the function's own for a function's block.
	scope: LexicalScope,
	/// What the body may assume: its frame's normalized env, or its written
	/// env for a constant body built before any env is normalized.
	assumption_env: AssumptionEnvIdx,
	/// Live inference table while checking a body, so diagnostics can name
	/// unresolved inference variables (`L` / `_`) instead of `?0`.
	infer: Option<&'a InferenceTable>,
}

/// Reusable per-body scratch buffers owned by [`SemanticsBuilder`] and
/// recycled across every body checked in a compilation.
#[derive(Default)]
pub(super) struct BodyScratch {
	open_targets: Vec<OpenTarget>,
	lookup: FxHashMap<(ScopeIdx, SymbolU32), LocalIdx>,
	scope_types: Vec<ScopeType>,
	pending_checks: Vec<PendingCheck>,
	obligations: Obligations,
}

impl BodyScratch {
	pub(super) fn recycle_obligations(&mut self, mut obligations: Obligations) {
		obligations.clear();
		self.obligations = obligations;
	}
}

/// Builds the expressions of one definition into a `Body` from its written
/// syntax. What is valid on the body whatever wrote it is its `BodyContext`'s.
pub(super) struct BodyBuilder<'a, 'ast> {
	sema: &'a mut Semantics,
	/// What lowers the written types and paths the body names.
	builder: &'a mut SemanticsBuilder<'ast>,
	body: Body,
	/// What lowering the body's types and expressions left to decide.
	obligations: Obligations,
	/// Where the expressions are written (`BodyContext::scope`).
	scope: LexicalScope,
	/// What the body may assume (`BodyContext::assumption_env`).
	assumption_env: AssumptionEnvIdx,
	owner: BodyOwner,
	/// The block scope being checked.
	current: ScopeIdx,
	/// The loops and `block`s being checked, innermost last: what a jump
	/// inside them can name.
	open_targets: Vec<OpenTarget>,
	/// The locals each scope declares, by name. A name is looked up in the
	/// current scope, then in each enclosing one; a later declaration of the
	/// same name in one scope replaces the entry, which shadows the earlier.
	lookup: FxHashMap<(ScopeIdx, SymbolU32), LocalIdx>,
	/// What each scope's value is checked against, index-aligned with the
	/// body's scopes.
	scope_types: Vec<ScopeType>,
	/// Function-scoped inference variables and their union-find table.
	/// Moved onto `Body` once settled in `finish()`.
	infer: InferenceTable,
	/// Checks that met an unresolved `InferVar` and wait until `finish()`.
	pending_checks: Vec<PendingCheck>,
}

/// Whether a local a name finds can be used where the name is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalReach {
	Visible,
	/// Declared outside the static data the name is written in.
	BehindStatic,
}

/// Whether two types are equal once some facts have rewritten them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeEquality {
	Equal,
	Diff,
	/// A constant left as written decides it.
	NeedsValues,
}

/// A loop or `block` being checked: what a jump inside it needs of it, and
/// what its `JumpTarget` is made of once its node is built.
#[derive(Clone, Copy)]
struct OpenTarget {
	index: TargetIdx,
	kind: TargetKind,
	label: Option<Spanned<SymbolU32>>,
	scope: ScopeIdx,
}

/// The type a scope's value is held to while its block is checked.
#[derive(Clone, Copy)]
struct ScopeType {
	/// What the context expects of the scope's value, if anything.
	expected: Option<TypeIndex>,
	/// The type the first value given to the scope settled on (its result,
	/// a `break`, a `return`); `None` until one does.
	ty: Option<TypeIndex>,
	/// The state a `continue` restarting the scope gives it: its parameters'
	/// types as one, `()` for a scope without any.
	state: TypeIndex,
}

impl<'a> BodyContext<'a> {
	pub(super) fn new(
		sema: &'a mut Semantics,
		strings: &'a StringInterner,
		body: &'a mut Body,
		scope: LexicalScope,
		assumption_env: AssumptionEnvIdx,
	) -> Self {
		Self {
			sema,
			strings,
			body,
			scope,
			assumption_env,
			infer: None,
		}
	}

	fn with_infer(mut self, infer: &'a InferenceTable) -> Self {
		self.infer = Some(infer);
		self
	}

	/// What a type means in this body's scope: comparisons and literal coercion
	/// work on normalized types.
	fn normalized(&mut self, ty: TypeIndex) -> TypeIndex {
		self.normalized_in(ty, self.assumption_env)
	}

	/// What a type means in `scope`. A projection that does not normalize stays
	/// as written; whoever wrote it has reported why.
	fn normalized_in(
		&mut self,
		ty: TypeIndex,
		scope: AssumptionEnvIdx,
	) -> TypeIndex {
		match self.sema.normalize(
			self.strings,
			scope,
			ty,
			NormalizationDepth::Deep,
			RewriteMode::Types,
		) {
			Ok(normalized) => normalized,
			Err(_) => ty,
		}
	}

	/// `ty` in this body's scope, rewritten by `facts`. A normalization that
	/// diverges is reported here, at `site`, once; `Err` means the failure is
	/// explained (here, or by its owner) and the caller only recovers.
	fn normalize_at(
		&mut self,
		ty: TypeIndex,
		facts: RewriteMode,
		site: TextSpan,
	) -> Result<TypeIndex, ()> {
		let site = SourceSpan::new(self.scope.file_id, site);
		match self.sema.normalize(
			self.strings,
			self.assumption_env,
			ty,
			NormalizationDepth::Deep,
			facts,
		) {
			Ok(ty) => Ok(ty),
			// Its owner reported it.
			Err(SolverError::Poisoned) => Err(()),
			Err(SolverError::Overflow) => {
				self.sema
					.diagnostics
					.push(self.sema.overflow_diagnostic(site));
				Err(())
			}
			Err(SolverError::Cycle(cycle)) => {
				let diagnostic = self.sema.cycle_diagnostic(
					self.strings,
					self.assumption_env,
					&cycle,
					site,
				);
				self.sema.diagnostics.push(diagnostic);
				Err(())
			}
			Err(SolverError::Pending) => {
				unreachable!("every signature is final when bodies are checked")
			}
		}
	}

	/// Whether two types are equal once `facts` have rewritten both. `Err`
	/// means one does not normalize and that is explained: by
	/// its owner, or here, at `site`.
	fn equality(
		&mut self,
		expected: TypeIndex,
		actual: TypeIndex,
		facts: RewriteMode,
		site: TextSpan,
	) -> Result<TypeEquality, ()> {
		if expected == actual {
			return Ok(TypeEquality::Equal);
		}
		if !self.sema.types.has_projection(expected)
			&& !self.sema.types.has_projection(actual)
		{
			return Ok(TypeEquality::Diff);
		}
		let expected = self.normalize_at(expected, facts, site)?;
		let actual = self.normalize_at(actual, facts, site)?;
		Ok(if expected == actual {
			TypeEquality::Equal
		} else if facts == RewriteMode::Types
			&& (self.sema.types.has_const_ref(expected)
				|| self.sema.types.has_const_ref(actual))
		{
			TypeEquality::NeedsValues
		} else {
			TypeEquality::Diff
		})
	}

	/// A field's type, as expected of the value given for it: as declared,
	/// with the struct's type arguments `args` for its parameters.
	fn field_type(
		&mut self,
		struct_index: StructIdx,
		args: &[TypeIndex],
		field: usize,
	) -> TypeIndex {
		let declared = self.sema.structs[usize::from(struct_index)]
			.field_types()
			.get(&self.sema.types, field);
		let ty = self.sema.instantiate(declared, args);
		let ty = self.normalized(ty);
		self.sema.types.collapse_error(ty)
	}

	/// What a string or array literal can become, read off `target`: a
	/// pointer to an array, a slice or core's `String`, or an array in
	/// no memory (a constant's type).
	fn static_target(&self, target: TypeIndex) -> Option<StaticTarget> {
		let (to, memory) = match *self.sema.types.resolve(target) {
			Type::Pointer { to, memory } => (to, Some(memory)),
			_ => (target, None),
		};
		match *self.sema.types.resolve(to) {
			Type::Array { of, length } => Some(StaticTarget {
				of,
				memory,
				shape: StaticShape::Array { length },
			}),
			Type::Slice { of } if memory.is_some() => Some(StaticTarget {
				of,
				memory,
				shape: StaticShape::Slice,
			}),
			Type::Struct { struct_index, .. }
				if memory.is_some()
					&& Some(struct_index)
						== self.sema.decls.intrinsics.string =>
			{
				Some(StaticTarget {
					of: TypeIndex::U8,
					memory,
					shape: StaticShape::Text,
				})
			}
			_ => None,
		}
	}

	fn source_span(&self, expr: ExprIdx) -> SourceSpan {
		SourceSpan::new(self.scope.file_id, self.body.span(expr))
	}

	/// Reports at `expr` and leaves it at `ERROR`, so nothing reports it again.
	fn push_error(
		&mut self,
		code: DiagnosticCode,
		message: String,
		expr: ExprIdx,
	) {
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(code.code())
				.with_message(message)
				.with_label(self.source_span(expr).primary_label()),
		);
		self.body.set_ty(expr, TypeIndex::ERROR);
	}

	/// Reports `diagnostic` about `expr` and leaves `expr` at `ERROR`, so
	/// nothing reports it again.
	fn reject(&mut self, expr: ExprIdx, diagnostic: Diagnostic<FileId>) {
		self.sema.diagnostics.push(diagnostic);
		self.body.set_ty(expr, TypeIndex::ERROR);
	}

	fn report_mismatch(&mut self, expr: ExprIdx, expected: TypeIndex) {
		let actual = self.body.ty(expr);
		let diagnostic = self.report_type_mismatch(expected, actual, expr);
		self.sema.diagnostics.push(diagnostic);
		// Reported: nothing reads a value from it, or reports it again.
		self.body.set_ty(expr, TypeIndex::ERROR);
	}

	fn report_type_mismatch(
		&self,
		expected: TypeIndex,
		actual: TypeIndex,
		expr: ExprIdx,
	) -> Diagnostic<FileId> {
		self.mismatch_at(expected, actual, self.body.span(expr))
	}

	/// `expr`, of the type it has so far (an untyped constant's kind, a
	/// literal's array), given where `target` is expected.
	fn report_found_mismatch(
		&self,
		expr: ExprIdx,
		target: TypeIndex,
	) -> Diagnostic<FileId> {
		self.report_type_mismatch(target, self.body.ty(expr), expr)
	}

	fn mismatch_at(
		&self,
		expected: TypeIndex,
		actual: TypeIndex,
		span: TextSpan,
	) -> Diagnostic<FileId> {
		let formatter = self
			.sema
			.type_formatter_in(self.strings, self.assumption_env)
			.with_infer(self.infer);
		super::literals::report_mismatch(
			&formatter,
			SourceSpan::new(self.scope.file_id, span),
			expected,
			actual,
		)
	}
}

impl<'a, 'ast> BodyBuilder<'a, 'ast> {
	/// The syntax tree of the file the body is written in.
	pub(super) fn ast(&self) -> &'ast ast::AST {
		self.builder.ast(self.scope.file_id)
	}

	pub(super) fn new(
		sema: &'a mut Semantics,
		builder: &'a mut SemanticsBuilder<'ast>,
		scope: LexicalScope,
		assumption_env: AssumptionEnvIdx,
		owner: BodyOwner,
	) -> Self {
		let scratch = std::mem::take(&mut builder.body_scratch);
		Self {
			sema,
			builder,
			body: Body::default(),
			obligations: scratch.obligations,
			scope,
			assumption_env,
			owner,
			current: ScopeIdx::ROOT,
			open_targets: scratch.open_targets,
			lookup: scratch.lookup,
			scope_types: scratch.scope_types,
			infer: InferenceTable::default(),
			pending_checks: scratch.pending_checks,
		}
	}

	/// Builds the parts of a literal (its elements, a repeat's value) in a
	/// scope of their own, which keeps the locals around it out
	/// of reach.
	fn static_scope<R>(
		&mut self,
		span: TextSpan,
		build: impl FnOnce(&mut Self) -> R,
	) -> R {
		let scope = self.enter_scope(ScopeKind::Static, span, None);
		let built = build(self);
		self.leave_scope(scope);
		built
	}

	/// The body built so far, in its scope.
	fn context(&mut self) -> BodyContext<'_> {
		BodyContext::new(
			self.sema,
			self.builder.strings,
			&mut self.body,
			self.scope,
			self.assumption_env,
		)
		.with_infer(&self.infer)
	}

	/// Checks `expr` as the whole body, against `expected`.
	pub(super) fn check_body(
		mut self,
		expr: ast::ExprId,
		expected: TypeIndex,
	) -> (Body, Obligations) {
		let expected = self.context().normalized(expected);
		self.enter_root(self.ast().expr_span(expr), expected);
		self.check(expr, expected);
		self.finish()
	}

	/// Settles all inference variables and queued checks for this body once,
	/// at `finish()`: reports any remaining unbound roots (E2003), flattens
	/// the inference table, runs queued checks in order, and moves the table
	/// onto `Body` for lazy on-demand resolution.
	fn settle_body(&mut self) {
		if self.infer.is_empty() && self.pending_checks.is_empty() {
			return;
		}
		let unresolved = self.infer.settle_unbound();
		for info in unresolved {
			self.report_unresolved_infer_var(info);
		}
		self.infer.flatten(&mut self.sema.types);
		let pending = std::mem::take(&mut self.pending_checks);
		for check in pending {
			match check {
				PendingCheck::Settle { expr, expected } => {
					let expected =
						self.infer.resolve(&mut self.sema.types, expected);
					let expected = self.sema.types.collapse_error(expected);
					let expected = self.context().normalized(expected);
					self.settle(expr, expected);
				}
				PendingCheck::StackValue { ty, span } => {
					let ty = self.infer.resolve(&mut self.sema.types, ty);
					let ty = self.sema.types.collapse_error(ty);
					let _ = self.require_stack_value(ty, span);
				}
				PendingCheck::UnusedValue { expr } => {
					self.check_expression_statement_value(expr);
				}
			}
		}
		self.body.set_infer(std::mem::take(&mut self.infer));
	}

	fn report_unresolved_infer_var(&mut self, info: InferVarInfo) {
		match info.origin {
			InferVarOrigin::TypeParam { name } => {
				let name = self.builder.strings.resolve(name).unwrap();
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::TypeAnnotationRequired.code(),
						)
						.with_message(format!(
							"cannot infer type for type parameter `{name}`"
						))
						.with_label(
							Label::primary(self.scope.file_id, info.span)
								.with_message("type annotation required"),
						),
				);
			}
			InferVarOrigin::Placeholder | InferVarOrigin::ArrayElement => {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::TypeAnnotationRequired.code(),
						)
						.with_message("type annotation required")
						.with_label(
							Label::primary(self.scope.file_id, info.span)
								.with_message("cannot infer type"),
						),
				);
			}
		}
	}

	/// Resolves `ty` and requires its outermost head to be known (not an
	/// unbound `InferVar`). If it is an unbound `InferVar`, reports E2003 at
	/// its origin, binds it to `ERROR`, and returns `TypeIndex::ERROR`.
	pub(super) fn require_known_head(&mut self, ty: TypeIndex) -> TypeIndex {
		let ty = self.infer.resolve(&mut self.sema.types, ty);
		if let Type::InferVar(var) = *self.sema.types.resolve(ty) {
			if let Some(info) = self.infer.take_unbound_for_error(var) {
				self.report_unresolved_infer_var(info);
			}
			return TypeIndex::ERROR;
		}
		ty
	}

	/// Normalizes `ty` in this body's scope if possible; leaves it as-is on
	/// `Pending` or any reported error so callers can decide whether to unify
	/// or queue.
	pub(super) fn try_normalize(&mut self, ty: TypeIndex) -> TypeIndex {
		if !self.sema.types.has_projection(ty) {
			return ty;
		}
		match self.sema.normalize(
			self.builder.strings,
			self.assumption_env,
			ty,
			NormalizationDepth::Deep,
			RewriteMode::Types,
		) {
			Ok(normalized) => normalized,
			Err(_) => ty,
		}
	}

	/// `args` (for `params_frame`'s chain) with every empty slot filled by a
	/// fresh `InferVar` naming that parameter at `span`.
	pub(super) fn fill_infer_vars<Args: FromIterator<TypeIndex>>(
		&mut self,
		params_frame: GenericFrameIdx,
		span: TextSpan,
		args: &[Option<TypeIndex>],
	) -> Args {
		(args.iter().enumerate())
			.map(|(at, arg)| match *arg {
				Some(arg) => arg,
				None => self.param_infer_var(params_frame, span, at),
			})
			.collect()
	}

	/// A fresh `InferVar` for the parameter at flat slot `at` of
	/// `params_frame`'s chain, at `span`.
	fn param_infer_var(
		&mut self,
		params_frame: GenericFrameIdx,
		span: TextSpan,
		at: usize,
	) -> TypeIndex {
		let frame = self
			.sema
			.generic_frames
			.chain(params_frame)
			.find(|&frame| self.sema.generic_frames.parent_count(frame) <= at)
			.unwrap();
		let index = at - self.sema.generic_frames.parent_count(frame);
		let name = self.sema.generic_frames.params(frame)[index].name.inner;
		let (_, ty) = self.infer.fresh(
			&mut self.sema.types,
			InferVarOrigin::TypeParam { name },
			span,
		);
		ty
	}

	/// Finishes building the body once all jump targets have been left.
	fn finish(mut self) -> (Body, Obligations) {
		self.settle_body();
		debug_assert!(self.open_targets.is_empty());
		debug_assert!(
			self.pending_checks.is_empty(),
			"unfinished pending checks at body end"
		);
		self.lookup.clear();
		self.scope_types.clear();
		self.builder.body_scratch = BodyScratch {
			open_targets: self.open_targets,
			lookup: self.lookup,
			scope_types: self.scope_types,
			pending_checks: self.pending_checks,
			obligations: Obligations::default(),
		};
		(self.body, self.obligations)
	}

	/// Pushes the root scope, which every body has.
	fn enter_root(&mut self, span: TextSpan, expected: TypeIndex) {
		let root = self.body.push_scope(ScopeKind::Ordinary, None, span);
		debug_assert_eq!(root, ScopeIdx::ROOT);
		self.scope_types.push(ScopeType {
			expected: Some(expected),
			ty: None,
			state: TypeIndex::UNIT,
		});
	}

	/// Checks an enum variant's value as a value of the enum's `repr`. A
	/// variant written without one counts on from `previous`, the variant
	/// before it; the first variant has nothing to count from.
	pub(super) fn check_variant_value(
		mut self,
		variant: &ast::EnumVariant,
		previous: Option<ConstIdx>,
		repr: TypeIndex,
	) -> (Body, Obligations) {
		let span = variant.name.span;
		self.enter_root(span, repr);
		// A missing or non-integer repr was reported on the enum; checking each
		// value against it would only repeat that.
		if repr == TypeIndex::ERROR {
			self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			return self.finish();
		}
		match (variant.value, previous) {
			(Some(value), _) => self.check(value, repr),
			(None, Some(previous)) => {
				self.body
					.push(ExprKind::NextDiscriminant(previous), repr, span)
			}
			(None, None) => {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::EnumVariantRequiresExplicitValue
								.code(),
						)
						.with_message("enum variant requires an explicit value")
						.with_label(
							Label::primary(self.scope.file_id, span)
								.with_message("add `= <value>` here"),
						)
						.with_note(
							"or add a value to an earlier variant to anchor \
							 auto-increment",
						),
				);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
		};
		self.finish()
	}

	/// Builds `expr` and holds it to `expected`: an untyped literal takes that
	/// type, any other type must equal it, and `!` fits any type, since no
	/// value ever arrives. `ERROR` expects nothing.
	fn check(&mut self, expr: ast::ExprId, expected: TypeIndex) -> ExprIdx {
		let built = self.build(expr, Some(expected));
		self.expect(built, expected)
	}

	/// Holds `expr` to `expected` where it is handed to the node that will
	/// hold it, before that node exists: the one place a typed value is
	/// converted, an exclusive pointer shared where a shared one to the same
	/// place is expected (`p` is `p.*.&`). The conversion is a node of its
	/// own, pushed after `expr` as a parent is after its child, so the caller
	/// holds the node this returns. Anything else is `settle`d in place.
	#[must_use]
	fn expect(&mut self, expr: ExprIdx, expected: TypeIndex) -> ExprIdx {
		let expected = self.infer.resolve(&mut self.sema.types, expected);
		let actual =
			self.infer.resolve(&mut self.sema.types, self.body.ty(expr));
		if actual != self.body.ty(expr) {
			self.body.set_ty(expr, actual);
		}
		if (self.sema.types.has_infer_var(expected)
			|| self.sema.types.has_infer_var(actual))
			&& expected != TypeIndex::ERROR
			&& actual != TypeIndex::ERROR
			&& actual != TypeIndex::NEVER
			&& !self.sema.types.needs_context(actual)
		{
			let expected_norm = self.try_normalize(expected);
			let actual_norm = self.try_normalize(actual);
			if self
				.infer
				.unify(&self.sema.types, expected_norm, actual_norm)
			{
				return expr;
			}
		}
		if let Type::Singleton { value } = *self.sema.types.resolve(actual)
			&& !matches!(
				*self.sema.types.resolve(expected),
				Type::Singleton { .. } | Type::InferVar(_) | Type::Error
			)
			&& !self.sema.types.has_infer_var(expected)
			&& !matches!(
				self.sema.concrete_types(self.assumption_env, expected),
				ConcreteTypes::Open
			) {
			let span = self.body.span(expr);
			let materialized = self.body.push(
				ExprKind::MaterializeSingleton { expr, value },
				expected,
				span,
			);
			self.obligations.exprs.push(ExprObligation::Representable {
				expr: materialized,
				target: expected,
			});
			return materialized;
		}
		self.settle(expr, expected);
		expr
	}

	/// Holds `expr` to `expected` in place, which works after the node
	/// holding it exists too: an untyped value takes the type (`coerce`), a
	/// typed one must be it already, and `!` fits any type, since no value
	/// ever arrives. `ERROR` expects nothing.
	fn settle(&mut self, expr: ExprIdx, expected: TypeIndex) {
		let orig_expected = expected;
		let mut expected = self.infer.resolve(&mut self.sema.types, expected);
		if self.sema.types.has_infer_var(orig_expected) {
			expected = self.sema.types.collapse_error(expected);
		}
		if expected == TypeIndex::ERROR {
			return;
		}
		let orig_actual = self.body.ty(expr);
		let mut actual = self.infer.resolve(&mut self.sema.types, orig_actual);
		if self.sema.types.has_infer_var(orig_actual) {
			actual = self.sema.types.collapse_error(actual);
		}
		if let Type::Singleton {
			value: expected_val,
		} = *self.sema.types.resolve(expected)
			&& !matches!(
				*self.sema.types.resolve(actual),
				Type::Singleton { .. }
					| Type::InferVar(_)
					| Type::Error
					| Type::Never
			) {
			if let Some(term) = self.expr_singleton_term(expr) {
				actual =
					self.sema.types.intern(Type::Singleton { value: term });
				self.body.set_ty(expr, actual);
			} else {
				self.context().report_mismatch(expr, expected);
				self.infer.bind_to_error(&self.sema.types, expected_val);
				return;
			}
		}
		if self.sema.types.needs_context(actual) {
			if self.sema.types.has_infer_var(expected) {
				// An array/string literal against `[T; ?N]` can coerce now
				// and teach `?N` its length when element type and memory are
				// already known.
				let can_coerce_static = self.sema.types.is_unplaced(actual)
					&& self.context().static_target(expected).is_some_and(
						|parts| {
							!self.sema.types.has_infer_var(parts.of)
								&& parts.memory.is_none_or(|memory| {
									!self.sema.types.has_infer_var(memory)
								})
						},
					);
				if !can_coerce_static {
					self.pending_checks
						.push(PendingCheck::Settle { expr, expected });
					return;
				}
			}
			return self.coerce(expr, expected);
		}
		if actual == TypeIndex::ERROR
			|| actual == TypeIndex::NEVER
			|| actual == expected
		{
			return;
		}
		if self.sema.types.has_infer_var(expected)
			|| self.sema.types.has_infer_var(actual)
		{
			let expected_norm = self.try_normalize(expected);
			let actual_norm = self.try_normalize(actual);
			if self
				.infer
				.unify(&self.sema.types, expected_norm, actual_norm)
			{
				return;
			}
			// Defer any mismatch that still mentions an `InferVar` until
			// `finish()`: either a later unification or E2003 error collapse
			// resolves it, and we never print raw `?0` in a mismatch.
			self.pending_checks
				.push(PendingCheck::Settle { expr, expected });
			return;
		}
		let span = self.body.span(expr);
		match self.context().equality(
			expected,
			actual,
			RewriteMode::Types,
			span,
		) {
			Ok(TypeEquality::Equal) => {}
			// A constant left as written is compared once it has a value.
			Ok(TypeEquality::NeedsValues) => self
				.obligations
				.exprs
				.push(ExprObligation::Equal { expr, expected }),
			Ok(TypeEquality::Diff) => {
				self.context().report_mismatch(expr, expected)
			}
			// Explained: nothing reads a value from it, and no mismatch on
			// top.
			Err(()) => self.body.set_ty(expr, TypeIndex::ERROR),
		}
	}

	/// Lowers `expr`. `expected` is the type the context hints at this site,
	/// if any; a type with `InferVar` positions in it (`Wrapper<_>`)
	/// constrains only the others. A construct whose meaning depends on its
	/// type reads it; the node's type may still differ, which is `expect`'s to
	/// report. An untyped literal stays untyped.
	fn build(
		&mut self,
		expr: ast::ExprId,
		expected: Option<TypeIndex>,
	) -> ExprIdx {
		let ast = self.ast();
		let span = ast.expr_span(expr);
		match ast.expr(expr) {
			ast::Expression::Int { value } => {
				self.body
					.push(ExprKind::Int(value), TypeIndex::CONST_INT, span)
			}
			ast::Expression::Float => {
				let source =
					&self.builder.files.get(self.scope.file_id).unwrap().source;
				match self.sema.numbers.parse_float(span.extract_str(source)) {
					Ok(value) => self.body.push(
						ExprKind::Float(value),
						TypeIndex::CONST_FLOAT,
						span,
					),
					Err(error) => {
						if error == NumberError::StorageLimit {
							self.sema.diagnostics.push(
								Diagnostic::error()
									.with_code(
										DiagnosticCode::Unsupported.code(),
									)
									.with_message(
										"numeric literal storage limit exceeded",
									)
									.with_label(
										SourceSpan::new(
											self.scope.file_id,
											span,
										)
										.primary_label(),
									),
							);
						}
						// Invalid spelling was already reported by the parser.
						self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
					}
				}
			}
			ast::Expression::Char => self.build_char(span),
			ast::Expression::Unary { operator, operand } => {
				let operator = Spanned {
					inner: operator,
					span: ast.operator_span(expr),
				};
				self.build_unary(operator, operand, expected, span)
			}
			ast::Expression::Binary {
				left,
				operator,
				right,
				..
			} => {
				let operator = Spanned {
					inner: operator,
					span: ast.operator_span(expr),
				};
				self.build_binary(operator, left, right, expected, span)
			}
			ast::Expression::Ident(name) => {
				let segment =
					ast::PathSegment::new(Spanned { inner: name, span });
				self.build_path(&[segment], expected, span)
			}
			ast::Expression::Path(segments) => {
				self.build_path(ast.list(segments), expected, span)
			}
			ast::Expression::Call { callee, arguments } => self.build_call(
				callee,
				Arguments::of(ast, arguments),
				expected,
				span,
			),
			ast::Expression::Tuple { elements } => {
				self.build_tuple(ast.list(elements), expected, span)
			}
			ast::Expression::Block { label, block } => {
				// A name not written yet (`block : {`) declares nothing.
				let label =
					label.filter(|name| name.inner != Keyword::Error.symbol());
				self.build_written_block(label, block, expected, span)
			}
			ast::Expression::IfElse {
				condition,
				then_block,
				else_block,
			} => self.build_if_else(
				condition, then_block, else_block, expected, span,
			),
			ast::Expression::Loop {
				label,
				header,
				block,
			} => {
				// A name not written yet (`loop : {`) declares nothing.
				let label =
					label.filter(|name| name.inner != Keyword::Error.symbol());
				self.build_loop(header, block, expected, label, span)
			}
			ast::Expression::Break { label, value } => {
				self.build_break(label, value, span)
			}
			ast::Expression::Continue { label, value } => {
				self.build_continue(label, value, span)
			}
			ast::Expression::NamedList { arguments } => {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::NamedListWithoutNames.code())
						.with_message("a named list needs names to give")
						.with_label(
							Label::primary(self.scope.file_id, span)
								.with_message(
									"nothing here declares these names",
								),
						)
						.with_note(
							"a named list gives the arguments of a call or of \
							 a `continue`, by the names they declare",
						),
				);
				self.build_named_values(arguments, span)
			}
			ast::Expression::Return { value } => self.build_return(value, span),
			ast::Expression::Deref { .. }
			| ast::Expression::ObjectAccess { .. }
			| ast::Expression::Index { .. } => self.build_read(expr),
			ast::Expression::AddressOf { value, mode } => {
				self.build_address_of(value, mode.into(), span)
			}
			ast::Expression::Borrow { mode, operand } => {
				let inner = self.build(operand, expected);
				self.wrap_borrow(mode.into(), inner, span)
			}
			ast::Expression::Placeholder => {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(
							DiagnosticCode::InvalidAssignmentTarget.code(),
						)
						.with_message(
							"`_` can only be used on the left of an assignment",
						)
						.with_label(Label::primary(self.scope.file_id, span)),
				);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
			ast::Expression::Error => {
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
			ast::Expression::Ascription { value, ty } => {
				self.build_ascription(value, ty)
			}
			ast::Expression::Match {
				scrutinee, arms, ..
			} => self.build_match(scrutinee, ast.list(arms), expected, span),
			ast::Expression::String => self.build_string(span),
			kind @ (ast::Expression::QualifiedPath { .. }
			| ast::Expression::Grouped { .. }) => {
				let rooted = RootedPath::of_expression(ast, kind).unwrap();
				match self.resolve_rooted_path(rooted, span) {
					Ok(path) => self.build_member_value(path, expected, span),
					Err(error) => error,
				}
			}
			ast::Expression::ArrayList { elements } => {
				self.build_array(ast.list(elements), expected, span)
			}
			ast::Expression::ArrayRepeat { value, count } => {
				self.build_array_repeat(value, count, expected, span)
			}
			ast::Expression::Static { container, value } => {
				self.build_static(container, value, expected, span)
			}
		}
	}

	/// Reports that `value`, untyped, needs a type from its context, and
	/// leaves it at `ERROR`.
	fn report_annotation_required(&mut self, value: ExprIdx) {
		let at = self.context().source_span(value);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TypeAnnotationRequired.code())
				.with_message("type annotation required")
				.with_label(
					at.primary_label()
						.with_message("the type of this value is not known"),
				),
		);
		self.body.set_ty(value, TypeIndex::ERROR);
	}

	fn report_unsupported(&mut self, span: TextSpan, what: &str) {
		self.sema.diagnostics.push(
			Diagnostic::bug()
				.with_code(DiagnosticCode::Unsupported.code())
				.with_message(format!("checking {what} is not supported yet"))
				.with_label(Label::primary(self.scope.file_id, span)),
		);
	}

	/// A tuple, each element built with the expected type's element at its
	/// position when the expected type is a tuple as long. Its type is its
	/// elements': one with an untyped literal in it is untyped, and takes its
	/// type from context later, as a literal does (`coerce`). A tuple of one
	/// is its element: `(x,)` is `(x)`.
	fn build_tuple(
		&mut self,
		elements: &[ast::ExprId],
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		if let [element] = *elements {
			return self.build(element, expected);
		}
		let hints = expected.and_then(|expected| {
			match *self.sema.types.resolve(expected) {
				Type::Tuple { elements: hints }
					if hints.len() == elements.len() =>
				{
					Some(hints)
				}
				_ => None,
			}
		});
		let mut values: SmallVec<[ExprIdx; 4]> =
			SmallVec::with_capacity(elements.len());
		let mut types: SmallVec<[TypeIndex; 4]> =
			SmallVec::with_capacity(elements.len());
		for (at, &element) in elements.iter().enumerate() {
			let hint = hints.map(|hints| self.sema.types.list(hints)[at]);
			// Held to its part here, before the tuple holding it exists; a
			// part not known yet holds it to nothing.
			let value = self.build(element, hint);
			let value = match hint {
				Some(hint) => self.expect(value, hint),
				None => value,
			};
			values.push(value);
			types.push(self.body.ty(value));
		}
		let ty = self.sema.types.intern_tuple(&types);
		let ty = self.sema.types.collapse_error(ty);
		let elements = self.body.push_args(values);
		let kind = ExprKind::Tuple {
			elements,
			order: ElementOrder::InOrder,
		};
		self.body.push(kind, ty, span)
	}

	/// An array literal is an array, data in no memory until its context
	/// places it (`coerce_static`). Its elements are built with the expected
	/// element type as their hint; its element type is the first typed
	/// element's, or the first one's (`[int; 3]`), which placing checks
	/// each element against.
	fn build_array(
		&mut self,
		elements: &[ast::ExprId],
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let hint =
			expected.and_then(|expected| self.array_element_hint(expected));
		let values: Vec<ExprIdx> = self.static_scope(span, |this| {
			(elements.iter())
				.map(|&element| this.build(element, hint))
				.collect()
		});
		let of = values
			.iter()
			.map(|&value| self.body.ty(value))
			.find(|&ty| !self.sema.types.has_const_kind(ty))
			.or_else(|| values.first().map(|&value| self.body.ty(value)))
			.or(hint)
			.unwrap_or_else(|| {
				let (_, of) = self.infer.fresh(
					&mut self.sema.types,
					InferVarOrigin::ArrayElement,
					span,
				);
				of
			});
		let bits = u64::try_from(values.len()).unwrap();
		let length = self.sema.types.intern(Type::value(bits));
		let ty = self.sema.types.intern(Type::Array { of, length });
		let elements = self.body.push_args(values);
		let expr = self.body.push(ExprKind::Array { elements }, ty, span);
		self.body.push_static(expr);
		expr
	}

	/// A repeat is an array as an array literal is, its length the count:
	/// an integer literal, a constant, or `_` for the length of the array its
	/// context gives. Placed in a memory, the count is checked against the
	/// memory's `Size`.
	fn build_array_repeat(
		&mut self,
		value: ast::ExprId,
		count: ast::ConstId,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let hint =
			expected.and_then(|expected| self.array_element_hint(expected));
		let value = self.static_scope(span, |this| this.build(value, hint));
		// The count is a length, which `repeat_length` holds to a literal or
		// a constant.
		let count_span = self.ast().const_span(count);
		let count = self.build_repeat_count(count);
		let of = self.body.ty(value);
		let length = match count {
			// A reported element leaves nothing to learn the length for.
			None if of == TypeIndex::ERROR => TypeIndex::ERROR,
			None => {
				let (_, length) = self.infer.fresh(
					&mut self.sema.types,
					InferVarOrigin::Placeholder,
					count_span,
				);
				length
			}
			Some(count) => self.repeat_length(count),
		};
		let ty = if length == TypeIndex::ERROR {
			TypeIndex::ERROR
		} else {
			self.sema.types.intern(Type::Array { of, length })
		};
		let expr =
			self.body
				.push(ExprKind::ArrayRepeat { value, count }, ty, span);
		self.body.push_static(expr);
		expr
	}

	/// `static::<M> value`: resolves `M` (requiring `M: Memory`), checks
	/// `value` in `ScopeKind::Static` (using `expected`'s pointee type when
	/// known), requires `value: Sized`, and yields `M::*T`.
	fn build_static(
		&mut self,
		container: ast::TypeId,
		value_expr: ast::ExprId,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let container_span = self.ast().type_span(container);
		let memory = self.builder.resolve_value_type(
			self.sema,
			&mut self.obligations.types,
			self.scope,
			container,
			&mut InferPolicy::Infer(&mut self.infer),
		);
		let memory = self.context().normalized(memory);
		if memory != TypeIndex::ERROR {
			let required =
				self.sema.decls.intrinsics.memory.expect(
					"static placement requires the intrinsic Memory trait",
				);
			self.obligations
				.types
				.push(TypeObligation::TraitMembership {
					frame: self.scope.generic_frame,
					subject: memory,
					required,
					reference: SourceSpan::new(
						self.scope.file_id,
						container_span,
					),
				});
		}
		let expected_to = expected.and_then(|exp| {
			let exp = self.infer.resolve(&mut self.sema.types, exp);
			let exp = self.context().normalized(exp);
			match *self.sema.types.resolve(exp) {
				Type::Pointer { to, .. }
					if !self.sema.types.has_infer_var(to) =>
				{
					Some(to)
				}
				_ => None,
			}
		});
		let value =
			self.static_scope(span, |this| this.build(value_expr, expected_to));
		let value_ty = self.body.ty(value);
		if memory == TypeIndex::ERROR || value_ty == TypeIndex::ERROR {
			return self.body.push(
				ExprKind::Static { value },
				TypeIndex::ERROR,
				span,
			);
		}
		// Unplaced literals and constants (`"hi"`, `[1, 2]`, `[0; 4]`,
		// `const BYTES: [u8; 3]`) already know how to place themselves into a
		// memory through `coerce_static` / `place_constant`.
		if self.sema.types.is_unplaced(value_ty) {
			let target_to = expected_to.unwrap_or(value_ty);
			if self.sema.types.has_const_kind(target_to) {
				self.context().push_error(
					DiagnosticCode::TypeAnnotationRequired,
					"type annotation required for static value".to_string(),
					value,
				);
				self.body.set_ty(value, TypeIndex::ERROR);
				return value;
			}
			let target = self.sema.types.intern(Type::Pointer {
				to: target_to,
				memory,
			});
			self.settle(value, target);
			return value;
		}
		if let Some(to) = expected_to {
			self.settle(value, to);
		}
		let value_ty = self.body.ty(value);
		let ty = if value_ty == TypeIndex::ERROR {
			TypeIndex::ERROR
		} else if self.sema.types.has_const_kind(value_ty) {
			self.context().push_error(
				DiagnosticCode::TypeAnnotationRequired,
				"type annotation required for static value".to_string(),
				value,
			);
			TypeIndex::ERROR
		} else {
			if let Some(sized) = self.sema.decls.intrinsics.sized {
				self.obligations
					.types
					.push(TypeObligation::TraitMembership {
						frame: self.scope.generic_frame,
						subject: value_ty,
						required: sized,
						reference: SourceSpan::new(
							self.scope.file_id,
							self.body.span(value),
						),
					});
			}
			self.sema.types.intern(Type::Pointer {
				to: value_ty,
				memory,
			})
		};
		let expr = self.body.push(ExprKind::Static { value }, ty, span);
		self.body.push_static(expr);
		expr
	}

	/// A repeat's count as written: an integer literal or a constant's path,
	/// `None` for `_`.
	fn build_repeat_count(&mut self, count: ast::ConstId) -> Option<ExprIdx> {
		let ast = self.ast();
		let span = ast.const_span(count);
		match ast.constant(count) {
			ast::ConstArgument::Infer => None,
			// Reported by the parser.
			ast::ConstArgument::Error => {
				Some(self.body.push(ExprKind::Error, TypeIndex::ERROR, span))
			}
			ast::ConstArgument::Literal(ast::Literal::Int(value)) => {
				Some(self.body.push(
					ExprKind::Int(value),
					TypeIndex::CONST_INT,
					span,
				))
			}
			ast::ConstArgument::Literal(_) => {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::TypeMistmatch.code())
						.with_message("an array's length is an integer")
						.with_label(
							Label::primary(self.scope.file_id, span)
								.with_message("not an integer"),
						),
				);
				Some(self.body.push(ExprKind::Error, TypeIndex::ERROR, span))
			}
			ast::ConstArgument::Named(ast::ConstPath::Ident(name)) => {
				let segment =
					ast::PathSegment::new(Spanned { inner: name, span });
				Some(self.build_path(&[segment], None, span))
			}
			ast::ConstArgument::Named(ast::ConstPath::Path(segments)) => {
				Some(self.build_path(ast.list(segments), None, span))
			}
			ast::ConstArgument::Named(
				path @ (ast::ConstPath::QualifiedPath { .. }
				| ast::ConstPath::Grouped { .. }),
			) => {
				let rooted = RootedPath::of_constant(ast, path)
					.expect("a bracketed constant path is rooted");
				Some(match self.resolve_rooted_path(rooted, span) {
					Ok(path) => self.build_member_value(path, None, span),
					Err(error) => error,
				})
			}
		}
	}

	/// A repeat's `count` as a length: a `Value`, or the `Const` it names.
	/// `ERROR` when it is neither (reported).
	fn repeat_length(&mut self, count: ExprIdx) -> TypeIndex {
		match self.body.kind(count) {
			_ if self.body.ty(count) == TypeIndex::ERROR => TypeIndex::ERROR,
			ExprKind::Int(bits) => self.sema.types.intern(Type::value(bits)),
			ExprKind::Const {
				constant,
				type_args,
			} if type_args.is_empty() => self.sema.types.intern_const_ref(constant, &[]),
			// Its instance's argument, as a length in a type.
			ExprKind::ConstParam { param } => param,
			// An impl's constant may depend on the impl's arguments, which
			// evaluation does not substitute (yet).
			ExprKind::Const { .. } | ExprKind::AbstractConst { .. } => {
				let span = self.body.span(count);
				self.report_unsupported(
					span,
					"a repeat count of a generic constant",
				);
				TypeIndex::ERROR
			}
			_ => {
				self.context().push_error(
					DiagnosticCode::ArrayRepeatCountNotConst,
					"an array's length is a constant".to_string(),
					count,
				);
				TypeIndex::ERROR
			}
		}
	}

	/// The element type an expected array or slice, or a pointer to one,
	/// gives its literal's elements; no constraint otherwise.
	fn array_element_hint(&self, expected: TypeIndex) -> Option<TypeIndex> {
		let expected = match *self.sema.types.resolve(expected) {
			Type::Pointer { to, .. } => to,
			_ => expected,
		};
		match *self.sema.types.resolve(expected) {
			Type::Array { of, .. } | Type::Slice { of } => Some(of),
			_ => None,
		}
	}

	/// A string literal is the byte array of its length (`[u8; 5]`), data in
	/// no memory until its context places it (`coerce_static`).
	fn build_string(&mut self, span: TextSpan) -> ExprIdx {
		let source =
			&self.builder.files.get(self.scope.file_id).unwrap().source;
		match unescape_string_literal(span.extract_str(source)) {
			Ok(contents) => {
				let bits = u64::try_from(contents.len()).unwrap();
				let symbol = self.builder.strings.get_or_intern(contents);
				let length = self.sema.types.intern(Type::value(bits));
				let ty = self.sema.types.intern(Type::Array {
					of: TypeIndex::U8,
					length,
				});
				let expr = self.body.push(ExprKind::String(symbol), ty, span);
				self.body.push_static(expr);
				expr
			}
			Err(error) => {
				self.sema.diagnostics.push(
					error.diagnostic(SourceSpan::new(self.scope.file_id, span)),
				);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
		}
	}

	fn build_char(&mut self, span: TextSpan) -> ExprIdx {
		let source =
			&self.builder.files.get(self.scope.file_id).unwrap().source;
		match parse_char_literal(span.extract_str(source)) {
			Ok(value) => self.body.push(
				ExprKind::Char(value),
				TypeIndex::CONST_CHAR,
				span,
			),
			Err(error) => {
				self.sema.diagnostics.push(
					error.diagnostic(SourceSpan::new(self.scope.file_id, span)),
				);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
		}
	}

	/// A value path: a local, or an item in scope. Locals come first, so a
	/// local shadows an item of the same name.
	fn build_path(
		&mut self,
		segments: &[ast::PathSegment],
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		if let [segment] = segments
			&& let Some((local, reach)) = self.lookup_local(segment.ident.inner)
		{
			self.sema.resolutions.record(
				Site::Name(SourceSpan::new(
					self.scope.file_id,
					segment.ident.span,
				)),
				Reference::Local {
					owner: self.owner,
					local,
				},
			);
			if segment.type_args.is_some() {
				let declared = SourceSpan::new(
					self.scope.file_id,
					self.body.local(local).name.span,
				);
				self.builder.resolve_rejected_type_args(
					self.sema,
					&mut self.obligations.types,
					self.scope,
					segment,
					&mut InferPolicy::Infer(&mut self.infer),
				);
				self.sema.diagnostics.push(report_type_args_not_allowed(
					self.builder.strings,
					&self.sema.decls,
					self.ast(),
					self.scope.file_id,
					segment,
					TypeArgsNotAllowedOn::Local(declared),
				));
			}
			if reach == LocalReach::BehindStatic {
				self.report_local_in_static_data(span);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			}
			let ty = self.body.local(local).ty;
			return self.body.push(ExprKind::Local(local), ty, span);
		}
		if let [segment] = segments
			&& let Some((frame, index)) = self
				.sema
				.generic_frames
				.resolve(self.scope.generic_frame, segment.ident.inner)
		{
			self.sema.resolutions.record(
				Site::Name(SourceSpan::new(
					self.scope.file_id,
					segment.ident.span,
				)),
				Reference::GenericParam { frame, index },
			);
			let kind = self.sema.generic_frames.param_kind(frame, index);
			return match kind {
				ParamKind::Const { ty } => {
					if segment.type_args.is_some() {
						self.builder.resolve_rejected_type_args(
							self.sema,
							&mut self.obligations.types,
							self.scope,
							segment,
							&mut InferPolicy::Infer(&mut self.infer),
						);
						self.sema.diagnostics.push(
							report_type_args_not_allowed(
								self.builder.strings,
								&self.sema.decls,
								self.ast(),
								self.scope.file_id,
								segment,
								TypeArgsNotAllowedOn::GenericParam {
									owner: self
										.sema
										.generic_frames
										.owner(frame),
									name: &self
										.sema
										.generic_frames
										.params(frame)
										[index as usize]
										.name,
									kind,
								},
							),
						);
					}
					let param = self.sema.generic_frames.param_types(frame)
						[index as usize];
					self.body.push(ExprKind::ConstParam { param }, ty, span)
				}
				ParamKind::Type => {
					let name = self
						.builder
						.strings
						.resolve(segment.ident.inner)
						.unwrap();
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::StructUsedAsValue.code())
							.with_message(format!(
								"expected a value, found type parameter `{name}`"
							))
							.with_label(Label::primary(
								self.scope.file_id,
								span,
							)),
					);
					self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
				}
			};
		}
		if let [segment] = segments
			&& segment.ident.inner == Keyword::SelfPascal.symbol()
			&& let Some(target) = self.impl_self_target(segment)
		{
			match *self.sema.types.resolve(target) {
				Type::Struct { .. } => {
					self.report_struct_used_as_value(
						Keyword::SelfPascal.symbol(),
						span,
					);
				}
				Type::Enum { enum_index, .. } => {
					self.report_enum_used_as_value(enum_index, span);
				}
				Type::Error => {}
				_ => {
					let rendered = self
						.sema
						.type_formatter_in(
							self.builder.strings,
							self.assumption_env,
						)
						.display_type(target);
					self.sema.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::StructUsedAsValue.code())
							.with_message(format!(
								"expected a value, found type `{rendered}`"
							))
							.with_label(Label::primary(
								self.scope.file_id,
								span,
							)),
					);
				}
			}
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		let walk = match self.resolve_value_path(segments) {
			ValuePath::Item(walk) => walk,
			ValuePath::Member(path) => {
				return self.build_member_value(path, expected, span);
			}
		};
		let Some(key) = walk.target.loc() else {
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		};
		let kind = key.symbol_kind(&self.sema.decls);
		// A bare struct name is an error of its own, whoever may construct it.
		if let PathTarget::Inaccessible(_) = walk.target
			&& !matches!(kind, DeclKind::Struct(_))
		{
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
			DeclKind::Const(const_index)
			| DeclKind::EnumVariant(const_index) => {
				let declared =
					self.sema.constants[usize::from(const_index)].ty();
				let pkg_args = self.sema.compose_path_package_args(
					self.scope.namespace,
					segments,
					self.sema.decls.package_id(key),
				);
				let ty = self.sema.instantiate(declared, &pkg_args);
				let ty = if pkg_args.is_empty() {
					let env =
						self.sema.assumption_envs.normalized(declared.frame());
					self.context().normalized_in(ty, env)
				} else {
					self.context().normalized(ty)
				};
				let type_args = if pkg_args.is_empty() {
					GenericArgs::EMPTY
				} else {
					self.sema
						.generic_args
						.push(pkg_args.into_iter().map(|ty| (ty, span)))
				};
				let kind = ExprKind::Const {
					constant: const_index,
					type_args,
				};
				self.body.push(kind, ty, span)
			}
			DeclKind::PackageConst(param_index) => {
				let decl =
					&self.sema.decls.package_params[usize::from(param_index)];
				let (package, index) = (decl.package, decl.index);
				let frame = self.sema.package_frame(package);
				let ty = self
					.sema
					.generic_frames
					.const_param_type_at(frame, index)
					.unwrap_or(TypeIndex::ERROR);
				let pkg_args = self.sema.compose_path_package_args(
					self.scope.namespace,
					segments,
					package,
				);
				let param = pkg_args[index as usize];
				match *self.sema.types.resolve(param) {
					Type::ConstRef {
						constant,
						type_args,
					} => {
						let list: SmallVec<[TypeIndex; INLINE_GENERIC_ARGS]> =
							self.sema.types.list(type_args).into();
						let type_args = if list.is_empty() {
							GenericArgs::EMPTY
						} else {
							self.sema
								.generic_args
								.push(list.into_iter().map(|t| (t, span)))
						};
						self.body.push(
							ExprKind::Const {
								constant,
								type_args,
							},
							ty,
							span,
						)
					}
					_ => {
						self.body.push(ExprKind::ConstParam { param }, ty, span)
					}
				}
			}
			DeclKind::Struct(struct_index) => {
				let name = self.sema.decls.name(struct_index);
				self.report_struct_used_as_value(name.inner, span);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
			DeclKind::Enum(enum_index) => {
				self.report_enum_used_as_value(enum_index, span);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
			DeclKind::Function(function_index) => {
				let pkg_args = self.sema.compose_path_package_args(
					self.scope.namespace,
					segments,
					self.sema.decls.package_id(key),
				);
				self.build_function_value(
					Callee::new(
						self.sema,
						function_index,
						&pkg_args,
						pkg_args.len(),
					),
					segments.last().unwrap(),
					expected,
					span,
				)
			}
			// A global's name is its handle, of its own nominal type: its value
			// is read with `Global::get` and written with `GlobalMut::set`.
			DeclKind::Global(global_index) => {
				let pkg_args = self.sema.compose_path_package_args(
					self.scope.namespace,
					segments,
					self.sema.decls.package_id(key),
				);
				let ty = self.sema.types.intern_global(global_index, &pkg_args);
				self.body.push(ExprKind::Global(global_index), ty, span)
			}
			// A memory's name is its handle, as a global's is.
			DeclKind::Memory(memory_index) => {
				let pkg_args = self.sema.compose_path_package_args(
					self.scope.namespace,
					segments,
					self.sema.decls.package_id(key),
				);
				let ty = self.sema.types.intern_memory(memory_index, &pkg_args);
				self.body.push(ExprKind::Memory(memory_index), ty, span)
			}
			other => {
				let segment = segments.last().unwrap();
				self.report_decl_not_a_value(key, other, segment, span);
				self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
			}
		}
	}

	fn report_enum_used_as_value(
		&mut self,
		enum_index: EnumIdx,
		span: TextSpan,
	) {
		let name = self.sema.decls.name(enum_index).inner;
		let name = self.builder.strings.resolve(name).unwrap();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::StructUsedAsValue.code())
				.with_message(format!("expected a value, found enum `{name}`"))
				.with_label(Label::primary(self.scope.file_id, span))
				.with_note(format!(
					"an enum's values are its variants: `{name}::Variant`"
				)),
		);
	}

	fn report_decl_not_a_value(
		&mut self,
		key: ItemLoc,
		kind: DeclKind,
		segment: &ast::PathSegment,
		span: TextSpan,
	) {
		let name = self.builder.strings.resolve(segment.ident.inner).unwrap();
		let noun = kind.noun();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::StructUsedAsValue.code())
				.with_message(format!(
					"expected a value, found {noun} `{name}`"
				))
				.with_label(Label::primary(self.scope.file_id, span))
				.with_label(
					key.source_span(&self.sema.decls.namespaces)
						.secondary_label()
						.with_message(format!(
							"`{name}` is the {noun} declared here"
						)),
				),
		);
	}

	/// Resolves a value path: an item the namespace walk reaches, or a member
	/// of the type the segments before the last name (`Ordering::of`,
	/// `Self::f`, `T::f`, `W::<T = u8>::new`). Multi-segment paths never look up
	/// local variables: `::` distinguishes path access from member access, and
	/// a local can never be a module or type. A path starting at a type
	/// parameter or `Self` names a type from its first segment; any other walks
	/// the namespace graph, and continues past a type where the walk stops at
	/// one.
	fn resolve_value_path<'s>(
		&mut self,
		segments: &'s [ast::PathSegment],
	) -> ValuePath<'s> {
		let (member, prefix) = segments.split_last().unwrap();
		let first = segments[0].ident.inner;
		if !prefix.is_empty()
			&& (first == Keyword::SelfPascal.symbol()
				|| self
					.sema
					.generic_frames
					.resolve(self.scope.generic_frame, first)
					.is_some())
		{
			let receiver = self.builder.resolve_type_path(
				self.sema,
				&mut self.obligations.types,
				self.scope,
				prefix,
				&mut InferPolicy::Infer(&mut self.infer),
			);
			return ValuePath::Member(MemberPath::new(receiver, member));
		}
		let walk = PathResolver::new(
			&mut self.sema.diagnostics,
			&mut self.sema.resolutions,
			self.builder.strings,
			&self.sema.decls,
			self.builder.asts,
		)
		.walk_path(self.scope.file_id, self.scope.namespace, segments);
		let Some(key) = walk.target.loc() else {
			return ValuePath::Item(walk);
		};
		if walk.is_complete(segments) {
			return ValuePath::Item(walk);
		}
		let stop = walk.stopped_at as usize;
		let stopped = &segments[stop];
		let instances = super::paths::collect_package_instances(
			&self.sema.decls,
			self.scope.namespace,
			&segments[..=stop],
		);
		let head = self.builder.resolve_named_type(
			self.sema,
			&mut self.obligations.types,
			self.scope,
			key,
			&instances,
			stopped,
			&mut InferPolicy::Infer(&mut self.infer),
			OmittedTypeArgs::Inferred,
		);
		let receiver = self.builder.resolve_type_member_path(
			self.sema,
			&mut self.obligations.types,
			self.scope,
			head,
			&prefix[stop + 1..],
			&mut InferPolicy::Infer(&mut self.infer),
		);
		ValuePath::Member(MemberPath::new(receiver, member))
	}

	/// The local `name` refers to from the current scope: declared in it or in
	/// a scope around it, and whether it lies past static data the name is
	/// written in.
	fn lookup_local(&self, name: SymbolU32) -> Option<(LocalIdx, LocalReach)> {
		let mut reach = LocalReach::Visible;
		let mut scope = Some(self.current);
		while let Some(at) = scope {
			if let Some(&local) = self.lookup.get(&(at, name)) {
				return Some((local, reach));
			}
			let scope_data = self.body.scope(at);
			if scope_data.kind == ScopeKind::Static {
				reach = LocalReach::BehindStatic;
			}
			scope = scope_data.parent;
		}
		None
	}

	/// A call. A callee that names a member of an object (`x.m(..)`) makes
	/// it a method call; `(x.f)(..)`, whose callee is a parenthesized list,
	/// calls the field's value.
	fn build_call(
		&mut self,
		callee: ast::ExprId,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let ast = self.ast();
		match ast.expr(callee) {
			ast::Expression::ObjectAccess { object, member } => self
				.build_method_call(
					object,
					&ast.segment(member),
					arguments,
					expected,
					span,
				),
			_ => self.build_plain_call(callee, arguments, expected, span),
		}
	}

	/// A call whose callee names no method: of a function named by a path,
	/// the construction of a struct, or of any other value whose type is
	/// callable (`build_value_call`). As a method call's receiver, a
	/// function's call reads its expected type from the method.
	fn build_plain_call(
		&mut self,
		callee: ast::ExprId,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let ast = self.ast();
		let callee_span = ast.expr_span(callee);
		let single;
		let segments = match ast.expr(callee) {
			ast::Expression::Ident(name) => {
				single = [ast::PathSegment::new(Spanned {
					inner: name,
					span: callee_span,
				})];
				&single[..]
			}
			ast::Expression::Path(segments) => ast.list(segments),
			kind @ (ast::Expression::QualifiedPath { .. }
			| ast::Expression::Grouped { .. }) => {
				let rooted = RootedPath::of_expression(ast, kind).unwrap();
				return match self.resolve_rooted_path(rooted, callee_span) {
					Ok(path) => self.build_member_call(
						path,
						callee_span,
						arguments,
						expected,
						span,
					),
					Err(error) => {
						self.build_unchecked_arguments(arguments);
						error
					}
				};
			}
			_ => {
				let callee = self.build(callee, None);
				return self.build_value_call(callee, arguments, span);
			}
		};
		if let [segment] = segments
			&& segment.ident.inner != Keyword::SelfPascal.symbol()
			&& (self.lookup_local(segment.ident.inner).is_some()
				|| self
					.sema
					.generic_frames
					.resolve(self.scope.generic_frame, segment.ident.inner)
					.is_some())
		{
			let callee = self.build_path(segments, None, callee_span);
			return self.build_value_call(callee, arguments, span);
		}
		// `Self(..)` constructs the struct the impl around it is for, with
		// that target's arguments.
		if let [segment] = segments
			&& segment.ident.inner == Keyword::SelfPascal.symbol()
		{
			let Some(target) = self.impl_self_target(segment) else {
				self.report_self_not_in_impl(segment.ident.span);
				self.build_unchecked_arguments(arguments);
				return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
			};
			if let Some(expr) = self.try_build_type_construction(
				target, segment, arguments, expected, span,
			) {
				return expr;
			}
			self.report_self_not_a_struct(target, segment.ident.span);
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		let walk = match self.resolve_value_path(segments) {
			ValuePath::Item(walk) => walk,
			ValuePath::Member(path) => {
				return self.build_member_call(
					path,
					callee_span,
					arguments,
					expected,
					span,
				);
			}
		};
		let Some(key) = walk.target.loc() else {
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		};
		let kind = key.symbol_kind(&self.sema.decls);
		// An enum's values are its variants: it is never built from its
		// repr, by position or by name, whoever may read the repr.
		if let DeclKind::Enum(enum_index) = kind {
			self.report_enum_constructed_from_repr(enum_index, span);
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		if matches!(kind, DeclKind::TypeAlias(_) | DeclKind::PackageType(_)) {
			let segment = segments.last().unwrap();
			if let PathTarget::Inaccessible(_) = walk.target {
				self.sema.diagnostics.push(report_private_identifier(
					&self.sema.decls.namespaces,
					self.builder.strings,
					segment.ident.inner,
					SourceSpan::new(self.scope.file_id, segment.ident.span),
					Some(key),
				));
			}
			let instances = super::paths::collect_package_instances(
				&self.sema.decls,
				self.scope.namespace,
				segments,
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
			if let Some(expr) = self.try_build_type_construction(
				ty, segment, arguments, expected, span,
			) {
				return expr;
			}
			self.report_decl_not_a_value(key, kind, segment, callee_span);
			self.build_unchecked_arguments(arguments);
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		// Any other item is called as the value it names.
		if !matches!(kind, DeclKind::Struct(_) | DeclKind::Function(_)) {
			let callee = self.build_path(segments, None, callee_span);
			return self.build_value_call(callee, arguments, span);
		}
		let DeclKind::Struct(struct_index) = kind else {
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
			let DeclKind::Function(function_index) = kind else {
				unreachable!("any other item is called as a value")
			};
			let pkg_args = self.sema.compose_path_package_args(
				self.scope.namespace,
				segments,
				self.sema.decls.package_id(key),
			);
			return self.build_function_call(
				Callee::new(
					self.sema,
					function_index,
					&pkg_args,
					pkg_args.len(),
				),
				segments.last().unwrap(),
				None,
				arguments,
				expected,
				span,
			);
		};
		let segment = segments.last().unwrap();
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
		// The struct's type arguments are learned within this call: from what
		// is written on its name, the expected type, and then the fields.
		let pkg_args = self.sema.compose_path_package_args(
			self.scope.namespace,
			segments,
			self.sema.decls.package_id(key),
		);
		let type_args =
			self.struct_type_args(struct_index, &pkg_args, segment, expected);
		self.build_construction(
			struct_index,
			type_args,
			segment.ident.span,
			Some(segment),
			arguments,
			expected,
			span,
		)
	}

	/// Constructs a struct named through a type alias, package type, or
	/// associated type; rejects an enum with `EnumConstructedFromRepr` and
	/// propagates `Type::Error`. Returns `None` when `ty` names any other type.
	fn try_build_type_construction(
		&mut self,
		ty: TypeIndex,
		segment: &ast::PathSegment,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> Option<ExprIdx> {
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
				let mut type_args: SmallVec<
					[Option<TypeIndex>; INLINE_GENERIC_ARGS],
				> = (self.sema.types)
					.list(type_args)
					.iter()
					.map(|&arg| Some(arg))
					.collect();
				self.hint_struct_type_args(
					struct_index,
					&mut type_args,
					expected,
				);
				Some(self.build_construction(
					struct_index,
					type_args,
					segment.ident.span,
					None,
					arguments,
					expected,
					span,
				))
			}
			Type::Enum { enum_index, .. } => {
				self.report_enum_constructed_from_repr(enum_index, span);
				self.build_unchecked_arguments(arguments);
				Some(self.body.push(ExprKind::Error, TypeIndex::ERROR, span))
			}
			Type::Error => {
				self.build_unchecked_arguments(arguments);
				Some(self.body.push(ExprKind::Error, TypeIndex::ERROR, span))
			}
			_ => None,
		}
	}

	fn report_enum_constructed_from_repr(
		&mut self,
		enum_index: EnumIdx,
		span: TextSpan,
	) {
		let name = self.sema.decls.name(enum_index).inner;
		let name = self.builder.strings.resolve(name).unwrap();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::EnumConstructedFromRepr.code())
				.with_message(format!(
					"enum `{name}` is not constructed from its repr"
				))
				.with_label(
					Label::primary(self.scope.file_id, span)
						.with_message("its values are its variants"),
				)
				.with_note(format!(
					"name a variant, `{name}::Variant`; for a value of every \
					 number, declare a struct holding it"
				)),
		);
	}

	/// The construction of `struct_index` from `arguments`, its type
	/// arguments as known before the fields are (`None` where unknown).
	#[allow(clippy::too_many_arguments)]
	fn build_construction(
		&mut self,
		struct_index: StructIdx,
		type_args: SmallVec<[Option<TypeIndex>; INLINE_GENERIC_ARGS]>,
		name_span: TextSpan,
		segment: Option<&ast::PathSegment>,
		arguments: Arguments<'_>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let target = CallTarget::struct_constructor(self.sema, struct_index);
		let mut type_args: Box<[TypeIndex]> =
			self.fill_infer_vars(target.generic_frame(), name_span, &type_args);
		let expected = expected
			.map(|expected| self.infer.resolve(&mut self.sema.types, expected));
		if let Some(expected) = expected
			&& expected != TypeIndex::ERROR
		{
			let expected = self.context().normalized(expected);
			let constructed =
				self.sema.types.intern_struct(struct_index, &type_args);
			let _ = self.infer.unify(&self.sema.types, expected, constructed);
			for arg in &mut type_args {
				*arg = self.infer.resolve(&mut self.sema.types, *arg);
			}
		}
		let mut given = GivenArguments::new();
		let reported = self.build_arguments(
			&target,
			&mut type_args,
			arguments,
			&mut given,
			span,
		);
		// A reported argument list may be why a type argument stays unknown.
		let already_reported = expected == Some(TypeIndex::ERROR)
			|| reported
			|| given.iter().any(|argument| {
				self.sema.types.has_error(self.body.ty(argument.value))
			});
		if already_reported {
			for arg in &mut type_args {
				self.infer.bind_to_error(&self.sema.types, *arg);
			}
		}
		for arg in &mut type_args {
			*arg = self.infer.resolve(&mut self.sema.types, *arg);
		}
		self.expect_arguments(target.generic_frame(), &type_args, &mut given);
		let args =
			self.use_args(&target, name_span, segment, &type_args, &given);
		let pkg_frame = self.sema.generic_frames.package_frame(
			self.sema.structs[usize::from(struct_index)].generic_params,
		);
		let proven = self.sema.generic_frames.generic_count(pkg_frame);
		self.check_use_bounds(&target, proven, name_span, args);
		let fields = self.arguments_value(
			&target,
			&type_args,
			&given,
			0,
			reported,
			arguments.span,
		);
		let ty = self.sema.types.intern_struct(struct_index, &type_args);
		let ty = self.sema.types.collapse_error(ty);
		// Fields need nothing; the value made of them does.
		let ty = self.require_stack_value(ty, span);
		self.body.push(
			ExprKind::StructConstructor {
				struct_index,
				fields,
			},
			ty,
			span,
		)
	}

	/// What a constructed struct's type arguments are known to be before its
	/// fields are: the ones written on its name (`Wrapper<u32>(..)`, a `_`
	/// anywhere in one unknown), else the expected type's when that is this
	/// struct. `None` per parameter when neither gives one; `ERROR` per
	/// parameter when the written count is wrong.
	fn struct_type_args(
		&mut self,
		struct_index: StructIdx,
		pkg_args: &[TypeIndex],
		segment: &ast::PathSegment,
		expected: Option<TypeIndex>,
	) -> SmallVec<[Option<TypeIndex>; INLINE_GENERIC_ARGS]> {
		let params_frame =
			self.sema.structs[usize::from(struct_index)].generic_params;
		let own = self
			.sema
			.generic_frames
			.own_frame(params_frame, GenericFrameOwner::Struct(struct_index));
		let own_len = self.sema.generic_frames.params(own).len();
		let mut type_args: SmallVec<[Option<TypeIndex>; INLINE_GENERIC_ARGS]> =
			(pkg_args.iter())
				.map(|&arg| Some(arg))
				.chain(std::iter::repeat_n(None, own_len))
				.collect();
		self.write_type_args(
			segment,
			own,
			GenericFrameOwner::Struct(struct_index),
			&mut type_args,
		);
		self.hint_struct_type_args(struct_index, &mut type_args, expected);
		type_args
	}

	fn hint_struct_type_args(
		&mut self,
		struct_index: StructIdx,
		type_args: &mut [Option<TypeIndex>],
		expected: Option<TypeIndex>,
	) {
		let Some(expected) = expected else {
			return;
		};
		// A disagreement teaches nothing: the construction's own type is held
		// to the expected one where the call is checked.
		let expected = self.context().normalized(expected);
		if let Type::Struct {
			struct_index: hinted,
			type_args: hints,
		} = *self.sema.types.resolve(expected)
			&& hinted == struct_index
		{
			for (at, arg) in type_args.iter_mut().enumerate() {
				learn_slot(arg, self.sema.types.list(hints)[at]);
			}
		}
	}

	/// Writes the type arguments written on `segment` for the parameters of
	/// `params_frame` into their slots of `type_args`, the flat list of its
	/// chain, checked against their parameters' kinds; their bounds are the
	/// call's to prove. A written `_` is an `InferVar`, and a parameter left
	/// out keeps its empty slot, for the call to infer. Arguments that bind
	/// no parameters make every slot of the frame `ERROR`.
	fn write_type_args(
		&mut self,
		segment: &ast::PathSegment,
		params_frame: GenericFrameIdx,
		owner: GenericFrameOwner,
		type_args: &mut [Option<TypeIndex>],
	) {
		if segment.type_args.is_none() {
			return;
		}
		let start = self.sema.generic_frames.parent_count(params_frame);
		let len = self.sema.generic_frames.params(params_frame).len();
		let slots = &mut type_args[start..start + len];
		let Some(bound) = self.builder.bind_written_type_args(
			self.sema,
			&mut self.obligations.types,
			self.scope,
			segment,
			params_frame,
			owner,
			&mut InferPolicy::Infer(&mut self.infer),
			OmittedTypeArgs::Inferred,
		) else {
			slots.fill(Some(TypeIndex::ERROR));
			return;
		};
		// Each argument is a type written in its own right, as a local's
		// is, not part of one that is checked whole.
		for (&written, &ty) in bound.written.iter().zip(&bound.types) {
			if let (Some(written), Some(ty)) = (written, ty)
				&& ty != TypeIndex::ERROR
			{
				let site = SourceSpan::new(
					self.scope.file_id,
					self.ast().generic_argument_span(written),
				);
				self.obligations.types.push(TypeObligation::WellFormed {
					frame: self.scope.generic_frame,
					ty,
					reference: site,
				});
			}
		}
		let mut args: SmallVec<[TypeIndex; 4]> = (bound.types.iter())
			.map(|ty| ty.unwrap_or(TypeIndex::ERROR))
			.collect();
		self.sema.check_argument_kinds(
			self.builder.strings,
			&mut self.obligations.types,
			self.scope,
			self.builder.asts,
			params_frame,
			&bound.written,
			&mut args,
		);
		for ((slot, ty), written) in
			slots.iter_mut().zip(args).zip(&bound.types)
		{
			if written.is_some() {
				*slot = Some(ty);
			}
		}
	}

	/// The flat `type_args` of a use of `target` through `segment`, each
	/// with where it is given: the argument written on `segment` for it, as
	/// `bind_type_args` pairs them, else the
	/// value given for a parameter declared as that type parameter (a
	/// receiver for `Self`), else the name.
	fn use_args(
		&mut self,
		target: &CallTarget,
		name_span: TextSpan,
		segment: Option<&ast::PathSegment>,
		type_args: &[TypeIndex],
		given: &[GivenArgument],
	) -> GenericArgs {
		let frame = target.generic_frame();
		let ast = self.ast();
		// Only the target's own parameters are written on its name.
		let written = segment
			.filter(|_| {
				frame != GenericFrameIdx::ROOT
					&& self.sema.generic_frames.owner(frame)
						== target.kind.owner()
			})
			.and_then(|segment| {
				bound_type_args(
					ast,
					ast.segment_type_args(segment),
					self.sema.generic_frames.params(frame),
				)
			})
			.unwrap_or_default();
		let written_from = self.sema.generic_frames.parent_count(frame);
		let identity = self.sema.generic_frames.identity_args(frame);
		let body = &self.body;
		let span_of = |slot: usize| {
			if let Some(&Some(written)) = slot
				.checked_sub(written_from)
				.and_then(|at| written.get(at))
			{
				return ast.generic_argument_span(written);
			}
			given
				.iter()
				.find(|argument| argument.declared == identity[slot])
				.map_or(name_span, |argument| body.span(argument.value))
		};
		self.sema.generic_args.push(
			type_args
				.iter()
				.enumerate()
				.map(|(slot, &ty)| (ty, span_of(slot))),
		)
	}

	/// Proves, for a use's final `args`, the bounds of each frame on
	/// `target`'s chain after the first `proven` arguments: the selection
	/// proved those.
	fn check_use_bounds(
		&mut self,
		target: &CallTarget,
		proven: usize,
		name_span: TextSpan,
		args: GenericArgs,
	) {
		self.check_frame_bounds(
			target.generic_frame(),
			proven,
			name_span,
			args,
		);
	}

	/// Proves, for a use's final `args`, the bounds of each frame on `frame`'s
	/// chain after the first `proven` arguments: the selection proved those.
	fn check_frame_bounds(
		&mut self,
		mut frame: GenericFrameIdx,
		proven: usize,
		name_span: TextSpan,
		args: GenericArgs,
	) {
		while frame != GenericFrameIdx::ROOT {
			let start = self.sema.generic_frames.parent_count(frame);
			if start >= proven {
				let own = self.sema.generic_frames.params(frame).len();
				self.sema.record_bounds_check(
					&mut self.obligations.types,
					self.scope.generic_frame,
					BoundRequirements::Frame {
						frame,
						args: args.prefix(start + own),
					},
					SourceSpan::new(self.scope.file_id, name_span),
					self.sema.generic_frames.owner(frame),
				);
			}
			frame = self.sema.generic_frames.parent(frame).unwrap();
		}
	}

	/// The target type `Self` names inside an impl around this body, recorded
	/// as what `Self` refers to, with any written type arguments reported.
	/// `None` when not inside an impl.
	fn impl_self_target(
		&mut self,
		segment: &ast::PathSegment,
	) -> Option<TypeIndex> {
		let site = SourceSpan::new(self.scope.file_id, segment.ident.span);
		let (impl_kind, target) =
			self.sema.resolve_impl_self(self.scope.generic_frame)?;
		self.sema.resolutions.record(
			Site::Name(site),
			match impl_kind {
				ImplKind::Inherent(index) => Reference::InherentImplSelf(index),
				ImplKind::Trait(index) => Reference::TraitImplSelf(index),
			},
		);
		if segment.type_args.is_some() {
			self.builder.resolve_rejected_type_args(
				self.sema,
				&mut self.obligations.types,
				self.scope,
				segment,
				&mut InferPolicy::Infer(&mut self.infer),
			);
			self.sema.diagnostics.push(
				self.sema.report_type_args_on_impl_self(
					self.builder.strings,
					self.ast(),
					self.scope.file_id,
					segment,
					impl_kind,
				),
			);
		}
		Some(target)
	}

	fn report_self_not_in_impl(&mut self, span: TextSpan) {
		let site = SourceSpan::new(self.scope.file_id, span);
		// A trait's `Self` is the type implementing it, which is not
		// known to be a struct; elsewhere `Self` names nothing.
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::CannotCallExpression.code())
				.with_message("`Self` names no struct here")
				.with_label(site.primary_label())
				.with_note(
					"`Self` is constructed only inside an impl for a struct",
				),
		);
	}

	fn report_self_not_a_struct(&mut self, target: TypeIndex, span: TextSpan) {
		if target == TypeIndex::ERROR {
			return;
		}
		let site = SourceSpan::new(self.scope.file_id, span);
		let target = self
			.sema
			.type_formatter_in(self.builder.strings, self.assumption_env)
			.display_type(target);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::CannotCallExpression.code())
				.with_message(format!(
					"`Self` is `{target}`, which is not a struct"
				))
				.with_label(site.primary_label())
				.with_note("only a struct is constructed through `Self`"),
		);
	}

	/// Whether every field of `struct_index` is visible here, which is where
	/// its constructor is.
	fn constructor_accessible(&self, struct_index: StructIdx) -> bool {
		self.sema
			.decls
			.constructor_accessible(self.scope.namespace, struct_index)
	}

	fn report_local_in_static_data(&mut self, span: TextSpan) {
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::LocalInStaticData.code())
				.with_message("a local variable cannot be used in static data")
				.with_label(
					Label::primary(self.scope.file_id, span)
						.with_message("a runtime value"),
				)
				.with_note(
					"a string or array literal is placed as data before the \
					 program runs, so its elements are constant expressions",
				),
		);
	}

	fn report_struct_used_as_value(&mut self, name: SymbolU32, span: TextSpan) {
		let name = self.builder.strings.resolve(name).unwrap();
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::StructUsedAsValue.code())
				.with_message(format!(
					"expected a value, found struct `{name}`"
				))
				.with_label(Label::primary(self.scope.file_id, span))
				.with_note(format!(
					"a struct's name is only a value when it is called: \
					 `{name}(...)`; to pass a constructor, pass a function \
					 that calls it"
				)),
		);
	}

	fn report_private_constructor(
		&self,
		struct_index: StructIdx,
		key: Option<ItemLoc>,
		segment: &ast::PathSegment,
	) -> Diagnostic<FileId> {
		let decl = &self.sema.decls.structs[usize::from(struct_index)];
		let strings = &*self.builder.strings;
		let name = strings
			.resolve(self.sema.decls.item(decl.loc).name.inner)
			.unwrap();
		let private: Vec<String> = self
			.sema
			.decls
			.fields
			.names(decl.fields)
			.iter()
			.zip(self.sema.decls.fields.visibility(decl.fields))
			.enumerate()
			.filter(|(_, (_, visibility))| **visibility == Visibility::Private)
			.map(|(at, (name, _))| match name {
				Some(name) => {
					format!("`{}`", strings.resolve(*name).unwrap())
				}
				None => format!("field {at}"),
			})
			.collect();
		let site = SourceSpan::new(self.scope.file_id, segment.ident.span);
		if private.is_empty() {
			return report_private_identifier(
				&self.sema.decls.namespaces,
				strings,
				segment.ident.inner,
				site,
				key,
			);
		}
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::PrivateItem.code())
			.with_message(format!(
				"the constructor of struct `{name}` is private"
			))
			.with_label(
				site.primary_label().with_message("private constructor"),
			);
		let fields = &self.sema.decls.fields;
		for (at, visibility) in
			fields.visibility(decl.fields).iter().enumerate()
		{
			let field = crate::tir::decls::FieldIdx::new(at as u32);
			if *visibility == Visibility::Private
				&& fields.name(decl.fields, field).is_some()
			{
				diagnostic = diagnostic.with_label(
					SourceSpan::new(
						self.sema.decls.file_id(decl.loc),
						fields.name_span(decl.fields, field),
					)
					.secondary_label()
					.with_message("private field"),
				);
			}
		}
		let fields = private.join(", ");
		diagnostic
			.with_note(format!(
				"a constructor is private if any field is: {fields} of `{name}` \
				 {} private",
				if private.len() == 1 { "is" } else { "are" }
			))
			.with_note(format!(
				"make every field of `{name}` `pub`, or expose a `pub func` that \
				 constructs it"
			))
	}

	fn build_unary(
		&mut self,
		op: Spanned<UnaryOp>,
		operand: ast::ExprId,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		// Every unary operator's method returns `Self`: the operand is expected
		// to have the result's type, and an untyped operand leaves the node
		// untyped until context coerces both.
		let operand = self.build(operand, expected);
		let ty = self.require_known_head(self.body.ty(operand));
		if ty == TypeIndex::ERROR {
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		if ty == TypeIndex::NEVER {
			// The operand never produces a value, so no operator is applied
			// and the unary expression itself diverges.
			return self.body.push(
				ExprKind::PrimitiveUnary {
					op: op.inner,
					operand,
				},
				TypeIndex::NEVER,
				span,
			);
		}
		if self.sema.types.is_unplaced(ty) {
			return self.report_operator_on_literal(
				op.inner.as_str(),
				operand,
				span,
			);
		}
		if ty.is_const_kind() {
			return self.body.push(
				ExprKind::PrimitiveUnary {
					op: op.inner,
					operand,
				},
				ty,
				span,
			);
		}
		let (kind, ty) = self.select_unary(op, operand);
		self.body.push(kind, ty, span)
	}

	fn build_binary(
		&mut self,
		op: Spanned<BinaryOp>,
		left: ast::ExprId,
		right: ast::ExprId,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		match op.inner {
			BinaryOp::And | BinaryOp::Or => {
				let lhs = self.check(left, TypeIndex::BOOL);
				let rhs = self.check(right, TypeIndex::BOOL);
				return self.body.push(
					ExprKind::PrimitiveBinary {
						op: op.inner,
						lhs,
						rhs,
					},
					TypeIndex::BOOL,
					span,
				);
			}
			BinaryOp::Assign => {
				return self.build_assign(left, right, span);
			}
			BinaryOp::AddAssign
			| BinaryOp::SubAssign
			| BinaryOp::MulAssign
			| BinaryOp::DivAssign
			| BinaryOp::RemAssign
			| BinaryOp::BitAndAssign
			| BinaryOp::BitOrAssign
			| BinaryOp::BitXorAssign
			| BinaryOp::LeftShiftAssign
			| BinaryOp::RightShiftAssign => {
				return self.build_compound_assign(op, left, right, span);
			}
			_ => {}
		}
		// An arithmetic or bitwise method returns `Self`, so its operands are
		// expected to have the result's type; a comparison returns `Bool`
		// whatever they are.
		let expected = if is_comparison(op.inner) {
			None
		} else {
			expected
		};
		// Both operands share one type (every operator trait takes
		// `rhs: Self`): a typed left side is what the right one is expected to
		// be, and below, a typed side gives its type to an untyped one.
		let lhs = self.build(left, expected);
		let left_ty =
			self.infer.resolve(&mut self.sema.types, self.body.ty(lhs));
		// A diverging left operand has no type to lend the right one, so it
		// must not become the right side's expectation.
		let rhs = if self.sema.types.needs_context(left_ty)
			|| left_ty == TypeIndex::NEVER
		{
			self.build(right, expected)
		} else {
			self.build(right, Some(left_ty))
		};
		let left_ty = self.require_known_head(self.body.ty(lhs));
		let right_ty = self.require_known_head(self.body.ty(rhs));
		if left_ty == TypeIndex::ERROR || right_ty == TypeIndex::ERROR {
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		if left_ty == TypeIndex::NEVER || right_ty == TypeIndex::NEVER {
			return self
				.build_diverging_binary(op, lhs, rhs, left_ty, right_ty, span);
		}
		// Data not placed in a memory has no operators of its own.
		for (ty, operand) in [(left_ty, lhs), (right_ty, rhs)] {
			if self.sema.types.is_unplaced(ty) {
				return self.report_operator_on_literal(
					op.inner.as_str(),
					operand,
					span,
				);
			}
		}
		let operand_ty = match (
			self.sema.types.has_const_kind(left_ty),
			self.sema.types.has_const_kind(right_ty),
		) {
			(true, true) => {
				if is_comparison(op.inner) {
					return self.report_untyped_comparison(span);
				}
				// Two literals are a character if either is, else a float if
				// either is; anything else untyped (a tuple of literals) keeps
				// the left side's shape.
				let ty =
					if !left_ty.is_const_kind() || !right_ty.is_const_kind() {
						left_ty
					} else if left_ty == TypeIndex::CONST_CHAR
						|| right_ty == TypeIndex::CONST_CHAR
					{
						TypeIndex::CONST_CHAR
					} else if left_ty == TypeIndex::CONST_FLOAT
						|| right_ty == TypeIndex::CONST_FLOAT
					{
						TypeIndex::CONST_FLOAT
					} else {
						TypeIndex::CONST_INT
					};
				return self.body.push(
					ExprKind::PrimitiveBinary {
						op: op.inner,
						lhs,
						rhs,
					},
					ty,
					span,
				);
			}
			(true, false) => {
				self.coerce(lhs, right_ty);
				right_ty
			}
			(false, true) => {
				self.coerce(rhs, left_ty);
				left_ty
			}
			(false, false) => {
				if left_ty != right_ty
					&& left_ty != TypeIndex::ERROR
					&& right_ty != TypeIndex::ERROR
				{
					let diagnostic = self
						.context()
						.report_type_mismatch(left_ty, right_ty, rhs);
					self.sema.diagnostics.push(diagnostic);
					return self.body.push(
						ExprKind::Error,
						TypeIndex::ERROR,
						span,
					);
				}
				left_ty
			}
		};
		let (kind, ty) = self.select_binary(op, lhs, rhs, operand_ty);
		self.body.push(kind, ty, span)
	}

	/// A binary with at least one `Never` operand. Since `!` fits every type,
	/// a lone diverging side lets the other side choose the operator; when
	/// that side is an untyped literal the node stays untyped for its context,
	/// exactly as two literals do. Two diverging operands apply no operator
	/// at all and are themselves `Never`.
	fn build_diverging_binary(
		&mut self,
		op: Spanned<BinaryOp>,
		lhs: ExprIdx,
		rhs: ExprIdx,
		left_ty: TypeIndex,
		right_ty: TypeIndex,
		span: TextSpan,
	) -> ExprIdx {
		if left_ty == TypeIndex::NEVER && right_ty == TypeIndex::NEVER {
			return self.body.push(
				ExprKind::PrimitiveBinary {
					op: op.inner,
					lhs,
					rhs,
				},
				TypeIndex::NEVER,
				span,
			);
		}
		let live_ty = if left_ty == TypeIndex::NEVER {
			right_ty
		} else {
			left_ty
		};
		// Data not placed in a memory has no operators of its own.
		if self.sema.types.is_unplaced(live_ty) {
			let live = if left_ty == TypeIndex::NEVER {
				rhs
			} else {
				lhs
			};
			return self.report_operator_on_literal(
				op.inner.as_str(),
				live,
				span,
			);
		}
		if self.sema.types.has_const_kind(live_ty) {
			if is_comparison(op.inner) {
				return self.report_untyped_comparison(span);
			}
			return self.body.push(
				ExprKind::PrimitiveBinary {
					op: op.inner,
					lhs,
					rhs,
				},
				live_ty,
				span,
			);
		}
		let (kind, ty) = self.select_binary(op, lhs, rhs, live_ty);
		self.body.push(kind, ty, span)
	}

	/// A comparison between untyped literals — or between one and a
	/// diverging operand — has no concrete type from which to choose its
	/// instruction.
	fn report_untyped_comparison(&mut self, span: TextSpan) -> ExprIdx {
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(
					DiagnosticCode::ComparisonTypeAnnotationRequired.code(),
				)
				.with_message(
					"type annotation required to compare untyped constants",
				)
				.with_label(Label::primary(self.scope.file_id, span)),
		);
		self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
	}

	/// The node for a unary operator on an operand of concrete type, and its
	/// type. Pushes nothing but call arguments, so a caller can rewrite a node
	/// in place with it.
	fn select_unary(
		&mut self,
		op: Spanned<UnaryOp>,
		operand: ExprIdx,
	) -> (ExprKind, TypeIndex) {
		let ty = self.body.ty(operand);
		let Some(lookup) = self.operator_impl(
			ty,
			self.sema.operators.unary(op.inner),
			self.body.span(operand),
			op.span,
			op.inner.as_str(),
		) else {
			return (ExprKind::Error, TypeIndex::ERROR);
		};
		if is_primitive_unary(op.inner, ty) {
			let kind = ExprKind::PrimitiveUnary {
				op: op.inner,
				operand,
			};
			return (kind, ty);
		}
		(self.method_call(lookup, ty, operand, None), ty)
	}

	/// The node for a binary operator on operands of concrete type `ty`, and
	/// its type. See `select_unary`.
	fn select_binary(
		&mut self,
		op: Spanned<BinaryOp>,
		lhs: ExprIdx,
		rhs: ExprIdx,
		ty: TypeIndex,
	) -> (ExprKind, TypeIndex) {
		// Enums compare natively, by their repr.
		if is_comparison(op.inner)
			&& matches!(self.sema.types.resolve(ty), Type::Enum { .. })
		{
			let kind = ExprKind::PrimitiveBinary {
				op: op.inner,
				lhs,
				rhs,
			};
			return (kind, TypeIndex::BOOL);
		}
		let Some(lookup) = self.operator_impl(
			ty,
			self.sema.operators.binary(op.inner),
			self.body.span(lhs),
			op.span,
			op.inner.as_str(),
		) else {
			return (ExprKind::Error, TypeIndex::ERROR);
		};
		let result = if is_comparison(op.inner) {
			TypeIndex::BOOL
		} else {
			ty
		};
		if is_primitive_binary(op.inner, ty) {
			let kind = ExprKind::PrimitiveBinary {
				op: op.inner,
				lhs,
				rhs,
			};
			return (kind, result);
		}
		(self.method_call(lookup, ty, lhs, Some(rhs)), result)
	}

	/// Whether `ty` implements the operator's trait, and through what. `None`
	/// when it does not (reported here) or `ty` is already an error.
	fn operator_impl(
		&mut self,
		ty: TypeIndex,
		method: Option<OperatorMethod>,
		operand_span: TextSpan,
		op_span: TextSpan,
		op: &str,
	) -> Option<(OperatorMethod, TraitImplLookup)> {
		if ty == TypeIndex::ERROR {
			return None;
		}
		let found = match method {
			Some(method) => {
				match self.sema.find_trait_impl_query(
					self.builder.strings,
					self.assumption_env,
					ty,
					method.trait_index,
				) {
					Ok(found) => found.map(|lookup| (method, lookup)),
					Err(error) => {
						let site = SourceSpan::new(self.scope.file_id, op_span);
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
							_ => {}
						}
						return None;
					}
				}
			}
			None => None,
		};
		if found.is_none() {
			// A pointer could mean either of two comparisons, so it has
			// neither: the help names both spellings.
			let pointer_equality =
				matches!(self.sema.types.resolve(ty), Type::Pointer { .. })
					&& method.is_some_and(|method| {
						Some(method.trait_index)
							== self.sema.decls.intrinsics.partial_eq
					});
			let ty = self
				.sema
				.type_formatter_in(self.builder.strings, self.assumption_env)
				.display_type(ty)
				.to_string();
			let label = Label::primary(self.scope.file_id, operand_span);
			let (message, label) = match method {
				Some(method) => {
					let name = self.sema.decls.name(method.trait_index).inner;
					let name = self.builder.strings.resolve(name).unwrap();
					(
						format!(
							"the trait bound `{ty}: {name}` is not satisfied"
						),
						label.with_message(format!(
							"the trait `{name}` is not implemented for `{ty}`"
						)),
					)
				}
				None => (format!("cannot apply `{op}` to `{ty}`"), label),
			};
			let mut diagnostic = Diagnostic::error()
				.with_code(DiagnosticCode::TraitBoundViolation.code())
				.with_message(message)
				.with_label(label)
				.with_label(
					Label::secondary(self.scope.file_id, op_span)
						.with_message(format!("required by `{op}`")),
				);
			if pointer_equality {
				diagnostic = diagnostic.with_note(
					"compare `ptr::address(a) == ptr::address(b)` for the \
					 same place, or `a.* == b.*` for equal contents",
				);
			}
			self.sema.diagnostics.push(diagnostic);
		}
		found
	}

	/// A call of the operator's method on operands of type `ty`, with the
	/// first as the receiver and the other, if any, as its argument: the
	/// selected impl's own, or the trait's declaration when the receiver is
	/// abstract or the impl inherits a default.
	fn method_call(
		&mut self,
		selected: (OperatorMethod, TraitImplLookup),
		ty: TypeIndex,
		receiver: ExprIdx,
		operand: Option<ExprIdx>,
	) -> ExprKind {
		let span = self.body.span(receiver);
		let selected_method = self.select_operator_method(selected, ty, span);
		let callee = match selected_method {
			SelectedMethod::Concrete { function, .. } => function,
			SelectedMethod::Abstract { method, .. } => method,
		};
		let receiver = if let Some(mode) =
			self.sema.decls.param_mode(callee, 0).borrow_mode()
			&& !matches!(self.body.kind(receiver), ExprKind::Borrow { .. })
		{
			let recv_span = self.body.span(receiver);
			self.wrap_borrow(mode, receiver, recv_span)
		} else {
			receiver
		};
		let args = match operand {
			Some(rhs) => {
				if let Some(mode) =
					self.sema.decls.param_mode(callee, 1).borrow_mode()
				{
					let rhs_span = self.body.span(rhs);
					self.wrap_borrow(mode, rhs, rhs_span)
				} else {
					rhs
				}
			}
			None => self.pack([], ElementOrder::InOrder, TypeIndex::UNIT, span),
		};
		match selected_method {
			SelectedMethod::Concrete {
				function,
				type_args,
			} => ExprKind::MethodCall {
				function,
				type_args,
				receiver,
				args,
			},
			SelectedMethod::Abstract { method, type_args } => {
				ExprKind::AbstractMethodCall {
					method,
					type_args,
					receiver,
					args,
				}
			}
		}
	}

	/// Which method an operator on operands of type `ty` calls, with its type
	/// arguments: the selected impl's own, with the impl's arguments, or the
	/// trait's declaration, with `ty` as `Self`, when the receiver is
	/// abstract or the impl inherits a default.
	fn select_operator_method(
		&mut self,
		(method, lookup): (OperatorMethod, TraitImplLookup),
		ty: TypeIndex,
		span: TextSpan,
	) -> SelectedMethod {
		if let TraitImplLookup::Concrete { impl_index, args } = lookup
			&& let TraitMemberSelection::Impl(
				MemberKind::Method(function) | MemberKind::Function(function),
			) = self.sema.decls.select_trait_member(
				impl_index,
				MemberKind::Method(method.method),
			) {
			return SelectedMethod::Concrete {
				function,
				type_args: self
					.sema
					.generic_args
					.push(args.iter().map(|&arg| (arg, span))),
			};
		}
		SelectedMethod::Abstract {
			method: method.method,
			type_args: self.sema.generic_args.push([(ty, span)]),
		}
	}

	/// `memory`'s `Size` (`<memory as Memory>::Size`), normalized; `ERROR`
	/// when the core declares no `Memory`.
	fn memory_size(&mut self, memory: TypeIndex) -> TypeIndex {
		let Some(projection) = self.sema.memory_size(memory) else {
			return TypeIndex::ERROR;
		};
		self.context().normalized(projection)
	}

	/// Gives an untyped subtree the type `target`, checking each literal is
	/// representable as it. Reports and leaves the offending node at `ERROR`
	/// when one does not.
	fn coerce(&mut self, expr: ExprIdx, target: TypeIndex) {
		// `!` fits every type and never produces a value, so there is nothing
		// to convert. Treating it as an untyped literal here would try to
		// select an operator for it or fail the literal-only coercion path.
		if self.body.ty(expr) == TypeIndex::NEVER {
			return;
		}
		// A target with an error anywhere in it (`heap::*[u8; NOPE]`), or a
		// projection that failed to normalize (e.g. a poisoned `heap::Size`),
		// was reported where it was written.
		let span = self.body.span(expr);
		let target =
			match self
				.context()
				.normalize_at(target, RewriteMode::Types, span)
			{
				Ok(target) if !self.sema.types.has_error(target) => target,
				_ => {
					self.body.set_ty(expr, TypeIndex::ERROR);
					return;
				}
			};
		// An untyped constant's body is of its kind already, and stays
		// untyped.
		if target.is_const_kind() {
			let actual = self.body.ty(expr);
			if actual != target {
				let diagnostic =
					self.context().report_type_mismatch(target, actual, expr);
				self.sema.diagnostics.push(diagnostic);
				self.body.set_ty(expr, TypeIndex::ERROR);
			}
			return;
		}
		match self.body.kind(expr) {
			ExprKind::Const { .. }
				if self.sema.types.is_unplaced(self.body.ty(expr)) =>
			{
				return self.place_constant(expr, target);
			}
			ExprKind::Const { .. }
			| ExprKind::AbstractConst { .. }
			| ExprKind::ConstParam { .. } => {
				return self.coerce_constant(expr, target);
			}
			ExprKind::String(_)
			| ExprKind::Array { .. }
			| ExprKind::ArrayRepeat { .. } => {
				return self.coerce_static(expr, target);
			}
			ExprKind::Tuple { elements, order } => {
				return self.coerce_tuple(expr, elements, order, target);
			}
			// A block is untyped through its result, an `if` through its
			// branches: each untyped one takes the type.
			ExprKind::Block {
				result: Some(result),
				..
			} => {
				self.coerce(result, target);
				return self.body.set_ty(expr, target);
			}
			ExprKind::IfElse {
				then_block,
				else_block: Some(else_block),
				..
			} => {
				for branch in [then_block, else_block] {
					if self.sema.types.needs_context(self.body.ty(branch)) {
						self.coerce(branch, target);
					}
				}
				return self.body.set_ty(expr, target);
			}
			ExprKind::Match { arms, .. } => {
				let bodies: Vec<ExprIdx> =
					self.body.arms(arms).iter().map(|arm| arm.body).collect();
				for arm in bodies {
					if self.sema.types.needs_context(self.body.ty(arm)) {
						self.coerce(arm, target);
					}
				}
				return self.body.set_ty(expr, target);
			}
			_ => {}
		}
		let concrete_types =
			self.sema.concrete_types(self.assumption_env, target);
		if let ConcreteTypes::Open = concrete_types {
			let diagnostic = self.context().report_found_mismatch(expr, target);
			self.sema.diagnostics.push(diagnostic);
			return self.body.set_ty(expr, TypeIndex::ERROR);
		}
		self.coerce_against(expr, target, &concrete_types);
	}

	/// Gives an untyped constant the type `target`. Whether its value is
	/// representable is decided once values exist (`decide_representable`), as
	/// a constant's body reads none.
	fn coerce_constant(&mut self, expr: ExprIdx, target: TypeIndex) {
		if let ConcreteTypes::Open =
			self.sema.concrete_types(self.assumption_env, target)
		{
			let diagnostic = self.context().report_found_mismatch(expr, target);
			self.sema.diagnostics.push(diagnostic);
			return self.body.set_ty(expr, TypeIndex::ERROR);
		}
		self.body.set_ty(expr, target);
		self.obligations
			.exprs
			.push(ExprObligation::Representable { expr, target });
	}

	/// Extracts the compile-time constant term an expression represents when
	/// coerced into a singleton type `const V`.
	fn expr_singleton_term(&mut self, expr: ExprIdx) -> Option<TypeIndex> {
		match self.body.kind(expr) {
			ExprKind::Int(bits) => {
				Some(self.sema.types.intern(Type::value(bits)))
			}
			ExprKind::PrimitiveUnary {
				op: ast::UnaryOp::InvertSign,
				operand,
			} => match self.body.kind(operand) {
				ExprKind::Int(bits) => Some(
					self.sema.types.intern(Type::exact_int(-i128::from(bits))),
				),
				_ => None,
			},
			ExprKind::Char(ch) => {
				Some(self.sema.types.intern(Type::CharValue(ch)))
			}
			ExprKind::ConstParam { param } => Some(param),
			ExprKind::Const {
				constant,
				type_args,
			}
			| ExprKind::AbstractConst {
				constant,
				type_args,
			} => {
				let args: super::types::ImplArgs = self
					.sema
					.generic_args
					.types(type_args)
					.iter()
					.map(|&arg| self.infer.resolve(&mut self.sema.types, arg))
					.collect();
				Some(self.sema.types.intern_const_ref(constant, &args))
			}
			_ => None,
		}
	}

	/// `coerce` against the scalars a literal must be representable as:
	/// `target`'s own, or the members common to every typeset it assumes.
	fn coerce_against(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
		concrete_types: &ConcreteTypes,
	) {
		match self.body.kind(expr) {
			ExprKind::Int(value) => {
				self.coerce_int(expr, expr, target, value, false);
			}
			ExprKind::Float(_) => self.coerce_float(expr, target),
			ExprKind::Char(value) => self.coerce_char(expr, target, value),
			// `-128` is in range for `i8` though `128` is not: a negated
			// literal is checked as the negative value, which an unsigned
			// type cannot represent, whether or not it negates.
			ExprKind::PrimitiveUnary {
				op: UnaryOp::InvertSign,
				operand,
			} if let ExprKind::Int(value) = self.body.kind(operand) => {
				if self.coerce_int(expr, operand, target, value, true) {
					self.body.set_ty(expr, target);
				}
			}
			ExprKind::PrimitiveUnary { op, operand } => {
				let diagnostic = match concrete_types {
					ConcreteTypes::Target(ty) if !allows_unary(*ty, op) => {
						Some(self.context().report_found_mismatch(expr, target))
					}
					ConcreteTypes::Target(_) => None,
					ConcreteTypes::Open => {
						unreachable!("an open target takes no untyped value")
					}
					ConcreteTypes::Closed(members) => members
						.iter()
						.find(|member| !allows_unary(member.ty, op))
						.map(|&member| {
							let at = self.context().source_span(expr);
							self.sema.report_typeset_member(
								self.builder.strings,
								self.assumption_env,
								String::from("constant"),
								target,
								member,
								at,
							)
						}),
				};
				if let Some(diagnostic) = diagnostic {
					return self.context().reject(expr, diagnostic);
				}
				self.coerce(operand, target);
				self.body.set_ty(expr, target);
			}
			ExprKind::PrimitiveBinary { op, lhs, rhs } => {
				debug_assert!(
					!is_comparison(op),
					"a comparison is never untyped"
				);
				self.coerce(lhs, target);
				self.coerce(rhs, target);
				// The operator could not be checked while its operands had no
				// type; it is now, and the node is rewritten in place.
				let op = Spanned {
					inner: op,
					span: self.body.span(expr),
				};
				let (kind, ty) = self.select_binary(op, lhs, rhs, target);
				self.body.set_kind(expr, kind);
				self.body.set_ty(expr, ty);
			}
			ExprKind::Borrow { place, .. } => {
				if let super::body::PlaceKind::Temp(inner)
				| super::body::PlaceKind::Static(inner) =
					self.body.place(place).kind
				{
					self.coerce(inner, target);
					let coerced = self.body.ty(inner);
					self.body.set_place_ty(place, coerced);
					self.body.set_ty(expr, coerced);
				} else {
					unreachable!(
						"only temporary borrows can wrap untyped expressions"
					);
				}
			}
			_ => unreachable!(
				"only literals and operators over them are untyped"
			),
		}
	}

	/// Checks an integer literal (`magnitude`, optionally negated) against
	/// `target`, then gives `literal` the type `target` and returns `true`.
	/// When `target` cannot represent it, it draws the report, leaves the node
	/// at `ERROR`, and returns `false`. `report` is the node a diagnostic
	/// points at — the unary itself, for a negated literal.
	fn coerce_int(
		&mut self,
		report: ExprIdx,
		literal: ExprIdx,
		target: TypeIndex,
		magnitude: u64,
		negated: bool,
	) -> bool {
		let value = if negated {
			-i128::from(magnitude)
		} else {
			i128::from(magnitude)
		};
		let value = ExactValue::Integer(value);
		if !self.check_literal_value(report, target, value) {
			return false;
		}
		self.body.set_ty(literal, target);
		true
	}

	/// Whether the literal `expr` holds, `value`, is representable as
	/// `target`; when not, reports it and leaves `expr` at `ERROR`.
	fn check_literal_value(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
		value: ExactValue,
	) -> bool {
		let at = self.context().source_span(expr);
		let diagnostic = match self.sema.check_representable(
			self.builder.strings,
			self.assumption_env,
			target,
			value,
			Represented::Unnamed,
			at,
		) {
			Ok(()) => return true,
			Err(NotRepresentable::Report(diagnostic)) => diagnostic,
			Err(NotRepresentable::WrongKind) => {
				self.context().report_found_mismatch(expr, target)
			}
		};
		self.context().reject(expr, diagnostic);
		false
	}

	/// Gives an untyped tuple the type `target`: each element is held to the
	/// target's element at its position, which coerces the untyped ones. A
	/// target that is not a tuple as long is a mismatch.
	fn coerce_tuple(
		&mut self,
		expr: ExprIdx,
		elements: ExprRange,
		order: ElementOrder,
		target: TypeIndex,
	) {
		let targets = match *self.sema.types.resolve(target) {
			Type::Tuple { elements: targets }
				if targets.len() == elements.len() =>
			{
				targets
			}
			_ => {
				let actual = self.body.ty(expr);
				let diagnostic =
					self.context().report_type_mismatch(target, actual, expr);
				self.sema.diagnostics.push(diagnostic);
				return self.body.set_ty(expr, TypeIndex::ERROR);
			}
		};
		let mut types = vec![TypeIndex::ERROR; elements.len()];
		for at in 0..elements.len() {
			let element = self.body.args(elements)[at];
			let position = usize::from(self.body.declared_index(order, at));
			let element_target = self.sema.types.list(targets)[position];
			self.settle(element, element_target);
			types[position] = self.body.ty(element);
		}
		let ty = self.sema.types.intern_tuple(&types);
		let ty = self.sema.types.collapse_error(ty);
		self.body.set_ty(expr, ty);
	}

	/// Rounds an exact float literal at each concrete type's width.
	fn coerce_float(&mut self, expr: ExprIdx, target: TypeIndex) {
		let ExprKind::Float(value) = self.body.kind(expr) else {
			unreachable!("coerce_float reads a floating literal")
		};
		if self.check_literal_value(expr, target, ExactValue::Float(value)) {
			self.body.set_ty(expr, target);
		}
	}

	/// A character literal is a `Char`, or an integer that can represent its
	/// code point, which it then is.
	fn coerce_char(&mut self, expr: ExprIdx, target: TypeIndex, value: char) {
		if !self.check_literal_value(expr, target, ExactValue::Char(value)) {
			return;
		}
		if target != TypeIndex::CHAR {
			self.body.set_kind(expr, ExprKind::Int(u64::from(value)));
		}
		self.body.set_ty(expr, target);
	}

	/// Places a string or array literal, data in no memory: it becomes a
	/// shared pointer to an array of its length or to a slice, in whatever
	/// memory `target` names, abstract ones included. A string literal can
	/// also become a pointer to core's `String`, whose bytes it holds: its
	/// contents are UTF-8, as no escape writes a lone byte. The data is read-only,
	/// so an exclusive pointer is not one it can become. In a constant's
	/// type it stays in no memory, as the array `target` is. A string's
	/// elements are bytes; an array literal's are checked against the
	/// target's element type. Placed, a repeat's count is a length in the
	/// memory, of its `Size`.
	fn coerce_static(&mut self, expr: ExprIdx, target: TypeIndex) {
		let literal = self.body.ty(expr);
		let Type::Array {
			of: literal_of,
			length,
		} = *self.sema.types.resolve(literal)
		else {
			unreachable!("a literal is an array")
		};
		// Only an array's length can be left to the literal.
		let parts = self.context().static_target(target);
		let known = parts.is_some_and(|parts| {
			!self.sema.types.has_infer_var(parts.of)
				&& parts
					.memory
					.is_none_or(|memory| !self.sema.types.has_infer_var(memory))
		});
		if self.sema.types.has_infer_var(target) && !known {
			self.infer.bind_to_error(&self.sema.types, literal);
			self.report_annotation_required(expr);
			return self.body.set_ty(expr, TypeIndex::ERROR);
		}
		let kind = self.body.kind(expr);
		let fits = parts.filter(|parts| match kind {
			ExprKind::String(_) => parts.of == TypeIndex::U8,
			_ => parts.shape != StaticShape::Text,
		});
		let Some(parts) = fits else {
			let note = match kind {
				ExprKind::String(_) => STRING_TARGETS_NOTE,
				_ => ARRAY_TARGETS_NOTE,
			};
			let diagnostic = self
				.context()
				.report_found_mismatch(expr, target)
				.with_note(note);
			self.sema.diagnostics.push(diagnostic);
			self.infer.bind_to_error(&self.sema.types, literal);
			return self.body.set_ty(expr, TypeIndex::ERROR);
		};
		match kind {
			ExprKind::String(_) => {}
			ExprKind::Array { elements } => {
				for at in 0..elements.len() {
					let element = self.body.args(elements)[at];
					self.settle(element, parts.of);
				}
				// An empty literal's element type is what it becomes.
				if elements.len() == 0 {
					let _ = self.infer.unify(
						&self.sema.types,
						literal_of,
						parts.of,
					);
				}
			}
			ExprKind::ArrayRepeat { value, count } => {
				self.settle(value, parts.of);
				if let (Some(count), Some(memory)) = (count, parts.memory) {
					let size = self.memory_size(memory);
					self.settle_repeat_length(count, size);
				}
				// `[value; _]` is as long as the array it becomes.
				if count.is_none() {
					return match parts.shape {
						StaticShape::Array {
							length: target_length,
						} if !self.sema.types.has_infer_var(target_length) => {
							let _ = self.infer.unify(
								&self.sema.types,
								length,
								target_length,
							);
							self.body.set_ty(expr, target)
						}
						_ => {
							self.infer.bind_to_error(&self.sema.types, length);
							self.infer.bind_to_error(&self.sema.types, target);
							self.report_annotation_required(expr);
							self.body.set_ty(expr, TypeIndex::ERROR)
						}
					};
				}
			}
			_ => unreachable!("only static data is coerced as static data"),
		}
		self.set_static_type(expr, target, parts, length);
	}

	/// A placed repeat's count is a length its memory's `Size` holds. An
	/// untyped one (a literal) takes `Size` as its type; a typed constant or a
	/// constant parameter keeps its own, checked through it
	/// (`TypeObligation::LengthFits`).
	fn settle_repeat_length(&mut self, count: ExprIdx, size: TypeIndex) {
		let length = match self.body.kind(count) {
			ExprKind::Const {
				constant,
				type_args,
			} if type_args.is_empty()
				&& !self.sema.constants[usize::from(constant)]
					.ty()
					.as_written()
					.is_const_kind() =>
			{
				self.sema.types.intern_const_ref(constant, &[])
			}
			ExprKind::ConstParam { param } => param,
			_ => return self.settle(count, size),
		};
		self.obligations.types.push(TypeObligation::LengthFits {
			frame: self.scope.generic_frame,
			length,
			size,
			reference: SourceSpan::new(
				self.scope.file_id,
				self.body.span(count),
			),
		});
	}

	/// Places the constant `expr` names, which holds data in no memory (an
	/// array): each use is its own copy, in the memory `target` names, as a
	/// literal is. Its element type is the target's. An array `target` (a
	/// constant's type) keeps it in no memory.
	fn place_constant(&mut self, expr: ExprIdx, target: TypeIndex) {
		let Type::Array { of: actual, length } =
			*self.sema.types.resolve(self.body.ty(expr))
		else {
			let diagnostic = self.context().report_found_mismatch(expr, target);
			self.sema.diagnostics.push(diagnostic);
			return self.body.set_ty(expr, TypeIndex::ERROR);
		};
		// A constant's bytes are not known to be UTF-8, so it is no `String`.
		let parts = self
			.context()
			.static_target(target)
			.filter(|parts| parts.shape != StaticShape::Text);
		let Some(parts) = parts else {
			let diagnostic = self
				.context()
				.report_found_mismatch(expr, target)
				.with_note(ARRAY_TARGETS_NOTE);
			self.sema.diagnostics.push(diagnostic);
			return self.body.set_ty(expr, TypeIndex::ERROR);
		};
		let span = self.body.span(expr);
		match self.context().equality(
			parts.of,
			actual,
			RewriteMode::Types,
			span,
		) {
			Ok(TypeEquality::Equal | TypeEquality::NeedsValues) => {}
			Ok(TypeEquality::Diff) => {
				return self.context().report_mismatch(expr, target);
			}
			Err(()) => return self.body.set_ty(expr, TypeIndex::ERROR),
		}
		self.set_static_type(expr, target, parts, length);
		if parts.memory.is_some() {
			self.body.push_static(expr);
		}
	}

	/// Gives static data `expr` of length `length` the type `target`, whose
	/// `parts` are as `static_target` reads them: a written `_` takes the
	/// data's length, and any other length must be the data's.
	fn set_static_type(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
		parts: StaticTarget,
		length: TypeIndex,
	) {
		let StaticShape::Array {
			length: target_length,
		} = parts.shape
		else {
			return self.body.set_ty(expr, target);
		};
		let target_length =
			self.infer.resolve(&mut self.sema.types, target_length);
		if let Type::InferVar(_) = *self.sema.types.resolve(target_length) {
			let _ = self.infer.unify(&self.sema.types, target_length, length);
			let of = parts.of;
			let mut ty = self.sema.types.intern(Type::Array { of, length });
			if let Some(memory) = parts.memory {
				ty = self.sema.types.intern(Type::Pointer { to: ty, memory });
			}
			return self.body.set_ty(expr, ty);
		}
		self.body.set_ty(expr, target);
		self.check_static_length(expr, target, length);
	}

	/// Checks that a string or array literal `expr` of length `length` is as
	/// long as `target`, the array it becomes. In a constant's body, a length
	/// that names a constant is compared once it has a value.
	fn check_static_length(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
		length: TypeIndex,
	) {
		let Some(StaticTarget {
			shape: StaticShape::Array {
				length: target_length,
			},
			..
		}) = self.context().static_target(target)
		else {
			unreachable!("a literal with a length becomes an array")
		};
		if target_length == length {
			return;
		}
		if self.sema.types.has_const_ref(target_length)
			|| self.sema.types.has_const_ref(length)
		{
			return self.obligations.exprs.push(ExprObligation::StaticLength {
				expr,
				target,
				length,
			});
		}
		self.context().decide_static_length(expr, target, length);
	}

	/// An operator applied to an untyped string or array literal, which has
	/// no operators of its own; placed, a pointer to it has its slice's or
	/// array's methods.
	fn report_operator_on_literal(
		&mut self,
		op: &str,
		operand: ExprIdx,
		span: TextSpan,
	) -> ExprIdx {
		let (noun, note) = match self.body.kind(operand) {
			ExprKind::String(_) => ("a string literal", STRING_TARGETS_NOTE),
			ExprKind::Array { .. } | ExprKind::ArrayRepeat { .. } => {
				("an array literal", ARRAY_TARGETS_NOTE)
			}
			_ => ("data in no memory", ARRAY_TARGETS_NOTE),
		};
		let at = self.context().source_span(operand);
		self.sema.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::TraitBoundViolation.code())
				.with_message(format!("cannot apply `{op}` to {noun}"))
				.with_label(at.primary_label())
				.with_note(note),
		);
		self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
	}
}

/// What a string or array literal can become (`static_target`).
#[derive(Clone, Copy)]
struct StaticTarget {
	/// The element type.
	of: TypeIndex,
	/// The memory it is placed in; `None` for an array in no memory.
	memory: Option<TypeIndex>,
	shape: StaticShape,
}

/// What a literal's data becomes behind its pointer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum StaticShape {
	/// An array of `length` elements.
	Array {
		length: TypeIndex,
	},
	Slice,
	/// core's `String`: a string literal's bytes, which are UTF-8.
	Text,
}

/// What a string literal can become, for the notes that reject one.
pub(super) const STRING_TARGETS_NOTE: &str = "a string literal is placed in \
	a memory as a shared string, byte slice or byte array: `heap::*String`, \
	`heap::*[u8]` or `heap::*[u8; N]`";

pub(super) const ARRAY_TARGETS_NOTE: &str = "an array literal is placed in a \
	memory as a shared array or slice: `heap::*[T; N]` or `heap::*[T]`";

/// The method an operator dispatches to, with its type arguments.
#[derive(Clone, Copy)]
enum SelectedMethod {
	/// The selected impl's own method, called directly.
	Concrete {
		function: FunctionIdx,
		type_args: GenericArgs,
	},
	/// The trait's declaration, whose impl is selected once the receiver is
	/// known.
	Abstract {
		method: FunctionIdx,
		type_args: GenericArgs,
	},
}

/// What a value path names.
enum ValuePath<'s> {
	/// What the namespace walk reached, all of the path or where it failed.
	Item(PathWalk),
	/// A member of the type the segments before the last name.
	Member(MemberPath<'s>),
}

/// A written call's arguments and their delimiters, borrowed from the AST.
/// The span belongs to their packed value; the call keeps its own span.
#[derive(Clone, Copy)]
struct Arguments<'e> {
	kind: ArgumentList<'e>,
	span: TextSpan,
}

impl<'e> Arguments<'e> {
	/// The argument list `arguments` of `ast`.
	fn of(ast: &'e AST, arguments: ast::ExprId) -> Self {
		Self {
			kind: ast.argument_list(arguments),
			span: ast.arguments_span(arguments),
		}
	}
}

#[cfg(test)]
mod tests {
	use indoc::indoc;

	use super::super::body::{
		Body, ElementOrder, ExprIdx, ExprKind, ExprRange, PlaceIdx, PlaceKind,
	};
	use super::super::decls::{DeclKind, FunctionIdx, MemberOwner};
	use super::super::eval::{ConstScalar, ConstValueState, EvaluatedConst};
	use super::super::paths::PathResolver;
	use super::super::resolutions::{NameResolutions, Reference, Site};
	use super::super::signatures::Semantics;
	use super::super::solver::{NormalizationDepth, RewriteMode};
	use super::super::types::{GenericFrameIdx, Type, TypeIndex};
	use crate::ast::{self, Spanned, StringInterner};
	use crate::diagnostics::TextOffset;
	use crate::diagnostics::{DiagnosticCode, TextSpan};
	use crate::testing::DiagnosticView;
	use crate::vfs::{self, FileId, Files};
	use codespan_reporting::diagnostic::Diagnostic;

	fn source_graph(
		source: &str,
		strings: &mut StringInterner,
	) -> vfs::CompilationUnit {
		let graph = recovered_graph(source, strings);
		DiagnosticView::new(
			"parse",
			&graph.collect_parser_diagnostics(),
			&graph.files,
		)
		.assert_no_errors();
		graph
	}

	/// `source_graph` without its check for a clean parse: what checking
	/// makes of the parser's recovery.
	fn recovered_graph(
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

	/// The source is a binary over the real core, so operators, memories
	/// and globals are checked against its actual traits.
	struct TestCase {
		files: Files,
		strings: StringInterner,
		sema: Semantics,
	}

	impl TestCase {
		fn new(source: &str) -> Self {
			let mut strings = ast::Keyword::create_interner();
			let graph = source_graph(source, &mut strings);
			Self::checked(graph, strings)
		}

		/// A source the parser reports and recovers from, and the parser's
		/// diagnostics, which `diagnostics` leaves out.
		fn recovered(source: &str) -> (Self, Vec<Diagnostic<FileId>>) {
			let mut strings = ast::Keyword::create_interner();
			let graph = recovered_graph(source, &mut strings);
			let parsed = graph.collect_parser_diagnostics();
			(Self::checked(graph, strings), parsed)
		}

		fn checked(
			graph: vfs::CompilationUnit,
			mut strings: StringInterner,
		) -> Self {
			let mut sema = crate::tir::check(&graph, &mut strings);
			// The core's own bodies use forms the checker does not cover
			// yet; those reports are not what this suite is about.
			let root_file = sema.decls.namespaces.file_id(
				sema.decls
					.namespaces
					.package_scope(sema.decls.root_package)
					.into(),
			);
			sema.diagnostics.retain(|diagnostic| {
				let in_core = diagnostic
					.labels
					.first()
					.is_some_and(|label| label.file_id != root_file);
				!(in_core
					&& diagnostic.code.as_deref()
						== Some(DiagnosticCode::Unsupported.code()))
			});
			Self {
				files: graph.files,
				strings,
				sema,
			}
		}

		fn diagnostics(&self) -> DiagnosticView<'_> {
			DiagnosticView::new(
				"typecheck",
				&self.sema.diagnostics,
				&self.files,
			)
		}

		fn resolve(&self, name: &str) -> DeclKind {
			let root = self
				.sema
				.decls
				.namespaces
				.package_scope(self.sema.decls.root_package);
			let file_id = self.sema.decls.namespaces.file_id(root.into());
			let segments: Box<[ast::PathSegment]> = name
				.split("::")
				.map(|segment| {
					ast::PathSegment::new(Spanned {
						inner: self.strings.get(segment).unwrap(),
						span: TextSpan::empty_at(TextOffset::ZERO),
					})
				})
				.collect();
			let mut scratch = Vec::new();
			let mut resolutions = NameResolutions::default();
			PathResolver::new(
				&mut scratch,
				&mut resolutions,
				&self.strings,
				&self.sema.decls,
				&[],
			)
			.resolve_path(file_id, root, &segments)
			.loc()
			.unwrap_or_else(|| panic!("expected `{name}` to resolve"))
			.symbol_kind(&self.sema.decls)
		}

		/// The checked block of the function `name`.
		fn body(&self, name: &str) -> &Body {
			let DeclKind::Function(index) = self.resolve(name) else {
				panic!("expected `{name}` to be a function");
			};
			self.sema.body(
				self.sema.function_implementations[usize::from(index)]
					.body()
					.expect("a function with a block has a body"),
			)
		}

		/// The rendered block of the member `name`, which only one impl or
		/// trait in the test defines with a block.
		fn member_shape(&self, name: &str) -> String {
			let symbol = self.strings.get(name).unwrap();
			let mut found =
				self.sema.decls.functions.iter().enumerate().filter(
					|&(index, function)| {
						self.sema.decls.item(function.loc).name.inner == symbol
							&& !matches!(function.owner, MemberOwner::Free)
							&& self.sema.function_implementations[index]
								.body()
								.is_some()
					},
				);
			let (index, _) = found.next().unwrap();
			assert!(found.next().is_none(), "`{name}` is declared twice");
			let body = self.sema.body(
				self.sema.function_implementations[index].body().unwrap(),
			);
			self.render(body, body.root())
		}

		fn display(&self, ty: TypeIndex) -> String {
			self.sema
				.type_formatter(&self.strings)
				.display_type(ty)
				.to_string()
		}

		fn display_in(&self, body: &Body, ty: TypeIndex) -> String {
			self.sema
				.type_formatter(&self.strings)
				.with_infer(Some(body.infer()))
				.display_type(ty)
				.to_string()
		}

		/// The type of `name`'s whole block.
		fn body_type(&self, name: &str) -> String {
			let body = self.body(name);
			self.display_in(body, body.ty(body.root()))
		}

		/// The function `name`'s block as an S-expression; see `render`.
		fn shape(&self, name: &str) -> String {
			let body = self.body(name);
			self.render(body, body.root())
		}

		/// A call's arguments in written order; when they are permuted, each
		/// is prefixed with the parameter it gives: `(call f 1=2 0=1)`.
		fn render_call(
			&self,
			body: &Body,
			head: &str,
			args: ExprRange,
			order: ElementOrder,
		) -> String {
			let mut text = format!("({head}");
			for (at, &arg) in body.args(args).iter().enumerate() {
				text.push(' ');
				if let ElementOrder::Permuted { .. } = order {
					let param = body.declared_index(order, at);
					text.push_str(&format!("{}=", usize::from(param)));
				}
				text.push_str(&self.render(body, arg));
			}
			text + ")"
		}

		/// A call's `head` and then its `args`, the value of `count`
		/// parameters: a tuple of several is written as its elements, as the
		/// call is; any other value, a lone parameter's, as itself.
		fn render_arguments(
			&self,
			body: &Body,
			head: &str,
			count: usize,
			args: ExprIdx,
		) -> String {
			match body.kind(args) {
				ExprKind::Tuple { elements, order } if count != 1 => {
					self.render_call(body, head, elements, order)
				}
				_ => format!("({head} {})", self.render(body, args)),
			}
		}

		fn param_count(&self, function: FunctionIdx) -> usize {
			self.sema.functions[usize::from(function)]
				.param_types()
				.len()
		}

		/// Renders a node without types: `(block (local x 1) => (+ x 2))`.
		/// A local is its name and declaration index (`x#1`), so shadowing
		/// shows; a jump names the label it leaves, or `loop`/`block`.
		fn render(&self, body: &Body, expr: ExprIdx) -> String {
			let list = |text: &str, items: &[ExprIdx]| {
				let mut text = format!("({text}");
				for &item in items {
					text.push(' ');
					text.push_str(&self.render(body, item));
				}
				text + ")"
			};
			let name = |symbol| self.strings.resolve(symbol).unwrap();
			match body.kind(expr) {
				ExprKind::Error => "error".to_string(),
				ExprKind::Int(value) => value.to_string(),
				ExprKind::Float(value) => {
					match self.sema.read_float_literal(value, body.ty(expr)) {
						Ok(value) => format!("{value:?}"),
						_ => self.sema.numbers.decimal_text(value),
					}
				}
				ExprKind::Char(value) => format!("{value:?}"),
				ExprKind::String(contents) => {
					format!("{:?}", self.strings.resolve(contents).unwrap())
				}
				ExprKind::ConstParam { param } => {
					let formatter = self.sema.type_formatter(&self.strings);
					format!("(param {})", formatter.display_type(param))
				}
				ExprKind::MaterializeSingleton { expr, .. } => {
					list("materialize", &[expr])
				}
				ExprKind::Array { elements } => {
					list("array", body.args(elements))
				}
				ExprKind::ArrayRepeat { value, count } => match count {
					Some(count) => list("repeat", &[value, count]),
					None => list("repeat _", &[value]),
				},
				ExprKind::Static { value } => list("static", &[value]),
				ExprKind::Const {
					constant,
					type_args,
				} => self.constant_name(body, constant, type_args),
				ExprKind::AbstractConst {
					constant,
					type_args,
				} => format!(
					"(abstract {})",
					self.constant_name(body, constant, type_args)
				),
				ExprKind::NextDiscriminant(index) => {
					name(self.sema.decls.name(index).inner).to_string()
				}
				ExprKind::Local(local) => self.local_name(body, local),
				ExprKind::Global(index) => {
					name(self.sema.decls.name(index).inner).to_string()
				}
				ExprKind::Memory(index) => {
					name(self.sema.decls.name(index).inner).to_string()
				}
				ExprKind::Function {
					function,
					type_args,
				} => self.callee(body, function, type_args),
				ExprKind::PrimitiveUnary { op, operand } => {
					list(op.as_str(), &[operand])
				}
				ExprKind::PrimitiveBinary { op, lhs, rhs } => {
					list(op.as_str(), &[lhs, rhs])
				}
				ExprKind::Call {
					function,
					type_args,
					args,
				} => {
					let callee = self.callee(body, function, type_args);
					self.render_arguments(
						body,
						&format!("call {callee}"),
						self.param_count(function),
						args,
					)
				}
				ExprKind::AbstractCall {
					method,
					type_args,
					args,
				} => {
					let callee = self.callee(body, method, type_args);
					self.render_arguments(
						body,
						&format!("abstract {callee}"),
						self.param_count(method),
						args,
					)
				}
				ExprKind::MethodCall {
					function,
					type_args,
					receiver,
					args,
				} => {
					let callee = self.callee(body, function, type_args);
					let head = format!(
						"call {callee} {}",
						self.render(body, receiver)
					);
					self.render_arguments(
						body,
						&head,
						self.param_count(function) - 1,
						args,
					)
				}
				ExprKind::AbstractMethodCall {
					method,
					type_args,
					receiver,
					args,
				} => {
					let callee = self.callee(body, method, type_args);
					let head = format!(
						"abstract {callee} {}",
						self.render(body, receiver)
					);
					self.render_arguments(
						body,
						&head,
						self.param_count(method) - 1,
						args,
					)
				}
				ExprKind::CallRef { callee, args } => {
					let head =
						format!("call_ref {}", self.render(body, callee));
					self.render_arguments(body, &head, 0, args)
				}
				ExprKind::Tuple { elements, order } => {
					self.render_call(body, "tuple", elements, order)
				}
				ExprKind::StructConstructor {
					struct_index,
					fields,
				} => {
					let name = name(self.sema.decls.name(struct_index).inner);
					let count = self.sema.structs[usize::from(struct_index)]
						.field_types()
						.len();
					self.render_arguments(body, name, count, fields)
				}
				ExprKind::FieldAccess { object, field, .. } => format!(
					"(. {} {})",
					self.render(body, object),
					self.field_name(body.ty(object), field)
				),
				ExprKind::Load(place) => {
					format!("(load {})", self.render_place(body, place))
				}
				ExprKind::AddressOf { place, mode } => {
					format!(
						"(.{} {})",
						mode.as_str(),
						self.render_place(body, place)
					)
				}
				ExprKind::Borrow { mode, place } => {
					format!(
						"({} {})",
						mode.as_str(),
						self.render_place(body, place)
					)
				}
				ExprKind::Block {
					statements, result, ..
				} => {
					let mut text = list("block", body.args(statements));
					if let Some(result) = result {
						text.pop();
						text.push_str(" => ");
						text.push_str(&self.render(body, result));
						text.push(')');
					}
					text
				}
				ExprKind::LocalDeclaration { pattern, value } => format!(
					"(local {} {})",
					self.render_pattern(body, pattern),
					self.render(body, value)
				),
				ExprKind::Match { scrutinee, arms } => {
					let mut text =
						format!("(match {}", self.render(body, scrutinee));
					for arm in body.arms(arms) {
						text.push_str(&format!(
							" ({} => {})",
							self.render_pattern(body, arm.pattern),
							self.render(body, arm.body)
						));
					}
					text + ")"
				}
				ExprKind::IfElse {
					condition,
					then_block,
					else_block,
				} => {
					let mut items = vec![condition, then_block];
					items.extend(else_block);
					list("if", &items)
				}
				// `(loop (i#1 total#2) = entry .. => next)`: the body's block
				// inline, after the parameters and the first state.
				ExprKind::Loop {
					scope,
					entry,
					body: loop_body,
				} => {
					let inner = self.render(body, loop_body);
					let inner = inner.strip_prefix("(block").unwrap();
					let head = match entry {
						Some(entry) => {
							let params: Vec<String> = (body
								.scope_locals(scope))
							.map(|param| self.local_name(body, param))
							.collect();
							format!(
								"(loop ({}) = {}",
								params.join(" "),
								self.render(body, entry)
							)
						}
						None => "(loop".to_string(),
					};
					head + inner
				}
				ExprKind::Break { target, value } => {
					let target = self.target_name(body, target);
					list(&format!("break {target}"), value.as_slice())
				}
				ExprKind::Continue { target, value } => {
					let target = self.target_name(body, target);
					list(&format!("continue {target}"), value.as_slice())
				}
				ExprKind::Return { value } => list("return", value.as_slice()),
				ExprKind::Drop { value } => list("drop", &[value]),
				ExprKind::Assign { target, value } => {
					list("=", &[target, value])
				}
				ExprKind::Store { place, value } => format!(
					"(store {} {})",
					self.render_place(body, place),
					self.render(body, value)
				),
				ExprKind::PrimitiveCompoundAssign { op, target, value } => {
					list(&format!("{}=", op.as_str()), &[target, value])
				}
				ExprKind::ConcreteCompoundAssign {
					method,
					type_args,
					target,
					value,
				} => list(
					&format!(
						"assign call {}",
						self.callee(body, method, type_args)
					),
					&[target, value],
				),
				ExprKind::AbstractCompoundAssign {
					method,
					type_args,
					target,
					value,
				} => list(
					&format!(
						"assign abstract {}",
						self.callee(body, method, type_args)
					),
					&[target, value],
				),
				ExprKind::PrimitiveCompoundStore { op, place, value } => {
					format!(
						"(store {}= {} {})",
						op.as_str(),
						self.render_place(body, place),
						self.render(body, value)
					)
				}
				ExprKind::ConcreteCompoundStore {
					method,
					type_args,
					place,
					value,
				} => format!(
					"(store call {} {} {})",
					self.callee(body, method, type_args),
					self.render_place(body, place),
					self.render(body, value)
				),
				ExprKind::AbstractCompoundStore {
					method,
					type_args,
					place,
					value,
				} => format!(
					"(store abstract {} {} {})",
					self.callee(body, method, type_args),
					self.render_place(body, place),
					self.render(body, value)
				),
			}
		}

		/// Renders a pattern: a binding is its local (`x#1`), a destructuring
		/// lists one child per element or field (`(tuple a#0 _)`,
		/// `(Point a#0 _)`), an integer reads as its type's value.
		fn render_pattern(
			&self,
			body: &Body,
			pattern: super::super::body::PatIdx,
		) -> String {
			use super::super::body::PatternKind;
			let list = |head: &str, children: &[super::super::body::PatIdx]| {
				let mut text = format!("({head}");
				for &child in children {
					text.push(' ');
					text.push_str(&self.render_pattern(body, child));
				}
				text + ")"
			};
			match body.pattern(pattern) {
				PatternKind::Wildcard => "_".to_string(),
				PatternKind::Bind(local) => self.local_name(body, local),
				PatternKind::Tuple(elements) => {
					list("tuple", body.patterns(elements))
				}
				PatternKind::Fields { owner, fields } => {
					let decls = &self.sema.decls;
					let name = decls.item(owner.loc(decls)).name.inner;
					let name = self.strings.resolve(name).unwrap();
					let count = owner.fields(decls).len();
					match body.pattern(fields) {
						PatternKind::Tuple(children) if count != 1 => {
							list(name, body.patterns(children))
						}
						_ => list(name, &[fields]),
					}
				}
				PatternKind::Int(bits) => {
					let integer =
						super::Integer::from_type(body.pattern_ty(pattern))
							.unwrap();
					if integer.is_signed() {
						let width = integer.mask().count_ones();
						let shift = 64 - width;
						(((bits << shift) as i64) >> shift).to_string()
					} else {
						bits.to_string()
					}
				}
				PatternKind::Char(value) => format!("{value:?}"),
				PatternKind::Constant {
					constant,
					type_args,
				} => self.constant_name(body, constant, type_args),
				PatternKind::AbstractConstant {
					constant,
					type_args,
				} => format!(
					"(abstract {})",
					self.constant_name(body, constant, type_args)
				),
				PatternKind::Or(alternatives) => {
					list("|", body.patterns(alternatives))
				}
				PatternKind::Error => "error".to_string(),
			}
		}

		fn render_place(&self, body: &Body, place: PlaceIdx) -> String {
			match body.place(place).kind {
				PlaceKind::Local(local) => self
					.strings
					.resolve(body.local(local).name.inner)
					.unwrap()
					.to_string(),
				PlaceKind::Temp(expr) | PlaceKind::Static(expr) => {
					self.render(body, expr)
				}
				PlaceKind::Deref { pointer, .. } => {
					format!("(* {})", self.render(body, pointer))
				}
				PlaceKind::Field { object, field, .. } => format!(
					"(. {} {})",
					self.render_place(body, object),
					self.field_name(body.place(object).ty, field)
				),
				PlaceKind::Element { object, index } => format!(
					"([] {} {})",
					self.render_place(body, object),
					self.render(body, index)
				),
			}
		}

		fn function_name(&self, index: super::FunctionIdx) -> &str {
			let name = self.sema.decls.name(index).inner;
			self.strings.resolve(name).unwrap()
		}

		/// A constant's name, with its type arguments when it has any.
		fn constant_name(
			&self,
			body: &Body,
			index: super::ConstIdx,
			type_args: super::GenericArgs,
		) -> String {
			let name = self.sema.decls.name(index).inner;
			self.with_type_args(
				body,
				self.strings.resolve(name).unwrap(),
				type_args,
			)
		}

		/// A called function's name, with its type arguments when it has
		/// any: `add`, `id<u8>`.
		fn callee(
			&self,
			body: &Body,
			index: super::FunctionIdx,
			type_args: super::GenericArgs,
		) -> String {
			self.with_type_args(body, self.function_name(index), type_args)
		}

		fn with_type_args(
			&self,
			body: &Body,
			name: &str,
			type_args: super::GenericArgs,
		) -> String {
			let type_args = self.sema.generic_args.types(type_args);
			if type_args.is_empty() {
				return name.to_string();
			}
			let type_args: Vec<String> = type_args
				.iter()
				.map(|&ty| self.display_in(body, ty))
				.collect();
			format!("{name}<{}>", type_args.join(", "))
		}

		fn local_name(&self, body: &Body, local: super::LocalIdx) -> String {
			let name = body.local(local).name.inner;
			format!(
				"{}#{}",
				self.strings.resolve(name).unwrap(),
				u32::from(local)
			)
		}

		fn field_name(
			&self,
			object: TypeIndex,
			field: crate::tir::decls::FieldIdx,
		) -> &str {
			let Type::Struct { struct_index, .. } =
				*self.sema.types.resolve(object)
			else {
				panic!("a field of a non-struct");
			};
			let decls = &self.sema.decls;
			let fields = decls.structs[usize::from(struct_index)].fields;
			let field = decls.fields.name(fields, field).unwrap();
			self.strings.resolve(field).unwrap()
		}

		/// A jump's target: its label, else its kind.
		fn target_name(&self, body: &Body, target: super::TargetIdx) -> String {
			match body.target(target).label {
				Some(label) => {
					self.strings.resolve(label.inner).unwrap().to_string()
				}
				None => body.target_kind(target).keyword().as_str().to_string(),
			}
		}

		/// The `(name, type)` of every local of `function`, in declaration
		/// order.
		fn locals(&self, function: &str) -> Vec<(String, String)> {
			let body = self.body(function);
			body.locals()
				.iter()
				.map(|local| {
					let name = self.strings.resolve(local.name.inner).unwrap();
					(name.to_string(), self.display_in(body, local.ty))
				})
				.collect()
		}
	}

	#[test]
	fn the_embedded_core_reports_nothing_but_unsupported_forms() {
		let case = TestCase::new("");
		case.diagnostics().assert_none();
	}

	#[test]
	fn parameters_are_locals_of_the_root_scope() {
		const SOURCE: &str = "func f(a: u32, mut b: u32) -> u32 { a + b }";
		let case = TestCase::new(SOURCE);
		case.diagnostics().assert_none();
		assert_eq!(case.shape("f"), "(block => (+ a#0 b#1))");
		assert_eq!(
			case.locals("f"),
			[("a".into(), "u32".into()), ("b".into(), "u32".into())]
		);
		let body = case.body("f");
		assert!(body.scope(super::ScopeIdx::ROOT).parent.is_none());
		// Each use of a parameter is recorded as a reference to it.
		let file_id = case.sema.decls.namespaces.file_id(
			case.sema
				.decls
				.namespaces
				.package_scope(case.sema.decls.root_package)
				.into(),
		);
		let start = SOURCE.find("a + b").unwrap() as u32;
		let site = Site::Name(crate::diagnostics::SourceSpan::new(
			file_id,
			TextSpan::from(start..start + 1),
		));
		assert!(matches!(
			case.sema.resolutions.get(site),
			Some(Reference::Local { local, .. }) if u32::from(local) == 0
		));
	}

	#[test]
	fn a_block_result_takes_the_return_type() {
		let case = TestCase::new(indoc! {"
				func literal() -> u8 { 200 + 50 }
				func nothing() {}
				func diverges() -> u32 { loop {} }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.body_type("literal"), "u8");
		assert_eq!(case.body_type("nothing"), "()");
		assert_eq!(case.body_type("diverges"), "!");
	}

	#[test]
	fn self_names_only_an_item() {
		let case = TestCase::new(indoc! {"
			func scalar() -> i32 { i32::SELF }
			func callable<C: Call>() -> C { C::SELF }
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MethodNotFound,
			DiagnosticCode::MethodNotFound,
		]);
	}

	#[test]
	fn a_block_without_a_result_does_not_give_a_value() {
		let case = TestCase::new("func f() -> u32 { local x: u32 = 1; }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	#[test]
	fn a_local_takes_its_written_type_or_its_values() {
		let case = TestCase::new(indoc! {"
				func f(a: u64) {
					local x: u8 = 1;
					local y = a;
					local z = (x, y);
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.locals("f"),
			[
				("a".into(), "u64".into()),
				("x".into(), "u8".into()),
				("y".into(), "u64".into()),
				("z".into(), "(u8, u64)".into()),
			]
		);
	}

	#[test]
	fn a_local_of_an_untyped_literal_needs_a_type() {
		// No value of `int` exists at runtime, so it is no
		// `StackValue`, and a local needs a type to hold the literal as.
		let case = TestCase::new("func f() { local x = 1; }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(
			diagnostic.message,
			"the trait bound `int: StackValue` is not satisfied"
		);
		assert_eq!(
			diagnostic.labels[0].message,
			"required to hold a value here"
		);
		assert_eq!(
			diagnostic.notes,
			["`int` is an untyped constant, with no value at runtime; \
				 give it a type, such as `i32`"]
		);
		assert_eq!(case.locals("f"), [("x".into(), "{unknown}".into())]);
	}

	#[test]
	fn a_local_of_an_untyped_array_is_suggested_a_typed_pointer() {
		// The suggested pointer's elements are typed: no value of an untyped
		// constant exists behind it either.
		let case = TestCase::new(indoc! {"
				func f() {
					local x = [1, 2];
					local y = [(1.5, 'c')];
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		let notes = case
			.sema
			.diagnostics
			.iter()
			.map(|diagnostic| diagnostic.notes[0].as_str())
			.collect::<Vec<_>>();
		assert_eq!(
			notes,
			[
				"`[int; 2]` is an array, which Wasm cannot hold on the \
				 stack; hold a pointer to it instead: `M::*[i32; 2]`",
				"`[(float, char); 1]` is an array, which Wasm cannot \
				 hold on the stack; hold a pointer to it instead: \
				 `M::*[(f64, Char); 1]`",
			]
		);
	}

	/// An inherent impl declares aliases beside its other members; a claim
	/// on one is proven in the impl's scope.
	#[test]
	fn an_inherent_impl_declares_aliases() {
		let case = TestCase::new(indoc! {"
				struct S();
				struct W<T>(value: T);
				impl S {
				    type Before = u32;
				    func value() -> u32 { Self::VALUE }
				    pub type Number: Ord = u8;
				    const VALUE: u32 = 42;
				}
				impl<T: Ord> W<T> {
				    type Inner: Ord = T;
				}
				func run() -> u32 { S::value() }
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn an_inherent_alias_claim_that_does_not_hold_is_reported() {
		for source in [
			"struct S(); impl S { type X: Ord = S; }",
			"struct W<T>(value: T); impl<T> W<T> { type X: Ord = T; }",
		] {
			let case = TestCase::new(source);
			assert!(
				case.diagnostics()
					.codes()
					.contains(&DiagnosticCode::TraitBoundViolation.code()),
				"{source}: {:?}",
				case.diagnostics().codes()
			);
		}
	}

	/// `S::X` is the alias's value with the impl's arguments substituted, in
	/// a signature, a body and the impl's own members alike.
	#[test]
	fn an_inherent_alias_names_its_value() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct S();
				impl S: Copy;
				impl S {
				    type X = u32;
				    func next(x: Self::X) -> Self::X { x + 1 }
				}
				struct W<T>(value: T);
				impl<T: StackValue> W<T> {
				    type Inner = T;
				    type Ptr = heap::*T;
				}
				func concrete(x: S::X) -> u32 { x }
				func generic<T: StackValue>(x: W<T>::Inner) -> T { x }
				func applied(x: W<u8>::Inner) -> u8 { local y: W<u8>::Inner = x; y }
				func pointer(p: W<i32>::Ptr) -> heap::*i32 { p }
			"});
		case.diagnostics().assert_none();
	}

	/// A value path through an inherent alias reaches the members of its
	/// value, as through a free alias: `S::P::new()`, `Self::P::ZERO`, and an
	/// alias of the value in a type (`S::P::Inner`).
	#[test]
	fn a_value_path_goes_through_an_inherent_alias() {
		let case = TestCase::new(indoc! {"
				struct P(x: u32);
				impl P {
				    type Inner = u32;
				    func new(x: Self::Inner) -> P { P(x) }
				    const ZERO: u32 = 0;
				}
				struct S();
				impl S: Copy;
				impl S {
				    type P = P;
				    func make() -> P { Self::P::new(Self::P::ZERO) }
				}
				func call() -> P { S::P::new(1) }
				func constant() -> u32 { S::P::ZERO }
				func chained(x: S::P::Inner) -> u32 { x }
			"});
		case.diagnostics().assert_none();
	}

	/// A path through any type naming an enum reaches its variants, in an
	/// expression and in a pattern: an alias's, an inherent alias's, and
	/// `Self` in the enum's impl.
	#[test]
	fn a_variant_is_named_through_a_path_to_its_enum() {
		let case = TestCase::new(indoc! {"
				enum E(value: u8) { A = 1, B = 2 }
				type F = E;
				struct S();
				impl S: Copy;
				impl S { type G = E; }
				impl E {
				    func first() -> E { Self::A }
				    func is_a(self: Self) -> u8 { match (self) { Self::A => 1, _ => 0 } }
				}
				func free() -> E { F::B }
				func inherent() -> E { S::G::A }
				func matched(e: E) -> u8 {
				    match (e) { F::A => 1, S::G::B => 2 }
				}
			"});
		case.diagnostics().assert_none();
	}

	/// `mod` names the module a path is written in, in a value, a type and a
	/// `use`, beside a method's receiver; `self` is only the receiver.
	#[test]
	fn mod_roots_a_path_in_the_current_module() {
		let case = TestCase::new(indoc! {"
				use mod::inner::helper;
				mod inner {
				    pub func helper() -> u32 { 1 }
				    pub struct P(pub x: u32);
				}
				struct S(v: u32);
				impl S {
				    func get(self: Self) -> u32 { mod::inner::helper() + self.v }
				}
				func typed(p: mod::inner::P) -> u32 { local mod::inner::P(x) = p; x + helper() }
			"});
		case.diagnostics().assert_none();
		// `self::` is rejected by the parser as a path root and recovered as
		// `mod::`, so `use`, types, bounds, patterns, and expressions each
		// report one diagnostic without cascading downstream errors.
		let (case, parsed) = TestCase::recovered(indoc! {"
				use self::inner::helper;
				mod inner {
				    pub trait Marker {}
				    pub func helper() -> u32 { 1 }
				    pub struct P(pub x: u32);
				}
				struct S(v: u32);
				impl S: self::inner::Marker {}
				impl S {
				    func get(self: Self) -> u32 { self::inner::helper() + self.v }
				}
				func typed(p: self::inner::P) -> u32 {
				    local self::inner::P(x) = p;
				    x + helper()
				}
			"});
		assert_eq!(parsed.len(), 5, "{parsed:?}");
		for diag in &parsed {
			assert_eq!(
				diag.code.as_deref(),
				Some(DiagnosticCode::ReservedIdentifier.code()),
				"{diag:?}"
			);
			assert!(
				diag.notes.iter().any(|note| note.contains("use `mod`")),
				"{diag:?}"
			);
		}
		case.diagnostics().assert_none();
	}

	/// An inherent alias comes before a trait's associated type of the same
	/// name; the qualified path names the trait's.
	#[test]
	fn an_inherent_alias_comes_before_a_traits() {
		let case = TestCase::new(indoc! {"
				struct S();
				trait Tr { type Item; }
				impl S: Tr { type Item = i32; }
				impl S { type Item = u8; }
				func inherent(x: S::Item) -> u8 { x }
				func traits(x: <S as Tr>::Item) -> i32 { x }
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn an_inherent_alias_naming_itself_is_a_cycle() {
		for source in [
			"struct C(); impl C { type A = Self::A; }",
			"struct C(); impl C { type A = Self::B; type B = Self::A; }",
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::CyclicTypeAlias]);
		}
	}

	#[test]
	fn an_inherent_alias_takes_no_arguments() {
		let case = TestCase::new(
			"struct S(); impl S { type X = u32; } func f(x: S::X<u8>) {}",
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
	}

	/// A type path reaches an inherent member only where it is visible: an
	/// alias, a function or a constant alike.
	#[test]
	fn a_private_inherent_member_in_a_type_is_reported() {
		let case = TestCase::new(indoc! {"
				mod m {
				    pub struct S();
				    impl S {
				        type X = u32;
				        pub type Y = u32;
				        func f() {}
				    }
				    func inside(x: S::X) {}
				}
				func alias(x: m::S::X) {}
				func public(x: m::S::Y) {}
				func function(x: m::S::f) {}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
		]);
		case.diagnostics()
			.assert_error_saying("associated type `X` is private");
		case.diagnostics()
			.assert_error_saying("associated function `f` is private");
	}

	/// An inherent alias holds its name in the type tier, which a function
	/// holds too: one name per head, in one impl or two.
	#[test]
	fn an_inherent_alias_shares_its_name_with_no_function() {
		for source in [
			"struct S(); impl S { type X = u32; func X() {} }",
			"struct S(); impl S { type X = u32; } impl S { func X() {} }",
			"struct S(); impl S { type X = u32; type X = u8; }",
			"struct W<T>(value: T);
			 impl W<i32> { type X = u8; }
			 impl W<u32> { type X = u16; }",
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::DuplicateDefinition]);
		}
	}

	#[test]
	fn unknown_character_escapes_are_rejected_in_every_literal_context() {
		for source in [
			r"func f() -> u32 { '\q' }",
			r"const C: Char = '\q';",
			r"func f(c: Char) { match (c) { '\q' => (), _ => () } }",
			r"func letter<const C: Char>() {} func f() { letter::<C = '\q'>(); }",
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::UnknownCharacterEscape]);
			case.diagnostics()
				.assert_error_saying("unknown character escape: `q`");
			let offset = source.find(r"\q").unwrap() + 1;
			assert_eq!(
				case.sema.diagnostics[0].labels[0].range,
				offset..offset + 1,
			);
		}
	}

	#[test]
	fn a_character_literal_is_a_char_or_an_integer_that_represents_it() {
		let case = TestCase::new(indoc! {"
				func c() -> Char { 'a' }
				func b() -> u8 { 'a' }
				func w() -> u16 { '€' }
				func digit(d: u8) -> u8 { d + '0' }
				func next() -> u8 { 'a' + 1 }
				func any<T: Integer>() -> T { 'a' }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("c"), "(block => 'a')");
		assert_eq!(case.shape("b"), "(block => 97)");
		assert_eq!(case.shape("w"), "(block => 8364)");
		assert_eq!(case.shape("next"), "(block => (+ 97 1))");
	}

	#[test]
	fn a_character_literal_must_be_representable_as_its_integer() {
		let case = TestCase::new("func f() -> u8 { '€' }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstantOutOfRange]);
		case.diagnostics().assert_error_saying(
			"constant `'€'` cannot be represented as `u8`",
		);
		let case = TestCase::new("func f<T: Integer>() -> T { '€' }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypesetBoundViolation]);
	}

	#[test]
	fn a_character_literal_is_no_float_and_has_no_default() {
		let case = TestCase::new("func f() -> f32 { 'a' }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
		let case = TestCase::new("func f() { local c = 'a'; }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		let case = TestCase::new("func f() -> Char { 'a' + 1 }");
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn a_character_pattern_compares_an_integer_by_code_point() {
		let case = TestCase::new(indoc! {"
				func f(b: u8) -> u32 { match (b) { 'a' => { 1 }, _ => { 0 } } }
				func g(c: Char) -> u32 { match (c) { 'a' => { 1 }, _ => { 0 } } }
			"});
		case.diagnostics().assert_none();
		let case = TestCase::new(
			"func f(b: u8) -> u32 { match (b) { '€' => { 1 }, _ => { 0 } } }",
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstantOutOfRange]);
		case.diagnostics().assert_error_saying(
			"constant `'€'` cannot be represented as `u8`",
		);
	}

	#[test]
	fn a_later_local_shadows_an_earlier_one_from_its_declaration_on() {
		let case = TestCase::new(
			"func f() -> u32 { local x: u32 = 1; local x = x + 1; x }",
		);
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block (local x#0 1) (local x#1 (+ x#0 1)) => x#1)"
		);
	}

	#[test]
	fn a_local_is_visible_only_in_its_block() {
		let case = TestCase::new(indoc! {"
				func f() -> u32 {
					block { local inner: u32 = 1; };
					inner
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
	}

	#[test]
	fn a_local_shadows_an_item_of_the_same_name() {
		let case = TestCase::new(
			"const x: u8 = 1; func f() -> u16 { local x: u16 = 2; x }",
		);
		case.diagnostics().assert_none();
		assert_eq!(case.shape("f"), "(block (local x#0 2) => x#0)");
	}

	#[test]
	fn a_statement_value_must_be_used_or_dropped() {
		let case = TestCase::new(indoc! {"
				func one() -> u32 { 1 }
				func f() {
					one();
					_ = one();
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnusedValue]);
		assert_eq!(case.shape("f"), "(block (call one) (drop (call one)))");
	}

	#[test]
	fn code_after_a_diverging_statement_is_unreachable() {
		let case =
			TestCase::new("func f() -> u32 { return 1; local x: u32 = 2; x }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnreachableCode]);
		case.diagnostics()
			.assert_warning(DiagnosticCode::UnreachableCode);
		assert_eq!(case.body_type("f"), "u32");
	}

	#[test]
	fn unreachable_statements_and_tail_are_still_typechecked() {
		let case = TestCase::new(
			"func f() -> u32 { return 1; local x: u32 = True; missing }",
		);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::UnreachableCode,
			DiagnosticCode::UndeclaredIdentifier,
		]);
		case.diagnostics()
			.assert_warning(DiagnosticCode::UnreachableCode);
	}

	#[test]
	fn an_uncalled_function_body_is_still_typechecked() {
		let case = TestCase::new("func unused() -> u32 { missing }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
	}

	#[test]
	fn if_branches_share_a_type() {
		let case = TestCase::new(indoc! {"
				func pick(c: Bool, a: u8) -> u8 { if (c) { a } else { 1 } }
				func nested(c: Bool) -> u16 { if (c) { 1 } else { if (!c) { 2 } else { 3 } } }
				func diverging(c: Bool, a: u8) -> u8 { if (c) { return a; } else { a } }
				func statement(c: Bool) { if (c) { pick(c, 1); } }
				func untyped(c: Bool) { local x: i64 = if (c) { 1 } else { 2 }; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnusedValue]);
		assert_eq!(
			case.shape("pick"),
			"(block => (if c#0 (block => a#1) (block => 1)))"
		);
		assert_eq!(case.body_type("diverging"), "u8");
		assert_eq!(case.body_type("nested"), "u16");
		// Context reaches literals through both branches.
		let body = case.body("untyped");
		let ExprKind::Block { statements, .. } = body.kind(body.root()) else {
			unreachable!()
		};
		let ExprKind::LocalDeclaration { value, .. } =
			body.kind(body.args(statements)[0])
		else {
			unreachable!()
		};
		assert_eq!(case.display(body.ty(value)), "i64");
		let ExprKind::IfElse { then_block, .. } = body.kind(value) else {
			unreachable!()
		};
		let ExprKind::Block {
			result: Some(result),
			..
		} = body.kind(then_block)
		else {
			unreachable!()
		};
		assert_eq!(case.display(body.ty(result)), "i64");
	}

	#[test]
	fn an_untyped_branch_takes_the_other_branchs_type() {
		let case = TestCase::new(
			"func f(c: Bool, a: u8) { local x = if (c) { 1 } else { a }; }",
		);
		case.diagnostics().assert_none();
		assert_eq!(case.locals("f")[2], ("x".into(), "u8".into()));
	}

	#[test]
	fn if_errors_are_reported_where_they_are_written() {
		let case = TestCase::new(indoc! {"
				func condition(a: u8) { if (a) { } }
				func mismatch(c: Bool, a: u8, b: u16) { local x = if (c) { a } else { b }; }
				func missing_else(c: Bool, a: u8) -> u8 { if (c) { a } }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::MissingElseBlock,
		]);
	}

	#[test]
	fn a_loop_is_typed_by_its_breaks() {
		let case = TestCase::new(indoc! {"
				func first(n: u32) -> u32 {
					local mut i: u32 = 0;
					loop {
						if (i == n) { break i; }
						i += 1;
					}
				}
				func endless() -> u8 { loop {} }
				func unit() { loop { break; } }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("first"),
			"(block (local i#1 0) => (loop (if (== i#1 n#0) (block (break loop i#1))) \
			 (+= i#1 1)))"
		);
		assert_eq!(case.body_type("endless"), "!");
		let body = case.body("unit");
		let ExprKind::Block {
			result: Some(lp), ..
		} = body.kind(body.root())
		else {
			unreachable!()
		};
		assert_eq!(case.display(body.ty(lp)), "()");
	}

	#[test]
	fn break_values_must_agree() {
		let case = TestCase::new(indoc! {"
				func f(c: Bool, a: u8, b: u16) {
					local x = loop { if (c) { break a; } break b; };
				}
				func untyped() { local x = loop { break 1; }; }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeAnnotationRequired,
		]);
	}

	/// A written `_` in a `local`'s type is learned from its value; the
	/// parts written are still held to it.
	#[test]
	fn a_partly_written_local_type_is_completed_by_its_value() {
		let case = TestCase::new(indoc! {"
				struct Pair<T>(a: T, b: T);
				func f(n: u32) {
					local x: (u32, _) = (0, n);
					local y: (_, _) = (n, n);
					local p: Pair<_> = Pair(n, n);
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.locals("f"),
			[
				("n".into(), "u32".into()),
				("x".into(), "(u32, u32)".into()),
				("y".into(), "(u32, u32)".into()),
				("p".into(), "Pair<u32>".into())
			]
		);

		// A literal takes its written part; one under a `_` stays untyped.
		let case = TestCase::new(indoc! {"
				func f(n: u32) {
					local x: (_, u8) = (n, 1);
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.locals("f")[1], ("x".into(), "(u32, u8)".into()));
		let case = TestCase::new(indoc! {"
				func f() {
					local x: (u32, _) = (0, 0);
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeAnnotationRequired]);

		let case = TestCase::new(indoc! {"
				func f(n: u32) {
					local x: (u8, _) = (n, n);
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	/// A parameter's type is written, or its initial value's; the body's
	/// result is the next state, and a `continue` gives it as a call's
	/// arguments, by position or by name.
	#[test]
	fn a_loop_state_is_typed_by_its_parameters() {
		let case = TestCase::new(indoc! {"
				func sum(n: u32) -> u32 {
					loop (i: u32 = 0, total = n) {
						if (i == n) { break total };
						if (i == 7) { continue(i + 2, total) };
						continue { total = total + i, i = i + 1 }
					}
				}
				func count() -> u32 {
					loop (mut i: u32 = 0) {
						i += 1;
						if (i > 3) { break i };
						continue { i }
					}
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.locals("sum"),
			[
				("n".into(), "u32".into()),
				("i".into(), "u32".into()),
				("total".into(), "u32".into())
			]
		);
		assert_eq!(
			case.shape("sum"),
			"(block => (loop (i#1 total#2) = (tuple 0 n#0) \
			 (if (== i#1 n#0) (block => (break loop total#2))) \
			 (if (== i#1 7) (block => (continue loop (tuple (+ i#1 2) total#2)))) \
			 => (continue loop (tuple 1=(+ total#2 i#1) 0=(+ i#1 1)))))"
		);
	}

	/// The first state is built outside the loop: it reads the names around
	/// the loop, and cannot jump to it.
	#[test]
	fn a_loop_state_is_first_given_outside_the_loop() {
		let case = TestCase::new(indoc! {"
				func f(i: u32) -> u32 {
					loop (i: u32 = i + 1) { break i }
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block => (loop (i#1) = (+ i#0 1) => (break loop i#1)))"
		);

		let case = TestCase::new(indoc! {"
				func f() {
					loop :l (i: u32 = block { break :l 0 }) { break }
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredLabel]);
	}

	/// A parameter without a written type needs a typed initial value, as a
	/// `local` does; the state's type is fixed there, so nothing later
	/// reports it again.
	#[test]
	fn an_untyped_parameter_needs_a_typed_initial_value() {
		let case = TestCase::new(indoc! {"
				func f() -> u32 {
					loop (i = 0, j: u32 = 0) {
						if (j == 0) { break 1 };
						(i + 1: u32, j)
					}
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	/// The next state is the whole state: a body that ends in a statement,
	/// a bare `continue` and a value of another type are mismatches.
	#[test]
	fn a_loop_body_gives_the_whole_next_state() {
		let case = TestCase::new(indoc! {"
				func f(c: Bool) {
					loop (i: u32 = 0) {
						if (c) { continue };
						if (c) { continue(c) };
						if (c) { break };
					}
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);

		// A body whose every path leaves gives nothing, and fits.
		let case = TestCase::new(indoc! {"
				func f() -> u32 {
					loop (i: u32 = 0) { break i }
				}
			"});
		case.diagnostics().assert_none();
	}

	/// A `continue` by name follows a call by name's rules: every parameter
	/// once, and nothing else.
	#[test]
	fn a_named_state_gives_every_parameter_once() {
		let case = TestCase::new(indoc! {"
				func f(c: Bool) {
					loop (a: u32 = 0, b: u32 = 0) {
						if (c) { continue { a = 1, x = 2, b } };
						if (c) { continue { a = 1, a = 2, b } };
						continue { a = 1 }
					}
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::DuplicateNamedArgument,
			DiagnosticCode::MissingArguments,
		]);
		case.diagnostics()
			.assert_error_saying("the loop has no parameter named `x`");
		case.diagnostics()
			.assert_error_saying("missing argument `b` for the loop");
	}

	/// A repeated parameter name is reported where it is declared, as a
	/// function's is. The parameter keeps its place in the state, but the
	/// name finds the first, in the body and in a named state.
	#[test]
	fn a_repeated_parameter_name_finds_the_first() {
		let case = TestCase::new(indoc! {"
				func positional() -> u32 {
					loop (a: u32 = 1, a: u64 = 2) { break a }
				}
				func named() -> u32 {
					loop (a: u32 = 1, a: u64 = 2) {
						if (a == 1) { break a };
						continue { a = a + 1 }
					}
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateParameter,
			DiagnosticCode::DuplicateParameter,
		]);
	}

	/// A labelled `continue` gives the state of the loop it names, by its
	/// names.
	#[test]
	fn a_labelled_continue_gives_the_named_loops_state() {
		let case = TestCase::new(indoc! {"
				func f(n: u32) -> u32 {
					loop :rows (row: u32 = 0) {
						if (row == n) { break row };
						loop (col: u32 = 0) {
							if (col == n) { continue :rows { row = row + 1 } };
							col + 1
						}
					}
				}
			"});
		case.diagnostics().assert_none();
	}

	/// A named list's names mean something only as a call's or a
	/// `continue`'s arguments: anywhere else, a loop body's result or one
	/// inside the arguments included, it is reported once, and its values
	/// are still checked, against nothing.
	#[test]
	fn a_named_list_outside_arguments_is_reported_once() {
		let case = TestCase::new(indoc! {"
				func f(x: u32) -> u32 {
					local y = { a = x, b = missing };
					loop (i: u32 = 0) {
						if (i == 0) { break { i } };
						if (i == 1) { continue({ i = i + 2 }) };
						{ i }
					}
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NamedListWithoutNames,
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::NamedListWithoutNames,
			DiagnosticCode::NamedListWithoutNames,
			DiagnosticCode::NamedListWithoutNames,
		]);
	}

	/// A loop body's result is its next state by position, as any block's
	/// result is its value; `continue` is called with the same list.
	#[test]
	fn continue_is_called_with_the_loops_parameters() {
		let case = TestCase::new(indoc! {"
				func f() -> u32 {
					loop (i: u32 = 0, total: u32 = 0) {
						if (i == 3) { break total };
						if (i == 1) { continue(i + 2, total) };
						if (i == 2) { continue { total = total + i, i = i + 1 } };
						(i + 1, total + i)
					}
				}
				func pair() -> u32 {
					loop (p: (u32, u32) = (0, 0)) {
						local (a, b) = p;
						if (a == 3) { break b };
						continue(a + 1, b + 2)
					}
				}
				func unit() {
					loop {
						continue();
					}
				}
			"});
		case.diagnostics().assert_none();
	}

	/// A positional next state is a complete expression, grouped or not.
	#[test]
	fn continue_accepts_an_unparenthesized_next_state() {
		let case = TestCase::new(indoc! {"
				func f() -> u32 {
					loop (i: u32 = 0) {
						if (i == 3) { break i };
						continue i + 1
					}
				}
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_label_names_the_scope_a_jump_leaves() {
		let case = TestCase::new(indoc! {"
				func f(c: Bool) -> u32 {
					loop :outer {
						loop {
							if (c) { break :outer 1; }
							continue :outer;
						}
					}
				}
				func labelled_block(c: Bool) -> u8 {
					block :found {
						if (c) { break :found 1; }
						2
					}
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block => (loop => (loop (if c#0 (block (break outer 1))) \
			 (continue outer))))"
		);
		assert_eq!(case.body_type("f"), "u32");
		assert_eq!(
			case.shape("labelled_block"),
			"(block => (block (if c#0 (block (break found 1))) => 2))"
		);
	}

	#[test]
	fn an_ascription_checks_its_value_against_its_type() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(t: T) -> T { t }
				func literal() -> u8 { (5: u8) }
				func inferred() { local x = id(5: u16); }
				func elements() { local t = (1: u8, 2: u16); }
			"});
		case.diagnostics().assert_none();
		// It leaves no node of its own.
		assert_eq!(case.shape("literal"), "(block => 5)");
		assert_eq!(case.body_type("literal"), "u8");
		assert_eq!(case.locals("inferred"), [("x".into(), "u16".into())]);
		assert_eq!(case.locals("elements"), [("t".into(), "(u8, u16)".into())]);
	}

	#[test]
	fn an_ascription_converts_nothing() {
		let case = TestCase::new(indoc! {"
				func takes(x: u16) {}
				func widened(a: u8) -> u16 { (a: u16) }
				func argument() { takes(1: u8); }
				func out_of_range() { local x = (300: u8); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ConstantOutOfRange,
		]);
	}

	#[test]
	fn jumps_need_a_target() {
		let case = TestCase::new(indoc! {"
				func outside() { break; }
				func outside_continue() { continue; }
				func unknown() { loop { break :nowhere; } }
				func not_a_loop() { block :l { continue :l; } }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::BreakOutsideOfLoop,
			DiagnosticCode::ContinueOutsideOfLoop,
			DiagnosticCode::UndeclaredLabel,
			DiagnosticCode::ContinueOutsideOfLoop,
		]);
	}

	#[test]
	fn a_break_leaves_the_nearest_written_block_or_loop() {
		let case = TestCase::new(indoc! {"
				func early(c: Bool) -> u32 {
					block {
						if (c) { break 1 };
						2
					}
				}
				func scoped(c: Bool) -> u32 {
					loop {
						block {
							if (c) { break };
						}
						break 3;
					}
				}
				func arm(o: Ordering) -> u32 {
					loop {
						match (o) {
							Ordering::Less => { break 4 },
							_ => block { break },
						}
					}
				}
				func past(c: Bool) -> u32 {
					loop :outer {
						block {
							if (c) { break :outer 5 };
						}
					}
				}
			"});
		case.diagnostics().assert_none();
		// The `if`'s braces are not a target: the `break` leaves the `block`.
		assert_eq!(
			case.shape("early"),
			"(block => (block (if c#0 (block => (break block 1))) => 2))"
		);
		// A `block` written to scope a temporary catches the `break` in it.
		assert_eq!(
			case.shape("scoped"),
			"(block => (loop (block (if c#0 (block => (break block)))) \
			 (break loop 3)))"
		);
		// An arm's braces are not a target; a `block` written in an arm is.
		assert_eq!(
			case.shape("arm"),
			"(block => (loop => (match o#0 (Less => (block => (break loop 4))) \
			 (_ => (block => (break block))))))"
		);
		assert_eq!(
			case.shape("past"),
			"(block => (loop => (block (if c#0 (block => (break outer 5))))))"
		);
	}

	#[test]
	fn continue_restarts_the_nearest_loop_through_a_block() {
		let case = TestCase::new(indoc! {"
				func f(c: Bool) {
					loop {
						block {
							if (c) { continue };
						}
						break;
					}
				}
				func g() { block { continue; } }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ContinueOutsideOfLoop]);
	}

	#[test]
	fn a_jump_with_no_target_is_not_known_to_diverge() {
		// Nothing after it is unreachable, a block it ends gives no `()`, and
		// its value is still checked.
		let case = TestCase::new(indoc! {"
				func f(c: Bool) -> u32 {
					local x: u32 = if (c) { break 0; } else { 1 };
					local y: u32 = if (c) { continue; } else { 2 };
					x
				}
				func g() { break missing; }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::BreakOutsideOfLoop,
			DiagnosticCode::ContinueOutsideOfLoop,
			DiagnosticCode::BreakOutsideOfLoop,
			DiagnosticCode::UndeclaredIdentifier,
		]);
	}

	#[test]
	fn a_labelled_jump_is_recorded_as_a_reference_to_its_label() {
		const SOURCE: &str = "func f() { loop :outer { break :outer; } }";
		let case = TestCase::new(SOURCE);
		case.diagnostics().assert_none();
		let file_id = case.sema.decls.namespaces.file_id(
			case.sema
				.decls
				.namespaces
				.package_scope(case.sema.decls.root_package)
				.into(),
		);
		let start = (SOURCE.rfind(":outer").unwrap() + 1) as u32;
		let site = Site::Label(crate::diagnostics::SourceSpan::new(
			file_id,
			TextSpan::from(start..start + "outer".len() as u32),
		));
		assert!(matches!(
			case.sema.resolutions.get(site),
			Some(Reference::Label { target, .. }) if u32::from(target) == 0
		));
	}

	#[test]
	fn a_jump_keyword_is_recorded_as_a_reference_to_its_target() {
		const SOURCE: &str =
			"func f() { loop :outer { loop { break; } continue :outer; } }";
		let case = TestCase::new(SOURCE);
		case.diagnostics().assert_none();
		let file_id = case.sema.decls.namespaces.file_id(
			case.sema
				.decls
				.namespaces
				.package_scope(case.sema.decls.root_package)
				.into(),
		);
		let site = |keyword: &str| {
			let start = SOURCE.find(keyword).unwrap() as u32;
			Site::Label(crate::diagnostics::SourceSpan::new(
				file_id,
				TextSpan::from(start..start + keyword.len() as u32),
			))
		};
		let target = |keyword| match case.sema.resolutions.get(site(keyword)) {
			Some(
				Reference::Break { owner, target }
				| Reference::Continue { owner, target },
			) => {
				let body = case.sema.owner_body(owner).unwrap();
				let at = body.target_keyword_span(target).start;
				&SOURCE[u32::from(at) as usize..]
			}
			other => panic!("`{keyword}` recorded {other:?}"),
		};
		assert!(target("break").starts_with("loop { break"));
		assert!(target("continue").starts_with("loop :outer"));
	}

	#[test]
	fn return_gives_the_function_its_value() {
		let case = TestCase::new(indoc! {"
				func early(c: Bool) -> u8 { if (c) { return 1; } 2 }
				func bare() { return; }
				func wrong() -> u8 { return; }
				func mismatch(a: u16) -> u8 { return a; }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
		assert_eq!(
			case.shape("early"),
			"(block (if c#0 (block (return 1))) => 2)"
		);
	}

	#[test]
	fn assignment_writes_a_mutable_local() {
		let case = TestCase::new(indoc! {"
				func f() {
					local mut x: u8 = 1;
					x = 2;
				}
				func immutable() {
					local x: u8 = 1;
					x = 2;
				}
				func errors() {
					errors() = ();
					_ = 1;
				}
			"});
		// Whether a local may be written depends on whether it holds a
		// borrow, which the ownership pass decides, after the body checks.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::CannotMutateImmutable,
			DiagnosticCode::InvalidAssignmentTarget,
			DiagnosticCode::TypeAnnotationRequired,
		]);
		assert_eq!(case.shape("f"), "(block (local x#0 1) (= x#0 2))");
	}

	#[test]
	fn a_global_is_a_handle_and_is_not_assigned() {
		let case = TestCase::new(indoc! {"
				global mut counter: u32 = 0;
				func f() {
					counter = 3;
					counter += 1;
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::InvalidAssignmentTarget,
			DiagnosticCode::InvalidAssignmentTarget,
		]);
		case.diagnostics().assert_error_saying(
			"a `global mut` is written with `counter.set(value)`",
		);
	}

	#[test]
	fn a_diverging_operand_takes_the_other_operands_type() {
		let case = TestCase::new(indoc! {"
				func stop() -> ! { loop {} }
				func left(x: i32) -> i32 { stop() + x }
				func right(x: i32) -> i32 { x + stop() }
				func compare(x: i32) -> Bool { x == stop() }
				func typed(x: u8) -> u8 { stop() + x }
				func literal() -> i32 { stop() + 1 }
				func nested() -> i32 { (stop() + 1) * 2 }
				func both() -> i32 { stop() + stop() }
				func takes(x: u8) -> u8 { x }
				func argument() -> u8 { takes(stop() + 1) }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.body_type("left"), "i32");
		assert_eq!(case.body_type("right"), "i32");
		assert_eq!(case.body_type("compare"), "Bool");
		assert_eq!(case.body_type("typed"), "u8");
		assert_eq!(case.body_type("literal"), "i32");
		assert_eq!(case.body_type("nested"), "i32");
		assert_eq!(case.body_type("argument"), "u8");
	}

	#[test]
	fn an_untyped_comparison_against_a_diverging_operand_needs_an_annotation() {
		let case = TestCase::new(indoc! {"
				func stop() -> ! { loop {} }
				func left() -> Bool { stop() == 1 }
				func right() -> Bool { 1 == stop() }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ComparisonTypeAnnotationRequired,
			DiagnosticCode::ComparisonTypeAnnotationRequired,
		]);
	}

	#[test]
	fn a_diverging_operand_does_not_skip_literal_coercion() {
		let case = TestCase::new(
			"func stop() -> ! { loop {} } func f() -> u8 { stop() + 256 }",
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstantOutOfRange]);
	}

	#[test]
	fn a_diverging_operand_does_not_make_a_literal_operable() {
		let case = TestCase::new(
			r#"func stop() -> ! { loop {} } func f() -> Bool { stop() == "x" }"#,
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics()
			.assert_error_saying("cannot apply `==` to a string literal");
	}

	#[test]
	fn a_diverging_operand_makes_a_unary_expression_diverge() {
		let case = TestCase::new(indoc! {"
				func stop() -> ! { loop {} }
				func negate() -> i32 { -stop() }
				func logical() -> Bool { !stop() }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.body_type("negate"), "!");
		assert_eq!(case.body_type("logical"), "!");
	}

	#[test]
	fn an_operator_call_carries_its_type_arguments() {
		let case = TestCase::new(indoc! {"
				struct W<T>(x: T);
				impl<T: Copy> W<T>: Copy;
				impl<T: StackValue> W<T>: Add { func add(self: Self, rhs: Self) -> Self { rhs } }
				func concrete(w: W<u8>) -> W<u8> { w + w }
				func generic<T: Add + Copy>(t: T) -> T { t + t }
				func assigned(w: W<u8>) { local mut v = w; v += w; }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("concrete"), "(block => (call add<u8> w#0 w#0))");
		assert_eq!(
			case.shape("generic"),
			"(block => (abstract add<T> t#0 t#0))"
		);
		assert_eq!(
			case.shape("assigned"),
			"(block (local v#1 w#0) (assign call add<u8> v#1 w#0))"
		);
	}

	#[test]
	fn compound_assignment_dispatches_like_its_operator() {
		let case = TestCase::new(indoc! {"
				struct V(x: u32);
				impl V: Copy;
				impl V: Add { func add(self: Self, rhs: Self) -> Self { rhs } }
				func scalar() { local mut a: u32 = 1; a += 2; a <<= 1; }
				func overloaded(v: V) { local mut w = v; w += v; }
				func generic<T: Add + Copy>(t: T) { local mut u = t; u += t; }
				func missing(c: Bool) { local mut d = c; d -= c; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		assert_eq!(
			case.shape("scalar"),
			"(block (local a#0 1) (+= a#0 2) (<<= a#0 1))"
		);
		assert_eq!(
			case.shape("overloaded"),
			"(block (local w#1 v#0) (assign call add w#1 v#0))"
		);
		assert_eq!(
			case.shape("generic"),
			"(block (local u#1 t#0) (assign abstract add<T> u#1 t#0))"
		);
	}

	#[test]
	fn a_field_of_a_value_is_read_and_written_through_its_root() {
		let case = TestCase::new(indoc! {"
				struct Inner(mut v: u8);
				struct Outer(mut inner: Inner, mut n: u32);
				struct Wrap<T>(value: T);
				func read(o: Outer) -> u8 { o.inner.v }
				func generic(w: Wrap<u16>) -> u16 { w.value }
				func write(o: Outer) { local mut p = o; p.inner.v = 1; p.n += 1; }
				func immutable(o: Outer) { o.n = 1; }
				func temporary(o: Outer) { read(o).v = 1; }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::CannotMutateImmutable,
			DiagnosticCode::UnknownStructField,
		]);
		assert_eq!(case.shape("read"), "(block => (. (. o#0 inner) v))");
		assert_eq!(case.body_type("generic"), "u16");
		assert_eq!(
			case.shape("write"),
			"(block (local p#1 o#0) (= (. (. p#1 inner) v) 1) (+= (. p#1 n) 1))"
		);
	}

	#[test]
	fn a_write_reports_only_its_first_denied_step_from_the_root() {
		// Permission flows from the root outward: an immutable root denies
		// every field after it, so the step nearest the root is the one to
		// fix, reported at its name.
		let source = indoc! {"
				memory heap: u32;
				struct S(mut x: i32);
				struct Y(s: S);
				struct Z(y: Y);
				func root(y: Y) { y.s.x = 5; }
				func nearest(mut z: Z) { z.y.s.x = 5; }
				func pointer(p: heap::*Y) { p.s.x = 5; }
			"};
		let case = TestCase::new(source);
		let errors: Vec<_> = case
			.diagnostics()
			.errors()
			.map(|error| {
				(error.message.as_str(), error.labels[0].range.clone())
			})
			.collect();
		let at = |written: &str, offset: usize| {
			let start = source.find(written).unwrap() + offset;
			start..start + 1
		};
		assert_eq!(
			errors,
			[
				("cannot assign to immutable local `y`", at("y.s.x", 0)),
				(
					"cannot assign to immutable field `y` of struct `Z`",
					at("z.y.s.x", 2)
				),
				(
					"cannot assign to immutable field `s` of struct `Y`",
					at("p.s.x", 2)
				),
			]
		);
	}

	#[test]
	fn a_write_in_place_needs_mut_on_every_field_it_changes() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Inner(mut value: u32, id: u32);
				struct Outer(mut inner: Inner, fixed: Inner, ptr: heap::*Inner);
				func local_fields(mut o: Outer) {
					o.inner.value = 1;
					o.inner.id = 2;
					o.fixed.value += 3;
				}
				func through_pointers(o: Outer, p: heap::*Outer) {
					o.ptr.value = 1;
					p.inner.value = 2;
					p.fixed.value = 3;
				}
				func whole_values(mut i: Inner, mut o: Outer, p: heap::*Inner) {
					i = Inner(1, 2);
					o.inner = Inner(3, 4);
					p.* = Inner(5, 6);
				}
			"});
		let errors: Vec<_> = case
			.diagnostics()
			.errors()
			.map(|error| error.message.as_str())
			.collect();
		assert_eq!(
			errors,
			[
				"cannot assign to immutable field `id` of struct `Inner`",
				"cannot assign to immutable field `fixed` of struct `Outer`",
				"cannot assign to immutable field `fixed` of struct `Outer`",
			]
		);
	}

	#[test]
	fn field_access_checks_the_field() {
		let case = TestCase::new(indoc! {"
				mod m { pub struct S(pub open: u8, closed: u8); }
				func f(s: m::S) -> u8 { s.open + s.closed }
				func g(s: m::S) -> u8 { s.missing }
				func h(x: u8) -> u8 { x.field }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateStructField,
			DiagnosticCode::UnknownStructField,
			DiagnosticCode::UnknownStructField,
		]);
	}

	#[test]
	fn a_field_takes_no_type_arguments() {
		let case = TestCase::new(indoc! {"
				struct P(x: u8);
				func f(p: P) -> u8 { p.x::<u8> }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
	}

	#[test]
	fn a_place_in_memory_is_read_written_and_addressed() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Node(mut value: u32, next: heap::*Node);
				func read(p: heap::*Node) -> u32 { p.*.value }
				func write(p: heap::*Node, q: heap::*Node) { p.* = Node(1, q); p.*.value += 2; }
				func value_address(&p: heap::*Node) -> &{p} heap::*u32 { p.*.value.& }
				func next(p: heap::*Node) -> u32 { p.*.next.*.value }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("read"), "(block => (load (. (* p#0) value)))");
		assert_eq!(
			case.shape("write"),
			"(block (store (* p#0) (Node 1 q#1)) (store += (. (* p#0) value) 2))"
		);
		assert_eq!(
			case.shape("value_address"),
			"(block => (.& (. (* p#0) value)))"
		);
		assert_eq!(
			case.shape("next"),
			"(block => (load (. (* (load (. (* p#0) next))) value)))"
		);
	}

	#[test]
	fn deref_and_address_of_require_a_pointer_and_place() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func not_a_pointer(x: u32) -> u32 { x.* }
				func local_address(x: u32) -> heap::*u32 { x.& }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::CannotDerefNonPointer,
			DiagnosticCode::InvalidAssignmentTarget,
		]);
	}

	#[test]
	fn a_call_checks_its_arguments_against_the_parameters() {
		let case = TestCase::new(indoc! {"
				func add(a: u32, b: u32) -> u32 { a + b }
				func f() -> u32 { add(1, 2) }
				func count() -> u32 { add(1) }
				func mismatch(c: Bool) -> u32 { add(c, 2) }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::TypeMistmatch,
		]);
		assert_eq!(case.shape("f"), "(block => (call add 1 2))");
	}

	#[test]
	fn a_generic_call_learns_its_type_arguments() {
		let case = TestCase::new(indoc! {"
				trait Number {}
				impl u32: Number {}
				impl i64: Number {}
				func id<T: StackValue>(x: T) -> T { x }
				func zero<T: StackValue + Number>() -> T { loop {} }
				func from_argument(a: u16) -> u16 { id(a) }
				func from_expected() -> u8 { id(1) }
				func from_turbofish() { local x = zero::<T = i64>(); }
				func from_result() -> u32 { zero() }
				func nothing() { _ = zero(); }
				func unsatisfied() { local x = zero::<T = Bool>(); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TraitBoundViolation,
		]);
		assert_eq!(case.body_type("from_argument"), "u16");
		assert_eq!(case.body_type("from_expected"), "u8");
		assert_eq!(case.locals("from_turbofish"), [("x".into(), "i64".into())]);
		assert_eq!(case.shape("from_expected"), "(block => (call id<u8> 1))");
	}

	#[test]
	fn a_function_is_a_value_of_its_own_type() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(x: T) -> T { x }
				func f() { local g = id::<T = u8>; local h = id; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeAnnotationRequired]);
		assert_eq!(case.locals("f")[0], ("g".into(), "id<u8>".into()));
	}

	#[test]
	fn a_function_item_held_in_a_value_is_called_through_call() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(x: T) -> T { x }
				func pair(a: u8, b: u16) {}
				func positional() -> u8 { local g = id::<T = u8>; g(1) }
				func named() { local g = pair; g{ b = 2, a = 1 }; }
				func shadowed(id: pair) { id(1, 2); }
				func counted() { local g = pair; g(1); }
				struct V(x: u32);
				impl V { func area(self: Self, k: u32) -> u32 { k } }
				func method(v: V) -> u32 { local m = V::area; m{ k = 1, self = v } }
				trait Make: StackValue { func make(n: u32) -> Self; }
				func declared<T: StackValue + Make>() -> T { local g = T::make; g(1) }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ArgumentCountMismatch]);
		assert_eq!(
			case.shape("positional"),
			"(block (local g#0 id<u8>) => (abstract call<id<u8>> g#0 1))"
		);
		assert_eq!(
			case.shape("named"),
			"(block (local g#0 pair) (abstract call<pair> g#0 (tuple 1=2 0=1)))"
		);
		assert_eq!(
			case.shape("shadowed"),
			"(block (abstract call<pair> id#0 (tuple 1 2)))"
		);
		assert_eq!(
			case.shape("counted"),
			"(block (local g#0 pair) (abstract call<pair> g#0 (tuple)))"
		);
		assert_eq!(
			case.shape("method"),
			"(block (local m#1 area) => (abstract call<area> m#1 (tuple 1=1 \
			 0=v#0)))"
		);
		assert_eq!(case.body_type("declared"), "T");
		assert_eq!(
			case.shape("declared"),
			"(block (local g#0 make<T>) => (abstract call<<T as \
			 Make>::make> g#0 1))"
		);
	}

	#[test]
	fn a_tuple_of_one_is_its_element() {
		let case = TestCase::new(indoc! {"
				func f(x: (u8,)) -> u8 { local (y,) = x; local (z) = y; (z,) }
				func g(p: (u8, u16)) { local (..) = p; }
				func h(mut a: u8) { (a,) = 1; }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.locals("f"),
			[
				("x".into(), "u8".into()),
				("y".into(), "u8".into()),
				("z".into(), "u8".into())
			]
		);
		assert_eq!(
			case.shape("f"),
			"(block (local y#1 x#0) (local z#2 y#1) => z#2)"
		);
		assert_eq!(case.shape("g"), "(block (local (tuple _ _) p#0))");
	}

	#[test]
	fn a_value_is_called_through_its_call_impl() {
		let case = TestCase::new(indoc! {"
				struct Adder(n: u32);
				impl Adder: Call {
					type Args = (u32, u32);
					type Result = u32;
					func call(self: Self, args: (u32, u32)) -> u32 { 0 }
				}
				func spread(a: Adder) -> u32 { a(1, 2) }
				func whole(a: Adder, p: (u32, u32)) -> u32 { a(p) }
				func apply<F: Call>(f: F, x: F::Args) -> F::Result { f(x) }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("spread"),
			"(block => (call call a#0 (tuple 1 2)))"
		);
		assert_eq!(case.shape("whole"), "(block => (call call a#0 p#1))");
		assert_eq!(
			case.shape("apply"),
			"(block => (abstract call<F> f#0 x#1))"
		);
	}

	#[test]
	fn a_value_without_a_call_impl_cannot_be_called() {
		let case = TestCase::new(indoc! {"
				struct Adder(n: u32);
				impl Adder: Call {
					type Args = (u32, u32);
					type Result = u32;
					func call(self: Self, args: (u32, u32)) -> u32 { 0 }
				}
				func number(x: u32) { x(1); }
				func named(a: Adder) { a{ args = (1, 2) }; }
				func too_many(a: Adder) { _ = a(1, 2, 3); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::PositionalOnlyCall,
			DiagnosticCode::ArgumentCountMismatch,
		]);
	}

	/// The parentheses of a call only mark it: when the arguments fill one
	/// parameter, the whole list is its value.
	#[test]
	fn the_argument_list_is_the_value_of_a_lone_parameter() {
		let case = TestCase::new(indoc! {"
				func g(p: (u8, u16)) {}
				func id<T: StackValue>(x: T) -> T { x }
				func unit(x: ()) {}
				struct W(x: (u8, u16));
				struct V();
				impl V { func m(self: Self, p: (u8, u16)) {} }
				func spread(a: u8, b: u16) { g(a, b); }
				func whole(a: u8, b: u16) { g((a, b)); }
				func named(a: u8, b: u16) { g{ p = (a, b) }; }
				func learned() -> (u8, u16) { id(1, 2) }
				func empty() { unit(); }
				func construct(a: u8, b: u16) -> W { W(a, b) }
				func method(v: V, a: u8, b: u16) { v.m(a, b); }
				func qualified(v: V, a: u8, b: u16) { V::m(v, (a, b)); }
				func item(a: u8, b: u16) { local k = g; k(a, b); }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("spread"), "(block (call g (tuple a#0 b#1)))");
		assert_eq!(case.shape("whole"), "(block (call g (tuple a#0 b#1)))");
		assert_eq!(
			case.shape("learned"),
			"(block => (call id<(u8, u16)> (tuple 1 2)))"
		);
		assert_eq!(case.shape("empty"), "(block (call unit (tuple)))");
		assert_eq!(
			case.shape("method"),
			"(block (call m v#0 (tuple a#1 b#2)))"
		);
	}

	/// Nothing is regrouped: a list of another length, one value that is no
	/// tuple for several parameters, or several for a lone parameter of a
	/// known type that is no such tuple, is a wrong count.
	#[test]
	fn the_argument_list_fills_several_parameters_one_each() {
		let case = TestCase::new(indoc! {"
				func f(a: u8, b: u16) {}
				func h(x: u32) {}
				struct V();
				impl V { func m(self: Self, p: (u8, u16)) {} }
				func missing(a: u8) { f(a); }
				func none() { h(); }
				func several() { h(1, 2); }
				func qualified(v: V, a: u8, b: u16) { V::m(v, a, b); }
			"});
		// The arguments that do fall on a parameter are still held to it.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	/// One value written for several parameters is their value as one, as
	/// the list they form would be: the call holds it whole.
	#[test]
	fn one_value_is_the_arguments_of_several_parameters() {
		let case = TestCase::new(indoc! {"
				func f(a: u8, b: u16) -> u16 { b }
				func none() {}
				struct Point(x: u8, y: u16);
				struct V();
				impl V { func m(self: Self, a: u8, b: u16) {} }
				func call(p: (u8, u16)) -> u16 { f(p) }
				func literal() -> u16 { f((1, 2)) }
				func unit() { none(()); }
				func construct(p: (u8, u16)) -> Point { Point(p) }
				func method(v: V, p: (u8, u16)) { v.m(p); }
				func qualified(t: (V, u8, u16)) { V::m(t); }
				func grouped(v: V, p: (u8, u16)) { V::m(v, p); }
			"});
		// `V::m(v, p)` is no regrouping: `p` falls on `a`.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::TypeMistmatch,
		]);
		assert_eq!(case.shape("call"), "(block => (call f p#0))");
		// The same call as `f(1, 2)`.
		assert_eq!(case.shape("literal"), "(block => (call f 1 2))");
		assert_eq!(case.shape("unit"), "(block (call none))");
		assert_eq!(case.shape("construct"), "(block => (Point p#0))");
		assert_eq!(case.shape("method"), "(block (call m v#0 p#1))");
		assert_eq!(case.shape("qualified"), "(block (call m t#0))");
	}

	/// A `call` of the wrong shape breaks the trait's contract, and still does
	/// not decide what the call takes: `Args` and `Result` are read from the
	/// impl.
	#[test]
	fn a_value_call_reads_args_and_result_from_its_call_impl() {
		let case = TestCase::new(indoc! {"
				struct X(n: u32);
				impl X: Call {
					type Args = u32;
					type Result = u32;
					func call(self: Self) -> u8 { 0 }
				}
				func f(x: X) -> u32 { x(1) }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
		assert_eq!(case.body_type("f"), "u32");
	}

	#[test]
	fn a_function_item_is_not_a_function_reference() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(x: T) -> T { x }
				func f() { local g: func(u8) -> u8 = id; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	#[test]
	fn a_function_reference_is_callable_by_a_compiler_rule() {
		let case = TestCase::new(indoc! {"
				func twice(f: func(u32) -> u32, x: u32) -> u32 { f(f(x)) }
				func spread(f: func(u32, u8) -> u8) -> u8 { f(1, 2) }
				func whole(f: func(u32, u8) -> u8, p: (u32, u8)) -> u8 { f(p) }
				func nothing(f: func()) { f(); }
				func apply<F: Call>(f: F, x: F::Args) -> F::Result { f(x) }
				func through(f: func(u32) -> u8) -> u8 { apply(f, 1) }
				func projected(x: <func(u32) -> u8 as Call>::Result) -> u8 { x }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("twice"),
			"(block => (call_ref f#0 (call_ref f#0 x#1)))"
		);
		assert_eq!(case.shape("spread"), "(block => (call_ref f#0 1 2))");
		assert_eq!(case.shape("whole"), "(block => (call_ref f#0 p#1))");
		assert_eq!(case.shape("nothing"), "(block (call_ref f#0))");
		assert_eq!(case.body_type("through"), "u8");
		assert_eq!(
			case.shape("through"),
			"(block => (call apply<func(u32) -> u8> f#0 1))"
		);
	}

	#[test]
	fn a_function_reference_has_call_as_a_method() {
		let case = TestCase::new(indoc! {"
				func one(f: func(u32) -> u8) -> u8 { f.call(1) }
				func two(f: func(u32, u8) -> u8) -> u8 { f.call(1, 2) }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("one"),
			"(block => (abstract call<func(u32) -> u8> f#0 1))"
		);
		assert_eq!(
			case.shape("two"),
			"(block => (abstract call<func(u32, u8) -> u8> f#0 (tuple 1 2)))"
		);
	}

	#[test]
	fn a_function_reference_is_called_by_position_with_its_parameter() {
		let case = TestCase::new(indoc! {"
				func named(f: func(u32) -> u32) { _ = f{ x = 1 }; }
				func too_many(f: func(u32, u8) -> u8) { _ = f(1, 2, 3); }
				func wrong(f: func(u32) -> u32) { _ = f(True); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PositionalOnlyCall,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	#[test]
	fn a_computed_function_item_is_evaluated_as_the_receiver() {
		let case = TestCase::new(indoc! {"
				func pair(a: u8, b: u16) {}
				func make() -> pair { pair }
				func f() { make(){ b = 2, a = 1 }; }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block (abstract call<pair> (call make) (tuple 1=2 0=1)))"
		);
	}

	#[test]
	fn an_expected_item_type_gives_a_function_value_its_arguments() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(x: T) -> T { x }
				func take(g: id<u8>) {}
				func annotated() { local g: id<u8> = id; }
				func argument() { take(id); }
				func returned() -> id<u16> { id }
				func generic<T: StackValue>() { local g: id<T> = id; }
				func other() { local g: id<u8> = take; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
		assert_eq!(case.locals("annotated"), [("g".into(), "id<u8>".into())]);
		assert_eq!(case.shape("argument"), "(block (call take id<u8>))");
		assert_eq!(case.shape("returned"), "(block => id<u16>)");
		assert_eq!(case.locals("generic"), [("g".into(), "id<T>".into())]);
	}

	#[test]
	fn a_string_literal_takes_a_byte_slice_or_array_from_its_context() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func slice() -> &{static} heap::*[u8] { "hello" }
				func array() -> &{static} heap::*[u8; 5] { "hello" }
				func escaped() -> &{static} heap::*[u8; 2] { "a\n" }
				func annotated() { local &s: heap::*[u8; 3] = "abc"; }
				func branches(c: Bool) -> &{static} heap::*[u8] { if (c) { "yes" } else { "no" } }
				func tuple() -> &{static} (heap::*[u8], u8) { ("a", 1) }
				func any_memory<Mem: Memory>() -> &{static} Mem::*[u8] { "abstract" }
			"#});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("slice"), r#"(block => "hello")"#);
		assert_eq!(case.body_type("slice"), "heap::*[u8]");
		assert_eq!(case.body_type("array"), "heap::*[u8; 5]");
		assert_eq!(case.shape("escaped"), r#"(block => "a\n")"#);
		assert_eq!(
			case.locals("annotated"),
			[("s".into(), "heap::*[u8; 3]".into())]
		);
		assert_eq!(case.body_type("branches"), "heap::*[u8]");
		assert_eq!(case.body_type("tuple"), "(heap::*[u8], u8)");
		assert_eq!(case.body_type("any_memory"), "Mem::*[u8]");
	}

	#[test]
	fn an_array_literal_takes_a_shared_array_or_slice_from_its_context() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				memory wide: u64;
				const SIZE: u32 = 3;
				func slice() -> &{static} heap::*[u32] { [1, 2, 3] }
				func array() -> &{static} heap::*[u8; 2] { [1, 2] }
				func empty() -> &{static} heap::*[u8] { [] }
				func annotated() { local &a: heap::*[u8; 1] = [9]; }
				func nested() -> &{static} heap::*[heap::*[u8]] { [[1], [2, 3]] }
				func repeat() -> &{static} heap::*[u16; 4] { [0; 4] }
				func repeat_constant() -> &{static} heap::*[u16; 3] { [7; SIZE] }
				func repeat_wide() -> &{static} wide::*[u8; 5] { [1; 5] }
				func any_memory<Mem: Memory>() -> &{static} Mem::*[u8; 2] { [1; 2] }
			"#});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("slice"), "(block => (array 1 2 3))");
		assert_eq!(case.body_type("slice"), "heap::*[u32]");
		assert_eq!(case.body_type("array"), "heap::*[u8; 2]");
		assert_eq!(case.body_type("empty"), "heap::*[u8]");
		assert_eq!(
			case.locals("annotated"),
			[("a".into(), "heap::*[u8; 1]".into())]
		);
		assert_eq!(case.body_type("nested"), "heap::*[heap::*[u8]]");
		assert_eq!(case.shape("repeat"), "(block => (repeat 0 4))");
		assert_eq!(case.body_type("repeat_constant"), "heap::*[u16; 3]");
		assert_eq!(case.body_type("repeat_wide"), "wide::*[u8; 5]");
		assert_eq!(case.body_type("any_memory"), "Mem::*[u8; 2]");
		// A repeat's count is a length in its memory, of its `Size`.
		let body = case.body("repeat_wide");
		let ExprKind::ArrayRepeat {
			count: Some(count), ..
		} = body.kind(body.statics()[0])
		else {
			panic!("expected a repeat");
		};
		assert_eq!(body.ty(count), TypeIndex::U64);
		// Every literal is static data, an inner one before its outer one.
		let body = case.body("nested");
		let lengths: Vec<usize> = body
			.statics()
			.iter()
			.map(|&expr| match body.kind(expr) {
				ExprKind::Array { elements } => elements.len(),
				_ => panic!("expected an array literal"),
			})
			.collect();
		assert_eq!(lengths, [1, 2, 2]);
	}

	#[test]
	fn an_array_literal_is_only_what_its_context_allows() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const LONG: u64 = 2;
				func number() -> u32 { [1] }
				func too_long() -> heap::*[u8; 2] { [1, 2, 3] }
				func repeat_too_long() -> heap::*[u8; 2] { [0; 3] }
				func element() -> heap::*[u8] { [True] }
				// A typed count is checked through its type: `u64` is too wide.
				func count_type() -> heap::*[u8; 2] { [0; LONG] }
				func computed(n: u32) -> heap::*[u8; 2] { [0; n] }
				func computed_slice(n: u32) -> heap::*[u8] { [0; n] }
				func untyped() { local a = [1]; }
				func operator() -> heap::*[u8] { [1] + [2] }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArraySizeMismatch,
			DiagnosticCode::ArraySizeMismatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArrayRepeatCountNotConst,
			DiagnosticCode::ArrayRepeatCountNotConst,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	/// A literal's elements are constant expressions: a local of the function
	/// is found (it still shadows an item) and reported, and a local declared
	/// inside the literal is the evaluator's to reject, with the block holding
	/// it.
	#[test]
	fn a_local_cannot_be_used_in_static_data() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const x: u8 = 5;
				func param(x: u8) -> heap::*[u8] { [x, 1] }
				func declared() -> heap::*[u8] { local y: u8 = 1; [y] }
				func inner() -> &{static} heap::*[u8] { [block { local z: u8 = 1; z }] }
				func outside(x: u8) -> &{static} heap::*[u8; 2] { [0; 2] }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::LocalInStaticData,
			DiagnosticCode::LocalInStaticData,
			DiagnosticCode::NotConstEvaluatable,
		]);
	}

	/// A function's static data is evaluated when the function is checked, so
	/// what fails in it is reported by `wx check`; a generic function's is
	/// evaluated per instance, where it is lowered.
	#[test]
	fn static_data_is_evaluated_when_its_function_is_checked() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func one() -> u8 { 1 }
				func call() -> &{static} heap::*[u8] { [one(), 1] }
				func overflow() -> &{static} heap::*[u8] { [200 + 100] }
				func nested() -> &{static} heap::*[heap::*[u8]] { [[one()]] }
				func generic<T>() -> &{static} heap::*[u8] { [one()] }
				func fine() -> &{static} heap::*[u16] { [1, 2 + 3, 4] }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NotConstEvaluatable,
			DiagnosticCode::ConstEvaluationFailed,
			DiagnosticCode::NotConstEvaluatable,
		]);
	}

	#[test]
	fn a_body_records_its_string_literals_as_static_data() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func branches(c: Bool) -> &{static} heap::*[u8] { if (c) { "yes" } else { "no" } }
				func none() -> u32 { 1 }
			"#});
		case.diagnostics().assert_none();
		let body = case.body("branches");
		let contents: Vec<&str> = body
			.statics()
			.iter()
			.map(|&expr| {
				let ExprKind::String(symbol) = body.kind(expr) else {
					panic!("expected a string literal");
				};
				case.strings.resolve(symbol).unwrap()
			})
			.collect();
		assert_eq!(contents, ["yes", "no"]);
		assert!(case.body("none").statics().is_empty());
	}

	/// A string literal's contents are UTF-8, as no escape writes a lone
	/// byte, so it can become a shared pointer to core's `String` in any
	/// memory. An array literal, an exclusive pointer and a byte constant's
	/// data cannot: none is known to be text the program cannot change.
	#[test]
	fn a_string_literal_becomes_a_string_its_context_names() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const BYTES: [u8; 2] = "ab";
				func returned() -> &{static} heap::*String { "héllo" }
				func annotated() { local &s: heap::*String = "abc"; }
				func passed(&s: heap::*String) -> &{s} heap::*String { s }
				func argument() -> &{static} heap::*String { passed("abc") }
				func any_memory<Mem: Memory>() -> &{static} Mem::*String { "abstract" }
				func array() -> heap::*String { [0x61] }
				func constant() -> heap::*String { BYTES }
			"#});
		assert_eq!(case.body_type("returned"), "heap::*String");
		assert_eq!(
			case.locals("annotated"),
			[("s".into(), "heap::*String".into())]
		);
		assert_eq!(case.body_type("argument"), "heap::*String");
		assert_eq!(case.body_type("any_memory"), "Mem::*String");
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	#[test]
	fn a_string_literal_waits_for_a_generic_call_to_learn_its_memory() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func take<Mem: Memory>(&s: Mem::*[u8], p: Mem::*u8) {}
				func call(p: heap::*u8) { take("abc", p); }
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_string_literal_is_a_shared_byte_type_of_its_length() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func length() -> heap::*[u8; 4] { "abc" }
				func number() -> u32 { "abc" }
				func untyped() { local s = "abc"; }
				func operator() -> heap::*[u8] { "a" + "b" }
				func negate() -> heap::*[u8] { -"a" }
				func expected(c: Bool) -> heap::*[u8] { if (c) { "a" } else { 1 } }
				func joined(c: Bool) { local x = if (c) { "a" } else { 1 }; }
				func escape() -> heap::*[u8] { "\q" }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArraySizeMismatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::UnknownCharacterEscape,
		]);
		case.diagnostics().assert_error_saying(
			"this string literal is 3 bytes long, but `heap::*[u8; 4]` holds 4",
		);
	}

	#[test]
	fn a_string_literal_is_ascribed_what_it_can_become() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func array() -> &{static} heap::*[u8; 3] { ("abc": heap::*[u8; 3]) }
				func slice() -> &{static} heap::*[u8] { ("abc": heap::*[u8]) }
				func number() -> u32 { ("abc": u32) }
				func length() -> heap::*[u8; 2] { ("abc": heap::*[u8; 2]) }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArraySizeMismatch,
		]);
		assert_eq!(case.shape("array"), r#"(block => "abc")"#);
	}

	#[test]
	fn an_array_literal_is_ascribed_what_it_can_become() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func array() -> &{static} heap::*[u8; 2] { ([1, 2]: heap::*[u8; 2]) }
				func slice() -> &{static} heap::*[u32] { ([1, 2]: heap::*[u32]) }
				func repeat() -> &{static} heap::*[u8; 3] { ([0; 3]: heap::*[u8; 3]) }
				func inferred() { local &a = ([1]: heap::*[u16]); }
				func number() -> u32 { ([1]: u32) }
				func pointer() -> heap::*u32 { ([1]: heap::*u32) }
				func length() -> heap::*[u8; 2] { ([1]: heap::*[u8; 2]) }
				func element() -> heap::*[u8] { ([True]: heap::*[u8]) }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArraySizeMismatch,
			DiagnosticCode::TypeMistmatch,
		]);
		assert_eq!(case.shape("array"), "(block => (array 1 2))");
		assert_eq!(
			case.locals("inferred"),
			[("a".into(), "heap::*[u16]".into())]
		);
	}

	#[test]
	fn a_constant_parameter_is_a_value_of_its_declared_type() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				struct Buffer<const N: u32>(data: heap::*[u8; N]);
				func scaled<const N: u32>(x: u32) -> u32 { x * N }
				func flag<const F: Bool>() -> Bool { F }
				func letter<const C: Char>() -> Char { C }
				func length<const N: u32>(b: Buffer<N>) -> u32 { N }
				const BIG: u32 = 300;
				func calls() {
					_ = scaled::<N = 4>(1);
					_ = scaled::<N = BIG>(1);
					_ = flag::<F = True>();
					_ = letter::<C = 'a'>();
				}
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_constant_parameter_is_an_integer_bool_or_char() {
		for (source, code) in [
			(
				"func f<const N: f32>() {}",
				DiagnosticCode::InvalidConstParamType,
			),
			(
				"func f<const N: (u8, u8)>() {}",
				DiagnosticCode::InvalidConstParamType,
			),
			("func f<const N: float>() {}", DiagnosticCode::Unsupported),
			("func f<T, const N: T>() {}", DiagnosticCode::Unsupported),
		] {
			TestCase::new(source).diagnostics().assert_codes(&[code]);
		}
	}

	#[test]
	fn a_constant_parameter_is_no_type() {
		let case = TestCase::new("func f<const N: u32>(x: N) {}");
		case.diagnostics().assert_codes(&[DiagnosticCode::NotAType]);
	}

	#[test]
	fn an_argument_is_of_its_parameters_kind() {
		let case = TestCase::new(indoc! {r#"
				func constant<const N: u32>() {}
				func ty<T>() {}
				func bare<const N: u32>() { ty::<T = N>(); }
				func calls() { constant::<N = u32>(); ty::<T = 4>(); }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::GenericArgumentKind,
			DiagnosticCode::GenericArgumentKind,
			DiagnosticCode::GenericArgumentKind,
		]);
		case.diagnostics()
			.assert_error_saying("`N` takes a constant, but this is a type");
		case.diagnostics()
			.assert_error_saying("`T` takes a type, but this is a constant");
	}

	#[test]
	fn a_constant_argument_is_representable_as_its_parameter() {
		for (source, code) in [
			(
				"func f<const N: u8>() {} func g() { f::<N = 256>(); }",
				DiagnosticCode::ConstantOutOfRange,
			),
			(
				"func f<const N: u8>() {} func g() { f::<N = -1>(); }",
				DiagnosticCode::ConstantOutOfRange,
			),
			(
				"func f<const N: i8>() {} func g() { f::<N = -129>(); }",
				DiagnosticCode::ConstantOutOfRange,
			),
			(
				"func f<const N: u8>() {} func g() { f::<N = 1.5>(); }",
				DiagnosticCode::TypeMistmatch,
			),
			(
				"func f<const N: Bool>() {} func g() { f::<N = 1>(); }",
				DiagnosticCode::TypeMistmatch,
			),
			(
				"const W: u32 = 1; func f<const N: u8>() {} func g() { f::<N = W>(); }",
				DiagnosticCode::TypeMistmatch,
			),
			(
				"const W: int = 300; func f<const N: u8>() {} func g() { f::<N = W>(); }",
				DiagnosticCode::ConstantOutOfRange,
			),
		] {
			TestCase::new(source).diagnostics().assert_codes(&[code]);
		}
		let case = TestCase::new(indoc! {r#"
				const W: int = 200;
				func f<const N: u8>() {}
				func g() { f::<N = 255>(); f::<N = 'a'>(); f::<N = W>(); }
				func h<const N: i8>() {}
				func k() { h::<N = -128>(); }
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_constant_parameter_as_a_length_fits_its_memorys_size() {
		// Its value is unknown in the body: every value of its type must fit.
		let case = TestCase::new(indoc! {r#"
				memory wide: u64;
				memory narrow: u32;
				func fits<const N: u32>(p: narrow::*[u8; N]) {}
				func widened<const N: u32>(p: wide::*[u8; N]) {}
				func any<const N: u32, M: Memory>(p: M::*[u8; N]) {}
				func unplaced<const N: u32>(p: narrow::*[[u8; N]; 2]) {}
				func too_wide<const N: u64>(p: narrow::*[u8; N]) {}
				func signed<const N: i32>(p: wide::*[u8; N]) {}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics()
			.assert_error_labeled("expected `u32`, found `u64`");
		case.diagnostics()
			.assert_error_labeled("expected `u64`, found `i32`");
	}

	#[test]
	fn a_constant_value_in_a_bound_is_checked() {
		let case = TestCase::new(indoc! {r#"
				func g<A: Array::{ const LEN: u8 }, B: Array::{ const LEN == 4 }>() {}
				func ok() { g::<A = [u8; 2], B = [u8; 4]>(); }
				func bad() { g::<A = [u8; 2], B = [u8; 3]>(); }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstComparisonUnsatisfied]);
	}

	#[test]
	fn an_abstract_constant_is_representable_as_what_a_bound_says() {
		// `u8` gives `u16`, not `i8`.
		let case = TestCase::new(indoc! {r#"
				func f<A: Array::{ const LEN: u8 }>() -> u8 { A::LEN }
				func wider<A: Array::{ const LEN: u8 }>() -> u16 { A::LEN }
				func signed<A: Array::{ const LEN: u8 }>() -> i8 { A::LEN }
				func none<A: Array>() -> u8 { A::LEN }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnrepresentableConstant,
			DiagnosticCode::UnrepresentableConstant,
		]);
		case.diagnostics().assert_error_saying(
			"constant `A::LEN` cannot be represented as `i8`",
		);
		case.diagnostics().assert_error_saying(
			"constant `A::LEN` cannot be represented as `u8`",
		);
	}

	#[test]
	fn representability_is_proved_at_a_call() {
		let case = TestCase::new(indoc! {r#"
				func f<A: Array::{ const LEN: u8 }>() {}
				func representable() { f::<A = [u16; 255]>() }
				func overflows() { f::<A = [u16; 256]>() }
				func implied<B: Array::{ const LEN: u8 }>() { f::<A = B>() }
				func wider<B: Array::{ const LEN: u16 }>() { f::<A = B>() }
				func unstated<B: Array>() { f::<A = B>() }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnrepresentableConstant,
			DiagnosticCode::UnrepresentableConstant,
			DiagnosticCode::UnrepresentableConstant,
		]);
		case.diagnostics().assert_error_saying(
			"constant `<[u16; 256] as Array>::LEN` cannot be represented as `u8`",
		);
	}

	#[test]
	fn representability_as_a_memory_size_is_read_through_its_typesets() {
		// `M::Size` is `u32` or `u64`: it gives `u32`, not `u16`, and `u8`
		// gives it.
		let case = TestCase::new(indoc! {r#"
				func f<M: Memory, A: Array::{ const LEN: M::Size }>() -> M::Size { A::LEN }
				func narrow<M: Memory, A: Array::{ const LEN: M::Size }>() -> u32 { A::LEN }
				func narrower<M: Memory, A: Array::{ const LEN: M::Size }>() -> u16 { A::LEN }
				func small<M: Memory, A: Array::{ const LEN: u8 }>() -> M::Size { A::LEN }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
		case.diagnostics().assert_error_saying(
			"constant `A::LEN` cannot be represented as `u16`",
		);
	}

	#[test]
	fn an_abstract_constant_is_representable_when_every_members_value_is() {
		// Every `Integer` is at most 8 bytes, so its size fits `u8` and any
		// `M::Size` without a bound saying so. `Wide` has a 300-byte member,
		// which `u8` cannot count; an unbounded `T`'s size is unknown.
		let source = indoc! {r#"
				struct Block(bytes: [u8; 300]);
				typeset Wide: Sized { u8, Block }
				func size<T: Integer>() -> u8 { T::SIZE }
				func size_as<M: Memory, T: Integer>() -> M::Size { T::SIZE }
				func need<M: Memory, T: Sized::{ const SIZE: M::Size }>() {}
				func at_call<M: Memory, T: Integer>() { need::<M, T>() }
				func wide<T: Wide>() -> u16 { T::SIZE }
				func narrow<T: Wide>() -> u8 { T::SIZE }
				func unbounded<T: Sized>() -> u8 { T::SIZE }
			"#};
		let case = TestCase::new(source);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnrepresentableConstant,
			DiagnosticCode::UnrepresentableConstant,
		]);
		let labels = case
			.sema
			.diagnostics
			.iter()
			.map(|diagnostic| {
				assert_eq!(
					diagnostic.message,
					"constant `T::SIZE` cannot be represented as `u8`"
				);
				let labels = diagnostic
					.labels
					.iter()
					.map(|label| label.message.as_str())
					.collect::<Vec<_>>();
				(labels, diagnostic.notes.len())
			})
			.collect::<Vec<_>>();
		// The member's value is known, so it is named; a bound would narrow
		// the members a caller may pass.
		assert_eq!(
			labels[0],
			(
				vec![
					"its value `300` for `Block` is out of range for `u8`",
					"`Block` is a member of `Wide` here",
				],
				1
			)
		);
		assert_eq!(labels[1], (vec!["its value is not known here"], 1));
		// The member label points where the typeset lists it.
		let member = case.sema.diagnostics[0]
			.labels
			.iter()
			.find(|label| label.message == "`Block` is a member of `Wide` here")
			.unwrap();
		let at = source.find("Block }").unwrap();
		assert_eq!(member.range, at..at + "Block".len());
	}

	#[test]
	fn per_member_values_prove_clauses_at_calls_and_lengths() {
		// A call's clause and a pointer's length read the members too, and a
		// member that does not fit is named where the clause is proved.
		let case = TestCase::new(indoc! {r#"
				struct Block(bytes: [u8; 300]);
				typeset Wide: Sized { u8, Block }
				func need<T: Sized::{ const SIZE: u8 }>() {}
				func fits<T: Integer>() { need::<T>() }
				func too_wide<T: Wide>() { need::<T>() }
				func length<M: Memory, T: Integer>(p: M::*[u8; T::SIZE]) {}
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
		let labels = case.sema.diagnostics[0]
			.labels
			.iter()
			.map(|label| label.message.as_str())
			.collect::<Vec<_>>();
		assert!(
			labels.contains(
				&"its value `300` for `Block` is out of range for `u8`"
			),
			"{labels:?}"
		);
	}

	#[test]
	fn a_written_bound_narrows_a_typesets_members() {
		// `Block`'s size does not fit `u8`, but the bound excludes it: the
		// body, a call that needs the bound, and a length all rely on it, and
		// only a call with `Block` is rejected.
		let case = TestCase::new(indoc! {r#"
				struct Block(bytes: [u8; 300]);
				typeset Wide: Sized { u8, Block }
				func narrow<T: Wide::{ const SIZE: u8 }>() -> u8 { T::SIZE }
				func need<T: Sized::{ const SIZE: u8 }>() {}
				func pass<T: Wide::{ const SIZE: u8 }>() { need::<T>() }
				func length<T: Wide::{ const SIZE: u8 }>(
					p: heap::*[u8; T::SIZE],
				) {}
				#[memory_limits{ min_pages = 1 }]
				memory heap: u32;
				func small() -> u8 { narrow::<T = u8>() }
				func too_wide() -> u8 { narrow::<T = Block>() }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
		let diagnostic = &case.sema.diagnostics[0];
		assert_eq!(
			diagnostic.message,
			"constant `<Block as Sized>::SIZE` cannot be represented as `u8`"
		);
	}

	#[test]
	fn several_typeset_bounds_are_their_shared_members() {
		// `T: Integer + Wide` is only `u8`: its size fits `u8`, and `0` and
		// `255` fit it, though `Block` and `u64` do not. `256` does not fit
		// `u8`.
		let case = TestCase::new(indoc! {r#"
				struct Block(bytes: [u8; 300]);
				typeset Wide: Sized { u8, Block }
				func size<T: Integer + Wide>() -> u8 { T::SIZE }
				func zero<T: Integer + Wide>() -> T { 0 }
				func max<T: Integer + Wide>() -> T { 255 }
				func over<T: Integer + Wide>() -> T { 256 }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypesetBoundViolation]);
		let over = &case.sema.diagnostics[0];
		assert_eq!(
			over.message,
			"constant `256` is not representable by every type `T` may be"
		);
		let labels = over
			.labels
			.iter()
			.map(|label| label.message.as_str())
			.collect::<Vec<_>>();
		assert_eq!(
			labels,
			[
				"cannot be represented as `u8`",
				"`u8` is a member of `Integer` here"
			]
		);
	}

	#[test]
	fn a_bound_no_type_satisfies_holds_for_every_value() {
		// Typesets sharing no member, or an empty one, leave no type `T` may
		// be: what holds for each of them holds, so the bodies check, and
		// only a call, which no type satisfies, is rejected. An unbounded `T`
		// is open, and nothing is known of it.
		let case = TestCase::new(indoc! {r#"
				typeset Unsigned: StackValue + Sized { u8, u64 }
				typeset Signed: StackValue + Sized { i8, i16 }
				typeset Empty: StackValue + Sized {}
				func disjoint_literal<T: Unsigned + Signed>() -> T { -300 }
				func disjoint_size<T: Unsigned + Signed>() -> u8 { T::SIZE }
				func empty_literal<T: Empty>() -> T { 1.5 }
				func empty_size<T: Empty>() -> u8 { T::SIZE }
				func open<T: StackValue>() -> T { 0 }
				func call() -> u8 { disjoint_size::<T = u8>() }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn representability_is_inherited_from_a_supertraits_bound() {
		let case = TestCase::new(indoc! {r#"
				trait Small: Array::{ const LEN: u8 } {}
				func f<A: Small>() -> u8 { A::LEN }
				func g<A: Small>() -> i8 { A::LEN }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
	}

	#[test]
	fn a_bound_states_representability_of_an_untyped_constant_only() {
		let case = TestCase::new(indoc! {r#"
				trait Sized { const SIZE: u32; type Item; const FIRST: Self::Item; }
				func typed<T: Sized::{ const SIZE: u8 }>() {}
				func projected<T: Sized::{ const FIRST: u8 }>() {}
				func untyped<A: Array::{ const LEN: u8 }>() {}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypedConstantBound,
			DiagnosticCode::TypedConstantBound,
		]);
		case.diagnostics().assert_error_saying(
			"constant `SIZE` has a type, so a bound cannot state what it is \
			 representable as",
		);
	}

	#[test]
	fn a_trait_function_bounding_self_assumes_it_in_its_body() {
		// A `where` bound on `Self` is no parameter: `f` takes one argument.
		let case = TestCase::new(indoc! {r#"
				trait Show: StackValue { func show(&self: Self); }
				trait Tr: StackValue {
					func f<T: StackValue>(&self: Self, t: T) where (Self: Show) { self.show() }
					func g(&self: Self) where (Self: Show) { self.show() }
				}
				func call<X: StackValue + Tr + Show>(x: X) { x.f::<T = u8>(1); x.g() }
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_call_proves_what_a_trait_function_requires_of_self() {
		let case = TestCase::new(indoc! {r#"
				trait Show: StackValue { func show(self: Self); }
				trait Tr: StackValue {
					func f(self: Self) where (Self: Show) { self.show() }
				}
				struct A();
				impl A: Tr {}
				struct B();
				impl B: Show { func show(self: Self) {} }
				impl B: Tr {}
				func concrete(a: A, b: B) { a.f(); b.f() }
				func generic<X: StackValue + Tr>(x: X) { x.f() }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics()
			.assert_error_saying("the trait bound `A: Show` is not satisfied");
		case.diagnostics()
			.assert_error_saying("the trait bound `X: Show` is not satisfied");
	}

	#[test]
	fn a_bound_is_reported_where_its_argument_is_given() {
		let source = indoc! {r#"
			trait Show { func show(self: Self); }
			trait Tr { func f(self: Self) where (Self: Show) {} }
			struct A();
			impl A: Tr {}
			func g<T: Show, U: Show>(t: T, u: U) {}
			func h<T: Show>() {}
			func calls(first: A, second: A, third: A) {
				g(first, second);
				h::<T = A>();
				third.f()
			}
		"#};
		let case = TestCase::new(source);
		let at: Vec<&str> = case
			.sema
			.diagnostics
			.iter()
			.filter(|diagnostic| {
				diagnostic.code.as_deref()
					== Some(DiagnosticCode::TraitBoundViolation.code())
					&& diagnostic.message.ends_with(": Show` is not satisfied")
			})
			.map(|diagnostic| &source[diagnostic.labels[0].range.clone()])
			.collect();
		assert_eq!(at, ["first", "second", "A", "third"]);
	}

	#[test]
	fn a_parameter_written_self_is_declared_but_cannot_be_named() {
		// The parser reports it and recovers its name as the error name: `S`
		// still takes an argument, and `Self` in the trait is its own.
		let (case, parsed) = TestCase::recovered(indoc! {r#"
				struct S<Self>(a: u8);
				func first(s: S<u8>) -> u8 { s.a }
				trait Tr: StackValue {
					func f<Self>(self: Self) -> Self;
				}
			"#});
		DiagnosticView::new("parse", &parsed, &case.files).assert_codes(&[
			DiagnosticCode::ReservedIdentifier,
			DiagnosticCode::ReservedIdentifier,
		]);
		case.diagnostics().assert_none();
	}

	/// What the trait impls below share: `Container::show_all` requires its
	/// items to be shown, `Wrap<T>`'s items are `T`.
	const SHOWN_ITEMS: &str = indoc! {r#"
		trait Show: StackValue { func show(self: Self); }
		trait Container: StackValue {
			type Item;
			func show_all(self: Self) where (Self: Container::{ Item: Show });
		}
		struct Wrap<T>(inner: T);
	"#};

	#[test]
	fn a_trait_impl_function_assumes_what_its_bound_on_self_means() {
		// `<Wrap<T> as Container>::Item: Show` means `T: Show` in the impl.
		let case = TestCase::new(&format!(
			"{SHOWN_ITEMS}{}",
			indoc! {r#"
					impl<T: StackValue> Wrap<T>: Container {
						type Item = T;
						func show_all(
							self: Self,
						) where (Self: Container::{ Item: Show }) {
							local Wrap(inner) = self;
							inner.show()
						}
					}
				"#}
		));
		case.diagnostics().assert_none();
	}

	#[test]
	fn without_a_bound_on_self_a_trait_impl_function_assumes_nothing() {
		let case = TestCase::new(&format!(
			"{SHOWN_ITEMS}{}",
			indoc! {r#"
					impl<T: StackValue> Wrap<T>: Container {
						type Item = T;
						func show_all(self: Self) { self.inner.show() }
					}
				"#}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::MethodNotFound]);
	}

	#[test]
	fn a_bound_on_self_reads_in_its_function_signature_checks() {
		// `Shown<Self::Item>` needs `Item: Show`, which only the clause gives.
		let case = TestCase::new(indoc! {r#"
				trait Show: StackValue { func show(self: Self); }
				struct Shown<X: Show>(x: X);
				trait Container {
					type Item;
					func shown(
						item: Shown<Self::Item>,
					) where (Self: Container::{ Item: Show });
				}
				struct Wrap<T>(inner: T);
				impl<T> Wrap<T>: Container {
					type Item = T;
					func shown(
						item: Shown<Self::Item>,
					) where (Self: Container::{ Item: Show }) {}
				}
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_where_bound_is_the_bound_written_on_the_parameter() {
		// The clause gives the body `T: Eq`, and a use proves it.
		let case = TestCase::new(indoc! {r#"
				func same<T>(a: T, b: T) -> Bool where (T: Eq + StackValue) {
					a == b
				}
				struct Opaque();
				func uses() -> Bool {
					local x: i32 = 1;
					local o = Opaque();
					same(x, x) && same(o, o)
				}
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `Opaque: Eq` is not satisfied",
		);
	}

	#[test]
	fn a_parameters_inline_and_where_bounds_merge() {
		let case = TestCase::new(indoc! {r#"
				trait Show: StackValue { func show(self: Self) -> i32; }
				func both<T: Show>(a: T, b: T) -> i32 where (T: Eq, T: Show) {
					if (a == b) { a.show() } else { b.show() }
				}
				struct Pair<T>(a: T, b: T) where (T: Show);
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_traits_where_bound_on_self_is_a_supertrait() {
		// `T: Show` gives `T: StackValue` through the clause, as through
		// `trait Show: StackValue`; an impl must prove it.
		let case = TestCase::new(indoc! {r#"
				trait Show where (Self: StackValue) {
					func show(self: Self) -> i32;
				}
				func held<T: Show>(x: T) -> T { x }
				impl i32: Show { func show(self: Self) -> i32 { self } }
				trait Looped where (Self: Looped) {}
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicTraitBounds]);
	}

	#[test]
	fn a_where_subject_the_item_cannot_bound_is_reported_once() {
		// A trait's header bounds `Self` alone; an associated type has no
		// subject of its own yet. Each says why.
		let case = TestCase::new(indoc! {r#"
				trait Tr where (u32: Eq) {}
				trait Assoc { type Item where (Self: Eq); }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::Unsupported,
			DiagnosticCode::Unsupported,
		]);
		case.diagnostics()
			.assert_error_saying("a trait's `where` bounds `Self`");
		case.diagnostics()
			.assert_error_saying("an associated type or a package type");
	}

	/// Items whose `where` bounds a projection: what `Show` the first item
	/// of a `Container` has.
	const FIRST_ITEMS: &str = indoc! {r#"
		trait Show: StackValue { func show(self: Self); }
		trait Container: StackValue {
			type Item: StackValue;
			func first(self: Self) -> Self::Item;
		}
		struct Text();
		impl Text: Show { func show(self: Self) {} }
		struct Bytes();
		struct Page();
		impl Page: Container {
			type Item = Text;
			func first(self: Self) -> Text { Text() }
		}
		struct Blob();
		impl Blob: Container {
			type Item = Bytes;
			func first(self: Self) -> Bytes { Bytes() }
		}
	"#};

	#[test]
	fn a_where_bound_on_a_projection_is_assumed_and_proved_at_each_use() {
		// Of an enclosing impl's parameter, and of the item's own parameter
		// through a qualified path: assumed in the body, proved at a use.
		let source = format!(
			"{FIRST_ITEMS}{}",
			indoc! {r#"
				struct Shelf<C>(c: C);
				impl<C: Container> Shelf<C> {
					func show_first(self: Self) where (C::Item: Show) {
						local Shelf(c) = self;
						c.first().show()
					}
				}
				func show_first<C: Container>(
					c: C,
				) where (<C as Container>::Item: Show) {
					c.first().show()
				}
				func main() {
					Shelf { c = Page() }.show_first();
					show_first(Page());
					Shelf { c = Blob() }.show_first();
					show_first(Blob());
				}
			"#}
		);
		let case = TestCase::new(&source);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics()
			.assert_error_saying("`<Blob as Container>::Item: Show`");
	}

	#[test]
	fn a_trait_functions_where_bound_on_a_projection_of_self_is_a_requirement()
	{
		let case = TestCase::new(&format!(
			"{FIRST_ITEMS}{}",
			indoc! {r#"
				trait Shown: Container {
					func show_first(self: Self) where (Self::Item: Show);
				}
				impl Page: Shown {
					func show_first(self: Self) where (Self::Item: Show) {
						self.first().show()
					}
				}
				func shown<S: Shown::{ Item: Show }>(s: S) { s.show_first() }
				func unshown<S: Shown>(s: S) { s.show_first() }
			"#}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying("`S::Item: Show`");
	}

	#[test]
	fn a_shorthand_through_the_items_own_parameter_asks_for_the_trait() {
		// The item's own bounds are not published while its subjects are
		// resolved; the qualified path says the same.
		let case = TestCase::new(&format!(
			"{FIRST_ITEMS}{}",
			"func f<C: Container>(c: C) where (C::Item: Show) {}"
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMemberNeedsQualification]);
		case.diagnostics().assert_error_saying("<C as Trait>::Item");
	}

	#[test]
	fn a_where_bound_on_a_concrete_subject_is_required_not_assumed() {
		// One that holds says nothing; one on an inherent impl's `Self` is
		// proved for its type; a partly concrete one is proved through its
		// impl's requirement on `T`.
		let case = TestCase::new(indoc! {r#"
				struct S(a: u32);
				impl S: Eq {}
				impl S {
					func same(self: Self) -> Bool where (Self: Eq) { self == self }
				}
				struct Wrap<T>(inner: T);
				impl<T: StackValue> Wrap<T> {
					func get(self: Self) -> T where (Wrap<T>: StackValue) {
						local Wrap(inner) = self;
						inner
					}
				}
				func holds() -> u32 where (u32: Eq) { 1 }
				func main() -> u32 {
					local s = S { a = 1 };
					_ = s.same();
					holds() + Wrap { inner = 2 }.get()
				}
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_false_concrete_where_bound_is_reported_once_where_written() {
		// Not again for the supertrait it brings in (`Eq: PartialEq`), nor
		// at each use: a clause without a parameter is the same everywhere.
		let source = indoc! {r#"
			struct Opaque();
			func fails() -> u32 where (Opaque: Eq) { 1 }
			func main() -> u32 { fails() + fails() }
		"#};
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_with(
			DiagnosticCode::TraitBoundViolation,
			|diagnostic| {
				let at = source.find("Opaque: Eq").unwrap() + "Opaque: ".len();
				assert_eq!(diagnostic.labels[0].range, at..at + "Eq".len());
			},
		);
	}

	#[test]
	fn a_bound_on_self_about_a_concrete_item_is_proved_where_it_is_written() {
		let case = TestCase::new(&format!(
			"{SHOWN_ITEMS}{}",
			indoc! {r#"
					struct Bytes();
					struct Text();
					impl Text: Show { func show(self: Self) {} }
					struct Bag();
					impl Bag: Container {
						type Item = Bytes;
						func show_all(
							self: Self,
						) where (Self: Container::{ Item: Show }) {}
					}
					struct Page();
					impl Page: Container {
						type Item = Text;
						func show_all(
							self: Self,
						) where (Self: Container::{ Item: Show }) {}
					}
				"#}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `<Bag as Container>::Item: Show` is not satisfied",
		);
	}

	#[test]
	fn a_call_of_a_trait_impl_function_proves_its_bound_on_self() {
		let case = TestCase::new(&format!(
			"{SHOWN_ITEMS}{}",
			indoc! {r#"
					impl<T: StackValue> Wrap<T>: Container {
						type Item = T;
						func show_all(
							self: Self,
						) where (Self: Container::{ Item: Show }) {
							local Wrap(inner) = self;
							inner.show()
						}
					}
					struct No();
					struct Yes();
					impl Yes: Show { func show(self: Self) {} }
					func calls(no: Wrap<No>, yes: Wrap<Yes>) {
						no.show_all();
						yes.show_all()
					}
				"#}
		));
		// Reported at the method for now; at the receiver, which gives
		// `Self`, is 6d-3.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		case.diagnostics().assert_error_saying(
			"the trait bound `<Wrap<No> as Container>::Item: Show` is not \
			 satisfied",
		);
	}

	#[test]
	fn a_bound_on_self_assumes_only_about_an_abstract_type() {
		// `Wrap2<T>: Show` would hold only if `T: Show`, which nothing reads
		// from an assumption about `Wrap2<T>`; `Always<T>: Show` holds anyway.
		let case = TestCase::new(&format!(
			"{SHOWN_ITEMS}{}",
			indoc! {r#"
					struct Wrap2<T>(x: T);
					impl<T: StackValue + Show> Wrap2<T>: Show { func show(self: Self) {} }
					struct Always<T>(x: T);
					impl<T: StackValue> Always<T>: Show { func show(self: Self) {} }
					struct Nest<T>(inner: T);
					impl<T: StackValue> Nest<T>: Container {
						type Item = Wrap2<T>;
						func show_all(
							self: Self,
						) where (Self: Container::{ Item: Show }) {}
					}
					struct Keep<T>(inner: T);
					impl<T: StackValue> Keep<T>: Container {
						type Item = Always<T>;
						func show_all(
							self: Self,
						) where (Self: Container::{ Item: Show }) {}
					}
				"#}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::Unsupported]);
		case.diagnostics().assert_error_saying(
			"assuming `Wrap2<T>: Show` is not supported yet",
		);
	}

	#[test]
	fn a_bound_on_self_is_compared_with_its_declarations_meaning() {
		// The declaration's bound, read with `Self` as `Wrap<T>`, means
		// `T: Show`, which the impl's own bound asks no more than; asking
		// for `Item: Eq` beside it is more than the trait does.
		let case = TestCase::new(indoc! {r#"
				trait Show: StackValue { func show(self: Self); }
				trait Eq: StackValue { func eq(self: Self, other: Self); }
				trait Container: StackValue {
					type Item;
					func pair<U: StackValue>(
						self: Self,
						u: U,
					) where (Self: Container::{ Item: Show });
					func single(
						self: Self,
					) where (Self: Container::{ Item: Show });
				}
				struct Wrap<T>(inner: T);
				impl<T: StackValue> Wrap<T>: Container {
					type Item = T;
					func pair<U: StackValue>(
						self: Self,
						u: U,
					) where (Self: Container::{ Item: Show }) {
						local Wrap(inner) = self;
						inner.show()
					}
					func single(self: Self) where (Self: Container::{ Item: Show + Eq }) {}
				}
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ImplStricterThanTrait]);
	}

	#[test]
	fn a_bound_on_self_equality_is_assumed_or_proved() {
		let source = indoc! {r#"
				trait Container: StackValue {
					type Item;
					func of_bytes(
						self: Self,
					) where (Self: Container::{ Item == u8 });
				}
				struct Bytes();
				impl Bytes: Container {
					type Item = u8;
					func of_bytes(
						self: Self,
					) where (Self: Container::{ Item == u8 }) {}
				}
				struct Words();
				impl Words: Container {
					type Item = u16;
					func of_bytes(
						self: Self,
					) where (Self: Container::{ Item == u8 }) {}
				}
				struct Any<T>(x: T);
				impl<T: StackValue> Any<T>: Container {
					type Item = T;
					func of_bytes(
						self: Self,
					) where (Self: Container::{ Item == u8 }) {}
				}
			"#};
		let case = TestCase::new(source);
		// `u8 == u8` holds, `u16 == u8` never does, and `T == u8` would be
		// an assumption about a parameter's value. Each is reported at the
		// equality itself.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::AssocTypeEqualityMismatch,
			DiagnosticCode::UnassumableEquality,
		]);
		case.diagnostics().assert_error_saying(
			"`<Any<T> as Container>::Item` is `T`, which a bound cannot \
			 require to be `u8`",
		);
		let at: Vec<&str> = case
			.sema
			.diagnostics
			.iter()
			.map(|diagnostic| &source[diagnostic.labels[0].range.clone()])
			.collect();
		assert_eq!(at, ["Item == u8", "Item == u8"]);
	}

	#[test]
	fn an_empty_array_takes_its_element_type_from_where_it_is_placed() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func placed() { local &a: heap::*[u8; 0] = []; }
				func repeated() { local &b: heap::*[u8; 4] = [7; _]; }
				func unplaced() { local c = []; }
			"#});
		// Only the empty array with nothing to place it in is not known.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeAnnotationRequired]);
	}

	#[test]
	fn a_repeat_of_a_reported_element_reports_nothing_more() {
		let case = TestCase::new(indoc! {r#"
				func f() {
					local v: u8 = 1;
					local y = [v; _];
				}
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::LocalInStaticData]);
	}

	#[test]
	fn an_array_type_length_is_an_integer_literal_or_a_constant() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				memory wide: u64;
				const N: u32 = 2;
				func literal(a: heap::*[u8; 2]) {}
				func constant(a: heap::*[u8; N]) {}
				func not_integer(a: heap::*[u8; True]) {}
				func too_long(a: heap::*[u8; 5000000000]) {}
				func long(a: wide::*[u8; 5000000000]) {}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ConstantOutOfRange,
		]);
	}

	#[test]
	fn a_constant_length_means_its_value() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				struct Buffer(data: heap::*[u8; TWO]);
				const TWO: u32 = 1 + 1;
				func same(a: heap::*[u8; TWO]) -> heap::*[u8; 2] { a }
				func text() { local &s: heap::*[u8; TWO] = "ab"; }
				func repeat() { local &z: heap::*[u8; TWO] = [0; _]; }
				func long() { local &s: heap::*[u8; TWO] = "abc"; }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ArraySizeMismatch]);
	}

	#[test]
	fn a_typed_constant_length_is_checked_through_its_type() {
		// Its type is its contract: every value of it must fit, so changing the
		// value within its type never breaks a use. `SMALL` holds 2 and is
		// still too wide for a `u32` memory.
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				memory wide: u64;
				const SHORT: u16 = 2;
				const N: u32 = 2;
				const SMALL: u64 = 2;
				const FLAG: Bool = True;
				const SIGNED: i32 = 4;
				func narrow(a: heap::*[u8; SHORT]) {}
				func widened(a: wide::*[u8; N]) {}
				func abstract<M: Memory>(a: M::*[u8; N]) {}
				func too_wide(a: heap::*[u8; SMALL]) {}
				func fits_wide(a: wide::*[u8; SMALL]) {}
				func flag(a: heap::*[u8; FLAG]) {}
				func signed(a: wide::*[u8; SIGNED]) {}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics()
			.assert_error_labeled("expected `u32`, found `u64`");
		case.diagnostics()
			.assert_error_labeled("expected `u32`, found `Bool`");
		case.diagnostics()
			.assert_error_labeled("expected `u64`, found `i32`");
	}

	/// A value a type cannot represent is reported the same wherever it meets
	/// the type: in a body, as an array's length, as a constant argument, as a
	/// pattern; a negated literal as its negative value.
	#[test]
	fn representability_reads_the_same_everywhere() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const BIG: int = 300;
				const HUGE: int = 5000000000;
				func value() { local x: u8 = 300; }
				func negated() { local x: u8 = -1; }
				func constant() { local x: u8 = BIG; }
				func length(p: heap::*[u8; 5000000000]) {}
				func named_length(p: heap::*[u8; HUGE]) {}
				func param<const N: u8>() {}
				func argument() { param::<N = 300>(); }
				func named_argument() { param::<N = BIG>(); }
				func pattern(x: u8) { match (x) { 300 => {}, _ => {} } }
				func flag<const F: Bool>() {}
				func no_literal() { flag::<F = 1>(); }
			"#});
		let codes = case.diagnostics().codes();
		let out_of_range = DiagnosticCode::ConstantOutOfRange.code();
		assert_eq!(
			codes.iter().filter(|&&code| code == out_of_range).count(),
			8
		);
		for expected in [
			"constant `300` cannot be represented as `u8`",
			"constant `-1` cannot be represented as `u8`",
			"constant `BIG = 300` cannot be represented as `u8`",
			"constant `5000000000` cannot be represented as `u32`",
			"constant `HUGE = 5000000000` cannot be represented as `u32`",
			"type mismatch",
		] {
			case.diagnostics().assert_error_saying(expected);
		}
		// Each value in a body, an argument and a pattern names it alike.
		let named_300 = case
			.diagnostics()
			.all()
			.iter()
			.filter(|diagnostic| {
				diagnostic.message
					== "constant `300` cannot be represented as `u8`"
			})
			.count();
		assert_eq!(named_300, 3);
	}

	/// A constant of another type is a type mismatch wherever it is given,
	/// naming its type: an untyped constant's kind, a literal's array, a
	/// typed constant's type.
	#[test]
	fn a_constant_of_another_type_is_a_type_mismatch() {
		let case = TestCase::new(indoc! {r#"
				const W: u32 = 1;
				const F: float = 1.5;
				func values() {
					local a: Bool = 1;
					local b: u8 = 1.5;
					local c: u8 = F;
					local d: u8 = W;
					local e: u32 = [1];
					local f: u32 = "hi";
				}
				func flag<const B: Bool>() {}
				func byte<const N: u8>() {}
				func arguments() {
					flag::<B = 1>();
					flag::<B = 'a'>();
					byte::<N = 1.5>();
					byte::<N = W>();
					byte::<N = "hi">();
				}
			"#});
		let labels: Vec<_> = case
			.diagnostics()
			.all()
			.iter()
			.inspect(|diagnostic| {
				assert_eq!(diagnostic.message, "type mismatch")
			})
			.map(|diagnostic| diagnostic.labels[0].message.as_str())
			.collect();
		let mut labels = labels;
		labels.sort_unstable();
		let mut expected = vec![
			"expected `Bool`, found `int`",
			"expected `u8`, found `float`",
			"expected `u8`, found `float`",
			"expected `u8`, found `u32`",
			"expected `u32`, found `[int; 1]`",
			"expected `u32`, found `[u8; 2]`",
			"expected `Bool`, found `int`",
			"expected `Bool`, found `char`",
			"expected `u8`, found `float`",
			"expected `u8`, found `u32`",
			"expected `u8`, found `[u8; 2]`",
		];
		expected.sort_unstable();
		assert_eq!(labels, expected);
	}

	/// A type alias's bounds are a claim about the type it gives, proven
	/// where it is declared; the alias stays that type.
	#[test]
	fn a_type_alias_claims_its_bounds() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				struct S();
				type Number: Ord = u32;
				type Small: Integer = u8;
				type Heap: Memory::{ Size == u32 } = heap;
				type Same<T: Ord>: Ord = T;
				func transparent(x: Number) -> u32 { x + 1 }
				func generic(x: Same<u8>) -> u8 { x }
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_type_alias_claim_that_does_not_hold_is_reported() {
		for (source, code) in [
			(
				"struct S(); type X: Ord = S;",
				DiagnosticCode::TraitBoundViolation,
			),
			(
				"type X: Integer = f32;",
				DiagnosticCode::TraitBoundViolation,
			),
			(
				"memory heap: u32; type X: Memory::{ Size == u64 } = heap;",
				DiagnosticCode::AssocTypeEqualityMismatch,
			),
			// Its parameters' bounds are what it may assume.
			("type X<T>: Ord = T;", DiagnosticCode::TraitBoundViolation),
		] {
			let case = TestCase::new(source);
			assert!(
				case.diagnostics().codes().contains(&code.code()),
				"{source}: {:?}",
				case.diagnostics().codes()
			);
		}
	}

	#[test]
	fn an_impls_associated_type_declares_no_bounds() {
		let case = TestCase::new(indoc! {r#"
				struct S();
				trait Tr { type Item: Ord; }
				impl S: Tr { type Item: Ord = u32; }
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ImplAssocTypeBounds]);
	}

	#[test]
	fn items_are_checked_against_what_holds_them() {
		// Read as any item, and reported once where checking reads the body
		// that is missing or the item that does not belong, with nothing
		// after it.
		for (source, code, saying) in [
			(
				"struct P(); impl P { func f(); }",
				DiagnosticCode::MissingItemBody,
				"missing body for `func` item",
			),
			(
				"struct P(); trait T { func f(); }\nimpl P: T { func f(); }",
				DiagnosticCode::MissingItemBody,
				"missing body for `func` item",
			),
			(
				"struct P(); impl P { const N: u32; }",
				DiagnosticCode::MissingItemBody,
				"missing body for `const` item",
			),
			(
				"const X: u32;",
				DiagnosticCode::MissingItemBody,
				"missing body for `const` item",
			),
			(
				"global G: u32;",
				DiagnosticCode::MissingItemBody,
				"missing body for `global` item",
			),
			(
				"struct P(); impl P { type A; }",
				DiagnosticCode::MissingItemBody,
				"missing body for `type` item",
			),
			(
				"struct P(); trait T { type A; } impl P: T { type A; }",
				DiagnosticCode::MissingItemBody,
				"missing body for `type` item",
			),
			(
				"trait T { const N = 1; }",
				DiagnosticCode::MissingConstantType,
				"missing type for `const` item",
			),
			(
				"struct P(); impl P { struct S(x: i32); }",
				DiagnosticCode::InvalidItem,
				"this item cannot be declared in an impl",
			),
			(
				"trait T { global G: u32 = 0; }",
				DiagnosticCode::InvalidItem,
				"this item cannot be declared in a trait",
			),
		] {
			let case = TestCase::new(source);
			case.diagnostics().assert_codes(&[code]);
			assert_eq!(case.diagnostics().all()[0].message, saying, "{source}");
		}
	}

	#[test]
	fn borrow_types_are_supported_only_as_results_yet() {
		// A borrow type is checked as a function's result (5.1); anywhere
		// else, and in the forms 5.1 leaves out, it is reported once.
		for (source, message) in [
			(
				"struct S(f: &{x} u32);",
				"borrow types are not supported yet",
			),
			("type T = &mut{p};", "borrow types are not supported yet"),
			(
				"struct Pair(a: u32); func f(&p: &{q} Pair) {}",
				"borrow types are not supported yet",
			),
			(
				"struct Pair(a: u32); func f(&p: Pair, &q: Pair) -> &{p} &{q} u32 { loop {} }",
				"borrow types are not supported yet",
			),
			(
				"struct Pair(a: u32); func f(&p: Pair) -> &{p.a} u32 { loop {} }",
				"a field in a result's origin is not supported yet",
			),
			(
				"func f(&mut x: u32) -> &mut{x} u32 { loop {} }",
				"a `&mut` result must be an address for now",
			),
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::Unsupported]);
			case.diagnostics().assert_error_saying(message);
		}
	}

	/// A `&mut` result writes through: every part of its type's
	/// `StackValue::Flat` has `CopyOut == ()`, so the solver decides, with
	/// the bounds in scope, and a tuple's parts are asked one by one.
	#[test]
	fn exclusive_results_hold_only_parts_that_write_through() {
		let prelude = "memory heap: u32;";
		for source in [
			"func f(&mut s: heap::*[u8]) -> &mut{s} heap::*u8 { loop {} }",
			"func f(&mut s: heap::*[u8]) -> &mut{s} (heap::*[u8], heap::*[u8]) { loop {} }",
			"func f(&mut s: heap::*[u8]) -> &mut{s} (heap::*u8, (), (heap::*u8,)) { loop {} }",
			"type Bytes = heap::*[u8]; func f(&mut s: Bytes) -> &mut{s} Bytes { loop {} }",
			"func f<P: StackValue::{ CopyOut == () }>(&mut p: P) -> &mut{p} P { loop {} }",
		] {
			let case = TestCase::new(&format!("{prelude} {source}"));
			case.diagnostics().assert_no_errors();
		}
		for (source, label) in [
			(
				"func f(&mut s: heap::*[u8]) -> &mut{s} (heap::*u8, u32) { loop {} }",
				"`(heap::*u8, u32)` holds `u32` by value",
			),
			(
				"func f<T: StackValue>(&mut s: heap::*[u8]) -> &mut{s} T { loop {} }",
				"`T` is a value borrowed exclusively",
			),
		] {
			let case = TestCase::new(&format!("{prelude} {source}"));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::Unsupported]);
			case.diagnostics().assert_error_saying(
				"a `&mut` result must be an address for now",
			);
			let labels: Vec<_> = case.diagnostics().all()[0]
				.labels
				.iter()
				.map(|label| label.message.clone())
				.collect();
			assert!(labels.iter().any(|m| m == label), "{source}: {labels:?}");
		}
	}

	/// An impl's result borrows what the trait's does: the same mode of the
	/// same parameter, or owned in both.
	#[test]
	fn an_impl_result_borrows_what_the_trait_result_borrows() {
		let header = "memory heap: u32; struct S(x: u32);";
		let ok = TestCase::new(&format!(
			"{header} trait Tr {{ func get(&self: heap::*Self) -> &{{self}} heap::*u32; }} \
			 impl S: Tr {{ func get(&self: heap::*Self) -> &{{self}} heap::*u32 {{ loop {{}} }} }}"
		));
		ok.diagnostics().assert_none();
		for (declared, implemented, label) in [
			(
				"-> &{self} heap::*u32",
				"-> heap::*u32",
				"expected a result borrowing `self` (&), found an owned result",
			),
			(
				"-> heap::*u32",
				"-> &{self} heap::*u32",
				"expected an owned result, found a result borrowing `self` (&)",
			),
			(
				"-> &{self} heap::*u32",
				"-> &mut{self} heap::*u32",
				"expected a result borrowing `self` (&), found a result borrowing `self` (&mut)",
			),
		] {
			let case = TestCase::new(&format!(
				"{header} trait Tr {{ func get(&mut self: heap::*Self) {declared}; }} \
				 impl S: Tr {{ func get(&mut self: heap::*Self) {implemented} {{ loop {{}} }} }}"
			));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::TraitImplSignatureMismatch]);
			case.diagnostics().assert_error_with(
				DiagnosticCode::TraitImplSignatureMismatch,
				|diagnostic| {
					assert!(
						diagnostic.labels.iter().any(|l| l.message == label),
						"{:?}",
						diagnostic.labels
					);
				},
			);
		}
	}

	#[test]
	fn generic_associated_types_are_not_supported_yet() {
		// Parsed as any generic alias, and reported once where checking
		// would need them: in a trait, a trait impl and an inherent impl.
		for (source, params) in [
			("trait Tr { type Item<T>; }", "<T>"),
			(
				"struct S(); trait Tr { type Item; } impl S: Tr { type Item<T> = u32; }",
				"<T>",
			),
			("struct S(); impl S { type Item<T, U> = u32; }", "<T, U>"),
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::Unsupported]);
			case.diagnostics().assert_error_with(
				DiagnosticCode::Unsupported,
				|diagnostic| {
					assert_eq!(
						diagnostic.message,
						"generic associated types are not supported yet"
					);
					let at = source.find(params).unwrap();
					assert_eq!(
						diagnostic.labels[0].range,
						at..at + params.len(),
						"{source}"
					);
				},
			);
		}
	}

	#[test]
	fn a_repeat_count_is_a_length() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				memory wide: u64;
				const BIG: u64 = 5000000000;
				const TYPED: u32 = 2;
				const FLAG: Bool = True;
				func fits() { local &a: wide::*[u8; TYPED] = [0; TYPED]; }
				func too_big() { local &a: heap::*[u8; _] = [0; BIG]; }
				func flag() { local &a: heap::*[u8; _] = [0; FLAG]; }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics()
			.assert_error_labeled("expected `u32`, found `u64`");
	}

	#[test]
	fn every_array_length_is_checked() {
		// Not only the length written right under a pointer: one in no memory,
		// through an alias, and nested.
		let case = TestCase::new(indoc! {r#"
				memory wide: u64;
				const FLAG: Bool = True;
				const NEG: i32 = -1;
				const X: int = -2;
				const TYPED: u32 = 4;
				const UNPLACED: [u8; FLAG] = [1];
				const NEGATIVE: [u8; NEG] = [1];
				const UNTYPED: [u8; X] = [];
				type Words = [u8; TYPED];
				func via_alias(p: wide::*Words) {}
				func nested(p: wide::*[[u8; FLAG]; 2]) {}
				func literal(p: wide::*[u8; -2]) {}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ConstantOutOfRange,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ConstantOutOfRange,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics()
			.assert_error_labeled("expected `u64`, found `i32`");
		case.diagnostics().assert_error_saying(
			"constant `X = -2` cannot be represented as `u64`",
		);
		case.diagnostics()
			.assert_error_saying("an array's length is never negative");
	}

	#[test]
	fn a_length_path_names_a_free_constant() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				trait Sized { const SIZE: u32; }
				func f() {}
				func function(a: heap::*[u8; f]) {}
				func missing(a: heap::*[u8; NOPE]) {}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArrayRepeatCountNotConst,
			DiagnosticCode::UndeclaredIdentifier,
		]);
	}

	#[test]
	fn a_length_names_a_constant_of_a_type() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				trait Sized { const SIZE: u32; }
				struct P();
				impl P: Sized { const SIZE: u32 = 3; }
				impl P { const OWN: u32 = 2; }
				type A = [u8; 4];
				func of_param<T: Sized>(a: heap::*[u8; T::SIZE]) {
					local b: heap::*[u8; T::SIZE] = a;
				}
				func of_impl(a: heap::*[u8; P::SIZE]) { local b: heap::*[u8; 3] = a; }
				func inherent(a: heap::*[u8; P::OWN]) { local b: heap::*[u8; 2] = a; }
				func of_array(a: heap::*[u8; A::LEN]) { local b: heap::*[u8; 4] = a; }
				func caller(a: heap::*[u8; 3]) { of_param::<T = P>(a); }
				func of_array_len<T: Array::{ const LEN: u32 }>(a: heap::*[u8; T::LEN]) {}
				func call(x: heap::*[u8; 3]) { of_array_len::<T = [u16; 3]>(x); }
				func abstract<M: Memory, T: Array::{ const LEN: u32 }>(a: M::*[u8; T::LEN]) {}
				trait Takes: StackValue { const K: u32; func f(self: Self, a: heap::*[u8; Self::K]); }
				impl P: Takes { const K: u32 = 1; func f(self: Self, a: heap::*[u8; 1]) {} }
				func qualified<T: Sized>(a: heap::*[u8; <T as Sized>::SIZE]) {}
				func of_written(a: heap::*[u8; <[u8; 4]>::LEN]) {
					local b: heap::*[u8; 4] = a;
				}
				func counted() {
					local &a: heap::*[u8; 3] = [0; <P as Sized>::SIZE];
				}
				const C: heap::*[u8; <P as Sized>::SIZE] = [7; _];
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_length_through_a_type_is_checked_as_any_constant() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				trait Sized { const SIZE: u32; }
				trait Wide { const N: u64; }
				struct P();
				impl P: Sized { const SIZE: u32 = 3; }
				func of_param<T: Sized>(a: heap::*[u8; T::SIZE]) {}
				func unbound<T>(a: heap::*[u8; T::SIZE]) {}
				func no_such(a: heap::*[u8; P::NOPE]) {}
				func wide<T: Wide>(a: heap::*[u8; T::N]) {}
				func wrong(a: heap::*[u8; 2]) { of_param::<T = P>(a); }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NotATraitMember,
			DiagnosticCode::NotATraitMember,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics().assert_error_saying(
			"no associated constant named `SIZE` found for this type",
		);
		case.diagnostics()
			.assert_error_labeled("expected `u32`, found `u64`");
	}

	#[test]
	fn a_constant_named_in_a_type_inside_its_own_value_is_a_cycle() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const C: u32 = block {
					local a: heap::*[u8; C] = [0; _];
					1
				};
			"#});
		// The local's type is compared once `C` has a value, and `C` has none
		// until its body is checked: rustc's `typeck(C)` to `eval(C)` and back.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicConstant]);
	}

	#[test]
	fn a_constant_whose_value_needs_its_own_type_is_a_cycle() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const A: heap::*[u8; A] = [0; _];
			"#});
		// `[0; _]` is as long as `A`'s type says, which is `A`'s value. The
		// constant owns the loop; the checks that met it are silent.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicConstant]);
	}

	#[test]
	fn a_constant_body_may_name_a_later_constant_in_a_type() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				struct Buf(data: heap::*[u8; N]);
				const N: u32 = M * 2;
				const TEXT: heap::*[u8; N] = "abcdefgh";
				const COPY: heap::*[u8; 8] = TEXT;
				const ZEROS: heap::*[u8; 8] = [0; N];
				const M: u32 = 4;
			"#});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_length_named_by_a_later_constant_is_checked_once_it_is_known() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const TEXT: heap::*[u8; N] = "abc";
				const COPY: heap::*[u8; 2] = TEXT;
				const ZEROS: heap::*[u8; 2] = [0; N];
				const N: u32 = 4;
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArraySizeMismatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArraySizeMismatch,
		]);
	}

	#[test]
	fn a_length_check_is_decided_after_the_body_is_built() {
		// Building a body never reads a value, so the length of `"ab"` is
		// compared with `N` after what the body could decide itself, in a
		// constant's and in a function's alike; the constant waits for the
		// other constants, the function does not.
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const N: u32 = 4;
				const IN_CONSTANT: (heap::*[u8; N], u8) = ("ab", True);
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArraySizeMismatch,
		]);
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const N: u32 = 4;
				func in_function() {
					local t: (heap::*[u8; N], u8) = ("ab", True);
				}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::ArraySizeMismatch,
		]);
	}

	/// The scope and type of the first parameter of the function `name`.
	fn first_param(
		case: &TestCase,
		name: &str,
	) -> (GenericFrameIdx, TypeIndex) {
		let DeclKind::Function(index) = case.resolve(name) else {
			panic!("expected `{name}` to be a function");
		};
		let signature = &case.sema.functions[usize::from(index)];
		(
			signature.generic_params,
			case.sema.types.list(signature.param_types().in_own_frame())[0],
		)
	}

	#[test]
	fn a_named_length_is_kept_unless_values_are_read() {
		let mut case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const N: u32 = 4;
				func named(a: heap::*[u8; N]) {}
				func written(a: heap::*[u8; 4]) {}
			"#});
		case.diagnostics().assert_none();
		let (scope, named) = first_param(&case, "named");
		let (_, written) = first_param(&case, "written");
		let without_values = RewriteMode::Types;
		let mut normalize = |ty, facts| {
			case.sema
				.normalize(
					&case.strings,
					case.sema.assumption_envs.normalized(scope),
					ty,
					NormalizationDepth::Deep,
					facts,
				)
				.unwrap()
		};
		// The two requests differ only in the facts, and neither is answered
		// from the other's cache entry, whichever is asked first.
		for _ in 0..2 {
			assert_eq!(normalize(named, without_values), named);
			assert_eq!(normalize(named, RewriteMode::TypesAndValues), written);
		}
		// A type that cannot reach a constant means the same either way.
		assert_eq!(normalize(written, without_values), written);
		assert_eq!(normalize(written, RewriteMode::TypesAndValues), written);
		assert!(case.sema.types.has_const_ref(named));
		assert!(!case.sema.types.has_const_ref(written));
	}

	#[test]
	fn a_match_in_a_constant_reads_later_constants() {
		let case = TestCase::new(indoc! {r#"
				const PICK: u8 = match (ON) {
					const YES => { 1 },
					const NO => { 0 },
				};
				const ON: Bool = True;
				const YES: Bool = True;
				const NO: Bool = False;
				const SIDE: u8 = match (Side::Left) {
					Side::Left => { 1 },
					Side::Right => { 2 },
				};
				enum Side(value: u8) { Left = 0, Right = 1 }
			"#});
		// Both matches are exhaustive once the constants they read are known;
		// a match is not evaluated (yet), which is all that is reported.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NotConstEvaluatable,
			DiagnosticCode::NotConstEvaluatable,
		]);
	}

	#[test]
	fn an_array_length_in_an_abstract_memory_is_representable_as_every_size() {
		let case = TestCase::new(indoc! {r#"
				func short<M: Memory>(a: M::*[u8; 5]) {}
				func long<M: Memory>(a: M::*[u8; 5000000000]) {}
				func annotated_local<M: Memory>() {
					local a: M::*[u8; 5000000000] = [0; _];
				}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypesetBoundViolation,
			DiagnosticCode::TypesetBoundViolation,
		]);
	}

	#[test]
	fn an_inferred_length_is_the_literals() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func f() {
					local &s: heap::*[u8; _] = "abc";
					local &t: heap::*[u8; 3] = s;
					local &a: heap::*[u16; _] = [1, 2];
					local &b: heap::*[u16; 2] = a;
					local &z: heap::*[u8; 4] = [0; _];
				}
				func mismatch() {
					local &s: heap::*[u8; _] = "abc";
					local t: heap::*[u8; 4] = s;
				}
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	#[test]
	fn an_inferred_length_needs_an_array_to_learn_from() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				func signature(a: heap::*[u8; _]) {}
				func slice() { local z: heap::*[u8] = [0; _]; }
				func neither() { local z: heap::*[u8; _] = [0; _]; }
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::InferOutsideBody,
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeAnnotationRequired,
		]);
	}

	#[test]
	fn enums_compare_natively() {
		let case = TestCase::new(
			"func less(o: Ordering) -> Bool { o == Ordering::Less }",
		);
		case.diagnostics().assert_none();
		assert_eq!(case.shape("less"), "(block => (== o#0 Less))");
	}

	/// A pointer has no `==`: identity is `ptr::address(..)`, contents `.*`.
	#[test]
	fn a_pointer_has_no_equality() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func same(a: heap::*u8, b: heap::*u8) -> Bool { a != b }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		assert_eq!(
			case.sema.diagnostics[0].notes,
			[
				"compare `ptr::address(a) == ptr::address(b)` for the same place, \
			  or `a.* == b.*` for equal contents"
			]
		);
	}

	#[test]
	fn a_constant_comparing_variants_is_evaluated() {
		let case = TestCase::new(
			"const SAME: Bool = Ordering::Less == Ordering::Greater;",
		);
		case.diagnostics().assert_none();
		let DeclKind::Const(index) = case.resolve("SAME") else {
			panic!("expected a constant");
		};
		assert_eq!(
			case.sema.solver.const_values[usize::from(index)],
			ConstValueState::Evaluated(EvaluatedConst::Scalars(Box::new([
				ConstScalar::bool(false)
			])))
		);
	}

	/// `==` of an `Eq` struct and of a tuple is evaluated as at run time:
	/// equal exactly when every field is.
	#[test]
	fn a_constant_comparing_structures_is_evaluated() {
		let case = TestCase::new(indoc! {"
				struct P(x: i32, y: u8);
				impl P: Eq {}
				const T: (u32, u64) = (1, 2);
				const SAME: Bool = P(1, 2) == P(1, 2) && T == T;
				const DIFFERENT: Bool = P(1, 2) != P(1, 3);
				const EQUAL: Bool = P(1, 2) == P(2, 2);
			"});
		case.diagnostics().assert_none();
		for (name, expected) in
			[("SAME", true), ("DIFFERENT", true), ("EQUAL", false)]
		{
			let DeclKind::Const(index) = case.resolve(name) else {
				panic!("expected a constant");
			};
			assert_eq!(
				case.sema.solver.const_values[usize::from(index)],
				ConstValueState::Evaluated(EvaluatedConst::Scalars(Box::new(
					[ConstScalar::bool(expected)]
				))),
				"{name}"
			);
		}
	}

	#[test]
	fn a_constant_whose_body_failed_its_checks_is_not_evaluated() {
		// `BAD` evaluates to a value of the wrong length; its check is what
		// says so, and that has not happened by the time anything could read
		// the value, so nothing does: `BAD` is poisoned, and `READ`, which
		// names it, is silent.
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const N: u32 = 4;
				const BAD: heap::*[u8; N] = "ab";
				const READ: heap::*[u8; N] = BAD;
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ArraySizeMismatch]);
		for name in ["BAD", "READ"] {
			let DeclKind::Const(index) = case.resolve(name) else {
				panic!("expected a constant");
			};
			assert_eq!(
				case.sema.solver.const_values[usize::from(index)],
				ConstValueState::Poisoned,
				"{name}"
			);
		}
	}

	#[test]
	fn a_constant_is_checked_before_a_later_constant_reads_it() {
		// `B` reads `A`'s value in its own check, before `A`'s turn: `A` is
		// checked on demand, and a mismatch in it is reported once.
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const B: heap::*[u8; A] = [0; _];
				const A: u32 = True;
			"#});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	#[test]
	fn a_function_item_is_a_zero_sized_constant() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(x: T) -> T { x }
				const ID: id<u8> = id;
				const AGAIN: id<u8> = ID;
				func f() -> u8 { ID(1) }
			"});
		case.diagnostics().assert_none();
		for name in ["ID", "AGAIN"] {
			let DeclKind::Const(index) = case.resolve(name) else {
				panic!("expected a constant");
			};
			assert_eq!(
				case.sema.solver.const_values[usize::from(index)],
				ConstValueState::Evaluated(EvaluatedConst::Scalars(Box::new(
					[]
				)))
			);
		}
		assert_eq!(case.shape("f"), "(block => (abstract call<id<u8>> ID 1))");
	}

	/// `Value` is `Global`'s, bound through its subtrait `GlobalMut`.
	#[test]
	fn a_bound_on_a_supertraits_value_holds_for_each_global() {
		let case = TestCase::new(indoc! {"
				global mut hits: u32 = 0;
				global mut flag: Bool = False;
				func bump<G: GlobalMut::{ Value == u32 }>(g: G) {
					g.set(g.get() + 1);
				}
				func f() { bump(hits); bump(flag); }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
		case.diagnostics().assert_error_saying(
			"type mismatch resolving `<flag as Global>::Value == u32`",
		);
	}

	#[test]
	fn a_global_handle_is_a_zero_sized_constant() {
		let case = TestCase::new(indoc! {"
				global mut counter: u32 = 0;
				const COUNTER: counter = counter;
				func read() -> u32 { COUNTER.get() }
			"});
		case.diagnostics().assert_none();
		let DeclKind::Const(index) = case.resolve("COUNTER") else {
			panic!("expected a constant");
		};
		assert_eq!(
			case.sema.solver.const_values[usize::from(index)],
			ConstValueState::Evaluated(EvaluatedConst::Scalars(Box::new([])))
		);
		assert_eq!(
			case.shape("read"),
			"(block => (abstract get<counter> COUNTER))"
		);
	}

	#[test]
	fn a_global_initializer_is_checked_against_its_type() {
		let case = TestCase::new("global small: u8 = 300;");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstantOutOfRange]);
	}

	#[test]
	fn a_path_through_a_type_calls_its_member_directly() {
		let case = TestCase::new(indoc! {"
				enum E(value: u8) { A = 0 }
				impl E { pub func pick<T: StackValue>(t: T) -> E { E::A } }
				struct W<T>(x: T);
				impl<T: StackValue> W<T> {
					pub func new(x: T) -> W<T> { W(x) }
					pub func get(self: Self) -> T { loop {} }
					func again(x: T) -> W<T> { Self::new(x) }
				}
				trait Make: StackValue { func make() -> Self; }
				struct P();
				impl P: Make { func make() -> Self { P() } }
				func inherent() -> E { E::pick(True) }
				func generic_impl(w: W<u8>) -> u8 { W::<T = u8>::get(w) }
				func constructed() -> W<u16> { W::<T = u16>::new(1) }
				func trait_impl() -> P { P::make() }
				func value() { local f = W::<T = u8>::new; }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("inherent"), "(block => (call pick<Bool> True))");
		assert_eq!(case.shape("generic_impl"), "(block => (call get<u8> w#0))");
		assert_eq!(case.shape("constructed"), "(block => (call new<u16> 1))");
		assert_eq!(case.member_shape("again"), "(block => (call new<T> x#0))");
		assert_eq!(case.shape("trait_impl"), "(block => (call make))");
		assert_eq!(case.locals("value"), [("f".into(), "new<u8>".into())]);
	}

	#[test]
	fn a_trait_declaration_is_called_with_its_receiver_as_self() {
		let case = TestCase::new(indoc! {"
				trait Make: StackValue {
					func make() -> Self;
					func zero() -> u32 { 0 }
				}
				struct P();
				impl P: Make { func make() -> Self { P() } }
				func abstract_receiver<T: StackValue + Make>() -> T { T::make() }
				func inherited_default() -> u32 { P::zero() }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("abstract_receiver"),
			"(block => (abstract make<T>))"
		);
		assert_eq!(
			case.shape("inherited_default"),
			"(block => (abstract zero<P>))"
		);
	}

	#[test]
	fn a_bracketed_root_names_the_receiver_and_maybe_its_trait() {
		let case = TestCase::new(indoc! {"
				trait Make: StackValue { func make() -> Self; }
				trait Other: StackValue { func make() -> Self; }
				struct P();
				impl P: Make { func make() -> Self { P() } }
				impl P: Other { func make() -> Self { P() } }
				struct W<T>(x: T);
				impl<T: StackValue> W<T> { pub func new(x: T) -> W<T> { W(x) } }
				func qualified() -> P { <P as Make>::make() }
				func abstract_qualified<T: StackValue + Make>() -> T { <T as Make>::make() }
				func grouped() -> W<u8> { <W<u8>>::new(1) }
				func ambiguous() -> P { P::make() }
				func not_implemented() -> Bool { <Bool as Make>::make() }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::AmbiguousTraitMember,
			DiagnosticCode::TraitBoundViolation,
		]);
		assert_eq!(case.shape("qualified"), "(block => (call make))");
		assert_eq!(
			case.shape("abstract_qualified"),
			"(block => (abstract make<T>))"
		);
		assert_eq!(case.shape("grouped"), "(block => (call new<u8> 1))");
	}

	#[test]
	fn trait_scope_requires_imports_for_implicit_concrete_members() {
		const ITEMS: &str = "
			mod extensions {
				pub struct S();
				pub trait Extension: StackValue {
					type Out;
					const CODE: u32;
					func extension(self: Self) -> u32 { 7 }
				}
				impl S: Extension {
					type Out = u32;
					const CODE: u32 = 7;
				}
			}
			use extensions::S;
		";
		for (usage, code) in [
			(
				"func f(x: S) -> u32 { x.extension() }",
				DiagnosticCode::MethodNotFound,
			),
			(
				"func f(x: S) -> u32 { S::extension(x) }",
				DiagnosticCode::MethodNotFound,
			),
			(
				"func f() -> u32 { S::CODE }",
				DiagnosticCode::MethodNotFound,
			),
			("func f(x: S::Out) {}", DiagnosticCode::NotATraitMember),
			("const C: u32 = S::CODE;", DiagnosticCode::MethodNotFound),
			(
				"memory heap: u32; func f(x: heap::*[u8; S::CODE]) {}",
				DiagnosticCode::NotATraitMember,
			),
		] {
			let case = TestCase::new(&format!("{ITEMS} {usage}"));
			case.diagnostics().assert_codes(&[code]);
			assert!(
				case.sema.diagnostics[0].notes.iter().any(|note| {
					note.contains("trait `Extension` is not in scope")
				}),
				"{usage}: {:?}",
				case.sema.diagnostics
			);
			for import in [
				"use extensions::Extension;",
				"use extensions::Extension as Renamed;",
				"use extensions::*;",
				"use extensions::{Extension as A, Extension as B};",
				"mod bridge { pub use super::extensions::*; } use bridge::*;",
			] {
				let case = TestCase::new(&format!("{ITEMS} {import} {usage}"));
				case.diagnostics().assert_none();
			}
		}
	}

	#[test]
	fn trait_scope_keeps_qualification_bounds_and_inherent_members_available() {
		let case = TestCase::new(indoc! {"
			mod extensions {
				pub struct S();
				pub trait Base: StackValue {
					type Out;
					const CODE: u32;
					func extension(self: Self) -> u32 { 7 }
				}
				pub trait Derived: Base {}
				impl S: Base { type Out = u32; const CODE: u32 = 7; }
				impl S: Derived {}
				impl S { pub func inherent(self: Self) -> u32 { 9 } }
			}
			use extensions::S;
			func qualified(x: S) -> u32 {
				<S as extensions::Base>::extension(x)
			}
			func associated(x: <S as extensions::Base>::Out) {}
			func bounded<T: extensions::Base>(x: T) -> u32 { x.extension() }
			func inherited<T: extensions::Derived>(x: T) -> u32 { x.extension() }
			func inherent(x: S) -> u32 { x.inherent() }
			func prove<T: extensions::Base>(x: T) {}
			func caller(x: S) { prove(x); }
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn trait_scope_filters_before_ambiguity_and_preserves_inherent_precedence()
	{
		const ITEMS: &str = "
			struct S();
			mod a {
				pub trait A: StackValue { func extension(self: Self) -> u32 { 1 } }
				impl super::S: A {}
			}
			mod b {
				pub trait B: StackValue { func extension(self: Self) -> u32 { 2 } }
				impl super::S: B {}
			}
			func f(x: S) -> u32 { x.extension() }
		";
		for import in ["use a::A;", "use b::B;"] {
			let case = TestCase::new(&format!("{ITEMS} {import}"));
			case.diagnostics().assert_none();
		}
		let case = TestCase::new(&format!("{ITEMS} use a::A; use b::B;"));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AmbiguousTraitMember]);
		let case = TestCase::new(&format!(
			"{ITEMS} use a::A; use b::B;
			 impl S {{ func extension(self: Self) -> u32 {{ 3 }} }}"
		));
		case.diagnostics().assert_none();
	}

	#[test]
	fn trait_scope_obeys_module_boundaries_and_shadowing() {
		const ITEMS: &str = "
			mod extensions {
				pub struct S();
				pub trait Extension: StackValue {
					func extension(self: Self) -> u32 { 7 }
				}
				impl S: Extension {}
			}
			use extensions::Extension;
		";
		for declarations in [
			"mod nested {
				func f(x: super::extensions::S) -> u32 { x.extension() }
			}",
			"mod nested {
				use super::extensions::*;
				struct Extension();
				func f(x: S) -> u32 { x.extension() }
			}",
		] {
			let case = TestCase::new(&format!("{ITEMS} {declarations}"));
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::MethodNotFound]);
		}
		let case = TestCase::new(&format!(
			"{ITEMS}
			 mod nested {{
				use super::extensions::*;
				func f(x: S) -> u32 {{ x.extension() }}
			 }}"
		));
		case.diagnostics().assert_none();
	}

	#[test]
	fn trait_scope_prelude_shadowing_does_not_change_operator_dispatch() {
		for import in ["", "use core::Add as Plus;"] {
			let case = TestCase::new(&format!(
				"struct Add(); {import}
				 func operator(x: u32) -> u32 {{ x + 1 }}
				 func method(x: u32) -> u32 {{ x.add(1) }}"
			));
			if import.is_empty() {
				case.diagnostics()
					.assert_codes(&[DiagnosticCode::MethodNotFound]);
			} else {
				case.diagnostics().assert_none();
			}
		}
	}

	#[test]
	fn trait_scope_failed_import_does_not_fall_back_to_the_prelude() {
		let case = TestCase::new(
			"mod missing {}
			 use missing::Add;
			 func f(x: u32) -> u32 { x.add(1) }",
		);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnresolvedImport,
			DiagnosticCode::MethodNotFound,
		]);
	}

	#[test]
	fn trait_scope_import_signatures_use_the_import_blocks_own_bindings() {
		const ITEMS: &str = "
			mod extensions {
				pub struct S();
				pub trait Extension { type Out; }
				impl S: Extension { type Out = u32; }
			}
			use extensions::Extension;
		";
		for import in [
			"",
			"use super::extensions::Extension as Alias;",
			"use super::extensions::*;",
		] {
			let case = TestCase::new(&format!(
				"{ITEMS}
				 import \"env\" as host {{
					use super::extensions::S;
					{import}
					func external(x: S::Out);
				 }}"
			));
			if import.is_empty() {
				case.diagnostics()
					.assert_codes(&[DiagnosticCode::NotATraitMember]);
			} else {
				case.diagnostics().assert_none();
			}
		}
	}

	#[test]
	fn trait_scope_does_not_import_a_dependency_traits_with_its_type() {
		use std::collections::HashMap;

		for import in ["", "use dep::Extension as Imported;"] {
			let mut strings = ast::Keyword::create_interner();
			let name = strings.get_or_intern("dep");
			let mut builder = vfs::CompilationUnitBuilder::new(&mut strings);
			builder.load_core();
			let workspace =
				vfs::VirtualFileSource::from_relative(HashMap::from([
					(
						"main.wx".to_string(),
						format!(
							"use package(\"dep\") as dep; use dep::S; {import}
							 func f(x: S) -> u32 {{ x.extension() }}"
						),
					),
					(
						"dep.wx".to_string(),
						"pub struct S();
						 pub trait Extension: StackValue {
							func extension(self: Self) -> u32 { 7 }
						 }
						 impl S: Extension {}"
							.to_string(),
					),
				]));
			let dep = builder
				.load_package(vfs::AbsolutePath::new("/dep.wx"), &workspace)
				.unwrap();
			let root = builder
				.load_package(vfs::AbsolutePath::new("/main.wx"), &workspace)
				.unwrap();
			builder.add_dependency(root, name, dep);
			let case = TestCase::checked(builder.build(root), strings);
			if import.is_empty() {
				case.diagnostics()
					.assert_codes(&[DiagnosticCode::MethodNotFound]);
			} else {
				case.diagnostics().assert_none();
			}
		}
	}

	#[test]
	fn a_member_must_exist_and_be_visible() {
		let case = TestCase::new(indoc! {"
				mod inner {
					pub struct S();
					impl S { func hidden() {} pub func shown() {} }
					trait Secret { func secret(); }
					impl S: Secret { func secret() {} }
				}
				func missing() { inner::S::nothing(); }
				func private() { inner::S::hidden(); inner::S::shown(); }
				func private_trait() { inner::S::secret(); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MethodNotFound,
			DiagnosticCode::PrivateItem,
			DiagnosticCode::MethodNotFound,
		]);
		case.diagnostics()
			.assert_error_saying("associated function `hidden` is private");
		// A private out-of-scope trait must not leak through import suggestions.
		assert!(case.sema.diagnostics[2].notes.is_empty());
		assert_eq!(case.sema.diagnostics[2].labels.len(), 1);
	}

	#[test]
	fn an_inherent_member_is_selected_by_name_and_its_use_proves_the_impls_bounds()
	 {
		let case = TestCase::new(indoc! {"
				struct Open();
				struct Closed();
				struct Conn<S>(fd: i32);
				trait CanSend {}
				impl Open: CanSend {}
				trait Fallback: StackValue { func send(self: Self) -> i32; }
				impl<S> Conn<S>: Fallback { func send(self: Self) -> i32 { 0 } }
				impl<S: CanSend> Conn<S> {
					func send(self: Self) -> i32 { 1 }
					const LIMIT: i32 = 4;
				}
				func open(c: Conn<Open>) -> i32 { c.send() + Conn::<S = Open>::LIMIT }
				func method(c: Conn<Closed>) -> i32 { c.send() }
				func constant() -> i32 { Conn::<S = Closed>::LIMIT }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics().assert_error_saying(
			"the trait bound `Closed: CanSend` is not satisfied",
		);
	}

	#[test]
	fn a_type_named_without_its_arguments_leaves_them_to_the_call() {
		let case = TestCase::new(indoc! {"
				struct W<T>(x: T);
				impl<T: StackValue> W<T> {
					pub func new(x: T) -> W<T> { W(x) }
					pub func empty() -> W<T> { loop {} }
					pub func of<U>() -> W<T> { loop {} }
				}
				struct M<T>(x: T);
				impl M<u8> { pub func one() -> M<u8> { loop {} } }
				impl M<u32> { pub func only() -> M<u32> { loop {} } }
				func from_argument(a: u8) -> W<u8> { W::new(a) }
				func from_expected() -> W<u16> { W::empty() }
				func with_own(a: u8) -> W<Bool> { W::of::<U = u8>() }
				func picked() -> M<u32> { M::only() }
				func uninferred() { W::empty(); }
				func other_impl() -> M<u8> { M::only() }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics()
			.assert_error_saying("cannot infer type for type parameter `T`");
		assert_eq!(
			case.shape("from_argument"),
			"(block => (call new<u8> a#0))"
		);
		assert_eq!(case.shape("from_expected"), "(block => (call empty<u16>))");
		assert_eq!(case.shape("with_own"), "(block => (call of<Bool, u8>))");
		assert_eq!(case.shape("picked"), "(block => (call only))");
	}

	#[test]
	fn a_receiver_call_learns_its_type_arguments_from_the_method() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct P<M: Memory, T>(addr: M::Size);
				impl<M: Memory, T: Sized> P<M, T> {
					pub func at(addr: M::Size) -> Self { Self{ addr } }
					pub func get(self: Self) -> M::*T { intrinsics::transmute(self.addr) }
					pub func peek(self: heap::*Self) -> M::*T { loop {} }
				}
				func by_value(n: u32) -> heap::*u8 { P::at(n).get() }
				func make<M: Memory, T: Sized>(a: u32) -> M::*P<M, T> {
					loop {}
				}
				func by_pointer(n: u32) -> heap::*u8 { make(n).peek() }
				func nothing_expected(n: u32) { P::at(n).get(); }
				func written_wins(n: u32) -> heap::*u8 {
					P::<M = heap, T = u16>::at(n).get()
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeMistmatch,
		]);
		assert_eq!(
			case.shape("by_value"),
			"(block => (call get<heap, u8> (call at<heap, u8> n#0)))"
		);
		assert_eq!(
			case.shape("by_pointer"),
			"(block => (call peek<heap, u8> (call make<heap, u8> n#0)))"
		);
	}

	#[test]
	fn an_impl_selected_before_its_arguments_proves_its_bounds_at_the_call() {
		let case = TestCase::new(indoc! {"
				trait Small {}
				impl u8: Small {}
				struct B<T>(x: T);
				impl<T: StackValue + Small> B<T> { pub func new(x: T) -> B<T> { B(x) } }
				func holds(a: u8) { local b = B::new(a); }
				func violated() { local b = B::new(True); }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	/// A call's type arguments are types written in their own right, not
	/// part of one checked whole, so each is normalized on its own: one
	/// deeper than the solver's budget is reported where it is written, and
	/// a constant's cycle once, as anywhere else.
	#[test]
	fn a_call_checks_each_type_argument_it_writes() {
		let deep = format!("{}Leaf{}", "Wrap<".repeat(140), ">".repeat(140));
		let case = TestCase::new(&format!(
			"trait Project {{ type Out; }}
			struct Wrap<T>();
			impl<T: Project> Wrap<T>: Project {{ type Out = T::Out; }}
			struct Leaf();
			impl Leaf: Project {{ type Out = i32; }}
			func g<T>() {{}}
			func f() {{ g::<T = <{deep} as Project>::Out>(); }}"
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeNormalizationOverflow]);

		// A constant is checked as one in a type is: its value's verdict is
		// its own, reported once, at the constant.
		let case = TestCase::new(indoc! {"
				const A: u32 = B;
				const B: u32 = A;
				func g<const N: u32>() {}
				func f() { g::<N = A>(); }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicConstant]);
	}

	/// An expression names the type arguments it writes, so none can be
	/// too many or too few: a name no parameter has is reported, and what
	/// is left out is inferred, as everywhere else in an expression.
	#[test]
	fn an_unknown_type_argument_name_leaves_the_frame_to_inference() {
		let case = TestCase::new(indoc! {"
				func id<T: StackValue>(x: T) -> T { x }
				func plain() {}
				struct W<T>(x: T);
				impl<T: StackValue> W<T> { func get(self: Self) -> T { local W(x) = self; x } }
				func unknown(a: u8) { _ = id::<U = u16>(a); }
				func own_none() { plain::<T = u8>(); }
				func method(w: W<u8>) -> u8 { w.get::<T = u8>() }
				func construction(a: u8) { _ = W::<U = u16>(a); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::UnknownParameterName,
		]);
		assert_eq!(case.shape("unknown"), "(block (drop (call id<u8> a#0)))");
		assert_eq!(case.shape("own_none"), "(block (call plain))");
		// The impl's argument, known from the receiver, is kept.
		assert_eq!(case.shape("method"), "(block => (call get<u8> w#0))");
	}

	/// A function's `Result` is what it returns to Wasm: its declared
	/// result, then each `&mut` parameter's copy-out, flattened. Called by
	/// its name it uses its modes; as a value, plain values and that whole
	/// result.
	#[test]
	fn a_function_value_returns_its_copy_outs() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			func inc(&mut x: u32) -> u32 { x += 1; x }
			func bump(&mut p: heap::*u32) { p.* += 1; }
			func both(&mut x: u32, &mut y: u32) { x += y; }
			func set<T: StackValue>(&mut x: T) {}
			func call_mut<F: Function::{ Args == u32, Result == (u32, u32) }>(
				f: F,
				v: u32,
			) -> (u32, u32) {
				f(v)
			}
			func by_name() -> u32 { local mut a: u32 = 1; inc(&mut a) }
			func generic() -> (u32, u32) { call_mut(inc, 1) }
			func held() -> (u32, u32) { local f = inc; f(1) }
			func pointer(p: heap::*u32) { local f = bump; f(p) }
			func two() -> (u32, u32) { local f = both; f(1, 2) }
			func instance() -> u32 { local f = set::<T = u32>; f(1) }
		"});
		case.diagnostics().assert_none();
		assert_eq!(case.body_type("by_name"), "u32");
		assert_eq!(case.body_type("held"), "(u32, u32)");
		assert_eq!(case.body_type("pointer"), "()");
		assert_eq!(case.body_type("two"), "(u32, u32)");
		assert_eq!(case.body_type("instance"), "u32");

		// A function with a `&mut` parameter does not satisfy a bound that
		// would drop what it gives back, nor take a borrow as a value.
		let case = TestCase::new(indoc! {"
			func inc(&mut x: u32) -> u32 { x += 1; x }
			func call<F: Function::{ Args == u32, Result == u32 }>(
				f: F,
				v: u32,
			) -> u32 {
				f(v)
			}
			func lost() -> u32 { call(inc, 1) }
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);

		let case = TestCase::new(indoc! {"
			func inc(&mut x: u32) -> u32 { x += 1; x }
			func held() -> u32 {
				local mut a: u32 = 1;
				local f = inc;
				local (r, _) = f(&mut a);
				r
			}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::OwnershipMismatch]);
	}

	#[test]
	fn a_function_value_proves_its_bounds_once_where_it_is_named() {
		let case = TestCase::new(indoc! {"
				trait Small {}
				impl u8: Small {}
				func take<T: StackValue + Small>(x: T) {}
				func holds(a: u8) { local g = take::<T = u8>; g(a); }
				func violated() { local g = take::<T = Bool>; g(True); }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	#[test]
	fn self_constructs_the_struct_its_impl_is_for() {
		let case = TestCase::new(indoc! {"
				struct W<T>(x: T);
				impl<T: StackValue> W<T> {
					func positional(x: T) -> W<T> { Self(x) }
					func named(x: T) -> Self { Self{ x } }
				}
				struct P();
				trait Make: StackValue { func make() -> Self; }
				impl P: Make { func make() -> Self { Self() } }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.member_shape("positional"), "(block => (W x#0))");
		assert_eq!(case.member_shape("named"), "(block => (W x#0))");
		assert_eq!(case.member_shape("make"), "(block => (P))");
	}

	#[test]
	fn self_is_constructed_only_where_it_names_an_accessible_struct() {
		let case = TestCase::new(indoc! {"
				mod inner { pub struct P(x: u32); }
				impl inner::P { func outside() -> inner::P { Self(1) } }
				struct W(x: u32);
				impl W {
					func bare() { local w = Self; }
					func written() -> W { Self::<u8>(1) }
				}
				enum E(value: u8) { A = 0 }
				impl E {
					func variant() -> E { Self(0) }
					func bare_enum() { local _ = Self; }
				}
				trait Make: StackValue { func prim() -> Self; func bare_prim(); }
				impl u32: Make {
					func prim() -> Self { Self(0) }
					func bare_prim() { local _ = Self; }
				}
				trait Tr: StackValue { func make() -> Self { Self() } }
				func free() { Self(); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateItem,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::EnumConstructedFromRepr,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::CannotCallExpression,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::CannotCallExpression,
			DiagnosticCode::CannotCallExpression,
		]);
		case.diagnostics()
			.assert_error_saying("the constructor of struct `P` is private");
		case.diagnostics()
			.assert_error_saying("enum `E` is not constructed from its repr");
		case.diagnostics()
			.assert_error_saying("expected a value, found enum `E`");
		case.diagnostics()
			.assert_error_saying("`Self` is `u32`, which is not a struct");
		case.diagnostics()
			.assert_error_saying("expected a value, found type `u32`");
		case.diagnostics()
			.assert_error_saying("`Self` names no struct here");
	}

	/// Named type arguments bind by name, in any order. In a type every
	/// parameter is written, `A` alone standing for `A = A`; in an
	/// expression one left out is inferred.
	#[test]
	fn named_type_arguments_bind_by_name() {
		let case = TestCase::new(indoc! {"
				struct Pair<A, B>(a: A, b: B);
				type Same<A> = Pair::<B = A, A>;
				func first(p: Pair::<B = u8, A = u32>) -> u32 { p.a }
				func same(p: Same<u32>) -> u32 { p.b }
				func pick<T: StackValue, U>(x: T) -> T { x }
				func inferred() -> u32 { pick::<U = u8>(1: u32) }
				func written() -> u32 { pick::<U = u8, T = u32>(1) }
			"});
		case.diagnostics().assert_none();
	}

	/// A named list's names are checked against the parameters: one no
	/// parameter has, one given twice, and, in a type, one left out. In an
	/// expression one left out is inferred, and here cannot be.
	#[test]
	fn named_type_arguments_are_checked_against_the_parameters() {
		let case = TestCase::new(indoc! {"
				struct Pair<A, B>(a: A, b: B);
				type Unknown = Pair::<A = u8, B = u8, C = u8>;
				type Twice = Pair::<A = u8, B = u8, A = u16>;
				type Missing = Pair::<A = u8>;
				func pick<T: StackValue, U>(x: T) -> T { x }
				func left_out() -> u32 { pick::<T = u32>(1) }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::DuplicateNamedArgument,
			DiagnosticCode::MissingArguments,
			DiagnosticCode::TypeAnnotationRequired,
		]);
		case.diagnostics().assert_error_saying(
			"struct `Pair` has no generic parameter named `C`",
		);
		case.diagnostics()
			.assert_error_saying("type argument `A` given more than once");
		case.diagnostics()
			.assert_error_saying("missing type argument `B` for struct `Pair`");
	}

	/// Type arguments on a name that takes none are still resolved, wherever
	/// the name is read, so what is wrong inside them is reported before
	/// they are.
	#[test]
	fn rejected_type_arguments_are_still_resolved() {
		let case = TestCase::new(indoc! {"
				struct P();
				impl P { const N: u32 = 1; }
				func f() -> u32 { P::N::<Missing> }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
	}

	#[test]
	fn an_associated_constant_is_read_like_its_function_would_be_called() {
		let case = TestCase::new(indoc! {"
				trait Sized {
					const SIZE: u32;
					const ALIGN: u32 = 4;
				}
				struct P();
				impl P: Sized { const SIZE: u32 = 8; }
				impl P { const ORIGIN: u8 = 0; }
				struct W<T>(x: T);
				impl<T> W<T> { const ID: u32 = 1; }
				func inherent() -> u8 { P::ORIGIN }
				func generic_inherent() -> u32 { W::<T = u8>::ID }
				func trait_impl() -> u32 { P::SIZE }
				func inherited() -> u32 { P::ALIGN }
				func abstract_receiver<T: Sized>() -> u32 { T::SIZE }
				func qualified() -> u32 { <P as Sized>::SIZE }
				const EVALUATED: u8 = P::ORIGIN;
				func written() -> u8 { P::ORIGIN::<u8> }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeArgumentsNotAllowed]);
		assert_eq!(case.shape("inherent"), "(block => ORIGIN)");
		assert_eq!(case.shape("generic_inherent"), "(block => ID<u8>)");
		assert_eq!(case.shape("trait_impl"), "(block => SIZE)");
		assert_eq!(case.shape("inherited"), "(block => (abstract ALIGN<P>))");
		assert_eq!(
			case.shape("abstract_receiver"),
			"(block => (abstract SIZE<T>))"
		);
		assert_eq!(case.shape("qualified"), "(block => SIZE)");
		let DeclKind::Const(index) = case.resolve("EVALUATED") else {
			panic!("expected a constant");
		};
		assert!(matches!(
			case.sema.solver.const_values[usize::from(index)],
			ConstValueState::Evaluated(_)
		));
	}

	#[test]
	fn a_method_call_passes_its_receiver_first() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct W<T>(x: T);
				impl<T: StackValue> W<T> {
					pub func get(self: Self) -> T { loop {} }
					pub func map<U: StackValue>(self: Self, u: U) -> W<U> { W(u) }
					pub func by_pointer(self: heap::*Self) -> T { loop {} }
				}
				trait Twice: StackValue { func twice(self: Self) -> Self; }
				impl u8: Twice { func twice(self: Self) -> Self { self } }
				func inherent(w: W<u8>) -> u8 { w.get() }
				func own_args(w: W<u8>) -> W<Bool> { w.map(True) }
				func turbofish(w: W<u8>) -> W<u16> { w.map::<U = u16>(1) }
				func trait_impl(a: u8) -> u8 { a.twice() }
				func abstract_receiver<T: StackValue + Twice>(t: T) -> T { t.twice() }
				func pointer(p: heap::*W<u8>) -> u8 { p.by_pointer() }
				func reverse(o: Ordering) -> Ordering { o.reverse() }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("inherent"), "(block => (call get<u8> w#0))");
		assert_eq!(
			case.shape("own_args"),
			"(block => (call map<u8, Bool> w#0 True))"
		);
		assert_eq!(
			case.shape("turbofish"),
			"(block => (call map<u8, u16> w#0 1))"
		);
		assert_eq!(case.shape("trait_impl"), "(block => (call twice a#0))");
		assert_eq!(
			case.shape("abstract_receiver"),
			"(block => (abstract twice<T> t#0))"
		);
		assert_eq!(
			case.shape("pointer"),
			"(block => (call by_pointer<u8> p#0))"
		);
		assert_eq!(case.shape("reverse"), "(block => (call reverse o#0))");
	}

	/// `Global::get` and `GlobalMut::set` are declarations a global's impls
	/// inherit, so they are called with the global as `Self`.
	#[test]
	fn a_global_is_read_and_written_through_its_handle() {
		let case = TestCase::new(indoc! {"
				global mut counter: u32 = 0;
				global limit: u32 = 10;
				func bump() -> u32 {
					counter.set(counter.get() + 1);
					counter.get()
				}
				func fixed() { limit.set(1); }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::MethodNotFound]);
		assert_eq!(
			case.shape("bump"),
			"(block (abstract set<counter> counter (+ (abstract get<counter> \
			 counter) 1)) => (abstract get<counter> counter))"
		);
	}

	#[test]
	fn a_method_call_needs_a_method_of_the_receiver() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct S();
				impl S: Copy;
				impl S {
					pub func by_value(self: Self) {}
					pub func associated() {}
				}
				func missing(s: S) { s.nothing(); }
				func not_a_method(s: S) { s.associated(); }
				func through_pointer(p: heap::*S) { p.by_value(); }
				func loaded(p: heap::*S) { p.*.by_value(); }
				func untyped() { (1).add(2); }
				func arguments(s: S) { s.by_value(1); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::MethodNotFound,
			DiagnosticCode::NotAMethod,
			DiagnosticCode::MethodNotFound,
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::ArgumentCountMismatch,
		]);
		case.diagnostics().assert_error_saying(
			"function `by_value` takes 0 arguments but 1 was supplied",
		);
	}

	#[test]
	fn a_call_by_name_binds_each_argument_to_its_parameter() {
		let case = TestCase::new(indoc! {"
				func f(a: u32, b: i64) -> u32 { a }
				func id<T: StackValue>(value: T, flag: Bool) -> T { value }
				func by_name() -> u32 {
					local a: u32 = 1;
					f{ b = 2, a }
				}
				func in_order() -> u32 { f{ a = 1, b = 2 } }
				func positional() -> u32 { f(1, 2) }
				func generic(x: u8) -> u8 { id{ flag = True, value = x } }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("by_name"),
			"(block (local a#0 1) => (call f 1=2 0=a#0))"
		);
		assert_eq!(case.shape("in_order"), "(block => (call f 1 2))");
		assert_eq!(case.shape("positional"), "(block => (call f 1 2))");
		assert_eq!(
			case.shape("generic"),
			"(block => (call id<u8> 1=True 0=x#0))"
		);
	}

	#[test]
	fn a_method_is_called_by_name_with_its_receiver_named_self() {
		let case = TestCase::new(indoc! {"
				struct S(n: u32);
				impl S {
					pub func pick(self: Self, n: u32, m: u32) -> u32 { n }
				}
				func method(s: S) -> u32 { s.pick{ m = 1, n = 2 } }
				func path(s: S) -> u32 { S::pick{ n = 2, self = s, m = 1 } }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.shape("method"), "(block => (call pick s#0 1=1 0=2))");
		assert_eq!(case.shape("path"), "(block => (call pick 1=2 0=s#0 2=1))");
	}

	/// A member of another kind does not provide the declaration of its name:
	/// a call selects the trait's declaration, as for a member the impl
	/// leaves out, and conformance reports the member.
	#[test]
	fn a_call_skips_an_impl_member_of_another_kind() {
		let case = TestCase::new(indoc! {"
				trait Size: StackValue { func size(self: Self) -> u32 { 0 } }
				struct S();
				impl S: Size { const size: u32 = 1; }
				func f(s: S) -> u32 { s.size() }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitImplItemKindMismatch]);
		assert_eq!(case.shape("f"), "(block => (abstract size<S> s#0))");
	}

	#[test]
	fn a_concrete_call_uses_the_impls_names() {
		let case = TestCase::new(indoc! {"
				struct P(v: u32);
				impl P: Add {
					func add(self: Self, other: Self) -> Self { other }
				}
				func impl_name(p: P, q: P) -> P { p.add{ other = q } }
				func path(p: P, q: P) -> P { P::add{ other = q, self = p } }
				func trait_name(p: P, q: P) -> P { p.add{ rhs = q } }
				func generic<T: Add>(a: T, b: T) -> T { a.add{ rhs = b } }
			"});
		// Renaming breaks the trait's contract; a concrete call still reads
		// the impl as written, and a call through the trait the declaration.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitImplSignatureMismatch,
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::MissingArguments,
		]);
		case.diagnostics()
			.assert_error_saying("function `add` has no parameter named `rhs`");
		assert_eq!(case.shape("impl_name"), "(block => (call add p#0 q#1))");
		assert_eq!(case.shape("path"), "(block => (call add 1=q#1 0=p#0))");
		assert_eq!(
			case.shape("generic"),
			"(block => (abstract add<T> a#0 b#1))"
		);
	}

	#[test]
	fn every_path_to_a_known_function_can_be_called_by_name() {
		let case = TestCase::new(indoc! {"
				trait Make: StackValue {
					func make(value: u32, scale: u32) -> Self;
				}
				struct S(n: u32);
				impl S: Make {
					func make(value: u32, scale: u32) -> Self { S(value) }
				}
				impl S {
					pub func twice(self: Self, by: u32) -> u32 { by }
					pub func again(self: Self) -> u32 {
						Self::twice{ by = 2, self }
					}
				}
				struct W<T>(x: T);
				impl<T: StackValue> W<T> {
					pub func new(x: T, flag: Bool) -> W<T> { W(x) }
				}
				func qualified() -> S {
					<S as Make>::make{ scale = 1, value = 2 }
				}
				func generic<T: StackValue + Make>() -> T { T::make{ scale = 1, value = 2 } }
				func learned(a: u8) -> W<u8> { W::new{ flag = True, x = a } }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.member_shape("again"),
			"(block => (call twice 1=2 0=self#0))"
		);
		assert_eq!(case.shape("qualified"), "(block => (call make 1=1 0=2))");
		assert_eq!(
			case.shape("generic"),
			"(block => (abstract make<T> 1=1 0=2))"
		);
		assert_eq!(
			case.shape("learned"),
			"(block => (call new<u8> 1=True 0=a#0))"
		);
	}

	#[test]
	fn a_call_by_name_reaches_the_first_parameter_of_a_name_declared_twice() {
		let case = TestCase::new(indoc! {"
				func d(a: u32, a: u32) {}
				func once() { d{ a = 1 } }
				func twice() { d{ a = 1, a = 2 } }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicateParameter,
			DiagnosticCode::DuplicateNamedArgument,
		]);
		assert_eq!(case.shape("once"), "(block => (call d 1))");
	}

	#[test]
	fn an_empty_call_by_name_gives_no_argument() {
		let case = TestCase::new(indoc! {"
				func none() {}
				func some(a: u32) {}
				func empty() { none{} }
				func missing() { some{} }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::MissingArguments]);
		assert_eq!(case.shape("empty"), "(block => (call none))");
	}

	#[test]
	fn a_call_by_name_reports_what_does_not_match_its_parameters() {
		let case = TestCase::new(indoc! {"
				struct S();
				impl S: Copy;
				impl S {
					pub func m(self: Self, n: u32) {}
				}
				func f(a: u32, b: i64) {}
				func unknown() { f{ a = 1, b = 2, c = 3 } }
				func twice() { f{ a = 1, a = 2, b = 3 } }
				func missing() { f{ b = 2 } }
				func receiver(s: S) { s.m{ self = s, n = 1 } }
				func mismatch(x: i64) { f{ a = x, b = x } }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::DuplicateNamedArgument,
			DiagnosticCode::MissingArguments,
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics()
			.assert_error_saying("function `f` has no parameter named `c`");
		case.diagnostics()
			.assert_error_saying("argument `a` given more than once");
		case.diagnostics()
			.assert_error_saying("missing argument `a` for function `f`");
		case.diagnostics()
			.assert_error_saying("function `m` has no parameter named `self`");
		assert_eq!(case.shape("missing"), "(block => (call f 1=2))");
	}

	#[test]
	fn a_reported_argument_list_does_not_also_report_an_uninferred_type() {
		let case = TestCase::new(indoc! {"
				func pair<T: StackValue>(a: T, b: T) -> T { a }
				func none<T: StackValue>(flag: Bool) -> T { loop {} }
				struct W<T>(x: T, y: T);
				func missing() { pair(1); }
				func missing_by_name() { pair{ a = 1 }; }
				func extra() { none(True, 1); }
				func unknown_name() { none{ flag = True, other = 1 }; }
				func construction() { W(1); }
				func construction_by_name() { W{ x = 1 }; }
				func uninferred() { none(True); }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::MissingArguments,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::UnknownParameterName,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::MissingArguments,
			DiagnosticCode::TypeAnnotationRequired,
		]);
		case.diagnostics().assert_error_saying(
			"struct constructor `W` takes 2 arguments but 1 was supplied",
		);
		case.diagnostics().assert_error_saying(
			"missing argument `y` for struct constructor `W`",
		);
	}

	#[test]
	fn an_argument_built_with_a_known_type_is_held_to_it() {
		let case = TestCase::new(indoc! {"
				func three<T: StackValue>(a: T, b: T, c: T) -> T { a }
				func f(x: u8, y: u16) { three(x, y, nothing); }
			"});
		// `T` is `u8` from `x` before `y` is built, so `y` is held to `u8`
		// although the failed third argument leaves `T` an error.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	#[test]
	fn a_local_pattern_takes_its_value_apart() {
		let case = TestCase::new(indoc! {"
				struct Point(x: u32, y: i64);
				impl Point: Copy;
				struct W<T>(a: T, b: Bool);
				func f(p: Point, t: (u8, (u16, u32)), w: W<u8>) {
					local Point(x, y) = p;
					local Point{ y as py, .. } = p;
					local (a, (_, c)) = t;
					local (.., (d, ..)) = t;
					local W(e, mut g) = w;
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block \
			 (local (Point x#3 y#4) p#0) \
			 (local (Point _ py#5) p#0) \
			 (local (tuple a#6 (tuple _ c#7)) t#1) \
			 (local (tuple _ (tuple d#8 _)) t#1) \
			 (local (W e#9 g#10) w#2))"
		);
		let types: Vec<String> = case.locals("f")[3..]
			.iter()
			.map(|(_, ty)| ty.clone())
			.collect();
		assert_eq!(
			types,
			["u32", "i64", "i64", "u8", "u32", "u16", "u8", "Bool"]
		);
	}

	#[test]
	fn named_struct_pattern_field_bindings_and_mutability() {
		let case = TestCase::new(indoc! {"
				struct Point(x: u32, y: u32);
				func ok(p: Point) -> u32 {
					local Point{ mut x, mut y as py } = p;
					x += 1;
					py += 2;
					x + py
				}
				func bad_equals(p: Point) -> u32 {
					local Point{ x = a, y = mut b } = p;
					a + b
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::InvalidMatchPattern,
			DiagnosticCode::InvalidMatchPattern,
		]);
		case.diagnostics().assert_error_saying(
			"use `x as a` to bind field `x` under another name",
		);
		case.diagnostics().assert_error_saying(
			"use `mut y as b` to bind field `y` under another name",
		);
	}

	#[test]
	fn a_local_pattern_must_fit_its_value() {
		let case = TestCase::new(indoc! {"
				struct Point(x: u32, y: u32);
				struct Pair(a: u32, b: u32);
				func f(p: Point, t: (u32, u32), q: Pair) {
					local (a, b, c) = t;
					local Point(x, .., ..) = p;
					local Point{ x } = p;
					local Point{ z, .. } = p;
					local (n, n) = t;
					local (m, k) = p;
					local Pair(r, s) = p;
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::DuplicateRestPattern,
			DiagnosticCode::MissingStructFields,
			DiagnosticCode::UnknownStructField,
			DiagnosticCode::DuplicatePatternBinding,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
		case.diagnostics().assert_error_saying(
			"this pattern has 3 elements but the tuple has 2",
		);
		case.diagnostics()
			.assert_error_saying("pattern does not mention field `y`");
	}

	#[test]
	fn a_local_pattern_cannot_test_a_value() {
		let case = TestCase::new(indoc! {"
				func f(t: (u32, u32)) -> u32 {
					local (a, 0) = t;
					a
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::RefutablePatternInLocal]);
		assert_eq!(
			case.shape("f"),
			"(block (local (tuple a#1 error) t#0) => a#1)"
		);
	}

	#[test]
	fn a_match_checks_each_arm_against_the_scrutinee() {
		let case = TestCase::new(indoc! {"
				func sign(x: i32) -> i32 {
					match (x) {
						0 => { 0 },
						-1 | -128 => { 1 },
						n => { n },
					}
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("sign"),
			"(block => (match x#0 \
			 (0 => (block => 0)) \
			 ((| -1 -128) => (block => 1)) \
			 (n#1 => (block => n#1))))"
		);
		assert_eq!(case.body_type("sign"), "i32");
	}

	#[test]
	fn a_match_compares_with_constants_and_destructures() {
		let case = TestCase::new(indoc! {"
				enum Dir(value: u8) { North = 0, South = 1 }
				const LIMIT: u8 = 10;
				struct P(x: u8, d: Dir);
				trait Lim { const MAX: u8; }
				struct S();
				impl S: Copy;
				impl S { const ZERO: u8 = 0; }
				func f<T: Lim>(p: P) -> u8 {
					match (p) {
						P(0, Dir::North) => { 1 },
						P(const LIMIT, d) => { 2 },
						P(x, Dir::South) => { x },
						P(S::ZERO | T::MAX, _) => { 3 },
						_ => { 4 },
					}
				}
			"});
		// `S::ZERO` is `0`, and `P(0, _)` is matched by the first and third
		// arms already: the arm is reachable through `T::MAX` alone.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnreachableMatchArm]);
		assert_eq!(
			case.shape("f"),
			"(block => (match p#0 \
			 ((P 0 North) => (block => 1)) \
			 ((P LIMIT d#1) => (block => 2)) \
			 ((P x#2 South) => (block => x#2)) \
			 ((P (| ZERO (abstract MAX<T>)) _) => (block => 3)) \
			 (_ => (block => 4))))"
		);
	}

	/// A struct pattern's list is one value of its fields, as a construction
	/// gives them: one pattern for several fields matches them all as a
	/// tuple, several for a lone tuple field match that tuple.
	#[test]
	fn a_struct_pattern_matches_its_fields_as_one_value() {
		let case = TestCase::new(indoc! {"
				struct P(x: u8, y: u16);
				struct W(x: (u8, u16));
				struct Unit();
				func whole(p: P) -> (u8, u16) { local P(t) = p; t }
				func grouped(p: P) -> u8 { local P((a, b)) = p; a }
				func any(p: P) { local P(_) = p; }
				func spread(w: W) -> u8 { local W(a, b) = w; a }
				func lone_rest(w: W) -> u16 { local W(.., b) = w; b }
				func field(w: W) -> (u8, u16) { local W(t) = w; t }
				func unit(u: Unit) { local Unit(e) = u; }
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.locals("whole")[1], ("t".into(), "(u8, u16)".into()));
		assert_eq!(
			case.locals("grouped")[1..],
			[("a".into(), "u8".into()), ("b".into(), "u16".into())]
		);
		assert_eq!(
			case.locals("spread")[1..],
			[("a".into(), "u8".into()), ("b".into(), "u16".into())]
		);
		assert_eq!(case.locals("lone_rest")[1], ("b".into(), "u16".into()));
		assert_eq!(case.locals("field")[1], ("t".into(), "(u8, u16)".into()));
		assert_eq!(case.locals("unit")[1], ("e".into(), "()".into()));
	}

	#[test]
	fn an_open_set_of_values_is_a_struct_with_constants() {
		// What an open enum was: a struct holding the repr, its names as
		// constants. Its one constructor is not covered by the constants, so a
		// `match` needs a catch-all, which may read the number.
		let errno = indoc! {"
				struct Errno(pub code: u16);
				impl Errno {
					pub const SUCCESS: Self = Self(0);
					pub const BADF: Self = Self(8);
				}
		"};
		let eq = "impl Errno: Eq {}\n";
		let case = TestCase::new(&format!(
			"{errno}{eq}{}",
			indoc! {"
				func describe(e: Errno) -> u16 {
					match (e) { Errno::SUCCESS => 0, Errno::BADF => 1, Errno(code) => code }
				}
				func any(n: u16) -> Errno { Errno(n) }
			"}
		));
		case.diagnostics().assert_none();

		let case = TestCase::new(&format!(
			"{errno}{eq}{}",
			indoc! {"
				func describe(e: Errno) -> u16 {
					match (e) { Errno::SUCCESS => 0, Errno::BADF => 1 }
				}
			"}
		));
		// The constants are the values 0 and 8; the others are too many to
		// name, so the struct's arm is a catch-all.
		case.diagnostics().assert_error_saying("pattern `Errno(_)`");

		// A constant is a pattern only for a type with `Eq`.
		let case = TestCase::new(&format!(
			"{errno}{}",
			indoc! {"
				func describe(e: Errno) -> u16 {
					match (e) { Errno::SUCCESS => 0, _ => 1 }
				}
			"}
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
	}

	#[test]
	fn an_enums_repr_is_read_as_its_fields() {
		// By position, by name, and by field access, typed as the repr.
		let case = TestCase::new(indoc! {"
				enum Signal(number: i32) { Hangup = 1, Interrupt = 2 }
				enum Ordering2(value: i8) { Less = -1, Equal = 0, Greater = 1 }
				func f(s: Signal, o: Ordering2) -> i32 {
					local Signal(a) = s;
					local Signal{ number } = s;
					local Signal(_) = s;
					local Ordering2(b): Ordering2 = o;
					local c: i8 = b;
					local d: i32 = s.number;
					a + number + d
				}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn an_enum_is_never_constructed_from_its_repr() {
		let case = TestCase::new(indoc! {"
				enum Signal(pub number: i32) { Hangup = 1, Interrupt = 2 }
				func f() {
					local a = Signal(5);
					local b = Signal{ number = 5 };
					local c = Signal;
				}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::EnumConstructedFromRepr,
			DiagnosticCode::EnumConstructedFromRepr,
			DiagnosticCode::StructUsedAsValue,
		]);
	}

	#[test]
	fn an_enums_repr_is_never_written() {
		// A repr is a field that is never `mut`: changing it is assigning a
		// variant. Through a pointer it is a place, read and addressed as a
		// struct's field is.
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				enum Signal(number: i32) { Hangup = 1, Interrupt = 2 }
				func f(mut s: Signal, p: heap::*Signal) -> i32 {
					s.number = 2;
					p.number += 1;
					local r: heap::*i32 = p.number.&;
					s = Signal::Interrupt;
					p.* = s;
					r.*
				}
		"});
		let errors: Vec<_> = case
			.diagnostics()
			.errors()
			.map(|error| error.message.as_str())
			.collect();
		assert_eq!(
			errors,
			[
				"cannot assign to immutable field `number` of enum `Signal`",
				"cannot assign to immutable field `number` of enum `Signal`",
			]
		);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::CannotMutateImmutable,
			DiagnosticCode::CannotMutateImmutable,
		]);
	}

	#[test]
	fn an_enums_repr_matches_every_value() {
		// After every variant it is unreachable; before them it is a
		// catch-all that binds the number.
		let source = |arms: &str| {
			format!(
				"enum Ordering2(value: i8) {{ Less = -1, Equal = 0, Greater = 1 }}\n\
				 func f(o: Ordering2) -> i8 {{ match (o) {{ {arms} }} }}\n"
			)
		};
		let case = TestCase::new(&source(
			"Ordering2::Less => 0, Ordering2::Equal => 1, \
			 Ordering2::Greater => 2, Ordering2(n) => n",
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnreachableMatchArm]);
		let case =
			TestCase::new(&source("Ordering2::Less => 0, Ordering2(n) => n"));
		case.diagnostics().assert_none();

		// A test inside it is refused, and says nothing about the arms
		// after it.
		let case = TestCase::new(&source("Ordering2(1) => 0, _ => 1"));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TestInEnumRepr]);
	}

	#[test]
	fn outside_its_module_an_enums_repr_is_read_where_it_is_pub() {
		let case = TestCase::new(indoc! {"
				mod inner {
					pub enum Hidden(value: i8) { A = 0 }
					pub enum Shown(pub value: i8) { A = 0 }
					func here(h: Hidden) -> i8 { h.value }
				}
				func f(h: inner::Hidden, s: inner::Shown) -> i8 {
					local inner::Hidden(a) = h;
					local b = h.value;
					local inner::Shown(c) = s;
					s.value
				}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateStructField,
			DiagnosticCode::PrivateStructField,
		]);
	}

	#[test]
	fn cores_bool_and_ordering_have_a_public_repr() {
		// Their numbers are their contract, so any package reads them.
		let case = TestCase::new(indoc! {"
				func f(b: Bool, o: Ordering) -> i8 {
					local Bool(n): Bool = b;
					local m: u8 = n;
					local Ordering(sign) = o;
					sign
				}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_struct_pattern_of_its_fields_as_one_value_counts_for_exhaustiveness() {
		let case = TestCase::new(indoc! {"
				struct P(x: u8, y: u16);
				struct W(x: (u8, u16));
				func covered(p: P) -> u8 {
					match (p) { P(0, _) => { 1 }, P(t) => { 2 } }
				}
				func missing(p: P) -> u8 {
					match (p) { P((0, _) | (1, _)) => { 1 } }
				}
				func unreachable(w: W) -> u8 {
					match (w) { W(0, _) => { 1 }, W(_) => { 2 }, W(a, b) => { 3 } }
				}
				func count(p: P) { local P(a, b, c) = p; }
				func lone(w: W) { local W(a, b, c) = w; }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NonExhaustiveMatch,
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::ArgumentCountMismatch,
			DiagnosticCode::ArgumentCountMismatch,
		]);
	}

	#[test]
	fn a_constant_has_its_value_wherever_a_pattern_may_name_it() {
		// A constant's value is known wherever a pattern may name it: in a
		// function's block, in a global's initializer, in a constant's own.
		let case = TestCase::new(indoc! {"
				enum Dir(value: u8) { North = 0, East = 1, South = 2 }
				const N: Dir = Dir::North;
				global g: Dir = match (N) {
					const N => { Dir::North },
					Dir::North => { Dir::South },
					_ => { Dir::East },
				};
				// The variants are known here too, so listing them all is
				// enough: no `_` is needed.
				global h: Dir = match (N) {
					Dir::North => { Dir::North },
					Dir::East => { Dir::East },
					Dir::South => { Dir::South },
				};
				func f(d: Dir) {
					match (d) {
						const N => {},
						Dir::North => {},
						_ => {},
					}
				}
			"});
		// In both, the second arm is covered by the first. Each global's
		// `match` is a constant in principle, but the evaluator folds no
		// control flow yet, so its initializer is not evaluated (E2014).
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::NonConstantGlobalInitializer,
			DiagnosticCode::NonConstantGlobalInitializer,
			DiagnosticCode::UnreachableMatchArm,
		]);
	}

	#[test]
	fn an_alternative_the_arms_before_it_cover_is_unreachable() {
		// The arm is reachable through `3`, but its `0` matches only what
		// the first arm does: the alternative is reported, not the arm.
		let source = indoc! {"
				func f(n: u32) -> u32 {
					match (n) {
						0 => 1,
						1 => 2,
						3 | 0 => 3,
						_ => 4,
					}
				}
			"};
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnreachableMatchArm]);
		let warning = case
			.sema
			.diagnostics
			.iter()
			.find(|d| d.message == "unreachable pattern")
			.expect("the alternative is reported as a pattern");
		let at = source.find("3 | 0").unwrap() + "3 | ".len();
		assert_eq!(warning.labels[0].range, at..at + 1);
	}

	#[test]
	fn a_struct_constant_is_the_pattern_of_its_value() {
		// `Eq` compares the fields, so a constant is its value's pattern:
		// `Errno::BADF` is `Errno(8)`. The same constant again, or another of
		// the same value, matches nothing new, and the values no constant
		// names are missing.
		let case = TestCase::new(indoc! {"
				struct Errno(pub code: u16);
				impl Errno {
					pub const BADF: Self = Self(8);
					pub const ALSO_BADF: Self = Self(8);
					pub const PIPE: Self = Self(64);
				}
				impl Errno: Eq {}
				func f(e: Errno) {
					match (e) {
						Errno::BADF => {},
						Errno::BADF => {},
						Errno::ALSO_BADF => {},
						Errno::PIPE => {},
					}
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::NonExhaustiveMatch,
		]);
		case.diagnostics()
			.assert_error_saying("pattern `Errno(_)` not covered");
	}

	#[test]
	fn a_constant_after_a_pattern_of_its_value_is_unreachable() {
		// `Errno(_)` and `Errno(code)` match every `Errno`, and `Errno(8)`
		// matches exactly the value `Errno::BADF` is, so a constant after any
		// of them matches nothing new.
		let case = TestCase::new(indoc! {"
				struct Errno(pub code: u16);
				impl Errno: Copy;
				impl Errno { pub const BADF: Self = Self(8); }
				impl Errno: Eq {}
				func f(e: Errno) {
					match (e) {
						Errno(_) => {},
						Errno::BADF => {},
					}
					match (e) {
						Errno(code) => {},
						Errno::BADF => {},
					}
					match (e) {
						Errno(8) => {},
						Errno::BADF => {},
						_ => {},
					}
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::UnreachableMatchArm,
		]);
	}

	#[test]
	fn constants_naming_every_value_are_exhaustive() {
		// A constant is its value, through nested structs and tuples, so the
		// constants of a type with few values may complete it.
		let case = TestCase::new(indoc! {"
				struct Switch(pub on: Bool);
				impl Switch {
					pub const ON: Self = Self(True);
					pub const OFF: Self = Self(False);
				}
				impl Switch: Eq {}
				struct Pair(a: Switch, b: Bool);
				impl Pair: Eq {}
				const FIRST: Pair = Pair(Switch::ON, False);
				const BOTH: (Switch, Bool) = (Switch::ON, True);
				func toggle(s: Switch) -> Switch {
					match (s) { Switch::ON => Switch::OFF, Switch::OFF => Switch::ON }
				}
				func pairs(p: Pair) -> u8 {
					match (p) {
						const FIRST => 0,
						Pair(Switch(Bool::True), Bool::True) => 1,
						Pair(Switch::OFF, _) => 2,
					}
				}
				func tuples(t: (Switch, Bool)) -> u8 {
					match (t) {
						const BOTH => 0,
						(Switch::ON, Bool::True) => 1,
						_ => 2,
					}
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnreachableMatchArm]);
	}

	#[test]
	fn a_trait_constant_written_again_is_unreachable() {
		// Over an abstract `Self` it has no value, so its identity is the
		// declaration with its `Self`: the same one again is the same test, and
		// the same declaration over another type is not.
		let case = TestCase::new(indoc! {"
				trait Limit: Eq + Copy { const MAX: Self; }
				func f<T: Limit, U: Limit>(x: T, y: U) {
					match (x) {
						T::MAX => {},
						T::MAX => {},
						_ => {},
					}
					match (x, y) {
						(T::MAX, _) => {},
						(_, U::MAX) => {},
						_ => {},
					}
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnreachableMatchArm]);
	}

	#[test]
	fn constants_whose_initializers_name_each_other_are_one_cycle() {
		// Each initializer's pattern compares with the other's value, so
		// checking one asks for the other's value, which needs the other
		// checked, which asks for the first one's value again. Only a checked
		// body is evaluated, so that is a loop, reported once.
		let case = TestCase::new(indoc! {"
				const A: Bool = match (True) { const B => { True }, _ => { False } };
				const B: Bool = match (True) { const A => { True }, _ => { False } };
				func f() -> Bool {
					match (True) {
						const A => { match (True) { const B => { True }, _ => { False } } },
						_ => { False },
					}
				}
			"});
		// The constants are poisoned, so the function that names them is silent.
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicConstant]);
	}

	#[test]
	fn a_float_literal_needs_eq_and_a_string_cannot_be_matched() {
		// The parser reads them; a float has only partial equality, and a
		// string has no equality at all.
		let case = TestCase::new(indoc! {r#"
				func f(x: f32, s: u8) {
					match (x) { 1.5 => {}, _ => {} }
					match (s) { "hi" => {}, _ => {} }
				}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::UnmatchableLiteral,
		]);
		case.diagnostics()
			.assert_error_saying("the trait bound `f32: Eq` is not satisfied");
		case.diagnostics()
			.assert_error_saying("a string cannot be matched");
	}

	#[test]
	fn a_match_constant_needs_eq() {
		let case = TestCase::new(indoc! {"
				struct P(x: u8);
				const F: f32 = 1.0;
				const ORIGIN: P = P(0);
				func floats(x: f32) {
					match (x) { const F => {}, _ => {} }
				}
				func points(p: P) {
					match (p) { const ORIGIN => {}, _ => {} }
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics()
			.assert_error_saying("the trait bound `f32: Eq` is not satisfied");
		case.diagnostics()
			.assert_error_saying("the trait bound `P: Eq` is not satisfied");
	}

	#[test]
	fn an_enum_satisfies_eq_and_partial_eq_structurally() {
		let case = TestCase::new(indoc! {"
				enum Color(value: u8) { Red = 0, Green }
				func needs_eq<T: Eq>(value: T) {}
				func needs_partial<T: PartialEq>(value: T) {}
				func f(color: Color) {
					needs_eq(color);
					needs_partial(color);
				}
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_float_or_an_aggregate_can_still_be_bound() {
		let case = TestCase::new(indoc! {"
				struct P(x: u8);
				func floats(x: f32) -> f32 {
					match (x) { whole => { whole + 1.0 } }
				}
				func points(p: P) -> P {
					match (p) { whole => { whole }, }
				}
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn every_test_in_a_local_pattern_poisons_the_pattern() {
		// A `local` always matches: every test in it is a mistake, and each
		// one poisons its own pattern, so the pattern takes the value apart
		// and binds without testing. Only the first test is reported.
		let case = TestCase::new(indoc! {"
				const C: u8 = 1;
				func f(x: (u8, u8)) {
					local (a, 5) = x;
					local (b, const C) = x;
					local (c, 5) | (0, 10) = x;
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::RefutablePatternInLocal,
			DiagnosticCode::RefutablePatternInLocal,
			DiagnosticCode::RefutablePatternInLocal,
			DiagnosticCode::NotBoundInAllAlternatives,
		]);
		assert_eq!(
			case.shape("f"),
			"(block (local (tuple a#1 error) x#0) (local (tuple b#2 error) x#0) \
			 (local (| (tuple c#3 error) (tuple error error)) x#0))"
		);
	}

	#[test]
	fn a_name_bound_twice_in_one_alternative_is_still_one_local() {
		// The name is bound twice in the second alternative, which is a
		// mistake, but it is still the one local the alternatives share: the
		// two bindings are of different types, and that is said too.
		let case = TestCase::new(indoc! {"
				func f(x: (i32, i32, i64)) {
					match (x) { (a, 5, 6) | (a, b, a) => { local _ = a; }, _ => {} }
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicatePatternBinding,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::UnreachableMatchArm,
		]);
		assert_eq!(
			case.shape("f"),
			"(block => (match x#0 ((| (tuple a#1 5 6) (tuple a#1 b#2 a#1)) => \
			 (block (local _ a#1))) (_ => (block))))"
		);
	}

	#[test]
	fn the_same_name_in_two_alternatives_is_one_local() {
		// The same name in two alternatives is one local, which the arm's
		// body reads.
		let case = TestCase::new(indoc! {"
				func f(x: (i32, i64)) {
					match (x) { (a, 5) | (a, 10) => { local _ = a; }, _ => {} }
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block => (match x#0 ((| (tuple a#1 5) (tuple a#1 10)) => (block \
			 (local _ a#1))) (_ => (block))))"
		);
	}

	#[test]
	fn a_binding_bound_differently_in_two_alternatives_is_an_error() {
		let case = TestCase::new(indoc! {"
				func f(x: (i32, i64)) {
					match (x) { (mut a, 5) | (a, 10) => {}, _ => {} }
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::InconsistentPatternBinding]);
		case.diagnostics().assert_error_saying(
			"variable `a` is bound inconsistently across alternatives separated \
			 by `|`",
		);
	}

	#[test]
	fn a_binding_must_have_the_same_type_in_all_alternatives() {
		// The two alternatives bind `a` and `b` at different types, so
		// neither can be one local of one type.
		let case = TestCase::new(indoc! {"
				func f(x: (i32, i64)) {
					match (x) { (a, b) | (b, a) => {} }
				}
			"});
		// `(b, a)` also matches only what `(a, b)` does.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::UnreachableMatchArm,
		]);
		case.diagnostics().assert_error_saying(
			"in the same arm, a binding must have the same type in all \
			 alternatives",
		);
	}

	#[test]
	fn nested_alternatives_bind_the_same_names() {
		// Each `|` is checked on its own: the inner one binds `a` in one
		// alternative and `b` in the other, and the outer one sees both.
		let case = TestCase::new(indoc! {"
				func f(x: ((i32, i32), i32)) {
					match (x) { ((a, 1) | (a, 2), 3) => {}, _ => {} }
					match (x) { ((a, 1) | (b, 2), 3) => {}, _ => {} }
					match (x) { ((a, 1) | (b, 2), 3) | ((a, 1), 3) => {}, _ => {} }
				}
			"});
		// In the third, `((a, 1), 3)` matches only what the first
		// alternative's `(a, 1)` does.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::UnreachableMatchArm,
		]);
	}

	#[test]
	fn a_name_bound_twice_in_one_pattern_is_an_error() {
		// A name bound in the same product is bound twice: the alternatives
		// of a `|` share a name, but two groups in one pattern do not.
		let case = TestCase::new(indoc! {"
				func f(x: ((i32, i32), (i32, i32))) {
					match (x) { ((a, 1) | (a, 2), (a, 3) | (a, 4)) => {}, _ => {} }
				}
				func g(x: ((i32, i32), i32)) {
					match (x) { ((a, 1) | (a, 2), a) => {}, _ => {} }
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::DuplicatePatternBinding,
			DiagnosticCode::DuplicatePatternBinding,
			DiagnosticCode::DuplicatePatternBinding,
		]);
	}

	#[test]
	fn a_local_pattern_binds_the_same_names_in_its_alternatives() {
		let case = TestCase::new(indoc! {"
				func f(x: (i32, i64)) {
					local (a, b) | (a, b) = x;
				}
				func g(x: (i32, i64)) {
					local (a, 5) | (0, 10) = x;
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::RefutablePatternInLocal,
			DiagnosticCode::NotBoundInAllAlternatives,
		]);
		assert_eq!(
			case.shape("f"),
			"(block (local (| (tuple a#1 b#2) (tuple a#1 b#2)) x#0))"
		);
	}

	#[test]
	fn a_value_in_a_pattern_is_a_constant_of_the_matched_type() {
		let case = TestCase::new(indoc! {"
				const C: u8 = 1;
				func g() {}
				func f(x: u8, b: Bool) {
					local y: u8 = 1;
					match (x) { const y => {}, _ => {} }
					match (x) { const g => {}, _ => {} }
					match (x) { 300 => {}, -1 => {}, _ => {} }
					match (x) { const True => {}, _ => {} }
					match (b) { const C => {}, _ => {} }
					match (x) { 1 | z => {}, _ => {} }
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::InvalidMatchPattern,
			DiagnosticCode::ConstantOutOfRange,
			DiagnosticCode::ConstantOutOfRange,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::NotBoundInAllAlternatives,
			DiagnosticCode::UnreachableMatchArm,
		]);
		case.diagnostics().assert_error_saying(
			"`y` is a local; a pattern compares with constants, and `y` would \
			 bind a new one",
		);
	}

	/// core implements no `Rem` for a float (an `fmod` is the math
	/// library's), so float `%` is refused wherever it is written, a constant
	/// included: constant evaluation relies on never meeting one.
	#[test]
	fn a_float_has_no_remainder() {
		let case = TestCase::new(indoc! {"
				func a(x: f64, y: f64) -> f64 { x % y }
				func b(x: f32, y: f32) -> f32 { x.rem(y) }
				const C: f64 = 5.0 % 2.0;
			"});
		// Constant bodies are checked before function bodies.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::MethodNotFound,
		]);
		case.diagnostics()
			.assert_error_saying("the trait bound `f64: Rem` is not satisfied");
	}

	#[test]
	fn match_arms_share_a_type() {
		let case = TestCase::new(indoc! {"
				func f(x: u8) -> u64 { match (x) { 0 => { 1 }, _ => { 2 } } }
				func g(x: u8) -> u8 {
					match (x) { 0 => { return 0 }, _ => { x } }
				}
				func h(x: u8) { local v = match (x) { 0 => { 1 }, _ => { True } }; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
		assert_eq!(case.body_type("f"), "u64");
		assert_eq!(case.body_type("g"), "u8");
	}

	#[test]
	fn every_untyped_arm_takes_a_later_typed_arms_type() {
		// The typed arm meets the first untyped one; the ones between are
		// coerced too, so `300` is held to `u8` like the others.
		let case = TestCase::new(indoc! {"
				func g() -> u8 { 5 }
				func f(x: u32) -> u8 { match (x) { 0 => 1, 1 => 2, _ => g() } }
				func h(x: u32) -> u8 { local v = match (x) { 0 => 1, 1 => 300, _ => g() }; v }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ConstantOutOfRange]);
		case.diagnostics().assert_error_saying(
			"constant `300` cannot be represented as `u8`",
		);
		assert_eq!(case.body_type("f"), "u8");
	}

	#[test]
	fn match_arm_bodies_may_be_expressions() {
		let case = TestCase::new(indoc! {"
				func f(x: u8) -> u8 {
					match (x) {
						0 => 1,
						n => n + 1,
					}
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(case.body_type("f"), "u8");
	}

	#[test]
	fn self_destructures_the_struct_its_impl_is_for() {
		let case = TestCase::new(indoc! {"
				struct W(x: u32, y: u32);
				impl W {
					func head(self: Self) -> u32 { local Self(x, ..) = self; x }
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.member_shape("head"),
			"(block (local (W x#1 _) self#0) => x#1)"
		);
	}

	#[test]
	fn a_match_must_cover_every_value() {
		let case = TestCase::new(indoc! {"
				enum Dir(value: u8) { North = 0, East, South, West }
				struct P(x: Bool, y: Bool);
				func a(d: Dir) -> u8 {
					match (d) { Dir::North => { 0 }, Dir::East => { 1 } }
				}
				func b(d: Dir) -> u8 {
					match (d) {
						Dir::North | Dir::East => { 0 },
						Dir::South | Dir::West => { 1 },
					}
				}
				func c(x: Bool, d: Dir) {
					match (x, d) { (const True, _) => {}, (_, Dir::North) => {} }
				}
				func i(x: u8) -> u8 { match (x) { 0 => { 0 }, 1 => { 1 } } }
				func s(p: P) {
					match (p) { P(const True, _) => {}, P(const False, const True) => {} }
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::NonExhaustiveMatch,
			DiagnosticCode::NonExhaustiveMatch,
			DiagnosticCode::NonExhaustiveMatch,
			DiagnosticCode::NonExhaustiveMatch,
		]);
		case.diagnostics().assert_error_saying(
			"non-exhaustive match: patterns `Dir::South` and `Dir::West` not \
			 covered",
		);
		case.diagnostics().assert_error_saying(
			"non-exhaustive match: patterns `(Bool::False, Dir::East)`, \
			 `(Bool::False, Dir::South)` and `(Bool::False, Dir::West)` not \
			 covered",
		);
		case.diagnostics().assert_error_saying(
			"non-exhaustive match: pattern `_` not covered",
		);
		case.diagnostics().assert_error_saying(
			"non-exhaustive match: pattern `P(Bool::False, Bool::False)` not \
			 covered",
		);
	}

	#[test]
	fn an_arm_the_arms_before_it_cover_is_unreachable() {
		let case = TestCase::new(indoc! {"
				const ZERO: u8 = 0;
				func u(x: u8) { match (x) { _ => {}, 0 => {} } }
				func v(b: Bool) {
					match (b) { const True => {}, const False => {}, _ => {} }
				}
				func w(x: u8) { match (x) { 0 | 1 => {}, 1 => {}, _ => {} } }
				func z(x: u8) { match (x) { const ZERO => {}, 0 => {}, _ => {} } }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::UnreachableMatchArm,
			DiagnosticCode::UnreachableMatchArm,
		]);
		case.diagnostics()
			.assert_warning(DiagnosticCode::UnreachableMatchArm);
	}

	#[test]
	fn a_constant_counts_by_its_value_unless_it_is_abstract() {
		let case = TestCase::new(indoc! {"
				enum Dir(value: u8) { North = 0, East, South }
				const N: Dir = Dir::North;
				trait Lim { const MAX: u8; }
				func k(d: Dir) {
					match (d) { const N => {}, Dir::East | Dir::South => {} }
				}
				func l<T: Lim>(x: u8) { match (x) { T::MAX => {} } }
				func m<T: Lim>(x: u8) { match (x) { T::MAX => {}, _ => {} } }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::NonExhaustiveMatch]);
		case.diagnostics().assert_error_saying(
			"non-exhaustive match: pattern `_` not covered",
		);
	}

	#[test]
	fn a_match_with_a_failed_pattern_is_not_checked_for_coverage() {
		let case =
			TestCase::new("func f(x: u8) { match (x) { const nope => {} } }");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
	}

	#[test]
	fn a_type_that_fails_to_normalize_is_not_reported_as_a_mismatch() {
		// The constant, the loop and the member each own their report; what
		// they poison is not compared with anything.
		let cases = [
			(
				"memory heap: u32;
				const BAD: u32 = 1 / 0;
				func f(a: heap::*[u8; BAD]) { local b: heap::*[u8; 4] = a; }",
				DiagnosticCode::ConstEvaluationFailed,
			),
			(
				"memory heap: u32;
				const A: u32 = B;
				const B: u32 = A;
				func f(a: heap::*[u8; A]) { local b: heap::*[u8; 4] = a; }",
				DiagnosticCode::CyclicConstant,
			),
			(
				"trait Tr { type Item; }
				struct P();
				impl P: Tr { type Item = <P as Tr>::Item; }
				func f(a: <P as Tr>::Item) { local b: u8 = a; }",
				DiagnosticCode::CyclicAssociatedType,
			),
		];
		for (source, owner) in cases {
			let case = TestCase::new(source);
			case.diagnostics().assert_codes(&[owner]);
		}
	}

	#[test]
	fn slices_and_arrays_have_the_slice_traits() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func f(s: heap::*[u8], a: heap::*[u16; 4]) {
					local n: u32 = s.len();
					local k: u32 = <[u16; 4] as Array>::LEN;
					local &t: heap::*[u16] = a.as_slice();
					local v: <[u8] as Slice>::Value = 5;
					local &w: heap::*u8 = s.last();
					local &u: heap::*[u16] = a.as_slice();
				}
				func g<M: Memory, T>(s: M::*[T]) -> M::Size { s.len() - 1 }
				func h<M: Memory, S: Slice>(&s: M::*S) -> &{s} M::*S::Value { s.first() }
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block \
			 (local n#2 (abstract len<[u8], heap> (& s))) \
			 (local k#3 (abstract LEN<[u16; 4]>)) \
			 (local t#4 (& (abstract as_slice<[u16; 4], heap> (& a)))) \
			 (local v#5 5) \
			 (local w#6 (& (abstract last<[u8], heap> (& s)))) \
			 (local u#7 (& (abstract as_slice<[u16; 4], heap> (& a)))))"
		);
	}

	#[test]
	fn pointers_have_the_pointer_trait() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Is<
					P: ptr::Pointer::{ Memory == M, Pointee == T },
					M: Memory,
					T,
				>();
				struct Needs<P: ptr::Pointer>();
				func concrete(a: Is<heap::*u8, heap, u8>, b: Is<heap::*(u8, u64), heap, (u8, u64)>) {}
				func generic<M: Memory, T>(p: Is<M::*T, M, T>) {}
				func pointee<M: Memory, T: StackValue>(x: <M::*T as ptr::Pointer>::Pointee) -> T { x }
				func size<P: ptr::Pointer>(n: <P::Memory as Memory>::Size) {}
				func element<M: Memory, S: Slice>(&p: M::*<M::*S as ptr::Pointer>::Pointee) -> &{p} M::*S::Value { p[0].& }
				func not_pointers(a: Needs<u32>, b: Needs<(heap::*u8, u8)>) {}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn pointer_metadata_keeps_recursive_slice_equalities_rigid() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				trait Tr { type Item; }
				func direct<T: Tr::{ Item == [T::Item] }>(
					p: heap::*T::Item,
				) -> <heap::*T::Item as ptr::Pointer>::Metadata {
					ptr::metadata(&p)
				}
				func mutual<
					T: Tr::{ Item == [U::Item] },
					U: Tr::{ Item == [T::Item] },
				>(p: heap::*T::Item) -> heap::*T::Item { intrinsics::transmute(p) }
				func nested<T: Tr::{ Item == [[T::Item]] }>(
					p: heap::*[T::Item],
				) -> <heap::*[T::Item] as ptr::Pointer>::Metadata {
					ptr::metadata(&p)
				}
				func not_thin<T: Tr::{ Item == [T::Item] }>(
					p: heap::*T::Item,
				) -> u32 { intrinsics::transmute(p) }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
	}

	#[test]
	fn a_pointer_carries_its_pointee_counts_as_metadata() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Is<P: ptr::Pointer::{ Metadata == X }, X: StackValue>();
				func concrete(
					a: Is<heap::*u8, ()>,
					b: Is<heap::*[u8], (u32, ())>,
					c: Is<heap::*[u8; 4], ()>,
					d: Is<heap::*[[u16]], (u32, (u32, ()))>,
					e: Is<heap::*heap::*[u8], ()>,
				) {}
				func abstract_memory<M: Memory>(a: Is<M::*[u8], (M::Size, ())>, b: Is<M::*u8, ()>) {}
				func any_element<M: Memory, T>(
					a: Is<M::*[T], (M::Size, <M::*T as ptr::Pointer>::Metadata)>,
				) {}
				func thin<M: Memory, T: Sized, A: Array + Sized>(
					a: Is<M::*T, ()>,
					b: Is<M::*A, ()>,
				) {}
				func unknown<M: Memory, T>(x: <M::*T as ptr::Pointer>::Metadata) -> () { x }
				func rigid<M: Memory, S: Slice>(
					x: <M::*S as ptr::Pointer>::Metadata,
				) -> <M::*S as ptr::Pointer>::Metadata {
					x
				}
				func not_thin<M: Memory, S: Slice>(x: <M::*S as ptr::Pointer>::Metadata) -> () { x }
			"});
		// Neither an unbounded `T` nor a `Slice` that may not be an array is
		// known to be thin.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	/// One part per field in declaration order, `()` for a sized one; a
	/// pointer whose parts are all `()` is thin. A slice pairs its length
	/// with its element's metadata, `()` included.
	#[test]
	fn a_pointer_to_a_struct_carries_its_fields_metadata() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Is<P: ptr::Pointer::{ Metadata == X }, X: StackValue>();
				struct String(bytes: [u8]);
				struct Message(header: u32, payload: [u8], checksum: [u8]);
				struct Image(pixels: [[u8]], palette: [u32]);
				struct Doc(title: String, body: Message);
				struct Point(x: u32, y: u32);
				func concrete(
					a: Is<heap::*String, (u32, ())>,
					b: Is<heap::*Message, ((), (u32, ()), (u32, ()))>,
					c: Is<heap::*Image, ((u32, (u32, ())), (u32, ()))>,
					d: Is<heap::*Doc, ((u32, ()), ((), (u32, ()), (u32, ())))>,
					e: Is<heap::*Point, ()>,
					f: Is<heap::*(u32, [u8]), ((), (u32, ()))>,
					g: Is<heap::*[String; 3], (u32, ())>,
					h: Is<heap::*[Point], (u32, ())>,
				) {}
				func abstract_memory<M: Memory>(
					a: Is<M::*Message, ((), (M::Size, ()), (M::Size, ()))>,
				) {}
			"});
		case.diagnostics().assert_none();
	}

	/// A field's part stays where it is whatever another field's type is, so
	/// a struct over a sized parameter is known, and over an unknown one is
	/// rigid rather than thin.
	#[test]
	fn a_struct_over_a_parameter_is_known_only_when_its_fields_are() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Is<P: ptr::Pointer::{ Metadata == X }, X: StackValue>();
				struct Tagged<T>(value: T, name: [u8]);
				struct Wrap<T>(value: T);
				func sized<M: Memory, T: Sized>(
					a: Is<M::*Tagged<T>, ((), (M::Size, ()))>,
					b: Is<M::*Wrap<T>, ()>,
				) {}
				func substituted(a: Is<heap::*Tagged<[u8]>, ((u32, ()), (u32, ()))>) {}
				func unknown<M: Memory, T>(x: <M::*Wrap<T> as ptr::Pointer>::Metadata) -> () {
					x
				}
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::TypeMistmatch]);
	}

	/// A place through a pointer to an unsized struct is formed, since its
	/// bytes are laid out over the pointer's counts; only loading the whole
	/// is refused, naming the field that makes it no value.
	#[test]
	fn an_unsized_struct_is_reached_through_its_fields_and_never_loaded() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Message(header: u32, payload: [u8]);
				func fields(&p: heap::*Message) -> &{p} (u32, u8, heap::*[u8]) {
					(p.header, p.payload[0], p.*.payload.&)
				}
				func whole(p: heap::*Message) { local m = p.*; }
				func unknown<M: Memory, T>(p: M::*T) { local x = p.*.&; }
			"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		diagnostics.assert_error_saying(
			"the trait bound `Message: StackValue` is not satisfied",
		);
	}

	/// A struct whose one unsized field is first is held as that field, so a
	/// pointer to it converts into one to the field.
	#[test]
	fn a_pointer_to_a_wrapper_is_held_as_one_to_its_field() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct String(bytes: [u8]);
				struct Message(header: u32, payload: [u8]);
				func into_bytes<M: Memory>(s: M::*String) -> M::*[u8] { intrinsics::transmute(s) }
				func held(s: heap::*Message) -> (u32, u32) { intrinsics::transmute(s) }
				func counts(
					m: <heap::*Message as ptr::Pointer>::Metadata,
				) -> <<heap::*Message as ptr::Pointer>::Metadata as StackValue>::Flat {
					intrinsics::transmute(m)
				}
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_pointer_is_held_as_its_address_and_metadata() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Needs<V: StackValue>();
				func nested(p: heap::*[[u8]]) -> (u32, u32, u32) { intrinsics::transmute(p) }
				func shared<M: Memory, S: Slice>(p: M::*S) -> M::*S { intrinsics::transmute(p) }
				func held<M: Memory, S: Slice>(a: Needs<M::*S>, b: Needs<(M::*S, u8)>) {}
				func not_thin<M: Memory, S: Slice>(p: M::*S) -> M::Size { intrinsics::transmute(p) }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
	}

	#[test]
	fn a_pointer_is_built_from_and_taken_apart_into_its_parts() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func slice(address: u32, len: u32) -> heap::*[u8] {
					ptr::from_raw_parts(address, (len, ()))
				}
				func value(address: u32) -> heap::*u64 { ptr::from_raw_parts(address, ()) }
				func len(s: heap::*[u8]) -> u32 {
					local (len, _) = ptr::metadata(&s);
					len
				}
				func start(s: heap::*[u8]) -> u32 { ptr::address(&s) }
				func generic_address<M: Memory, T>(p: M::*T) -> M::Size { ptr::address(&p) }
				func thin(p: heap::*[u8; 4]) -> () { ptr::metadata(&p) }
				func generic_len<M: Memory, T>(s: M::*[T]) -> M::Size {
					local (len, _) = ptr::metadata(&s);
					len
				}
				func grid(at: u32, rows: u32, cols: u32) -> heap::*[[u8]] {
					ptr::from_flat_parts(at, (rows, cols))
				}
				func shape(g: heap::*[[u8]]) -> (u32, u32) { ptr::flat_metadata(&g) }
				func generic_flat<M: Memory, T>(s: M::*[T]) -> M::Size {
					local (len, _) = ptr::flat_metadata(&s);
					len
				}
				func rebuild<P: ptr::Pointer>(p: P, at: <P::Memory as Memory>::Size) -> P {
					ptr::from_raw_parts::<P>(at, ptr::metadata(&p))
				}
				func round_trip<P: ptr::Pointer>(p: P) -> P { ptr::from_raw_parts(ptr::address(&p), ptr::metadata(&p)) }
				func passed<P: ptr::Pointer>(p: P) -> P { intrinsics::transmute(p) }
				func no_length(address: u32) -> heap::*[u8] { ptr::from_raw_parts(address, ()) }
			"});
		// A generic element's metadata has no flat form yet: whether it is
		// `()` decides what flattening drops. The structured one has its
		// length first.
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
		]);
	}

	/// The message states the equality with the use's arguments; the label
	/// says what its sides reduce to.
	#[test]
	fn an_equality_mismatch_states_the_equality_and_shows_the_values() {
		let case = TestCase::new(indoc! {"
				trait Container { type Item; }
				struct Bytes(); impl Bytes: Container { type Item = u8; }
				struct Words(); impl Words: Container { type Item = u16; }
				func same<A: Container, B: Container::{ Item == A::Item }>() {}
				func pair() { same::<A = Bytes, B = Words>(); }
				func widen(x: u32) -> u64 { intrinsics::transmute(x) }
			"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::AssocTypeEqualityMismatch,
			DiagnosticCode::AssocTypeEqualityMismatch,
		]);
		diagnostics.assert_error_saying(
			"type mismatch resolving \
			 `<Words as Container>::Item == <Bytes as Container>::Item`",
		);
		diagnostics.assert_error_saying(
			"type mismatch resolving \
			 `<u64 as StackValue>::Repr == <u32 as StackValue>::Repr`",
		);
		let rendered = diagnostics.render();
		assert!(
			rendered.contains("expected `u8`, found `u16`"),
			"{rendered}"
		);
		assert!(
			rendered.contains("expected `i32`, found `i64`"),
			"{rendered}"
		);
	}

	/// core is the last place a name is looked up, so the program's own items
	/// shadow its: `address(5)` calls the program's `address`, not core's.
	#[test]
	fn a_program_item_shadows_the_core_prelude() {
		let case = TestCase::new(indoc! {"
				struct Layout();
				func trap() {}
				func address(x: u32) -> u32 { x }
				func f() -> u32 { address(5) }
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_value_is_a_stack_value() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				type R = [u8];
				struct S(x: [u8; 4]);
				func f(x: [u8]) {}
				func g() -> R { trap() }
				func h(t: ([u8], u8), c: func([u16; 2]) -> u8) {}
				func k<M: Memory, T: Slice>(t: T, ok: M::*T) {}
				func l(p: heap::*[u8]) { local v: [u8; 2] = trap(); }
				func m<M: Memory, T>(t: T, p: M::*[T], q: M::*[T; 3], r: ([u8])) {}
				func n() -> S { trap() }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics().assert_error_saying(
			"`[u8]` is a slice, which Wasm cannot hold on the stack; hold a \
			 pointer to it instead: `M::*[u8]`",
		);
		case.diagnostics().assert_error_saying(
			"`T` is not known to be a `StackValue`; require `T: StackValue`",
		);
		case.diagnostics().assert_error_saying(
			"the trait bound `S: StackValue` is not satisfied",
		);
	}

	/// The bound is stated as the parameter's scope reads it: through its
	/// only bound declaring the member, or qualified when two do.
	#[test]
	fn a_stack_value_bound_names_a_member_as_its_scope_resolves_it() {
		let case = TestCase::new(indoc! {"
				trait Memory { type Size; }
				trait Table { type Size; }
				func one<M: Memory>(size: M::Size) {}
				func both<M: Memory + Table>(size: <M as Memory>::Size) {}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics().assert_error_saying(
			"the trait bound `M::Size: StackValue` is not satisfied",
		);
		case.diagnostics().assert_error_saying(
			"the trait bound `<M as Memory>::Size: StackValue` is not satisfied",
		);
	}

	/// A field, a tuple's element and a type argument need nothing: what holds
	/// them by value states what it needs.
	#[test]
	fn a_type_argument_may_be_a_slice() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Box<T>(p: heap::*T);
				struct Header(len: u32, data: [u8; 16]);
				func id<M: Memory, T>(p: M::*T) -> M::*T { p }
				func len<M: Memory, S: Slice>(p: M::*S) -> M::Size { p.len() }
				func of_array<A: Array>() {}
				func value<T: StackValue>() {}
				func f(s: heap::*[u8], b: Box<[u8]>, h: heap::*Header) {
					local p = id(s);
					local n = len(s);
					local b: Box<[u8]> = Box(b.p);
					of_array::<A = [u8; 2]>();
					of_array::<A = [u8]>();
					value::<T = [u8]>();
					local z = Layout::<Mem = heap>::of::<T = [u8]>();
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn slice_subslice_typecheck() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func ok(
					ro: heap::*[u32],
					rw: heap::*[u32],
					arr_ro: heap::*[u16; 4],
					arr_rw: heap::*[u16; 4],
				) {
					local &s1: heap::*[u32] = ro.subslice(1, 2);
					local &s2: heap::*[u32] = rw.subslice(0, 1);
					local &s3: heap::*[u32] = rw.subslice(1, 2);
					local &a1: heap::*[u16] = arr_ro.subslice(1, 2);
					local &a2: heap::*[u16] = arr_rw.subslice(1, 2);
					_ = (s1, s2, s3, a1, a2);
				}
			"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_load_reads_a_stack_value() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func f<M: Memory, T>(p: M::*T) { local x = p.*; }
				func g<M: Memory, T: Copy + Sized>(p: M::*T) -> T { p.* }
				func h(p: heap::*[u8; 2]) { local x = p.*; }
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	/// An abstract pointee is thin when it is `Sized`; otherwise its pointer's
	/// metadata is unknown.
	#[test]
	fn a_pointer_to_an_unbounded_parameter_may_be_fat() {
		let case = TestCase::new(indoc! {"
				func thin<M: Memory, T: Sized>(p: M::*T) -> M::Size {
					intrinsics::transmute(p)
				}
				func fat<M: Memory, T>(p: M::*T) -> M::Size { intrinsics::transmute(p) }
				func any<M: Memory, T>(p: M::*T) -> M::*T { p }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
	}

	#[test]
	fn a_literal_is_data_its_context_places() {
		let case = TestCase::new(indoc! {r#"
				memory heap: u32;
				const GREETING: [u8; 5] = "hello";
				const SHORT: heap::*[u8; 4] = GREETING;
				const WORDS: heap::*[u16] = GREETING;
				func f() {
					local s: heap::*[u8] = GREETING;
					local t: heap::*[u8; _] = "abc";
					local u = "abc";
					local v = GREETING;
					local w = "a" + "b";
				}
			"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ArraySizeMismatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		case.diagnostics().assert_error_saying(
			"this constant holds 5 elements, but `heap::*[u8; 4]` holds 4",
		);
		case.diagnostics()
			.assert_error_saying("cannot apply `+` to a string literal");
		assert_eq!(
			case.shape("f"),
			"(block \
			 (local s#0 GREETING) \
			 (local t#1 \"abc\") \
			 (local u#2 \"abc\") \
			 (local v#3 GREETING) \
			 (local w#4 error))"
		);
	}

	#[test]
	fn an_element_is_a_place_in_the_slice() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func f(s: heap::*[u8], a: heap::*[u16; 4], m: heap::*[heap::*[u8]]) {
					local e: u8 = s[0];
					a[1] = 5;
					a[2] += 1;
					local &r: heap::*u8 = m[0][1].&;
				}
				func g<M: Memory, S: Slice::{ Value: Copy }>(
					s: M::*S,
					i: M::Size,
				) -> S::Value {
					s[i]
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block \
			 (local e#3 (load ([] (* s#0) 0))) \
			 (store ([] (* a#1) 1) 5) \
			 (store += ([] (* a#1) 2) 1) \
			 (local r#4 (.& ([] (* (load ([] (* m#2) 0))) 1))))"
		);
		assert_eq!(case.shape("g"), "(block => (load ([] (* s#0) i#1)))");
	}

	/// An array place is indexed where it is, as a struct place's field is
	/// read: `h.data[i]` through the pointer `h`, writable when `h` is
	/// exclusive. `s.*[i]` is the same element as `s[i]`.
	#[test]
	fn an_array_place_is_indexed_in_place() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct Header(len: u32, mut data: [u8; 4]);
				func f(h: heap::*Header, s: heap::*[u8], m: heap::*[[u8; 2]]) {
					h.data[1] = 5;
					local a: u8 = s.*[0];
					local b: u8 = m[1][0];
				}
				func k(h: heap::*Header) { local x = h.len[0]; }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CannotIndex]);
		assert_eq!(
			case.shape("f"),
			"(block \
			 (store ([] (. (* h#0) data) 1) 5) \
			 (local a#3 (load ([] (* s#1) 0))) \
			 (local b#4 (load ([] ([] (* m#2) 1) 0))))"
		);
	}

	#[test]
	fn only_a_slice_or_an_array_is_indexed() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				func f(ps: heap::*heap::*[u8], o: Ordering) {
					local a: u8 = ps[0];
					local b: u8 = o[0];
					local c: u8 = 7[0];
				}
			"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::CannotIndex,
			DiagnosticCode::CannotIndex,
			DiagnosticCode::TypeAnnotationRequired,
		]);
		case.diagnostics().assert_error_saying(
			"dereference the outer one first, as `x.*[i]`",
		);
	}

	#[test]
	fn a_field_is_reached_through_one_pointer() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct P(mut x: u32, next: heap::*P);
				func f(p: heap::*P) {
					local x: u32 = p.x;
					p.x = 3;
					local y: u32 = p.next.x;
					local z: u32 = p.*.x;
				}
				func g(pp: heap::*heap::*P) -> u32 { pp.x }
			"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnknownStructField]);
		case.diagnostics().assert_error_saying("as `p.*.field`");
		assert_eq!(
			case.shape("f"),
			"(block \
			 (local x#1 (load (. (* p#0) x))) \
			 (store (. (* p#0) x) 3) \
			 (local y#2 (load (. (* (load (. (* p#0) next))) x))) \
			 (local z#3 (load (. (* p#0) x))))"
		);
	}

	#[test]
	fn a_field_through_a_pointer_is_a_place() {
		let case = TestCase::new(indoc! {"
				memory heap: u32;
				struct P(mut x: u32, next: heap::*P);
				func f(p: heap::*P, s: heap::*[heap::*P], v: heap::*[P]) {
					p.x += 1;
					local &r: heap::*u32 = p.x.&;
					local a: u32 = (p.*).x;
					local b: u32 = s[0].x;
					local c: u32 = v[0].x;
				}
			"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.shape("f"),
			"(block \
			 (store += (. (* p#0) x) 1) \
			 (local r#3 (.& (. (* p#0) x))) \
			 (local a#4 (load (. (* p#0) x))) \
			 (local b#5 (load (. (* (load ([] (* s#1) 0))) x))) \
			 (local c#6 (load (. ([] (* v#2) 0) x))))"
		);
	}

	// ── Unfinished member accesses and paths ────────────────────────────
	//
	// The parser keeps `x.` and `a::` with the error symbol for the missing
	// name (`PathSegment::missing`) and reports it once. Checking builds the
	// object or the path's prefix and selects nothing for the name, without
	// a second report, and goes on with the rest of the body.

	/// Exactly `parsed` from the parser, and nothing from checking.
	fn assert_recovered(source: &str, parsed: &[DiagnosticCode]) {
		let (case, parser) = TestCase::recovered(source);
		DiagnosticView::new("parse", &parser, &case.files).assert_codes(parsed);
		case.diagnostics().assert_none();
	}

	#[test]
	fn a_missing_function_result_is_reported_once() {
		for source in [
			"func f() -> {}",
			"func f() -> { 1 }",
			"struct S(); impl S { pub func f(self: Self) -> { self } }",
			"trait Tr: StackValue { func f(self: Self) -> ; }",
			"trait Tr: StackValue { func f(self: Self) -> { self } }",
		] {
			assert_recovered(source, &[DiagnosticCode::UnexpectedToken]);
		}
	}

	#[test]
	fn checking_continues_after_a_missing_function_result() {
		let (case, parser) = TestCase::recovered(
			"func f() -> { missing() }\nfunc g() { also_missing() }",
		);
		DiagnosticView::new("parse", &parser, &case.files)
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::UndeclaredIdentifier,
		]);
	}

	#[test]
	fn a_missing_impl_target_or_trait_is_reported_once() {
		for (source, parsed) in [
			(
				"trait Show {} struct P(); impl P: {}",
				DiagnosticCode::UnexpectedToken,
			),
			(
				"trait Show {} struct P(); impl P: ;",
				DiagnosticCode::UnexpectedToken,
			),
			(
				"trait Show {} struct P(); impl P:\nfunc f() {}",
				DiagnosticCode::UnexpectedToken,
			),
			(
				"trait Show { type A; } struct P();\nimpl P: { type A = u8; func f(x: u8) -> u8 { x } }",
				DiagnosticCode::UnexpectedToken,
			),
			("struct P(); impl<T> P: {}", DiagnosticCode::UnexpectedToken),
			("struct P(); impl {}", DiagnosticCode::UnexpectedToken),
			(
				"trait Show {} impl : Show {}",
				DiagnosticCode::UnexpectedToken,
			),
			(
				"mod names { pub trait Show {} } struct P(); impl P: names:: {}",
				DiagnosticCode::InvalidNamespace,
			),
			(
				"mod names { pub trait Show {} } func f<T: names::>() {}",
				DiagnosticCode::InvalidNamespace,
			),
		] {
			assert_recovered(source, &[parsed]);
		}
	}

	#[test]
	fn checking_continues_after_a_missing_impl_trait() {
		let (case, parser) = TestCase::recovered(
			"struct P();\nimpl P: { func f() { missing() } }\nfunc g() { also_missing() }",
		);
		DiagnosticView::new("parse", &parser, &case.files)
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UndeclaredIdentifier,
			DiagnosticCode::UndeclaredIdentifier,
		]);
	}

	#[test]
	fn a_missing_bound_is_reported_once() {
		for source in [
			"trait X: {}",
			"func f<T: >() {}",
			"typeset X: { u8 }",
			"trait X { type Item: ; }",
			"trait X { type Item: = u8; }",
			"trait Tr { type Item; }\nfunc f<T: Tr::{ Item: }>() {}",
		] {
			assert_recovered(source, &[DiagnosticCode::UnexpectedToken]);
		}
	}

	#[test]
	fn a_missing_member_is_reported_once() {
		let unexpected = &[DiagnosticCode::UnexpectedToken];
		// A struct's field, directly and through a pointer.
		assert_recovered(
			"struct P(x: u32);\nfunc f(p: P) {\n    local a = p.\n}\n",
			unexpected,
		);
		assert_recovered(
			indoc! {"
				memory heap: u32;
				struct P(x: u32);
				func f(p: heap::*P) {
				    local a = p.
				}
			"},
			unexpected,
		);
		// A value with no fields, and a method call.
		assert_recovered(
			"func f() {\n    local a = Ordering::Less;\n    local b = a.\n}\n",
			unexpected,
		);
		assert_recovered(
			"struct P(x: u32);\nfunc f(p: P) {\n    p.(1);\n}\n",
			unexpected,
		);
	}

	/// A value coerced to a type with an error inside it is not reported
	/// again: the error was, where the type is written.
	#[test]
	fn a_type_with_an_error_inside_is_reported_once() {
		let case = TestCase::new(
			"memory heap: u32;\nfunc f() {\n    local a: heap::*[u8; NOPE] = [0; 4];\n}\n",
		);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UndeclaredIdentifier]);
	}

	#[test]
	fn a_missing_path_segment_is_reported_once() {
		let namespace = &[DiagnosticCode::InvalidNamespace];
		let unexpected = &[DiagnosticCode::UnexpectedToken];
		// A value through a type and through a namespace.
		assert_recovered(
			"func f() {\n    local a = Ordering::\n}\n",
			namespace,
		);
		assert_recovered("func f() {\n    local a = core::\n}\n", namespace);
		// A pattern.
		assert_recovered(
			indoc! {"
				func f(o: Ordering) {
				    match (o) {
				        Ordering:: => (),
				        _ => (),
				    }
				}
			"},
			namespace,
		);
		// A type: a local's, a parameter's, a field's (a member of a type).
		assert_recovered(
			"func f() {\n    local a: core:: = 1;\n}\n",
			unexpected,
		);
		assert_recovered("func f(a: core::) {}\n", unexpected);
		assert_recovered("struct S(a: Ordering::);\n", unexpected);
		// A use path, and one whose prefix does not resolve, which is.
		assert_recovered("mod a {}\nuse a::;\n", unexpected);
		assert_recovered(
			"mod a {\n    pub mod b {}\n    pub mod c {}\n}\nuse a::{b::, c::};\n",
			&[
				DiagnosticCode::UnexpectedToken,
				DiagnosticCode::UnexpectedToken,
			],
		);
		let (case, _) = TestCase::recovered("use nowhere::;\n");
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnresolvedImport]);
		// After a trait-qualified root: a value, a type, an array's length.
		let qualified = "trait Tr: StackValue {\n    type Item;\n    func make() -> Self;\n}\n";
		for source in [
			"func f<T: Tr>() {\n    local a = <T as Tr>::\n}\n",
			"func f<T: Tr>(a: <T as Tr>::) {}\n",
			"memory heap: u32;\nfunc f<T: Array>(a: heap::*[u8; <T as Array>::]) {}\n",
		] {
			assert_recovered(&format!("{qualified}{source}"), namespace);
		}
		// An array's length: in a signature, a local's type and a repeat.
		for source in [
			"memory heap: u32;\nfunc f(a: heap::*[u8; ]) {}\n",
			"memory heap: u32;\nfunc f() {\n    local a: heap::*[u8; ] = [0; 4];\n}\n",
			"memory heap: u32;\nfunc f() {\n    local a: heap::*[u8; 4] = [0; ];\n}\n",
		] {
			assert_recovered(source, unexpected);
		}
		// A bound's entry: a constant's name, a type's `=` and its type.
		for source in [
			"func f<T: Array::{ const }>() {}\n",
			"func f<T: Array::{ const, Value == u8 }>() {}\n",
			"func f<M: Memory::{ Size }>() {}\n",
			"func f<M: Memory::{ Size == }>() {}\n",
		] {
			assert_recovered(source, unexpected);
		}
	}

	/// The statement after an unfinished one, and the items after it, are
	/// still checked.
	#[test]
	fn checking_goes_on_after_a_missing_name() {
		let (case, parser) = TestCase::recovered(indoc! {"
			struct P(x: u32);
			func f(p: P) {
			    p.
			    local b: u8 = 300;
			}
			func g() -> u32 { h() }
		"});
		DiagnosticView::new("parse", &parser, &case.files).assert_codes(&[
			DiagnosticCode::UnexpectedToken,
			DiagnosticCode::MissingSemicolon,
		]);
		case.diagnostics().assert_codes(&[
			DiagnosticCode::ConstantOutOfRange,
			DiagnosticCode::UndeclaredIdentifier,
		]);
	}

	/// A `local` with no value yet (or no type after its `:`) is a local all
	/// the same: reported by the parser alone, it is declared, so a later
	/// use finds it and says nothing more.
	#[test]
	fn a_local_without_its_value_is_still_declared() {
		let (case, parser) = TestCase::recovered(indoc! {"
			func f() -> u32 {
			    local a: u32
			    local b: = 1;
			    a + b
			}
		"});
		DiagnosticView::new("parse", &parser, &case.files).assert_codes(&[
			DiagnosticCode::MissingLocalInitializer,
			DiagnosticCode::MissingSemicolon,
			DiagnosticCode::UnexpectedToken,
		]);
		case.diagnostics().assert_none();
	}

	/// A parameter whose type is not written yet is still declared: its
	/// uses find it, and its error type says nothing more.
	#[test]
	fn a_parameter_without_its_type_is_still_declared() {
		let (case, parser) = TestCase::recovered(indoc! {"
			func f(x: u32, y: ) -> u32 {
			    x + y
			}
		"});
		DiagnosticView::new("parse", &parser, &case.files)
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		case.diagnostics().assert_none();
	}

	/// A named argument whose value is not written yet still names its
	/// parameter, so the call is checked whole and says nothing more.
	#[test]
	fn a_named_argument_without_its_value_is_silent() {
		let (case, parser) = TestCase::recovered(indoc! {"
			func g(a: u32, b: u32) {}
			func f() {
			    g{ a = , b = 1 };
			}
		"});
		DiagnosticView::new("parse", &parser, &case.files)
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		case.diagnostics().assert_none();
	}

	/// A label not written yet declares nothing and names nothing, and the
	/// checker says nothing about it.
	#[test]
	fn a_label_without_its_name_is_silent() {
		let (case, parser) = TestCase::recovered(indoc! {"
			func f() {
			    block : {
			        loop { break : }
			    }
			}
		"});
		DiagnosticView::new("parse", &parser, &case.files).assert_codes(&[
			DiagnosticCode::UnexpectedToken,
			DiagnosticCode::UnexpectedToken,
		]);
		case.diagnostics().assert_none();
	}

	#[test]
	fn sized_satisfaction_by_type_class() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			enum Color(v: u8) { Red = 0 }
			struct Pair(a: u32, b: u8);
			struct UnsizedSlice(x: u32, tail: [u8]);
			struct WithRef(f: funcref);
			func need<T: Sized>() {}
			func ok<M: Memory, T, S: Sized>() {
				need::<T = u32>();
				need::<T = ()>();
				need::<T = Color>();
				need::<T = Pair>();
				need::<T = (u8, u64)>();
				need::<T = [u16; 4]>();
				need::<T = heap::*[u8]>();
				need::<T = M::*T>();
				need::<T = S>();
			}
			func bad<T>() {
				need::<T = [u8]>();
				need::<T = funcref>();
				need::<T = func(u32) -> u32>();
				need::<T = UnsizedSlice>();
				need::<T = WithRef>();
				need::<T>();
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn sized_representability_rejects_oversized_layout_for_32bit_memory() {
		let case = TestCase::new(indoc! {"
			memory heap32: u32;
			memory heap64: u64;
			const BIG: int = 1 << 33;
			func ok() -> Layout<heap64> {
				Layout::<Mem = heap64>::of::<T = [u8; BIG]>()
			}
			func too_big() -> Layout<heap32> {
				Layout::<Mem = heap32>::of::<T = [u8; BIG]>()
			}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
	}

	#[test]
	fn layout_cycle_through_sized_size_is_a_constant_cycle() {
		let case = TestCase::new(indoc! {"
			struct A(x: [u8; <A as Sized>::SIZE]);
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicConstant]);
	}

	#[test]
	fn generic_struct_layout_cycle_is_a_constant_cycle() {
		let case = TestCase::new(indoc! {"
			struct A<T>(x: [u8; <A<T> as Sized>::SIZE]);
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicConstant]);
	}

	#[test]
	fn const_layout_cycle_reports_on_user_const() {
		let case = TestCase::new(indoc! {"
			const N: int = <[u8; N] as Sized>::SIZE;
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::CyclicConstant]);
		let rendered = diagnostics.render();
		assert!(
			rendered.contains("evaluating constant `N`"),
			"expected cycle owner to be `N`, got:\n{rendered}"
		);
	}

	#[test]
	fn dereferencing_unsized_or_funcref_pointer_requires_sized() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			struct WithRef(f: funcref);
			func deref_ref(p: heap::*funcref) -> funcref { p.* }
			func field_ref(p: heap::*WithRef) -> funcref { p.f }
			func deref_param<M: Memory, T>(p: M::*T) { local _ = p.*; }
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::TraitBoundViolation,
		]);
		let funcref = &case.sema.diagnostics[0];
		assert_eq!(
			funcref.message,
			"the trait bound `funcref: Sized` is not satisfied"
		);
		assert_eq!(
			funcref.labels[0].message,
			"required to access it in linear memory"
		);
		assert_eq!(funcref.notes, ["`funcref` has no size in linear memory"]);
		assert_eq!(
			case.sema.diagnostics[2].notes,
			["`T` is not known to be `Sized`; require `T: Sized`"]
		);
	}

	#[test]
	fn unqualified_sized_or_stack_value_member_suggests_qualification() {
		let case = TestCase::new(indoc! {"
			struct Pair(a: u32, b: u8);
			func bad_size() -> u32 { Pair::SIZE }
			func bad_repr(x: Pair::Repr) {}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::NotATraitMember,
			DiagnosticCode::MethodNotFound,
		]);
		let rendered = diagnostics.render();
		assert!(
			rendered.contains("qualify it as `<Pair as Sized>::SIZE`"),
			"expected Sized qualification note, got:\n{rendered}"
		);
		assert!(
			rendered.contains("qualify it as `<Pair as StackValue>::Repr`"),
			"expected StackValue qualification note, got:\n{rendered}"
		);
	}

	/// Past `<T as Trait>::Assoc`, a member is selected through the bounds
	/// `Assoc` declares, as in a type: not one only its value has, and each
	/// segment before the last must be a type.
	#[test]
	fn a_path_past_a_trait_qualified_member_names_members_of_its_bounds() {
		let case = TestCase::new(indoc! {"
			trait Container { type Item; const N: u32; }
			struct Counter();
			impl Counter { func new() -> Self { Counter() } }
			struct Bag();
			impl Bag: Container { type Item = Counter; const N: u32 = 1; }
			func missing() -> u32 { <Bag as Container>::Item::nope() }
			func inherent() { <Bag as Container>::Item::new(); }
			func past_constant() -> u32 { <Bag as Container>::N::more }
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::NotATraitMember,
			DiagnosticCode::TypeMemberNeedsQualification,
			DiagnosticCode::NotAType,
		]);
		diagnostics.assert_error_saying(
			"`new` is not selected through `<Bag as Container>::Item`",
		);
		diagnostics.assert_error_saying("no member named `nope`");
		diagnostics.assert_error_saying(
			"expected type, found associated constant `N`",
		);
	}

	#[test]
	fn value_position_reports_wrong_kind_for_type_only_declarations() {
		let case = TestCase::new(indoc! {"
			trait T {}
			mod m {}
			type Alias = i32;
			func f<U>() {
				local _ = T;
				local _ = m;
				local _ = Alias;
				local _ = U;
			}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::StructUsedAsValue,
		]);
		diagnostics.assert_error_saying("expected a value, found trait `T`");
		diagnostics.assert_error_labeled("`T` is the trait declared here");
		diagnostics.assert_error_saying("expected a value, found module `m`");
		diagnostics
			.assert_error_saying("expected a value, found type alias `Alias`");
		diagnostics
			.assert_error_saying("expected a value, found type parameter `U`");
	}

	#[test]
	fn a_local_does_not_shadow_a_module_or_type_in_a_qualified_path() {
		let case = TestCase::new(indoc! {"
			mod url {
				pub const BASE: i32 = 1;
				pub func parse() -> i32 { 1 }
				pub func encode(x: i32) -> i32 { x }
			}
			struct S();
			impl S {
				pub func make() -> i32 { 2 }
			}
			func f() -> i32 {
				local url = url::parse();
				local a = url::encode(url) + url::BASE;
				local S: i32 = 3;
				a + S::make() + S
			}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn member_positions_report_wrong_member_kind() {
		let case = TestCase::new(indoc! {"
			trait Tr {
				type Item;
				const N: u32;
			}
			struct S();
			impl S {
				pub type Alias = i32;
				pub const C: u32 = 4;
				pub func f() {}
			}
			impl S: Tr {
				type Item = i32;
				const N: u32 = 4;
			}
			func bad_type_inherent(x: S::C) {}
			func bad_type_trait<T: Tr>(x: T::N) {}
			func bad_type_qualified(x: <S as Tr>::N) {}
			func bad_value_inherent() { local _ = S::Alias; }
			func bad_value_trait<T: Tr>() { local _ = T::Item; }
			func bad_len_alias(x: [u8; S::Alias]) {}
			func bad_len_func(x: [u8; S::f]) {}
			func bad_len_trait<T: Tr>(x: [u8; T::Item]) {}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::NotAType,
			DiagnosticCode::NotAType,
			DiagnosticCode::NotAType,
			DiagnosticCode::ArrayRepeatCountNotConst,
			DiagnosticCode::ArrayRepeatCountNotConst,
			DiagnosticCode::ArrayRepeatCountNotConst,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::StructUsedAsValue,
		]);
	}

	#[test]
	fn bare_constant_generic_arguments_and_alias_variants() {
		let case = TestCase::new(indoc! {"
			memory heap: u32;
			const SIZE: u32 = 4;
			type Flag = Bool;
			trait HasLen { const LEN: u32; }
			struct S();
			impl S {
				pub const LEN: u32 = 8;
				pub type FlagTy = Bool;
				pub func self_len() -> u32 { take::<N = Self::LEN>() }
			}
			impl S: HasLen { const LEN: u32 = 16; }
			struct Buf<const N: u32>(data: heap::*[u8; N]);
			func take<const N: u32>() -> u32 { N }
			func flag<const F: Bool>() -> Bool { F }
			func from_trait<T: HasLen>() -> u32 {
				take::<N = T::LEN>() + take::<N = <T as HasLen>::LEN>()
			}
			func sized_len<T: Sized::{ const SIZE: u32 }>() -> u32 {
				take::<N = <T as Sized>::SIZE>()
			}
			func arrays(
				c: Buf<SIZE>,
				d: Buf<S::LEN>,
				e: Buf<<S as HasLen>::LEN>,
				f: Buf<<S>::LEN>,
			) -> u32 {
				let_use(c, d, e, f);
				_ = flag::<F = True>();
				_ = flag::<F = Bool::True>();
				_ = flag::<F = Flag::True>();
				_ = flag::<F = S::FlagTy::False>();
				from_trait::<T = S>()
					+ S::self_len()
					+ sized_len::<T = u32>()
					+ take::<N = <u32 as Sized>::SIZE>()
			}
			func let_use(
				c: Buf<4>,
				d: Buf<8>,
				e: Buf<16>,
				f: Buf<8>,
			) {}
		"});
		case.diagnostics().assert_none();

		// Without a representability clause, `<T as Sized>::SIZE` cannot be
		// passed to a `u32` constant parameter.
		let bad = TestCase::new(indoc! {"
			func take<const N: u32>() -> u32 { N }
			func unguarded<T: Sized>() -> u32 { take::<N = <T as Sized>::SIZE>() }
		"});
		bad.diagnostics()
			.assert_codes(&[DiagnosticCode::UnrepresentableConstant]);
	}

	#[test]
	fn constructors_and_patterns_through_free_and_inherent_aliases() {
		let case = TestCase::new(indoc! {"
			struct Point(x: i32, y: i32);
			struct Pair<A, B>(first: A, second: B);
			enum Code(pub v: i32) { Ok = 0, Err = 1 }

			type FP = Point;
			type IntPair<T> = Pair<i32, T>;
			type FC = Code;

			struct Holder();
			impl Holder {
				pub type P = Point;
				pub type C = Code;
				pub func roundtrip(x: i32, y: i32) -> i32 {
					local p = Self::P(x, y);
					local Self::P(a, b) = p;
					local q = Self::P{ x = a, y = b };
					local Self::P{ x as c, y as d } = q;
					c + d
				}
			}

			struct Outer();
			struct Mid();
			impl Outer { pub type Next = Mid; }
			impl Mid { pub type Leaf = Point; }

			struct Wrap<T>(v: T);
			impl<T: StackValue> Wrap<T> {
				pub type Doubled = Pair<T, T>;
				pub func dup(x: T, y: T) -> Pair<T, T> {
					local p = Self::Doubled(x, y);
					local Self::Doubled(a, b) = p;
					Pair(a, b)
				}
			}

			trait HasOut { type Out; }
			func via_trait<T: HasOut::{ Out == Point }>(x: i32) -> i32 {
				local p = T::Out(x, x + 1);
				local T::Out(a, b) = p;
				a + b
			}

			func free_alias() -> i32 {
				local p = FP(1, 2);
				local FP(a, b) = p;
				local q = FP{ x = a, y = b };
				local FP{ x, y } = q;
				local r: Pair<i32, u8> = IntPair(x, 3);
				local IntPair(m, n) = r;
				local s = IntPair::<T = u8>(m, n);
				s.first + y
			}

			func inherent_and_chained(c: Code) -> i32 {
				local p = Holder::P(4, 5);
				local Holder::P(a, b) = p;
				local q = Outer::Next::Leaf(a, b);
				local Outer::Next::Leaf(x, y) = q;
				local d = Wrap::<T = i32>::Doubled(x, y);
				local Wrap::<T = i32>::Doubled(u, v) = d;
				local FC(code1) = c;
				local Holder::C(code2) = c;
				u + v + code1 + code2
			}
		"});
		case.diagnostics().assert_none();
	}

	#[test]
	fn constructors_and_patterns_through_aliases_enforce_visibility_and_kinds()
	{
		let case = TestCase::new(indoc! {"
			mod m {
				pub struct Hidden(x: i32);
				pub struct Open(pub x: i32);
				pub enum PrivRepr(v: u8) { A = 0 }

				pub type PubHidden = Hidden;
				type PrivAlias = Open;
				pub type PubEnum = PrivRepr;

				pub struct S();
				impl S {
					pub type Hidden = Hidden;
					type PrivMember = Open;
					pub type EnumAlias = PrivRepr;
					pub type Num = i32;
				}
			}

			struct Point(x: i32);
			type Num = i32;
			struct Wrap<T>(v: T);
			impl<T> Wrap<T> { pub type P = Point; }

			func hidden_fields(h: m::Hidden) {
				_ = m::PubHidden(1);
				local m::PubHidden(_) = h;
				_ = m::S::Hidden(1);
				local m::S::Hidden(_) = h;
			}

			func private_aliases(o: m::Open) {
				_ = m::PrivAlias(1);
				local m::PrivAlias(_) = o;
				_ = m::S::PrivMember(1);
				local m::S::PrivMember(_) = o;
			}

			func enum_errors(e: m::PrivRepr) {
				_ = m::PubEnum(0);
				_ = m::S::EnumAlias(0);
				local m::PubEnum(_) = e;
				local m::S::EnumAlias(_) = e;
			}

			func non_struct_aliases(x: i32) {
				_ = Num(1);
				_ = m::S::Num(1);
				local Num(_) = x;
				local m::S::Num(_) = x;
				match (x) {
					m::S::Num => {},
					_ => {},
				}
			}

			func inferred_receiver(p: Point) {
				_ = Wrap::P(1);
				_ = Wrap::P(1);
				local Wrap::P(_) = p;
			}
		"});
		case.diagnostics().assert_codes(&[
			// hidden_fields: 4 private constructor errors
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
			// private_aliases: 4 private item/member errors
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
			DiagnosticCode::PrivateItem,
			// enum_errors: 2 EnumConstructedFromRepr + 2 PrivateStructField
			DiagnosticCode::EnumConstructedFromRepr,
			DiagnosticCode::EnumConstructedFromRepr,
			DiagnosticCode::PrivateStructField,
			DiagnosticCode::PrivateStructField,
			// non_struct_aliases: 2 StructUsedAsValue + 3 InvalidMatchPattern
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::InvalidMatchPattern,
			DiagnosticCode::InvalidMatchPattern,
			DiagnosticCode::InvalidMatchPattern,
			// inferred_receiver: 3 TypeAnnotationRequired
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeAnnotationRequired,
		]);
	}

	#[test]
	fn self_pattern_destructures_enum_repr_with_visibility() {
		let ok = TestCase::new(indoc! {"
			mod m {
				pub enum Priv(v: u8) { A = 0 }
				pub enum Open(pub v: u8) { A = 0 }
				impl Priv {
					pub func raw(self: Self) -> u8 {
						local Self(x) = self;
						local Self{ v } = self;
						x + v
					}
				}
			}
			impl m::Open {
				func raw(self: Self) -> u8 {
					local Self(x) = self;
					local Self{ v } = self;
					x + v
				}
			}
		"});
		ok.diagnostics().assert_none();

		let bad = TestCase::new(indoc! {"
			mod m {
				pub enum Priv(v: u8) { A = 0 }
			}
			impl m::Priv {
				func raw(self: Self) -> u8 {
					local Self(x) = self;
					x
				}
			}
			func outside(x: i32) {
				local Self(_) = x;
			}
		"});
		bad.diagnostics().assert_codes(&[
			DiagnosticCode::PrivateStructField,
			DiagnosticCode::InvalidMatchPattern,
		]);
	}

	#[test]
	fn associated_constant_infers_receiver_args_and_checks_impl_bounds() {
		let ok = TestCase::new(indoc! {"
			trait Tag: StackValue {}
			impl u32: Tag {}
			struct Wrap<T>(v: u32);
			impl<T: Tag> Wrap<T> {
				pub const EMPTY: Self = Wrap(0);
			}
			func from_expected() -> Wrap<u32> {
				local w: Wrap<u32> = Wrap::EMPTY;
				w
			}
		"});
		ok.diagnostics().assert_none();

		let bad = TestCase::new(indoc! {"
			trait Tag: StackValue {}
			impl u32: Tag {}
			struct Wrap<T>(v: u32);
			impl<T: Tag> Wrap<T> {
				pub const EMPTY: Self = Wrap(0);
				pub const ZERO: u32 = 0;
			}
			func missing_arg() -> u32 { Wrap::ZERO }
			func missing_expected() { _ = Wrap::EMPTY; }
			func violated_bound() -> Wrap<i32> { Wrap::EMPTY }
		"});
		bad.diagnostics().assert_codes(&[
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn inherent_alias_edge_cases_and_rejections() {
		// Accepted edge cases: recursive struct field via pointer alias,
		// projection as alias value, private alias in public signature.
		let ok = TestCase::new(indoc! {"
			memory heap: u32;
			struct Node(next: Node::Ptr);
			impl Node { pub type Ptr = heap::*Node; }

			trait Iter { type Item; }
			struct P<I>(it: I);
			impl<I: Iter> P<I> { pub type Item = I::Item; }
			struct Range();
			impl Range: Iter { type Item = u32; }
			func projected(x: P<Range>::Item) -> u32 { x }

			mod m {
				pub struct S();
				impl S { type Secret = u32; }
				pub func exposed(x: S::Secret) -> u32 { x }
			}
			func uses_exposed() -> u32 { m::exposed(1) }
		"});
		ok.diagnostics().assert_none();

		// Impl target cannot be an associated type (inherent or trait impl).
		for source in [
			"struct A(); struct S(); impl S { type X = A; } impl S::X {}",
			"trait Tr {} struct A(); struct S(); impl S { type X = A; } impl S::X: Tr {}",
		] {
			let case = TestCase::new(source);
			case.diagnostics()
				.assert_codes(&[DiagnosticCode::InvalidImplTarget]);
			case.diagnostics().assert_error_saying(
				"cannot use an associated type as an impl target",
			);
		}

		// Wrap<T>::X with only `impl Wrap<i32>` fails when checking generic code.
		let concrete_only = TestCase::new(indoc! {"
			struct Wrap<T>(v: T);
			impl Wrap<i32> { type X = u8; }
			func bad<T>(x: Wrap<T>::X) {}
		"});
		concrete_only
			.diagnostics()
			.assert_codes(&[DiagnosticCode::NotATraitMember]);

		// Wrap<_>::X in type position is rejected (Infer matches no impl target).
		let infer_receiver = TestCase::new(indoc! {"
			struct Wrap<T>(v: T);
			impl<T> Wrap<T> { type X = T; }
			func bad(x: i32) { local _: Wrap<_>::X = x; }
		"});
		infer_receiver
			.diagnostics()
			.assert_codes(&[DiagnosticCode::NotATraitMember]);

		// Impl bounds on an inherent alias are proven at the use site.
		let bound_at_use = TestCase::new(indoc! {"
			trait Marker {}
			struct Unmarked();
			struct Wrap<T>(v: T);
			impl<T: Marker> Wrap<T> { type X = T; }
			func bad(x: Wrap<Unmarked>::X) {}
		"});
		bound_at_use
			.diagnostics()
			.assert_codes(&[DiagnosticCode::TraitBoundViolation]);

		// A struct field whose inherent alias expands to the struct itself is
		// infinite size.
		let infinite = TestCase::new(indoc! {"
			struct Node(inner: Node::Inner);
			impl Node { type Inner = Node; }
		"});
		infinite
			.diagnostics()
			.assert_codes(&[DiagnosticCode::RecursiveTypeWithoutIndirection]);

		// Impl's bounds naming its own alias is a cycle.
		let impl_cycle = TestCase::new(
			"trait Tr { type A; } struct W<T>(v: T); impl<T: Tr::{ A == W<T>::B }> W<T> { type B = i32; }",
		);
		impl_cycle
			.diagnostics()
			.assert_codes(&[DiagnosticCode::CyclicTypeAlias]);

		// A struct's bounds naming its own alias is resolved cleanly once
		// `StructParams` breaks recursion, or fails if the impl's header
		// depends back on `W`'s bounds.
		let struct_cycle = TestCase::new(
			"trait Tr { type A; } struct W<T: Tr::{ A == W<T>::B }>(v: T); impl<T: Tr::{ A == i32 }> W<T> { type B = i32; }",
		);
		struct_cycle.diagnostics().assert_none();

		// Projection as receiver (`T::Out::X` and `<i32 as Tr>::Out::X`) -> E2075.
		let proj_receiver = TestCase::new(indoc! {"
			struct Wrap<T>(v: T);
			impl<T> Wrap<T> { pub type X = T; }
			trait Tr { type Out; }
			impl i32: Tr { type Out = Wrap<u8>; }
			func generic<T: Tr::{ Out == Wrap<i32> }>(x: T::Out::X) {}
			func concrete(x: <i32 as Tr>::Out::X) {}
		"});
		proj_receiver.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMemberNeedsQualification,
			DiagnosticCode::TypeMemberNeedsQualification,
		]);

		// An inherent `Item` does not satisfy a trait's required `Item`.
		let not_trait = TestCase::new(indoc! {"
			trait Tr { type Item; }
			struct S();
			impl S { type Item = u32; }
			impl S: Tr {}
		"});
		not_trait
			.diagnostics()
			.assert_codes(&[DiagnosticCode::IncompleteTraitImpl]);
	}

	#[test]
	fn array_length_shares_type_path_resolution_and_diagnostics() {
		// Chained trait-qualified path in an array length (`<T as Outer>::Inner::LEN`).
		let chained = TestCase::new(indoc! {"
			memory heap: u32;
			trait HasLen { const LEN: u32; }
			trait Outer { type Inner: HasLen; }
			struct S();
			impl S: HasLen { const LEN: u32 = 4; }
			impl S: Outer { type Inner = S; }
			func take<T: Outer>(x: heap::*[u8; <T as Outer>::Inner::LEN]) {}
			func call(x: heap::*[u8; 4]) { take::<T = S>(x); }
		"});
		chained.diagnostics().assert_none();

		// A private type prefix in an array length is reported once, not twice.
		let private_prefix = TestCase::new(indoc! {"
			memory heap: u32;
			mod m {
				struct Secret();
				impl Secret {
					pub const N: u32 = 4;
				}
			}
			func f(x: heap::*[u8; m::Secret::N]) {}
		"});
		private_prefix
			.diagnostics()
			.assert_codes(&[DiagnosticCode::PrivateItem]);

		// Generic arguments written on constants in array lengths are rejected.
		let bad_args = TestCase::new(indoc! {"
			memory heap: u32;
			const K: u32 = 4;
			enum E(v: u32) { A = 4 }
			type Alias = E;
			trait HasLen { const LEN: u32; }
			func f<const N: u32, T: HasLen>(
				a: heap::*[u8; N::<u32>],
				b: heap::*[u8; K::<u32>],
				c: heap::*[u8; E::A::<u32>],
				d: heap::*[u8; Alias::A::<u32>],
				e: heap::*[u8; <T as HasLen>::LEN::<u32>],
			) {}
		"});
		bad_args.diagnostics().assert_codes(&[
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
	}

	#[test]
	fn type_arguments_do_not_bypass_local_or_generic_param_shadowing() {
		let case = TestCase::new(indoc! {"
			func f<T: StackValue>(x: T) -> T { x }
			func plain(x: i32) -> i32 { x }
			struct Box<T>(v: T);

			func demo<Box, const N: u32>() {
				local f = plain;
				_ = f::<T = i32>(1);
				_ = Box::<T = i32>(2);
				local x: i32 = 5;
				_ = x::<u32>;
				_ = N::<u32>;
			}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::StructUsedAsValue,
			DiagnosticCode::TypeArgumentsNotAllowed,
			DiagnosticCode::TypeArgumentsNotAllowed,
		]);
		diagnostics
			.assert_error_saying("type arguments are not allowed on local `f`");
		diagnostics.assert_error_saying(
			"expected a value, found type parameter `Box`",
		);
		diagnostics
			.assert_error_saying("type arguments are not allowed on local `x`");
		diagnostics.assert_error_saying(
			"type arguments are not allowed on constant parameter `N`",
		);
	}

	#[test]
	fn infer_vars_propagate_across_method_chains_and_sibling_arguments() {
		let case = TestCase::new(indoc! {"
			use core::ptr::RawPtr;

			memory heap: u32;

			struct W<T>(v: T);
			impl<T: StackValue> W<T> {
				func empty() -> Self { loop {} }
				func new(v: T) -> Self { W(v) }
				func push(self: Self, v: T) -> Self { W(v) }
			}

			func pair<T: StackValue>(a: W<T>, b: W<T>) -> (W<T>, W<T>) {
				(a, b)
			}

			func chain(n: u32) -> heap::*u8 {
				RawPtr::from_addr(n).add(1).as_ptr()
			}

			func siblings() -> (W<u8>, W<u8>) {
				pair(W::empty(), W::new(5: u8))
			}

			func across_statements() -> W<u8> {
				local w = W::empty();
				w.push(5: u8)
			}
		"});
		case.diagnostics().assert_none();
		assert_eq!(
			case.locals("across_statements"),
			[("w".into(), "W<u8>".into())]
		);
	}

	#[test]
	fn infer_vars_defer_projection_checks_and_never_learn_through_projections()
	{
		let case = TestCase::new(indoc! {"
			use core::ptr::RawPtr;

			memory heap: u32;

			func make<U: StackValue>() -> U { loop {} }

			func wrong_size(n: u64) -> heap::*u8 {
				RawPtr::from_addr(n).add(1).as_ptr()
			}

			func projection_does_not_infer_base(n: u32) {
				_ = RawPtr::<T = u8>::from_addr(n);
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeAnnotationRequired,
		]);
	}

	#[test]
	fn infer_vars_select_trait_members_by_head_and_require_known_heads() {
		let case = TestCase::new(indoc! {"
			trait Tag: StackValue {
				func tag(&self: Self) -> u32;
			}
			struct W<T>(v: T);
			impl<T: StackValue> W<T> {
				func empty() -> Self { loop {} }
				func take(self: Self, v: T) {}
			}
			impl<T: StackValue> W<T>: Tag {
				func tag(&self: Self) -> u32 { 1 }
			}

			func ok() -> u32 {
				local w = W::empty();
				local t = w.tag();
				w.take(5: u8);
				t
			}

			func make<T: StackValue>() -> T { loop {} }
			func bare_method() {
				_ = make().tag();
			}
			func bare_operator() {
				_ = make() + 1;
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TypeAnnotationRequired,
		]);
	}

	#[test]
	fn written_placeholder_in_generic_type_alias_is_one_infer_var() {
		let case = TestCase::new(indoc! {"
			trait Marker {}
			struct Pair<A, B>(first: A, second: B);
			struct Unit();
			type Same<T> = Pair<T, T>;
			type Bounded<T: Marker> = Pair<T, T>;

			func ok(p: Pair<i32, i32>) -> Pair<i32, i32> {
				local Same(a, b) = p;
				Same(a, b)
			}

			func bad_ctor() {
				_ = Same(1: i32, 2: u32);
			}

			func bad_pat(p: Pair<i32, u32>) {
				local Same(_, _) = p;
			}

			func bad_bound() {
				_ = Bounded(Unit(), Unit());
			}
		"});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TypeMistmatch,
			DiagnosticCode::TraitBoundViolation,
		]);
	}

	#[test]
	fn invalid_memory_size_poisons_projections_and_avoids_cascading_errors() {
		let case = TestCase::new(indoc! {"
			// Declared before `heap` to ensure poisoning does not depend on
			// declaration order.
			func before(n: u32) -> u32 {
				_ = take_size::<M = heap>(n);
				take_size::<M = heap>(1)
			}

			memory heap: u16x8;

			func take_size<M: Memory>(n: M::Size) -> M::Size { n }

			func after(p: heap::*[i32], i: u32) -> u32 {
				_ = p[i];
				_ = p[1];
				p.len()
			}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		diagnostics
			.assert_error_saying("`u16x8: PointerSize` is not satisfied");
	}

	#[test]
	fn unsatisfied_assoc_type_bound_poisons_impl_member_without_cascading() {
		let case = TestCase::new(indoc! {"
			trait HasSize {
				type Size: PointerSize;
			}
			struct Bad();
			impl Bad: HasSize {
				type Size = u16x8;
			}

			func use_size<T: HasSize>(n: T::Size) -> T::Size { n }

			func caller(x: u32) -> u32 {
				_ = use_size::<T = Bad>(1);
				use_size::<T = Bad>(x)
			}
		"});
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::TraitBoundViolation]);
		diagnostics
			.assert_error_saying("`u16x8: PointerSize` is not satisfied");
	}

	#[test]
	fn self_referential_assoc_type_bound_reenters_without_false_cycle() {
		let case = TestCase::new(indoc! {"
			trait Mirror {
				type Out: StackValue;
			}
			impl u32: Mirror {
				type Out = u32;
			}
			impl i32: Mirror {
				type Out = u32;
			}

			trait Checked {
				type A: StackValue + Mirror::{ Out == Self::A };
			}
			struct Good();
			impl Good: Checked {
				type A = u32;
			}
			struct Bad();
			impl Bad: Checked {
				type A = i32;
			}

			func get<T: Checked>(x: T::A) -> T::A { x }

			func callers() -> (u32, u32) {
				(get::<T = Good>(1), get::<T = Bad>(1))
			}
		"});
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::AssocTypeEqualityMismatch]);
	}

	/// In a package with parameters, every trait takes them as hidden
	/// leading arguments (`Count` is `Count[M]`). A trait-qualified member
	/// is still selected through the bound that names the same trait.
	#[test]
	fn a_trait_qualified_member_is_selected_in_a_package_with_parameters() {
		let case = TestCase::new(indoc! {"
			package type M: Sized;
			trait Count { const N: u32; func make() -> u32; }
			func constant<C: Count>() -> u32 { <C as Count>::N }
			func call<C: Count>() -> u32 { <C as Count>::make() }
			func unqualified<C: Count>() -> u32 { C::N + C::make() }
		"});
		case.diagnostics().assert_no_errors();
	}

	#[test]
	fn static_placement_types_and_coercions() {
		let case = TestCase::new(indoc! {r#"
			memory heap: u32;
			memory rodata: u32;
			struct Point(x: i32, y: i32);
			struct Entry(name: rodata::*String, id: u32);
			const BYTES: [u8; 3] = "xyz";
			const PT: heap::*Point = static::<heap> Point(1, 2);
			global G: heap::*Entry = static::<heap> Entry(static::<rodata> "add", 7);

			func take_str<M: Memory>(&s: M::*String) {}
			func take_u32<M: Memory>(&p: M::*u32) {}

			func f() {
				local &p = static::<heap> Point(1, 2);
				local &s = static::<heap> "hello";
				local &t: heap::*String = static::<heap> "hello";
				local &b: heap::*[u8] = static::<heap> "hello";
				local &a = static::<heap> [(1: u8), 2, 3];
				local &sl: heap::*[u16] = static::<heap> [1, 2];
				local &from_const: heap::*[u8] = static::<heap> BYTES;
				take_str(static::<heap> "inferred");
				take_u32(static::<heap> 42);
			}
		"#});
		case.diagnostics().assert_no_errors();
		assert_eq!(
			case.locals("f"),
			[
				("p".into(), "heap::*Point".into()),
				("s".into(), "heap::*[u8; 5]".into()),
				("t".into(), "heap::*String".into()),
				("b".into(), "heap::*[u8]".into()),
				("a".into(), "heap::*[u8; 3]".into()),
				("sl".into(), "heap::*[u16]".into()),
				("from_const".into(), "heap::*[u8]".into()),
			]
		);
	}

	#[test]
	fn static_placement_diagnostics() {
		let case = TestCase::new(indoc! {r#"
			memory heap: u32;
			trait HasValue { const VALUE: Self; }
			func one() -> u32 { 1 }
			func non_memory() { local _ = static::<u32> (1: u32); }
			func uses_local(x: u32) { local _ = static::<heap> x; }
			func non_const() { local _ = static::<heap> one(); }
			func untyped() { local _ = static::<heap> 42; }
			func unsized<T: HasValue>() { local _ = static::<heap> T::VALUE; }
		"#});
		case.diagnostics().assert_codes(&[
			DiagnosticCode::TraitBoundViolation,
			DiagnosticCode::LocalInStaticData,
			DiagnosticCode::NotConstEvaluatable,
			DiagnosticCode::TypeAnnotationRequired,
			DiagnosticCode::TraitBoundViolation,
		]);
	}
}
