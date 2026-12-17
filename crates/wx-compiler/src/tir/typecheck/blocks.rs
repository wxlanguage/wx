//! Blocks, statements, locals and control flow: `{ .. }`, `local`, `if`,
//! `loop`, labels, `break`, `continue` and `return`.
//!
//! Every block is a scope (`body::Scope`), entered before anything inside it
//! is checked. A value given to a scope (a block's result, a `break`, a
//! `return`) is held to the scope's type: the context's expectation when there
//! is one, else the type the first value settled on (`ScopeType`).

use codespan_reporting::diagnostic::{Diagnostic, Label};
use smallvec::{SmallVec, smallvec};
use string_interner::symbol::SymbolU32;

use super::calls::{NamedMatch, NamedOwner};
use super::infer::PendingCheck;
use super::patterns::PatternContext;
use super::{BodyBuilder, OpenTarget, ScopeType};
use crate::ast::{self, Spanned};
use crate::diagnostics::{DiagnosticCode, SourceSpan, TextOffset, TextSpan};
use crate::symbols::Keyword;
use crate::tir::body::{
	self, Body, BodyOwner, ElementOrder, ExprIdx, ExprKind, ExprObligation,
	LocalIdx, Obligations, ParamIdx, ScopeIdx, ScopeKind, TargetIdx,
	TargetKind,
};
use crate::tir::decls::{FunctionIdx, report_duplicate_parameter};
use crate::tir::resolutions::{Reference, Site};
use crate::tir::signatures::InferPolicy;
use crate::tir::types::TypeIndex;

impl BodyBuilder<'_, '_> {
	/// Checks a function's block as its body. Its named parameters are the
	/// root scope's first locals (`Body::params` says which parameter each
	/// is), and the block's statements are written directly in the root
	/// scope, which `return` leaves.
	pub(in crate::tir) fn check_function(
		mut self,
		function_index: FunctionIdx,
		header: &ast::FunctionHeader,
		block: ast::BlockId,
	) -> (Body, Obligations) {
		let function = &self.sema.functions[usize::from(function_index)];
		let frames = &self.sema.generic_frames;
		let reader = self.scope.generic_frame;
		let (param_types, return_type) = (
			function.param_types().in_frame(frames, reader),
			function.return_type().in_frame(frames, reader),
		);
		// A type with a reported part in it expects nothing more.
		let return_type = self.context().normalized(return_type);
		let return_type = self.sema.types.collapse_error(return_type);
		let span = self.ast().block_span(block);
		self.enter_root(span, return_type);
		let params = self.ast().list(header.params);
		self.body.reserve_params(params.len());
		for (at, param) in params.iter().enumerate() {
			let ty = self.sema.types.list(param_types)[at];
			let ty = self.context().normalized(ty);
			let ty = self.sema.types.collapse_error(ty);
			// A parameter whose name is missing (reported by the parser)
			// binds nothing.
			let binding = param.binding;
			let local = (!binding.is_missing()).then(|| {
				let mode = super::super::ownership::BindingMode::from_ast(
					binding.borrow(),
				);
				self.declare_local(binding.name, ty, binding.mut_span(), mode)
			});
			self.body.push_param(local);
		}
		self.build_block_in(ScopeIdx::ROOT, block, span);
		self.finish()
	}

	/// Enters a new scope inside the current one; `leave_scope` returns to
	/// its parent.
	pub(super) fn enter_scope(
		&mut self,
		kind: ScopeKind,
		span: TextSpan,
		expected: Option<TypeIndex>,
	) -> ScopeIdx {
		let scope = self.body.push_scope(kind, Some(self.current), span);
		self.scope_types.push(ScopeType {
			expected,
			ty: None,
			state: TypeIndex::UNIT,
		});
		self.current = scope;
		scope
	}

	pub(super) fn leave_scope(&mut self, scope: ScopeIdx) {
		self.current = self.body.scope(scope).parent.unwrap();
	}

	/// Enters a jump target inside the current one, owning `scope`, and
	/// gives it the next index; `leave_target` returns to its parent.
	fn enter_target(
		&mut self,
		kind: TargetKind,
		label: Option<Spanned<SymbolU32>>,
		scope: ScopeIdx,
	) -> TargetIdx {
		let parent = self.open_targets.last().map(|parent| parent.index);
		let index = self.body.push_target(label, parent);
		self.open_targets.push(OpenTarget {
			index,
			kind,
			label,
			scope,
		});
		index
	}

	/// Leaves `target`, the innermost one, whose node is `construct`.
	fn leave_target(&mut self, target: TargetIdx, construct: ExprIdx) {
		let OpenTarget { index, .. } = self
			.open_targets
			.pop()
			.expect("a target is left once entered");
		debug_assert_eq!(index, target);
		self.body.finish_target(index, construct);
	}

	/// Declares a local in the current scope. It is visible from here on, and
	/// hides any local of the same name declared before it.
	pub(super) fn declare_local(
		&mut self,
		name: Spanned<SymbolU32>,
		ty: TypeIndex,
		mut_span: Option<TextSpan>,
		mode: super::super::ownership::BindingMode,
	) -> LocalIdx {
		let local = self.body.push_local(
			self.current,
			body::Local {
				name,
				ty,
				mut_span,
				mode,
			},
		);
		self.lookup.insert((self.current, name.inner), local);
		local
	}

	/// `{ .. }` in a scope of its own, held to `expected`.
	pub(super) fn build_block(
		&mut self,
		block: ast::BlockId,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let scope = self.enter_scope(ScopeKind::Ordinary, span, expected);
		let block = self.build_block_in(scope, block, span);
		self.leave_scope(scope);
		block
	}

	/// `block :label { .. }`, a block a `break` can leave.
	pub(super) fn build_written_block(
		&mut self,
		label: Option<Spanned<SymbolU32>>,
		block: ast::BlockId,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let scope = self.enter_scope(ScopeKind::Ordinary, span, expected);
		let target = self.enter_target(TargetKind::Block, label, scope);
		let block = self.build_block_in(scope, block, span);
		self.leave_target(target, block);
		self.leave_scope(scope);
		block
	}

	/// The statements of a block, in `scope`, which is the current one. Its
	/// tail, the last expression written without a `;`, is its result.
	fn build_block_in(
		&mut self,
		scope: ScopeIdx,
		block: ast::BlockId,
		span: TextSpan,
	) -> ExprIdx {
		let ast = self.ast();
		let ast::Block { statements, tail } = ast.block(block);
		let (statements, result) = (ast.list(statements), tail);
		let (built, flow) = self.build_statements(statements, result, span.end);
		let result = result.map(|result| {
			let hint = self.scope_hint(scope);
			let value = self.build(result, hint);
			self.give(scope, value, true)
		});
		if result.is_none() {
			match flow {
				StatementFlow::Convergent => self.give_unit(scope, span),
				StatementFlow::Divergent => {}
				// Whether it reaches its end is not known, so neither is
				// what it gives there.
				StatementFlow::Unknown => {
					self.scope_types[usize::from(scope)]
						.ty
						.get_or_insert(TypeIndex::ERROR);
				}
			}
		}
		let ty = self.scope_type(scope);
		let statements = self.body.push_args(built);
		self.body.push(
			ExprKind::Block {
				scope,
				statements,
				result,
			},
			ty,
			span,
		)
	}

	/// Builds `statements`, and how control flows through them
	/// (`StatementFlow`). What follows the first divergent one (of type `!`),
	/// `result` included, is reported unreachable once, and still checked. Each `local` among them
	/// opens the rest of the block, up to `end`, as a scope of its own; the
	/// block's own scope closes them all when it is left.
	fn build_statements(
		&mut self,
		statements: &[ast::StmtId],
		result: Option<ast::ExprId>,
		block_end: TextOffset,
	) -> (SmallVec<[ExprIdx; 8]>, StatementFlow) {
		let ast = self.ast();
		let mut built = SmallVec::with_capacity(statements.len());
		let mut divergent_at = None;
		let mut unknown = false;
		for (at, &statement) in statements.iter().enumerate() {
			let statement = self.build_statement(statement, block_end);
			match self.body.ty(statement) {
				TypeIndex::NEVER if divergent_at.is_none() => {
					divergent_at = Some(at);
				}
				TypeIndex::ERROR => unknown = true,
				_ => {}
			}
			built.push(statement);
		}
		let Some(at) = divergent_at else {
			let flow = if unknown {
				StatementFlow::Unknown
			} else {
				StatementFlow::Convergent
			};
			return (built, flow);
		};
		let start = statements
			.get(at + 1)
			.map(|&statement| ast.statement_span(statement).start)
			.or(result.map(|result| ast.expr_span(result).start));
		let end = result.map(|result| ast.expr_span(result).end).or(statements
			.last()
			.map(|&statement| ast.statement_span(statement).end));
		if let (Some(start), Some(end)) = (start, end) {
			self.sema.diagnostics.push(
				Diagnostic::warning()
					.with_code(DiagnosticCode::UnreachableCode.code())
					.with_message("unreachable code")
					.with_label(
						Label::primary(
							self.scope.file_id,
							TextSpan::new(start, end),
						)
						.with_message("this code will never be executed"),
					),
			);
		}
		(built, StatementFlow::Divergent)
	}

	fn build_statement(
		&mut self,
		statement: ast::StmtId,
		block_end: TextOffset,
	) -> ExprIdx {
		let ast = self.ast();
		match ast.statement(statement) {
			ast::Statement::Expression(expr) => {
				self.build_expression_statement(expr)
			}
			ast::Statement::LocalDefinition { pattern, ty, value } => self
				.build_local(
					pattern,
					ty,
					value,
					ast.statement_span(statement),
					block_end,
				),
		}
	}

	/// An expression as a statement: its value, if it has one, must be used.
	fn build_expression_statement(&mut self, expr: ast::ExprId) -> ExprIdx {
		let value = self.build(expr, None);
		let ty = self
			.infer
			.resolve(&mut self.sema.types, self.body.ty(value));
		if self.sema.types.has_infer_var(ty) {
			self.pending_checks
				.push(PendingCheck::UnusedValue { expr: value });
		} else {
			self.check_expression_statement_value(value);
		}
		value
	}

	pub(super) fn check_expression_statement_value(&mut self, value: ExprIdx) {
		let ty = self
			.infer
			.resolve(&mut self.sema.types, self.body.ty(value));
		let ty = self.sema.types.collapse_error(ty);
		if self.sema.types.needs_context(ty) {
			self.report_annotation_required(value);
		} else if ty != TypeIndex::UNIT
			&& ty != TypeIndex::NEVER
			&& ty != TypeIndex::ERROR
		{
			let at = self.context().source_span(value);
			self.sema.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::UnusedValue.code())
					.with_message("value must be used")
					.with_label(
						at.primary_label().with_message("value never used"),
					)
					.with_note(
						"if you don't need the value, drop it with \
						 an assignment to `_`",
					),
			);
		}
	}

	/// `(value: ty)`: the value checked as a local of that type would be. The
	/// ascription leaves no node of its own.
	pub(super) fn build_ascription(
		&mut self,
		value: ast::ExprId,
		ty: ast::TypeId,
	) -> ExprIdx {
		let ty = self.builder.resolve_value_type(
			self.sema,
			&mut self.obligations.types,
			self.scope,
			ty,
			&mut InferPolicy::Infer(&mut self.infer),
		);
		let ty = self.context().normalized(ty);
		self.check(value, ty)
	}

	/// `local pattern [: ty] = value`. Without a written type the local
	/// takes the value's, which must be known: an untyped literal needs an
	/// annotation. What the pattern binds is declared in the rest of the
	/// block, up to `block_end`, a scope opened after the value is built
	/// (`ScopeKind::Ordinary`).
	fn build_local(
		&mut self,
		pattern: ast::PatId,
		ty: Option<ast::TypeId>,
		value: ast::ExprId,
		span: TextSpan,
		block_end: TextOffset,
	) -> ExprIdx {
		let pattern_span = self.ast().pattern_span(pattern);
		let (value, local_ty) = self.build_initial(ty, value, pattern_span);
		// A mode written on the binding is expected of the value as a
		// parameter's is of its argument, and borrows the same way.
		let modifier = self.ast().pattern_modifier(pattern);
		let value = self.implicit_borrow(
			super::super::ownership::BindingMode::from_ast(modifier.borrow()),
			value,
		);
		let ty = if self.body.ty(value) == TypeIndex::NEVER {
			TypeIndex::NEVER
		} else {
			TypeIndex::UNIT
		};
		self.enter_scope(
			ScopeKind::Ordinary,
			TextSpan::new(span.end, block_end),
			None,
		);
		let pattern =
			self.check_pattern(pattern, local_ty, &mut PatternContext::local());
		self.body
			.push(ExprKind::LocalDeclaration { pattern, value }, ty, span)
	}

	/// The type a binding is declared with, if one is written: its `_` parts
	/// `InferVar`s.
	fn declared_type(&mut self, ty: ast::TypeId) -> TypeIndex {
		let ty = self.builder.resolve_value_type(
			self.sema,
			&mut self.obligations.types,
			self.scope,
			ty,
			&mut InferPolicy::Infer(&mut self.infer),
		);
		self.context().normalized(ty)
	}

	/// `value`, the initial value of a binding declared `ty`, held to it, and
	/// the type the binding takes: the declared one, else the value's. It must
	/// be a
	/// `StackValue`: no untyped constant (a literal), and no data in no memory
	/// that the value brought (E2046; a written slice or array is reported
	/// where it is written). One that is not is reported at `span`, the
	/// binding, and is `ERROR`.
	fn build_initial(
		&mut self,
		ty: Option<ast::TypeId>,
		value: ast::ExprId,
		span: TextSpan,
	) -> (ExprIdx, TypeIndex) {
		let declared = ty.map(|ty| self.declared_type(ty));
		let value = self.build(value, declared);
		let value = match declared {
			Some(declared) => self.expect(value, declared),
			None => value,
		};
		let actual = self
			.infer
			.resolve(&mut self.sema.types, self.body.ty(value));
		// A reported value takes the binding with it.
		let ty = match declared {
			Some(declared) if actual != TypeIndex::ERROR => {
				self.infer.resolve(&mut self.sema.types, declared)
			}
			_ => actual,
		};
		let types = &self.sema.types;
		let held = !types.has_const_kind(ty)
			&& (!types.has_unplaced(ty)
				|| declared
					.is_some_and(|declared| types.has_unplaced(declared)));
		if held {
			return (value, ty);
		}
		(value, self.require_stack_value(ty, span))
	}

	/// `match scrutinee { pattern => expr | { .. }, .. }`. Each arm's bindings
	/// are declared in a scope of its own, around its body. The arms share a
	/// type as an `if`'s branches do. The arms must cover every value, and each
	/// must match one the arms before it do not (`exhaustiveness`).
	pub(super) fn build_match(
		&mut self,
		scrutinee: ast::ExprId,
		arms: &[ast::MatchArm],
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let scrutinee = self.build(scrutinee, None);
		let mut scrutinee_ty = self.require_known_head(self.body.ty(scrutinee));
		if self.sema.types.needs_context(scrutinee_ty) {
			self.report_annotation_required(scrutinee);
			scrutinee_ty = TypeIndex::ERROR;
		}
		let mut built: SmallVec<[body::Arm; 4]> =
			SmallVec::with_capacity(arms.len());
		let ast = self.ast();
		for &ast::MatchArm { pattern, body } in arms {
			// Its bindings are in scope after its pattern.
			let scope = self.enter_scope(
				ScopeKind::Ordinary,
				TextSpan::new(
					ast.pattern_span(pattern).end,
					ast.branch_span(body).end,
				),
				None,
			);
			let pattern = self.check_pattern(
				pattern,
				scrutinee_ty,
				&mut PatternContext::arm(),
			);
			let body = self.build_branch(body, expected);
			self.leave_scope(scope);
			built.push(body::Arm {
				pattern,
				body,
				scope,
			});
		}
		let bodies: SmallVec<[ExprIdx; 4]> =
			built.iter().map(|arm| arm.body).collect();
		let ty = self.join_arms(&bodies);
		let arms = self.body.push_arms(built);
		let expr =
			self.body
				.push(ExprKind::Match { scrutinee, arms }, ty, span);
		// An arm may compare with a constant, whose value is not known yet.
		self.obligations.exprs.push(ExprObligation::Match(expr));
		expr
	}

	/// The type a match's arms share: the first typed one's, which every
	/// untyped arm takes; `!` gives way to the others, and with no arm the
	/// match is `!`. While the arms are untyped they join among themselves
	/// (`int` with `{float}` is `{float}`) and the match waits for its
	/// context, which coerces each of them.
	fn join_arms(&mut self, arms: &[ExprIdx]) -> TypeIndex {
		let Some(&first) = arms
			.iter()
			.find(|&&arm| self.body.ty(arm) != TypeIndex::NEVER)
		else {
			return TypeIndex::NEVER;
		};
		let mut joined = first;
		let mut ty = self.body.ty(first);
		for &arm in arms {
			if arm == first || self.body.ty(arm) == TypeIndex::NEVER {
				continue;
			}
			ty = self.join_branches(joined, arm);
			if ty == TypeIndex::ERROR {
				return ty;
			}
			// An untyped arm that gave way keeps the typed one as the one the
			// rest join.
			if !self.sema.types.needs_context(self.body.ty(arm)) {
				joined = arm;
			}
		}
		// `join_branches` coerced only the arm a typed one met (`joined`);
		// the untyped arms joined before it still wait for a type
		// (`0, 1, g()` with `g() -> u8`). The match is typed now, so its
		// context will not coerce them.
		if ty != TypeIndex::ERROR && !self.sema.types.needs_context(ty) {
			for &arm in arms {
				if self.sema.types.needs_context(self.body.ty(arm)) {
					self.coerce(arm, ty);
				}
			}
		}
		ty
	}

	/// `if condition { .. } else { .. }`. Without `else` the `if` is `()`, so
	/// its block must be too; when it is not, the `if` is an error, which its
	/// context does not report again. With one, the branches share a type: an untyped
	/// branch takes the other's, and `!` gives way to the other.
	pub(super) fn build_if_else(
		&mut self,
		condition: ast::ExprId,
		then_block: ast::BlockId,
		else_block: Option<ast::Branch>,
		expected: Option<TypeIndex>,
		span: TextSpan,
	) -> ExprIdx {
		let condition = self.check(condition, TypeIndex::BOOL);
		let then_span = self.ast().block_span(then_block);
		let Some(else_block) = else_block else {
			let then_block = self.build_block(then_block, None, then_span);
			let then_ty = self.body.ty(then_block);
			let mut ty = TypeIndex::UNIT;
			if then_ty != TypeIndex::UNIT
				&& then_ty != TypeIndex::NEVER
				&& then_ty != TypeIndex::ERROR
			{
				ty = TypeIndex::ERROR;
				let found = self
					.sema
					.type_formatter_in(
						self.builder.strings,
						self.assumption_env,
					)
					.display_type(then_ty);
				let at = self.context().source_span(then_block);
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::MissingElseBlock.code())
						.with_message("`if` may be missing an `else` clause")
						.with_label(at.primary_label().with_message(format!(
							"expected `()`, found `{found}`"
						)))
						.with_note("`if` without `else` evaluates to `()`"),
				);
			}
			return self.body.push(
				ExprKind::IfElse {
					condition,
					then_block,
					else_block: None,
				},
				ty,
				span,
			);
		};
		let then_block = self.build_block(then_block, expected, then_span);
		let else_block = self.build_branch(else_block, expected);
		let ty = self.join_branches(then_block, else_block);
		self.body.push(
			ExprKind::IfElse {
				condition,
				then_block,
				else_block: Some(else_block),
			},
			ty,
			span,
		)
	}

	/// An `else` branch or a match arm's body: the construct's own block,
	/// the `if` of an `else if`, or an arm's expression. Each is held to
	/// `expected` as a block's result is (`give`), before the `if` or `match`
	/// holding it exists, so `A => p` and `A => { p }` are checked alike.
	fn build_branch(
		&mut self,
		branch: ast::Branch,
		expected: Option<TypeIndex>,
	) -> ExprIdx {
		match branch {
			ast::Branch::Block(block) => {
				let span = self.ast().block_span(block);
				self.build_block(block, expected, span)
			}
			ast::Branch::Expression(expr) => match expected {
				Some(expected) => self.check(expr, expected),
				None => self.build(expr, None),
			},
		}
	}

	/// The type two branches share, coercing an untyped one to the other's.
	fn join_branches(&mut self, first: ExprIdx, second: ExprIdx) -> TypeIndex {
		let (first_ty, second_ty) = (self.body.ty(first), self.body.ty(second));
		if first_ty == TypeIndex::NEVER {
			return second_ty;
		}
		if second_ty == TypeIndex::NEVER || first_ty == second_ty {
			return first_ty;
		}
		if first_ty == TypeIndex::ERROR || second_ty == TypeIndex::ERROR {
			return TypeIndex::ERROR;
		}
		match (
			self.sema.types.needs_context(first_ty),
			self.sema.types.needs_context(second_ty),
		) {
			(true, false) => {
				self.coerce(first, second_ty);
				second_ty
			}
			(false, true) => {
				self.coerce(second, first_ty);
				first_ty
			}
			// A character literal with an integer one is a character, and two
			// numeric literals are a float if either is.
			(true, true)
				if first_ty == TypeIndex::CONST_CHAR
					&& second_ty == TypeIndex::CONST_INT
					|| first_ty == TypeIndex::CONST_INT
						&& second_ty == TypeIndex::CONST_CHAR =>
			{
				TypeIndex::CONST_CHAR
			}
			(true, true)
				if first_ty.is_numeric_const_kind()
					&& second_ty.is_numeric_const_kind() =>
			{
				TypeIndex::CONST_FLOAT
			}
			_ => {
				let diagnostic = self
					.context()
					.report_type_mismatch(first_ty, second_ty, second);
				self.sema.diagnostics.push(diagnostic);
				TypeIndex::ERROR
			}
		}
	}

	/// `loop :l (a: A = x, b = y) { body }`, or `loop { body }` without
	/// parameters, whose state is `()`. Each initial value is built before
	/// the loop, outside it (it sees neither the parameters nor the loop's
	/// label), and types its parameter as a `local`'s value does. The
	/// parameters are then the loop scope's locals, in order, and the first
	/// state is their initial values as one. The body is a block of its own,
	/// whose result is the next state. The loop's type is what its `break`s
	/// give it.
	pub(super) fn build_loop(
		&mut self,
		header: Option<ast::LoopHeaderId>,
		block: ast::BlockId,
		expected: Option<TypeIndex>,
		label: Option<Spanned<SymbolU32>>,
		span: TextSpan,
	) -> ExprIdx {
		let ast = self.ast();
		let block_span = ast.block_span(block);
		let outer = self.current;
		let scope = self.enter_scope(
			ScopeKind::Ordinary,
			TextSpan::new(block_span.start, span.end),
			expected,
		);
		let entry = header.map(|header| {
			let header = ast.loop_header(header);
			let params = ast.list(header.params);
			let initials = ast.list(header.initials);
			self.current = outer;
			let mut values: SmallVec<[ExprIdx; 4]> =
				SmallVec::with_capacity(params.len());
			let mut types: SmallVec<[TypeIndex; 4]> =
				SmallVec::with_capacity(params.len());
			for (param, &initial) in params.iter().zip(initials) {
				let span = param.binding.name.span;
				let (value, ty) = self.build_initial(param.ty, initial, span);
				values.push(value);
				// A parameter whose name the parser reported missing makes the
				// state an error, which nothing reports again.
				types.push(if param.binding.is_missing() {
					TypeIndex::ERROR
				} else {
					ty
				});
			}
			self.current = scope;
			self.declare_params(params, &types);
			let state = match *types {
				[ty] => ty,
				_ => self.sema.types.intern_tuple(&types),
			};
			let state = self.sema.types.collapse_error(state);
			self.scope_types[usize::from(scope)].state = state;
			if let [value] = *values {
				return value;
			}
			self.pack(values, ElementOrder::InOrder, state, span)
		});
		let state = self.scope_types[usize::from(scope)].state;
		let target = self.enter_target(TargetKind::Loop, label, scope);
		let body = self.build_block(block, Some(state), block_span);
		self.leave_scope(scope);
		// A first state that never arrives never starts the loop.
		let ty = match entry {
			Some(entry) if self.body.ty(entry) == TypeIndex::NEVER => {
				TypeIndex::NEVER
			}
			_ => self.scope_type(scope),
		};
		let construct =
			self.body
				.push(ExprKind::Loop { scope, entry, body }, ty, span);
		self.leave_target(target, construct);
		construct
	}

	/// Declares a loop's parameters in the current scope, the loop's, of
	/// `types`. A parameter whose name the parser reported missing keeps its
	/// position, and no name finds it. A repeated name is reported, and
	/// finds the first.
	fn declare_params(
		&mut self,
		params: &[ast::FunctionParam],
		types: &[TypeIndex],
	) {
		for (param, &ty) in params.iter().zip(types) {
			let binding = param.binding;
			if binding.is_missing() {
				let local = body::Local {
					name: binding.name,
					ty,
					mut_span: None,
					mode: super::super::ownership::BindingMode::Owned,
				};
				self.body.push_local(self.current, local);
				continue;
			}
			let mut_span = binding.mut_span();
			let mode = super::super::ownership::BindingMode::from_ast(
				binding.borrow(),
			);
			let first = (self.body.scope_locals(self.current))
				.map(|param| self.body.local(param).name)
				.find(|first| first.inner == binding.name.inner);
			let Some(first) = first else {
				self.declare_local(binding.name, ty, mut_span, mode);
				continue;
			};
			self.sema.diagnostics.push(report_duplicate_parameter(
				self.builder.strings,
				self.scope.file_id,
				binding.name,
				first,
			));
			let local = body::Local {
				name: binding.name,
				ty,
				mut_span,
				mode: super::super::ownership::BindingMode::Owned,
			};
			self.body.push_local(self.current, local);
		}
	}

	/// `continue { b: 2, a }`, a call by name of the loop `target`: each
	/// value gives the parameter of its name (`match_names`), held to its
	/// type.
	fn build_named_state(
		&mut self,
		target: ScopeIdx,
		arguments: ast::NamedList,
		span: TextSpan,
	) -> ExprIdx {
		let ast = self.ast();
		let labels = ast.list(arguments.labels);
		let arg_values = ast.list(arguments.values);
		let params: SmallVec<[LocalIdx; 4]> =
			self.body.scope_locals(target).collect();
		let names: SmallVec<[Option<SymbolU32>; 4]> = (params.iter())
			.map(|&param| self.body.local(param).name.inner)
			.map(|name| (name != Keyword::Error.symbol()).then_some(name))
			.collect();
		let owner = NamedOwner::Loop(target);
		let matches = self.match_names(&names, arguments, owner, span);
		let mut types: SmallVec<[TypeIndex; 4]> =
			smallvec![TypeIndex::ERROR; params.len()];
		let mut values: SmallVec<[ExprIdx; 4]> =
			SmallVec::with_capacity(matches.len());
		for &NamedMatch { argument, param } in &matches {
			let at = argument as usize;
			let local = params[param as usize];
			self.sema.resolutions.record(
				Site::Label(SourceSpan::new(
					self.scope.file_id,
					labels[at].span,
				)),
				Reference::Local {
					owner: self.owner,
					local,
				},
			);
			let ty = self.body.local(local).ty;
			let value = self.build(arg_values[at], Some(ty));
			let value = self.expect(value, ty);
			types[param as usize] = self.body.ty(value);
			values.push(value);
		}
		if matches.len() != arguments.len() || matches.len() != params.len() {
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		}
		// One parameter's state is its value.
		if let [value] = *values {
			return value;
		}
		let ty = self.sema.types.intern_tuple(&types);
		let ty = self.sema.types.collapse_error(ty);
		let order = self.body.push_permutation(
			matches.iter().map(|given| ParamIdx::new(given.param)),
		);
		self.pack(values, order, ty, span)
	}

	/// The values of a named list whose names mean nothing here, each built
	/// against nothing, standing in an error node for the list.
	pub(super) fn build_named_values(
		&mut self,
		arguments: ast::NamedList,
		span: TextSpan,
	) -> ExprIdx {
		for &value in self.ast().list(arguments.values) {
			self.build(value, Some(TypeIndex::ERROR));
		}
		self.body.push(ExprKind::Error, TypeIndex::ERROR, span)
	}

	/// `break`, leaving the nearest loop, or the scope `label` names, with
	/// `value` (`()` without one).
	pub(super) fn build_break(
		&mut self,
		label: Option<Spanned<SymbolU32>>,
		value: Option<ast::ExprId>,
		span: TextSpan,
	) -> ExprIdx {
		let Some(target) = self.jump_target(label, span, Jump::Break) else {
			// Its value is still checked, against nothing.
			if let Some(value) = value {
				self.build(value, Some(TypeIndex::ERROR));
			}
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		};
		let scope = target.scope;
		let value = value.map(|value| {
			let hint = self.scope_hint(scope);
			let value = self.build(value, hint);
			self.give(scope, value, false)
		});
		if value.is_none() {
			self.give_unit(scope, span);
		}
		self.body.push(
			ExprKind::Break {
				target: target.index,
				value,
			},
			TypeIndex::NEVER,
			span,
		)
	}

	/// `continue`, restarting the nearest loop, or the loop `label` names: a
	/// call of it, whose arguments are its next state, by position or by
	/// name. Without any (`continue`, `continue()`) the state is `()`.
	pub(super) fn build_continue(
		&mut self,
		label: Option<Spanned<SymbolU32>>,
		value: Option<ast::ExprId>,
		span: TextSpan,
	) -> ExprIdx {
		let Some(target) = self.jump_target(label, span, Jump::Continue) else {
			// Its operand is still checked, against nothing.
			if let Some(value) = value {
				let ast = self.ast();
				if let ast::Expression::NamedList { arguments } =
					ast.expr(value)
				{
					self.build_named_values(arguments, ast.expr_span(value));
				} else {
					self.build(value, Some(TypeIndex::ERROR));
				}
			}
			return self.body.push(ExprKind::Error, TypeIndex::ERROR, span);
		};
		let scope = target.scope;
		let state = self.scope_types[usize::from(scope)].state;
		let value = value.map(|value| {
			let ast = self.ast();
			let value = match ast.expr(value) {
				ast::Expression::NamedList { arguments } => self
					.build_named_state(scope, arguments, ast.expr_span(value)),
				_ => self.build(value, Some(state)),
			};
			self.expect(value, state)
		});
		if value.is_none()
			&& state != TypeIndex::UNIT
			&& state != TypeIndex::ERROR
		{
			let diagnostic =
				self.context().mismatch_at(state, TypeIndex::UNIT, span);
			self.sema.diagnostics.push(diagnostic);
		}
		self.body.push(
			ExprKind::Continue {
				target: target.index,
				value,
			},
			TypeIndex::NEVER,
			span,
		)
	}

	/// `return`, leaving the body with `value` (`()` without one).
	pub(super) fn build_return(
		&mut self,
		value: Option<ast::ExprId>,
		span: TextSpan,
	) -> ExprIdx {
		let value = value.map(|value| {
			let hint = self.scope_hint(ScopeIdx::ROOT);
			let value = self.build(value, hint);
			self.give(ScopeIdx::ROOT, value, false)
		});
		if value.is_none() {
			self.give_unit(ScopeIdx::ROOT, span);
		}
		if let BodyOwner::Function(function) = self.owner {
			self.sema.resolutions.record(
				Site::Label(SourceSpan::new(
					self.scope.file_id,
					Keyword::Return.span_at(span.start),
				)),
				Reference::Return { function },
			);
		}
		self.body
			.push(ExprKind::Return { value }, TypeIndex::NEVER, span)
	}

	/// The target a `break` or `continue` leaves: the one whose label it
	/// names, else the nearest one it can jump to. Reports and gives `None`
	/// when there is none, and gives `None` silently for a label not written
	/// yet (`break :`), which the parser reported.
	fn jump_target(
		&mut self,
		label: Option<Spanned<SymbolU32>>,
		span: TextSpan,
		jump: Jump,
	) -> Option<OpenTarget> {
		if label.is_some_and(|name| name.inner == Keyword::Error.symbol()) {
			return None;
		}
		let found = self.open_targets.iter().rev().copied().find(|open| {
			match (label, open.label) {
				(Some(name), Some(target_label)) => {
					target_label.inner == name.inner
				}
				(Some(_), None) => false,
				// A `break` leaves the nearest target, a `continue` the
				// nearest loop.
				(None, _) => match jump {
					Jump::Break => true,
					Jump::Continue => open.kind == TargetKind::Loop,
				},
			}
		});
		if let Some(target) = found {
			if let Some(name) = label {
				self.sema.resolutions.record(
					Site::Label(SourceSpan::new(self.scope.file_id, name.span)),
					Reference::Label {
						owner: self.owner,
						target: target.index,
					},
				);
			}
			if jump == Jump::Continue && target.kind != TargetKind::Loop {
				self.sema.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::ContinueOutsideOfLoop.code())
						.with_message("`continue` can only restart a loop")
						.with_label(Label::primary(self.scope.file_id, span)),
				);
				return None;
			}
			self.sema.resolutions.record(
				Site::Label(SourceSpan::new(
					self.scope.file_id,
					jump.keyword().span_at(span.start),
				)),
				jump.reference(self.owner, target.index),
			);
			return Some(target);
		}
		let diagnostic = match (label, jump) {
			(Some(name), _) => {
				let name_text =
					self.builder.strings.resolve(name.inner).unwrap();
				Diagnostic::error()
					.with_code(DiagnosticCode::UndeclaredLabel.code())
					.with_message(format!(
						"use of undeclared label `{name_text}`"
					))
					.with_label(
						Label::primary(self.scope.file_id, name.span)
							.with_message("undeclared label"),
					)
			}
			(None, Jump::Break) => Diagnostic::error()
				.with_code(DiagnosticCode::BreakOutsideOfLoop.code())
				.with_message("`break` outside of a loop or `block`")
				.with_label(Label::primary(self.scope.file_id, span)),
			(None, Jump::Continue) => Diagnostic::error()
				.with_code(DiagnosticCode::ContinueOutsideOfLoop.code())
				.with_message("`continue` outside of a loop")
				.with_label(Label::primary(self.scope.file_id, span)),
		};
		self.sema.diagnostics.push(diagnostic);
		None
	}

	/// What a value given to `scope` is expected to be: the type an earlier
	/// value settled on, else the context's expectation.
	fn scope_hint(&self, scope: ScopeIdx) -> Option<TypeIndex> {
		let ScopeType { expected, ty, .. } =
			self.scope_types[usize::from(scope)];
		ty.or(expected)
	}

	/// The scope's type once its block is checked: `!` when nothing gave it
	/// a value.
	fn scope_type(&self, scope: ScopeIdx) -> TypeIndex {
		self.scope_types[usize::from(scope)]
			.ty
			.unwrap_or(TypeIndex::NEVER)
	}

	/// Holds `value`, given to `scope`, to its type, or settles the scope's
	/// type on it when nothing is known yet, and returns the node the scope
	/// is given (`expect`'s). A `!` value settles nothing. An untyped value
	/// settles it only for a block's result (`allow_untyped`), which the
	/// context coerces later; a `break` or `return` needs a type.
	#[must_use]
	fn give(
		&mut self,
		scope: ScopeIdx,
		value: ExprIdx,
		allow_untyped: bool,
	) -> ExprIdx {
		let ty = self.body.ty(value);
		if ty == TypeIndex::NEVER {
			return value;
		}
		if let Some(hint) = self.scope_hint(scope) {
			self.scope_types[usize::from(scope)].ty.get_or_insert(hint);
			return self.expect(value, hint);
		}
		let settled = if self.sema.types.needs_context(ty) && !allow_untyped {
			self.report_annotation_required(value);
			TypeIndex::ERROR
		} else {
			ty
		};
		self.scope_types[usize::from(scope)].ty = Some(settled);
		value
	}

	/// `give` for a `()` with no node of its own: a block without a result,
	/// a bare `break` or `return`, reported at `span`.
	fn give_unit(&mut self, scope: ScopeIdx, span: TextSpan) {
		let Some(hint) = self.scope_hint(scope) else {
			self.scope_types[usize::from(scope)].ty = Some(TypeIndex::UNIT);
			return;
		};
		if hint == TypeIndex::UNIT
			|| (self.sema.types.has_infer_var(hint)
				&& self.infer.unify(&self.sema.types, hint, TypeIndex::UNIT))
		{
			self.scope_types[usize::from(scope)].ty = Some(TypeIndex::UNIT);
			return;
		}
		self.scope_types[usize::from(scope)].ty = Some(TypeIndex::ERROR);
		if hint == TypeIndex::ERROR {
			return;
		}
		let diagnostic =
			self.context().mismatch_at(hint, TypeIndex::UNIT, span);
		self.sema.diagnostics.push(diagnostic);
	}
}

/// How control flows through a block's statements.
#[derive(Clone, Copy)]
enum StatementFlow {
	/// It reaches past the last one, where the block's result or `()` is.
	Convergent,
	/// It never gets past one of type `!`.
	Divergent,
	/// Not known: one is an error, which might have been either (a jump
	/// with no target, a misspelled call of a `-> !` function).
	Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Jump {
	Break,
	Continue,
}

impl Jump {
	fn keyword(self) -> Keyword {
		match self {
			Jump::Break => Keyword::Break,
			Jump::Continue => Keyword::Continue,
		}
	}

	/// What its keyword refers to: `target`, of the body `owner`.
	fn reference(self, owner: BodyOwner, target: TargetIdx) -> Reference {
		match self {
			Jump::Break => Reference::Break { owner, target },
			Jump::Continue => Reference::Continue { owner, target },
		}
	}
}
