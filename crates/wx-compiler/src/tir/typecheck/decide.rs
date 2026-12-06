//! Deciding what building a body left open: what reads values (constants'
//! lengths, representability, equalities between constants left as written)
//! and a match's usefulness. A constant's body is built before any value
//! exists, so its obligations are decided after every constant body is built;
//! a function's or global's are decided right after it is built.

use super::{BodyContext, StaticShape, StaticTarget, TypeEquality};
use crate::diagnostics::DiagnosticCode;
use crate::tir::body::{ExprIdx, ExprKind, ExprObligation, Obligations};
use crate::tir::decls::ConstIdx;
use crate::tir::literals::{
	ExactValue, NotRepresentable, Represented, UntypedValue,
};
use crate::tir::numbers::DecimalFloat;
use crate::tir::solver::RewriteMode;
use crate::tir::types::TypeIndex;

impl BodyContext<'_> {
	/// Decides what building the body left open, once every constant body is
	/// built and every declaration is checked, reading values, and reports
	/// what fails.
	pub(in crate::tir) fn decide(&mut self, obligations: Obligations) {
		for obligation in &obligations.types {
			self.sema
				.check_obligation(self.strings, obligation)
				.expect("every signature and every constant body exists");
		}
		for check in obligations.exprs {
			match check {
				ExprObligation::Equal { expr, expected } => {
					self.decide_equal(expr, expected);
				}
				ExprObligation::StaticLength {
					expr,
					target,
					length,
				} => self.decide_static_length(expr, target, length),
				ExprObligation::Match(expr) => {
					self.check_match_usefulness(expr)
				}
				ExprObligation::Representable { expr, target } => {
					self.decide_representable(expr, target)
				}
			}
		}
	}

	/// Decides a recorded `Equal`, now that constants have values.
	fn decide_equal(&mut self, expr: ExprIdx, expected: TypeIndex) {
		let actual = self.body.ty(expr);
		let span = self.body.span(expr);
		match self.equality(expected, actual, RewriteMode::TypesAndValues, span)
		{
			Ok(TypeEquality::Equal) => {}
			Ok(_) => self.report_mismatch(expr, expected),
			Err(()) => self.body.set_ty(expr, TypeIndex::ERROR),
		}
	}

	/// Decides a recorded `Representable`: the untyped constant `expr` names
	/// has a value of its kind representable as `target`, as a literal of that
	/// value would. A constant without a value reports itself.
	fn decide_representable(&mut self, expr: ExprIdx, target: TypeIndex) {
		// Without a value, a representability clause in scope said it is.
		let Some((constant, value)) = self.untyped_value(expr, target) else {
			return;
		};
		let value = match value {
			UntypedValue::Known(value) => value,
			UntypedValue::KnownFloat(value) => {
				self.decide_float_representable(expr, target, constant, value);
				return;
			}
			UntypedValue::Abstract(_) | UntypedValue::Failed => return,
		};
		let kind = self.sema.constants[usize::from(constant)].ty;
		let value = match kind {
			TypeIndex::CONST_CHAR => {
				match u32::try_from(value).ok().and_then(char::from_u32) {
					Some(value) => ExactValue::Char(value),
					// Reported where the constant is.
					None => return,
				}
			}
			_ => ExactValue::Integer(value),
		};
		self.check_constant_value(expr, target, constant, value);
	}

	fn decide_float_representable(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
		constant: ConstIdx,
		value: DecimalFloat,
	) {
		self.check_constant_value(
			expr,
			target,
			constant,
			ExactValue::Float(value),
		);
	}

	/// Whether the untyped `constant` that `expr` names, of `value`, is
	/// representable as `target`; when not, reports it and leaves `expr` at
	/// `ERROR`.
	fn check_constant_value(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
		constant: ConstIdx,
		value: ExactValue,
	) {
		let name = self.sema.decls.name(constant).inner;
		let name = self.strings.resolve(name).unwrap();
		let at = self.source_span(expr);
		let diagnostic = match self.sema.check_representable(
			self.strings,
			self.assumption_env,
			target,
			value,
			Represented::Named(name),
			at,
		) {
			Ok(()) => return,
			Err(NotRepresentable::Report(diagnostic)) => diagnostic,
			// `expr` has `target` as its type already: the constant's own is
			// its kind.
			Err(NotRepresentable::WrongKind) => self.report_type_mismatch(
				target,
				self.sema.constants[usize::from(constant)].ty,
				expr,
			),
		};
		self.reject(expr, diagnostic);
	}

	/// The constant an untyped `expr` names, and its value. `None` when it has
	/// none here: it failed (reported where it is), or it is a trait's constant
	/// over a type not known here and no representability clause in scope says
	/// it is representable as `target` and not every typeset member's value is
	/// (reported); `Abstract` when it is.
	fn untyped_value(
		&mut self,
		expr: ExprIdx,
		target: TypeIndex,
	) -> Option<(ConstIdx, UntypedValue)> {
		let (constant, args) = match self.body.kind(expr) {
			ExprKind::Const { constant, .. } => (constant, Vec::new()),
			ExprKind::AbstractConst {
				constant,
				type_args,
			} => (constant, self.sema.generic_args.types(type_args).to_vec()),
			_ => unreachable!("only a constant's representability is decided"),
		};
		let env = self.assumption_env;
		match self
			.sema
			.untyped_value(self.strings, env, constant, &args)
			.ok()?
		{
			value @ (UntypedValue::Known(_) | UntypedValue::KnownFloat(_)) => {
				Some((constant, value))
			}
			UntypedValue::Failed => None,
			UntypedValue::Abstract(members) => {
				let subject = self.normalized(args[0]);
				let Some(rejected) = self
					.sema
					.abstract_constant_rejection(
						self.strings,
						env,
						(subject, constant),
						members,
						target,
					)
					.ok()?
				else {
					return Some((constant, UntypedValue::Abstract(members)));
				};
				let diagnostic = self.sema.report_unrepresentable_constant(
					self.strings,
					self.assumption_env,
					self.source_span(expr),
					(subject, constant),
					target,
					rejected,
					None,
				);
				self.sema.diagnostics.push(diagnostic);
				None
			}
		}
	}

	/// Decides a literal's length against its array's, reading values.
	pub(super) fn decide_static_length(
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
		}) = self.static_target(target)
		else {
			unreachable!("a literal with a length becomes an array")
		};
		let scope = self.assumption_env;
		// A length that is negative, not an integer, or not known here was
		// reported where it is written, or is checked per instance.
		let (Some(bits), Some(length)) = (
			self.sema.known_length(self.strings, scope, target_length),
			self.sema.known_length(self.strings, scope, length),
		) else {
			return;
		};
		if bits == length {
			return;
		}
		let target = self
			.sema
			.type_formatter_in(self.strings, self.assumption_env)
			.display_type(target);
		let literal = match self.body.kind(expr) {
			ExprKind::String(_) => {
				format!("this string literal is {length} bytes long")
			}
			ExprKind::Const { .. } => {
				format!("this constant holds {length} elements")
			}
			_ => format!("this array literal has {length} elements"),
		};
		self.push_error(
			DiagnosticCode::ArraySizeMismatch,
			format!("{literal}, but `{target}` holds {bits}"),
			expr,
		);
	}
}
