use std::borrow::Cow;
use std::fmt::Write as _;

use codespan_reporting::diagnostic::Diagnostic;

use super::clauses::{AssumptionEnvIdx, BindingRef, Readiness};
use super::decls::{ConstIdx, TypesetIdx};
use super::eval::{EvaluatedConst, ResolvedConstant};
use super::numbers::{DecimalFloat, FloatRangeError};
use super::signatures::Semantics;
use super::solver::{NormalizationDepth, RewriteMode, SolverError};
use super::types::{GenericFrameOwner, Substitution, Type, TypeIndex};
use crate::ast::{Spanned, StringInterner, UnaryOp};
use crate::{
	diagnostics::{DiagnosticCode, SourceSpan, TextOffset, TextSpan},
	vfs::FileId,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringLiteralErrorKind {
	UnknownEscape(char),
	Unterminated,
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug))]
pub struct StringLiteralError {
	pub kind: StringLiteralErrorKind,
	/// Byte range relative to the opening quote, including UTF-8 characters.
	pub span: TextSpan,
}

impl StringLiteralError {
	pub(super) fn diagnostic(self, literal: SourceSpan) -> Diagnostic<FileId> {
		let reference = SourceSpan::new(
			literal.file_id,
			TextSpan::new(
				literal.span.start + u32::from(self.span.start),
				literal.span.start + u32::from(self.span.end),
			),
		);
		let (code, message, label) = match self.kind {
			StringLiteralErrorKind::UnknownEscape(ch) => (
				DiagnosticCode::UnknownCharacterEscape,
				format!("unknown character escape: `{}`", ch.escape_debug()),
				"unknown character escape",
			),
			StringLiteralErrorKind::Unterminated => (
				DiagnosticCode::UnterminatedStringLiteral,
				"unterminated string literal".to_string(),
				"missing closing quote",
			),
		};
		Diagnostic::error()
			.with_code(code.code())
			.with_message(message)
			.with_label(reference.primary_label().with_message(label))
	}
}

/// Decodes a quoted string token. Plain strings borrow their contents;
/// an owned buffer is allocated only when an escape needs decoding.
/// Unknown escapes are errors, rather than silently becoming literal backslashes.
pub fn unescape_string_literal(
	source: &str,
) -> Result<Cow<'_, str>, StringLiteralError> {
	let unterminated = || StringLiteralError {
		kind: StringLiteralErrorKind::Unterminated,
		span: TextSpan::new(
			TextOffset::ZERO,
			TextOffset::from(source.len() as u32),
		),
	};
	let mut chars = source.char_indices();
	if chars.next() != Some((0, '"')) {
		return Err(unterminated());
	}
	let mut decoded: Option<String> = None;
	while let Some((offset, ch)) = chars.next() {
		match ch {
			'"' if offset + 1 == source.len() => {
				return Ok(match decoded {
					Some(value) => Cow::Owned(value),
					None => Cow::Borrowed(&source[1..offset]),
				});
			}
			'"' => return Err(unterminated()),
			'\\' => {
				let Some((escape_offset, escape)) = chars.next() else {
					return Err(unterminated());
				};
				let value = match escape {
					'n' => '\n',
					'r' => '\r',
					't' => '\t',
					'\\' => '\\',
					'"' => '"',
					'0' => '\0',
					ch => {
						return Err(StringLiteralError {
							kind: StringLiteralErrorKind::UnknownEscape(ch),
							span: TextSpan::new(
								TextOffset::from(escape_offset as u32),
								TextOffset::from(
									(escape_offset + ch.len_utf8()) as u32,
								),
							),
						});
					}
				};
				decoded
					.get_or_insert_with(|| {
						String::with_capacity(source.len()) + &source[1..offset]
					})
					.push(value);
			}
			// A line break is `\n` whatever the file's line endings are.
			'\r' if source[offset + 1..].starts_with('\n') => {
				decoded.get_or_insert_with(|| {
					String::with_capacity(source.len()) + &source[1..offset]
				});
			}
			ch => {
				if let Some(output) = &mut decoded {
					output.push(ch);
				}
			}
		}
	}
	Err(unterminated())
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn decodes_supported_escapes_and_borrows_plain_strings() {
		for (source, expected) in [
			(r#""plain λ""#, "plain λ"),
			(r#""""#, ""),
			(r#""\n\r\t\\\"\0""#, "\n\r\t\\\"\0"),
			(r#""slash\\n""#, "slash\\n"),
		] {
			assert_eq!(unescape_string_literal(source).unwrap(), expected);
		}
		assert!(matches!(
			unescape_string_literal(r#""plain""#).unwrap(),
			Cow::Borrowed("plain")
		));
	}

	#[test]
	fn raw_crlf_line_breaks_decode_as_lf() {
		for (source, expected) in [
			("\"a\r\nb\"", "a\nb"),
			("\"a\rb\"", "a\rb"),
			("\"a\\r\\nb\"", "a\r\nb"),
		] {
			assert_eq!(unescape_string_literal(source).unwrap(), expected);
		}
		assert_eq!(parse_char_literal("'\r\n'"), Ok('\n'));
	}

	#[test]
	fn unknown_escapes_have_utf8_byte_ranges() {
		for (source, ch, start, end) in [
			(r#""\o""#, 'o', 2, 3),
			(r#""λ\💥""#, '💥', 4, 8),
			(r#""\x41""#, 'x', 2, 3),
		] {
			let error = unescape_string_literal(source).unwrap_err();
			assert_eq!(error.kind, StringLiteralErrorKind::UnknownEscape(ch));
			assert_eq!(error.span, TextSpan::from(start..end));
		}
	}

	#[test]
	fn escaped_quotes_and_dangling_backslashes_do_not_terminate_strings() {
		for source in ["\"", "\"text", "\"text\\", r#""text\""#, "not quoted"] {
			let error = unescape_string_literal(source).unwrap_err();
			assert_eq!(error.kind, StringLiteralErrorKind::Unterminated);
			assert_eq!(error.span, TextSpan::from(0..source.len() as u32));
		}
	}
	#[test]
	fn character_literals_decode_supported_escapes() {
		for (source, expected) in [
			("'λ'", 'λ'),
			(r"'\n'", '\n'),
			(r"'\r'", '\r'),
			(r"'\t'", '\t'),
			(r"'\\'", '\\'),
			(r"'\''", '\''),
			(r#"'\"'"#, '"'),
			(r"'\0'", '\0'),
			(r"'\x00'", '\0'),
			(r"'\x7f'", '\x7f'),
			(r"'\xFF'", 'ÿ'),
		] {
			assert_eq!(parse_char_literal(source), Ok(expected), "{source}");
		}
	}

	#[test]
	fn unknown_character_escapes_have_utf8_byte_ranges() {
		for (source, ch, end) in
			[(r"'\q'", 'q', 3), (r"'\💥'", '💥', 6), (r"'\λ'", 'λ', 4)]
		{
			assert_eq!(
				parse_char_literal(source),
				Err(CharLiteralError::UnknownEscape {
					ch,
					span: TextSpan::from(2..end),
				}),
			);
		}
	}

	#[test]
	fn malformed_character_literals_keep_their_existing_errors() {
		assert_eq!(parse_char_literal("''"), Err(CharLiteralError::Empty));
		for source in ["'ab'", r"'\x'", r"'\x0'", r"'\xGG'"] {
			assert_eq!(
				parse_char_literal(source),
				Err(CharLiteralError::TooLong),
				"{source}",
			);
		}
	}
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum CharLiteralError {
	Empty,
	TooLong,
	UnknownEscape { ch: char, span: TextSpan },
}

impl CharLiteralError {
	pub(super) fn diagnostic(self, literal: SourceSpan) -> Diagnostic<FileId> {
		let message = match self {
			Self::Empty => "empty character literal",
			Self::TooLong => "character literal may only contain one codepoint",
			Self::UnknownEscape { ch, span } => {
				return StringLiteralError {
					kind: StringLiteralErrorKind::UnknownEscape(ch),
					span,
				}
				.diagnostic(literal);
			}
		};
		Diagnostic::error()
			.with_code(DiagnosticCode::InvalidCharacterLiteral.code())
			.with_message(message)
			.with_label(literal.primary_label())
	}
}

pub fn parse_char_literal(s: &str) -> Result<char, CharLiteralError> {
	let content = if s.starts_with('\'') && s.ends_with('\'') && s.len() >= 2 {
		&s[1..s.len() - 1]
	} else {
		s
	};

	let mut chars = content.chars();
	let value = match chars.next() {
		None => return Err(CharLiteralError::Empty),
		Some('\\') => match chars.next() {
			None => return Err(CharLiteralError::Empty),
			Some('n') => '\n',
			Some('r') => '\r',
			Some('t') => '\t',
			Some('\\') => '\\',
			Some('\'') => '\'',
			Some('"') => '"',
			Some('0') => '\0',
			Some('x') => {
				let hi = chars.next().and_then(|c| c.to_digit(16));
				let lo = chars.next().and_then(|c| c.to_digit(16));
				match (hi, lo) {
					(Some(h), Some(l)) => {
						let codepoint = h * 16 + l;
						char::from_u32(codepoint).unwrap()
					}
					_ => return Err(CharLiteralError::TooLong),
				}
			}
			Some(ch) => {
				let content_offset = usize::from(s.len() != content.len());
				let offset = content_offset + content.len()
					- chars.as_str().len()
					- ch.len_utf8();
				return Err(CharLiteralError::UnknownEscape {
					ch,
					span: TextSpan::from(
						offset as u32..(offset + ch.len_utf8()) as u32,
					),
				});
			}
		},
		Some('\r') if chars.as_str() == "\n" => chars.next().unwrap(),
		Some(c) => c,
	};

	if chars.next().is_some() {
		return Err(CharLiteralError::TooLong);
	}

	Ok(value)
}

/// An integer type, for the range of a literal or a constant of it.
#[derive(Clone, Copy)]
pub(super) enum Integer {
	I8,
	U8,
	I16,
	U16,
	I32,
	U32,
	I64,
	U64,
}

impl Integer {
	pub(super) fn from_type(ty: TypeIndex) -> Option<Self> {
		Some(match ty {
			TypeIndex::U8 => Self::U8,
			TypeIndex::I8 => Self::I8,
			TypeIndex::U16 => Self::U16,
			TypeIndex::I16 => Self::I16,
			TypeIndex::U32 => Self::U32,
			TypeIndex::I32 => Self::I32,
			TypeIndex::U64 => Self::U64,
			TypeIndex::I64 => Self::I64,
			_ => return None,
		})
	}

	/// Whether `value` is in the type's range.
	pub(super) fn contains(self, value: i128) -> bool {
		i128::from(self.min()) <= value && value <= i128::from(self.max())
	}

	pub(super) fn is_signed(self) -> bool {
		match self {
			Self::I8 | Self::I16 | Self::I32 | Self::I64 => true,
			Self::U8 | Self::U16 | Self::U32 | Self::U64 => false,
		}
	}

	pub(super) fn max(self) -> u64 {
		match self {
			Self::I8 => i8::MAX as u64,
			Self::U8 => u8::MAX as u64,
			Self::I16 => i16::MAX as u64,
			Self::U16 => u16::MAX as u64,
			Self::I32 => i32::MAX as u64,
			Self::U32 => u32::MAX as u64,
			Self::I64 => i64::MAX as u64,
			Self::U64 => u64::MAX,
		}
	}

	fn min(self) -> i64 {
		match self {
			Self::I8 => i8::MIN as i64,
			Self::U8 => 0,
			Self::I16 => i16::MIN as i64,
			Self::U16 => 0,
			Self::I32 => i32::MIN as i64,
			Self::U32 => 0,
			Self::I64 => i64::MIN,
			Self::U64 => 0,
		}
	}
}

#[derive(Clone, Copy)]
pub(super) enum Float {
	F32,
	F64,
}

impl Float {
	pub(super) fn from_type(ty: TypeIndex) -> Option<Self> {
		Some(match ty {
			TypeIndex::F32 => Self::F32,
			TypeIndex::F64 => Self::F64,
			_ => return None,
		})
	}

	fn mantissa_bits(self) -> u32 {
		match self {
			Self::F32 => 24,
			Self::F64 => 53,
		}
	}

	/// Whether the integer `value` is a value of the type, exactly.
	fn holds_exactly(self, value: i128) -> bool {
		let value = value.unsigned_abs();
		value == 0
			|| 128 - value.leading_zeros() - value.trailing_zeros()
				<= self.mantissa_bits()
	}
}

/// A concrete type a target may be: the target itself, or, for an abstract
/// target, a member of a typeset it is bounded by, as written. An untyped
/// value given the target must be representable as every one.
#[derive(Clone, Copy)]
pub(super) enum ConcreteType {
	Target(TypeIndex),
	Member(TypesetIdx, Spanned<TypeIndex>),
}

/// An exact compile-time value, checked against a type
/// (`Semantics::check_representable`).
#[derive(Clone, Copy)]
pub(super) enum ExactValue {
	Integer(i128),
	Char(char),
	Float(DecimalFloat),
}

/// How a report names a value checked against a type.
#[derive(Clone, Copy)]
pub(super) enum Represented<'a> {
	/// A constant written as its value (`300`, `'a'`), named by it:
	/// "constant `300`".
	Unnamed,
	/// A named untyped constant, named with its value: "constant
	/// `BIG = 300`".
	Named(&'a str),
}

/// Why a value is not representable as a type
/// (`Semantics::check_representable`).
pub(super) enum NotRepresentable {
	/// Reported as a value that type cannot represent.
	Report(Diagnostic<FileId>),
	/// The type is of another kind (a `Bool` for an integer): the caller's
	/// mismatch to report, which knows what was expected.
	WrongKind,
}

/// Why a concrete type cannot represent a value, of whichever kind it is.
#[derive(Clone, Copy)]
enum UnrepresentableValue {
	/// Outside an integer type's range.
	OutOfRange,
	/// Not exactly a value of a float type.
	Inexact,
	/// It reads as infinity at a float type's width.
	TooLarge,
	/// It is nonzero but rounds to zero at a float type's width.
	TooSmall,
	/// The type holds no value of its kind.
	WrongKind,
}

/// Why a concrete type cannot represent an integer.
#[derive(Clone, Copy)]
pub(super) enum UnrepresentableInteger {
	/// Outside an integer type's range.
	OutOfRange,
	/// Not exactly a value of a float type.
	Inexact,
	/// Neither an integer nor a float type.
	WrongKind,
}

/// Why a concrete type cannot represent a character.
#[derive(Clone, Copy)]
pub(super) enum UnrepresentableChar {
	/// A code point outside an integer type's range.
	OutOfRange,
	/// Neither `Char` nor an integer type.
	WrongKind,
}

/// Why a concrete type cannot represent a float literal.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug))]
pub(super) enum UnrepresentableFloat {
	/// It reads as infinity at the concrete type's width.
	TooLarge,
	/// It is nonzero but rounds to zero at the concrete type's width.
	TooSmall,
	/// It is no float type.
	WrongKind,
}

impl ConcreteType {
	pub(super) fn ty(&self) -> TypeIndex {
		match *self {
			ConcreteType::Target(ty) => ty,
			ConcreteType::Member(_, member) => member.inner,
		}
	}

	/// An integer: an integer type's value, or a float type's exactly.
	pub(super) fn holds_integer(
		&self,
		value: i128,
	) -> Result<(), UnrepresentableInteger> {
		if let Some(integer) = Integer::from_type(self.ty()) {
			integer
				.contains(value)
				.then_some(())
				.ok_or(UnrepresentableInteger::OutOfRange)
		} else if let Some(float) = Float::from_type(self.ty()) {
			float
				.holds_exactly(value)
				.then_some(())
				.ok_or(UnrepresentableInteger::Inexact)
		} else {
			Err(UnrepresentableInteger::WrongKind)
		}
	}

	/// A character: a `Char`, or an integer type its code point is a value
	/// of.
	pub(super) fn holds_char(
		&self,
		code_point: u32,
	) -> Result<(), UnrepresentableChar> {
		if self.ty() == TypeIndex::CHAR {
			return Ok(());
		}
		match Integer::from_type(self.ty()) {
			Some(integer) if integer.contains(i128::from(code_point)) => Ok(()),
			Some(_) => Err(UnrepresentableChar::OutOfRange),
			None => Err(UnrepresentableChar::WrongKind),
		}
	}

	/// Whether `op` means anything over a value of the concrete type.
	pub(super) fn allows_unary(&self, op: UnaryOp) -> bool {
		let ty = self.ty();
		match op {
			UnaryOp::InvertSign => {
				Integer::from_type(ty).is_some_and(Integer::is_signed)
					|| Float::from_type(ty).is_some()
			}
			UnaryOp::BitNot => Integer::from_type(ty).is_some(),
			UnaryOp::Not => false,
		}
	}
}

/// What an untyped constant reads as.
pub(super) enum UntypedValue {
	Known(i128),
	KnownFloat(DecimalFloat),
	/// A trait's constant over a `Self` not known here: only a representability
	/// clause says what it is representable as.
	Abstract,
	/// It has no value; why was reported where it is.
	Failed,
}

impl Semantics {
	/// Convert an exact decimal once, directly at the concrete target width.
	pub(super) fn read_float_literal(
		&self,
		literal: DecimalFloat,
		concrete: ConcreteType,
	) -> Result<f64, UnrepresentableFloat> {
		let read = match Float::from_type(concrete.ty()) {
			Some(Float::F32) => self.numbers.to_f32(literal).map(f64::from),
			Some(Float::F64) => self.numbers.to_f64(literal),
			None => return Err(UnrepresentableFloat::WrongKind),
		};
		read.map_err(|error| match error {
			FloatRangeError::TooLarge => UnrepresentableFloat::TooLarge,
			FloatRangeError::TooSmall => UnrepresentableFloat::TooSmall,
		})
	}

	/// The value of `constant` read with `args` (a trait constant's are
	/// `[Self]`), in `env`.
	pub(super) fn untyped_value(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		constant: ConstIdx,
		args: &[TypeIndex],
	) -> Result<UntypedValue, SolverError> {
		let resolved = match self.resolve_constant(strings, env, constant, args)
		{
			Ok(resolved) => resolved,
			Err(SolverError::Pending) => return Err(SolverError::Pending),
			Err(_) => return Ok(UntypedValue::Failed),
		};
		Ok(match resolved {
			ResolvedConstant::Exact(value) => UntypedValue::Known(value),
			ResolvedConstant::Length(length) => {
				let length = match self.normalize(
					strings,
					env,
					length,
					NormalizationDepth::Deep,
					RewriteMode::TypesAndValues,
				) {
					Ok(length) => length,
					Err(SolverError::Pending) => {
						return Err(SolverError::Pending);
					}
					Err(_) => return Ok(UntypedValue::Failed),
				};
				match *self.types.resolve(length) {
					Type::Value { bits } => {
						UntypedValue::Known(i128::from(bits))
					}
					_ => UntypedValue::Abstract,
				}
			}
			ResolvedConstant::Instance(instance) => {
				match self.instance_value(strings, instance, None) {
					Ok(EvaluatedConst::Int(value)) => {
						UntypedValue::Known(*value)
					}
					Ok(EvaluatedConst::Float(value)) => {
						UntypedValue::KnownFloat(*value)
					}
					_ => UntypedValue::Failed,
				}
			}
			ResolvedConstant::Abstract => UntypedValue::Abstract,
			ResolvedConstant::DataEnd(_) => {
				unreachable!("`Memory::DATA_END` is a pointer, not untyped")
			}
			ResolvedConstant::Item => {
				unreachable!("an item's `SELF` is the item, not untyped")
			}
		})
	}

	/// The types an untyped value given `ty` must be representable as: `ty`
	/// itself when it is a scalar or `Char`, or every member of every typeset
	/// an abstract `ty` is bounded by. Empty when no untyped value can be
	/// given `ty`.
	pub(super) fn concrete_types(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Vec<ConcreteType> {
		if Integer::from_type(ty).is_some()
			|| Float::from_type(ty).is_some()
			|| ty == TypeIndex::CHAR
		{
			return vec![ConcreteType::Target(ty)];
		}
		// An abstract type is constrained by its own bounds alone, so read
		// the typesets those name rather than probing every typeset.
		let mut concrete_types = Vec::new();
		for trait_index in self.clause_tables().declared_traits(
			&self.types,
			env,
			ty,
			self.solver.state.recursion_budget,
		) {
			let Some(typeset) =
				self.decls.traits[usize::from(trait_index)].typeset
			else {
				continue;
			};
			for &member in self.typeset_members(typeset) {
				concrete_types.push(ConcreteType::Member(typeset, member));
			}
		}
		concrete_types
	}

	/// The integers every concrete type of `ty` holds, as an inclusive range.
	/// `None` when a concrete type is no integer type, or there is none.
	fn integer_range(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> Option<(i128, i128)> {
		let mut range: Option<(i128, i128)> = None;
		for concrete in self.concrete_types(env, ty) {
			let integer = Integer::from_type(concrete.ty())?;
			let (low, high) =
				(i128::from(integer.min()), i128::from(integer.max()));
			let (lowest, highest) = range.unwrap_or((low, high));
			range = Some((lowest.max(low), highest.min(high)));
		}
		range
	}

	/// Whether `value` is representable as `ty`.
	pub(super) fn value_representable(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		value: i128,
	) -> bool {
		self.integer_range(env, ty)
			.is_some_and(|(low, high)| low <= value && value <= high)
	}

	pub(super) fn float_representable(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		value: DecimalFloat,
	) -> bool {
		let concrete = self.concrete_types(env, ty);
		!concrete.is_empty()
			&& concrete
				.iter()
				.all(|&ty| self.read_float_literal(value, ty).is_ok())
	}

	/// Whether being representable as `assumed` implies being representable as
	/// `target`.
	pub(super) fn representable_implies(
		&self,
		env: AssumptionEnvIdx,
		assumed: TypeIndex,
		target: TypeIndex,
	) -> bool {
		if assumed == target {
			return true;
		}
		let assumed_types = self.concrete_types(env, assumed);
		let targets = self.concrete_types(env, target);
		let fits_f32 = assumed_types.iter().any(|ty| ty.ty() == TypeIndex::F32);
		let fits_f64 = fits_f32
			|| assumed_types.iter().any(|ty| ty.ty() == TypeIndex::F64);
		if fits_f64
			&& !targets.is_empty()
			&& targets.iter().all(|ty| {
				ty.ty() == TypeIndex::F64
					|| (fits_f32 && ty.ty() == TypeIndex::F32)
			}) {
			return true;
		}
		match (
			self.integer_range(env, assumed),
			self.integer_range(env, target),
		) {
			(Some((low, high)), Some((lowest, highest))) => {
				lowest <= low && high <= highest
			}
			_ => false,
		}
	}

	/// Whether a representability clause in `env`, or on a declaration along
	/// `subject`'s projection path, says `subject`'s `constant` is
	/// representable as `ty` (normalized).
	pub(super) fn assumed_representable(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		subject: TypeIndex,
		constant: ConstIdx,
		ty: TypeIndex,
	) -> Result<bool, SolverError> {
		let tables = self.clause_tables();
		let sources = tables.declarations_of(
			&self.types,
			env,
			subject,
			self.solver.state.recursion_budget,
		);
		match sources.readiness {
			Readiness::Ready => {}
			Readiness::Pending => return Err(SolverError::Pending),
			Readiness::Overflowed => return Err(SolverError::Overflow),
		}
		let mut stated = Vec::new();
		for source in sources {
			for clause in tables.clauses.representable(source.clauses.range()) {
				if clause.target.constant == constant
					&& source.names(
						&self.types,
						&self.generic_frames,
						clause.subject,
						subject,
					) {
					stated.push((clause.ty, source.context));
				}
			}
		}
		for (assumed, context) in stated {
			// A declaration's clause names its trait's `Self`, which is the
			// projection's base here.
			let assumed = match context {
				Some(context) => self.types.substitute(
					assumed,
					Substitution {
						frames: &self.generic_frames,
						frame: context.frame,
						args: &[context.receiver],
					},
				),
				None => assumed,
			};
			let assumed = self.normalize(
				strings,
				env,
				assumed,
				NormalizationDepth::Deep,
				RewriteMode::TypesAndValues,
			)?;
			if self.representable_implies(env, assumed, ty) {
				return Ok(true);
			}
		}
		Ok(false)
	}

	/// Whether `value` is representable as `target`: as `target`, or as every
	/// member of the typesets an abstract `target` is bounded by. The first
	/// type that cannot represent it is reported, `value` named as `what`
	/// says, the same wherever a constant meets a type, written as its value
	/// or by its name: in a body, as an array's length, as a constant
	/// argument, as a pattern. A concrete type of another kind (a `Bool` for
	/// an integer) is `WrongKind`, for the caller to report as its own
	/// mismatch.
	pub(super) fn check_representable(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		target: TypeIndex,
		value: ExactValue,
		what: Represented<'_>,
		at: SourceSpan,
	) -> Result<(), NotRepresentable> {
		for concrete in self.concrete_types(env, target) {
			let Err(reason) = self.holds(concrete, value) else {
				continue;
			};
			return Err(match (concrete, reason) {
				(ConcreteType::Target(_), UnrepresentableValue::WrongKind) => {
					NotRepresentable::WrongKind
				}
				_ => NotRepresentable::Report(self.report_unrepresentable(
					strings, value, what, concrete, reason, at,
				)),
			});
		}
		Ok(())
	}

	/// E2005, E2007, E2061, E2062, or E2033 for a member of a typeset:
	/// `value`, named as `what` says, is not held by `concrete`.
	fn report_unrepresentable(
		&self,
		strings: &StringInterner,
		value: ExactValue,
		what: Represented<'_>,
		concrete: ConcreteType,
		reason: UnrepresentableValue,
		at: SourceSpan,
	) -> Diagnostic<FileId> {
		// "constant `300`", "constant `BIG = 300`".
		let mut message = String::from("constant `");
		if let Represented::Named(name) = what {
			message.push_str(name);
			message.push_str(" = ");
		}
		match value {
			ExactValue::Integer(value) => write!(message, "{value}"),
			ExactValue::Char(value) => write!(message, "{value:?}"),
			ExactValue::Float(value) => {
				message.push_str(&self.numbers.decimal_text(value));
				Ok(())
			}
		}
		.expect("writing to a String cannot fail");
		message.push('`');
		let ty = match concrete {
			ConcreteType::Member(typeset, member) => {
				return self.report_typeset_member(
					strings, message, typeset, member, at,
				);
			}
			ConcreteType::Target(ty) => {
				self.type_formatter(strings).display_type(ty)
			}
		};
		let (code, predicate, label) = match reason {
			UnrepresentableValue::OutOfRange => (
				DiagnosticCode::ConstantOutOfRange,
				"cannot be represented as",
				Some(format!("out of range for `{ty}`")),
			),
			UnrepresentableValue::Inexact => (
				DiagnosticCode::ConstantNotExact,
				"cannot be represented exactly as",
				None,
			),
			UnrepresentableValue::TooLarge => {
				(DiagnosticCode::ConstantTooLarge, "is too large for", None)
			}
			UnrepresentableValue::TooSmall => (
				DiagnosticCode::ConstantTooSmall,
				"is too small to represent in",
				None,
			),
			UnrepresentableValue::WrongKind => {
				unreachable!("a value of another kind is its caller's mismatch")
			}
		};
		write!(message, " {predicate} `{ty}`")
			.expect("writing to a String cannot fail");
		let label = match label {
			Some(label) => at.primary_label().with_message(label),
			None => at.primary_label(),
		};
		Diagnostic::error()
			.with_code(code.code())
			.with_message(message)
			.with_label(label)
	}

	/// Why `concrete` cannot represent `value`, of whichever kind it is.
	fn holds(
		&self,
		concrete: ConcreteType,
		value: ExactValue,
	) -> Result<(), UnrepresentableValue> {
		match value {
			ExactValue::Integer(value) => concrete
				.holds_integer(value)
				.map_err(|reason| match reason {
					UnrepresentableInteger::OutOfRange => {
						UnrepresentableValue::OutOfRange
					}
					UnrepresentableInteger::Inexact => {
						UnrepresentableValue::Inexact
					}
					UnrepresentableInteger::WrongKind => {
						UnrepresentableValue::WrongKind
					}
				}),
			ExactValue::Char(value) => concrete
				.holds_char(u32::from(value))
				.map_err(|reason| match reason {
					UnrepresentableChar::OutOfRange => {
						UnrepresentableValue::OutOfRange
					}
					UnrepresentableChar::WrongKind => {
						UnrepresentableValue::WrongKind
					}
				}),
			ExactValue::Float(value) => self
				.read_float_literal(value, concrete)
				.map(|_| ())
				.map_err(|reason| match reason {
					UnrepresentableFloat::TooLarge => {
						UnrepresentableValue::TooLarge
					}
					UnrepresentableFloat::TooSmall => {
						UnrepresentableValue::TooSmall
					}
					UnrepresentableFloat::WrongKind => {
						UnrepresentableValue::WrongKind
					}
				}),
		}
	}

	/// E2002: a value of type `found` is given at `at`, where `expected` is.
	pub(super) fn report_mismatch(
		&self,
		strings: &StringInterner,
		at: SourceSpan,
		expected: TypeIndex,
		found: TypeIndex,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter(strings);
		Diagnostic::error()
			.with_code(DiagnosticCode::TypeMistmatch.code())
			.with_message("type mismatch")
			.with_label(at.primary_label().with_message(format!(
				"expected `{}`, found `{}`",
				formatter.display_type(expected),
				formatter.display_type(found)
			)))
	}

	/// E2033: `what` is not representable as `member`, one of the members of
	/// `typeset` an abstract target may be.
	pub(super) fn report_typeset_member(
		&self,
		strings: &StringInterner,
		mut what: String,
		typeset: TypesetIdx,
		member: Spanned<TypeIndex>,
		at: SourceSpan,
	) -> Diagnostic<FileId> {
		let decl = &self.decls.typesets[usize::from(typeset)];
		let name = strings
			.resolve(self.decls.item(decl.loc).name.inner)
			.unwrap();
		let member_name =
			self.type_formatter(strings).display_type(member.inner);
		write!(
			what,
			" is not representable by every member of typeset `{name}`"
		)
		.expect("writing to a String cannot fail");
		Diagnostic::error()
			.with_code(DiagnosticCode::TypesetBoundViolation.code())
			.with_message(what)
			.with_label(at.primary_label().with_message(format!(
				"cannot be represented as `{member_name}`"
			)))
			.with_label(
				SourceSpan::new(self.decls.file_id(decl.loc), member.span)
					.secondary_label()
					.with_message(format!("`{member_name}` is a member here")),
			)
	}

	/// E2102: a bound states what `constant` is representable as, but the
	/// constant has a type, `declared`.
	pub(super) fn report_typed_constant_bound(
		&self,
		strings: &StringInterner,
		at: SourceSpan,
		constant: ConstIdx,
		declared: TypeIndex,
	) -> Diagnostic<FileId> {
		let decl = &self.decls.constants[usize::from(constant)];
		let name = strings
			.resolve(self.decls.item(decl.loc).name.inner)
			.unwrap();
		let declared = self.type_formatter(strings).display_type(declared);
		Diagnostic::error()
			.with_code(DiagnosticCode::TypedConstantBound.code())
			.with_message(format!(
				"constant `{name}` has a type, so a bound cannot state what it \
				 is representable as"
			))
			.with_label(at.primary_label())
			.with_label(
				self.decls
					.declaration_span(decl.loc)
					.secondary_label()
					.with_message(format!(
						"`{name}` is declared `{declared}` here"
					)),
			)
			.with_note(
				"only an untyped constant (`const_int`, `const_float`, `const_char`) takes its type \
				 from where it is used",
			)
	}

	/// `subject`'s `constant` is not representable as `ty`, which the entry
	/// `source` requires: `value` is its value, or `None` when it has none
	/// here and no representability clause in scope says it is.
	pub(super) fn report_unrepresentable_constant(
		&mut self,
		strings: &StringInterner,
		reference: SourceSpan,
		(subject, constant): (TypeIndex, ConstIdx),
		ty: TypeIndex,
		value: Option<i128>,
		source: Option<(BindingRef, GenericFrameOwner)>,
	) -> Diagnostic<FileId> {
		let read = self.types.intern_const_ref(constant, &[subject]);
		let formatter = self.type_formatter(strings);
		let (read, ty) =
			(formatter.display_type(read), formatter.display_type(ty));
		let name = self.decls.name(constant).inner;
		let name = strings.resolve(name).unwrap();
		let label = match value {
			Some(value) => {
				format!("its value `{value}` is out of range for `{ty}`")
			}
			None => "its value is not known here".to_owned(),
		};
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::UnrepresentableConstant.code())
			.with_message(format!(
				"constant `{read}` cannot be represented as `{ty}`"
			))
			.with_label(reference.primary_label().with_message(label));
		if let Some((source, owner)) = source {
			diagnostic = diagnostic.with_label(
				self.binding_span(source).secondary_label().with_message(
					match owner.name(&self.decls) {
						Some(owner) => format!(
							"required by this bound in `{}`",
							strings.resolve(owner.inner).unwrap()
						),
						None => "required by this bound".to_owned(),
					},
				),
			);
		}
		if value.is_none() {
			diagnostic = diagnostic.with_note(format!(
				"state it in a bound: `where {{ const {name}: {ty} }}`"
			));
		}
		diagnostic
	}
}
