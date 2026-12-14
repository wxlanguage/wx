use std::borrow::Cow;
use std::fmt::Write as _;

use codespan_reporting::diagnostic::{Diagnostic, Label};
use smallvec::SmallVec;

use super::clauses::{
	AssumptionEnvIdx, Readiness, RepresentableSource, trait_constant_subject,
};
use super::decls::{ConstIdx, MemberOwner, TraitImplIdx, TypesetIdx};
use super::eval::{EvaluatedConst, ResolvedConstant};
use super::numbers::{DecimalFloat, FloatRangeError};
use super::signatures::Semantics;
use super::solver::{NormalizationDepth, RewriteMode, SolverError};
use super::types::{
	GenericFrameOwner, ImplArgs, Substitution, Type, TypeIndex,
};
use crate::ast::{StringInterner, UnaryOp};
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

	pub(super) fn min(self) -> i64 {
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

/// A member of a typeset: its type, and the synthetic impl that makes it
/// one, which records where the typeset lists it.
#[derive(Clone, Copy)]
pub(super) struct TypesetMember {
	pub(super) typeset: TypesetIdx,
	pub(super) impl_index: TraitImplIdx,
	pub(super) ty: TypeIndex,
}

/// The concrete types a type may be. An untyped value given the type must be
/// representable as every one.
pub(super) enum ConcreteTypes {
	/// The type itself, a concrete one.
	Target(TypeIndex),
	/// An abstract type no typeset bounds: the types implementing its bounds,
	/// which are open, so none is known.
	Open,
	/// The members every typeset bounding an abstract type shares, as the
	/// first of them lists them. None when they share none, and then no type
	/// satisfies its bounds: what holds for each of its types holds for it.
	Closed(Vec<TypesetMember>),
}

impl ConcreteTypes {
	/// Whether every one of the types satisfies `f`; not when they are open.
	pub(super) fn all(&self, mut f: impl FnMut(TypeIndex) -> bool) -> bool {
		match self {
			ConcreteTypes::Target(ty) => f(*ty),
			ConcreteTypes::Open => false,
			ConcreteTypes::Closed(members) => {
				members.iter().all(|member| f(member.ty))
			}
		}
	}

	/// The integers every one of the types holds: every integer when there is
	/// none. `None` when one is no integer type, or they are open.
	fn integer_range(&self) -> Option<IntegerRange> {
		let range = |ty| Integer::from_type(ty).map(IntegerRange::of);
		match self {
			ConcreteTypes::Target(ty) => range(*ty),
			ConcreteTypes::Open => None,
			ConcreteTypes::Closed(members) => {
				members.iter().try_fold(IntegerRange::ALL, |held, member| {
					Some(held.intersection(range(member.ty)?))
				})
			}
		}
	}

	/// Whether one of the types satisfies `f`; not when they are open.
	pub(super) fn any(&self, mut f: impl FnMut(TypeIndex) -> bool) -> bool {
		match self {
			ConcreteTypes::Target(ty) => f(*ty),
			ConcreteTypes::Open => false,
			ConcreteTypes::Closed(members) => {
				members.iter().any(|member| f(member.ty))
			}
		}
	}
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

/// The integers from `lowest` to `highest`, inclusive.
#[derive(Clone, Copy)]
pub(super) struct IntegerRange {
	lowest: i128,
	highest: i128,
}

impl IntegerRange {
	const ALL: IntegerRange = IntegerRange {
		lowest: i128::MIN,
		highest: i128::MAX,
	};

	fn of(integer: Integer) -> IntegerRange {
		IntegerRange {
			lowest: i128::from(integer.min()),
			highest: i128::from(integer.max()),
		}
	}

	fn contains(self, value: i128) -> bool {
		self.lowest <= value && value <= self.highest
	}

	fn contains_range(self, other: IntegerRange) -> bool {
		self.lowest <= other.lowest && other.highest <= self.highest
	}

	fn intersection(self, other: IntegerRange) -> IntegerRange {
		IntegerRange {
			lowest: self.lowest.max(other.lowest),
			highest: self.highest.min(other.highest),
		}
	}
}

/// Whether the concrete `ty` holds the integer `value`: as an integer type's
/// value, or a float type's exactly.
fn holds_integer(
	ty: TypeIndex,
	value: i128,
) -> Result<(), UnrepresentableInteger> {
	if let Some(integer) = Integer::from_type(ty) {
		integer
			.contains(value)
			.then_some(())
			.ok_or(UnrepresentableInteger::OutOfRange)
	} else if let Some(float) = Float::from_type(ty) {
		float
			.holds_exactly(value)
			.then_some(())
			.ok_or(UnrepresentableInteger::Inexact)
	} else {
		Err(UnrepresentableInteger::WrongKind)
	}
}

/// Whether the concrete `ty` holds a character: as a `Char`, or as an integer
/// type its code point is a value of.
fn holds_char(
	ty: TypeIndex,
	code_point: u32,
) -> Result<(), UnrepresentableChar> {
	if ty == TypeIndex::CHAR {
		return Ok(());
	}
	match Integer::from_type(ty) {
		Some(integer) if integer.contains(i128::from(code_point)) => Ok(()),
		Some(_) => Err(UnrepresentableChar::OutOfRange),
		None => Err(UnrepresentableChar::WrongKind),
	}
}

/// Whether `op` means anything over a value of the concrete `ty`.
pub(super) fn allows_unary(ty: TypeIndex, op: UnaryOp) -> bool {
	match op {
		UnaryOp::InvertSign => {
			Integer::from_type(ty).is_some_and(Integer::is_signed)
				|| Float::from_type(ty).is_some()
		}
		UnaryOp::BitNot => Integer::from_type(ty).is_some(),
		UnaryOp::Not => false,
	}
}

/// What an untyped constant reads as.
pub(super) enum UntypedValue {
	Known(i128),
	KnownFloat(DecimalFloat),
	/// Not known here (`ResolvedConstant::Abstract`): a representability
	/// clause says what it is representable as, or, for a trait's constant,
	/// the values the typeset members its `Self` may be give it.
	Abstract(MemberValues),
	/// It has no value; why was reported where it is.
	Failed,
}

/// The values of a trait constant over an abstract `Self`, one for each
/// typeset member `Self` may be: `<T as Sized>::SIZE` with `T: Integer` is 1,
/// 2, 4 or 8.
#[derive(Clone, Copy)]
pub(super) enum MemberValues {
	/// Not known: no typeset bounds `Self`, the constant is no integer, or a
	/// member gives it no value.
	Unknown,
	/// The least and greatest of all its values, as typesets are closed:
	/// a value is representable as an integer type when both are. `None`
	/// when no type satisfies the bounds of `Self`, and it has no value.
	Closed(Option<MemberExtremes>),
}

/// The members giving a trait constant its least and greatest values.
#[derive(Clone, Copy)]
pub(super) struct MemberExtremes {
	pub(super) least: MemberValue,
	pub(super) greatest: MemberValue,
}

/// A trait constant's value when its `Self` is `member`.
#[derive(Clone, Copy)]
pub(super) struct MemberValue {
	pub(super) member: TypesetMember,
	pub(super) value: i128,
}

/// What is known, where it is used, of a constant's value that is not
/// representable as a type.
#[derive(Clone, Copy)]
pub(super) enum RejectedValue {
	/// Its `Self` is abstract, and no representability clause in scope says
	/// it is representable.
	Unknown,
	Known(i128),
	/// Its value for one of the typeset members its `Self` may be.
	ForMember(MemberValue),
}

impl Semantics {
	/// Convert an exact decimal once, directly at the concrete target width.
	pub(super) fn read_float_literal(
		&self,
		literal: DecimalFloat,
		ty: TypeIndex,
	) -> Result<f64, UnrepresentableFloat> {
		let read = match Float::from_type(ty) {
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
				match self.types.resolve(length).as_exact_int() {
					Some(value) => UntypedValue::Known(value),
					None => UntypedValue::Abstract(MemberValues::Unknown),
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
			ResolvedConstant::Abstract => {
				self.member_values(strings, env, constant, args)?
			}
			ResolvedConstant::DataEnd(_) => {
				unreachable!("`Memory::DATA_END` is a pointer, not untyped")
			}
			ResolvedConstant::Item => {
				unreachable!("an item's `SELF` is the item, not untyped")
			}
		})
	}

	/// `constant` read for each typeset member its `Self` in `args` may be,
	/// when it is a trait's integer constant and each member gives it a value;
	/// no values otherwise.
	fn member_values(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		constant: ConstIdx,
		args: &[TypeIndex],
	) -> Result<UntypedValue, SolverError> {
		let MemberOwner::Trait(trait_index) =
			self.decls.constants[usize::from(constant)].owner
		else {
			return Ok(UntypedValue::Abstract(MemberValues::Unknown));
		};
		if self.constants[usize::from(constant)].ty().as_written()
			!= TypeIndex::CONST_INT
		{
			return Ok(UntypedValue::Abstract(MemberValues::Unknown));
		}
		let position = self.trait_receiver_position(trait_index);
		let ConcreteTypes::Closed(members) =
			self.concrete_types(env, args[position])
		else {
			return Ok(UntypedValue::Abstract(MemberValues::Unknown));
		};
		let mut member_args = args.to_vec();
		let mut extremes: Option<MemberExtremes> = None;
		for member in members {
			member_args[position] = member.ty;
			let UntypedValue::Known(value) =
				self.untyped_value(strings, env, constant, &member_args)?
			else {
				return Ok(UntypedValue::Abstract(MemberValues::Unknown));
			};
			let read = MemberValue { member, value };
			extremes = Some(match extremes {
				None => MemberExtremes {
					least: read,
					greatest: read,
				},
				Some(MemberExtremes { least, greatest }) => MemberExtremes {
					least: if value < least.value { read } else { least },
					greatest: if value > greatest.value {
						read
					} else {
						greatest
					},
				},
			});
		}
		Ok(UntypedValue::Abstract(MemberValues::Closed(extremes)))
	}

	/// The types an untyped value given `ty` must be representable as: `ty`
	/// itself when it is concrete, or the members common to every typeset an
	/// abstract `ty` is bounded by, since it is one of each.
	pub(super) fn concrete_types(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
	) -> ConcreteTypes {
		if !self.types.is_abstract(ty) {
			return ConcreteTypes::Target(ty);
		}
		// An abstract type is constrained by its own bounds alone, so read
		// the typesets those name rather than probing every typeset.
		let mut typesets = self
			.clause_tables()
			.declared_traits(
				&self.types,
				env,
				ty,
				self.solver.state.recursion_budget,
			)
			.filter_map(|trait_ref| {
				self.decls.traits[usize::from(trait_ref.trait_index)].typeset
			});
		let Some(first) = typesets.next() else {
			return ConcreteTypes::Open;
		};
		let mut members: Vec<TypesetMember> = self
			.typeset_members(first)
			.iter()
			.zip(&self.decls.typesets[usize::from(first)].member_impls)
			.map(|(&ty, &impl_index)| TypesetMember {
				typeset: first,
				impl_index,
				ty,
			})
			.collect();
		for typeset in typesets {
			let others = self.typeset_members(typeset);
			members.retain(|member| others.contains(&member.ty));
		}
		ConcreteTypes::Closed(members)
	}

	/// Whether `value` is representable as `ty`.
	pub(super) fn value_representable(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		value: i128,
	) -> bool {
		self.concrete_types(env, ty)
			.integer_range()
			.is_some_and(|range| range.contains(value))
	}

	pub(super) fn float_representable(
		&self,
		env: AssumptionEnvIdx,
		ty: TypeIndex,
		value: DecimalFloat,
	) -> bool {
		self.concrete_types(env, ty)
			.all(|ty| self.read_float_literal(value, ty).is_ok())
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
		let targets = self.concrete_types(env, target);
		// Every value is representable as a type no type satisfies.
		if let ConcreteTypes::Closed(members) = &targets
			&& members.is_empty()
		{
			return true;
		}
		let assumed_types = self.concrete_types(env, assumed);
		let fits_f32 = assumed_types.any(|ty| ty == TypeIndex::F32);
		let fits_f64 = fits_f32 || assumed_types.any(|ty| ty == TypeIndex::F64);
		if fits_f64
			&& targets.all(|ty| {
				ty == TypeIndex::F64 || (fits_f32 && ty == TypeIndex::F32)
			}) {
			return true;
		}
		match (assumed_types.integer_range(), targets.integer_range()) {
			(Some(assumed), Some(target)) => target.contains_range(assumed),
			_ => false,
		}
	}

	/// Whether a representability clause in `env`, or on a declaration along
	/// its `Self`'s projection path, says the constant `reference` names is
	/// representable as `ty` (normalized).
	pub(super) fn assumed_representable(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		reference: TypeIndex,
		ty: TypeIndex,
	) -> Result<bool, SolverError> {
		let tables = self.clause_tables();
		let mut stated: SmallVec<
			[(TypeIndex, Option<super::clauses::SelfSubstitution>); 4],
		> = SmallVec::new();
		let trait_const = match *self.types.resolve(reference) {
			Type::ConstRef { constant, .. } => {
				trait_constant_subject(&self.types, &self.decls, reference)
					.map(|subject| (constant, subject))
			}
			Type::GenericParam { .. } => None,
			_ => unreachable!(
				"an abstract constant is read through a reference or \
				 constant parameter"
			),
		};
		match trait_const {
			// About its `Self`: the clauses along its projection path, then
			// the scope's.
			Some((constant, subject)) => {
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
				for source in sources {
					for clause in
						tables.clauses.representable(source.clauses.range())
					{
						let Type::ConstRef {
							constant: stated_constant,
							..
						} = *self.types.resolve(clause.constant)
						else {
							continue;
						};
						if stated_constant == constant
							&& let Some(clause_subject) =
								clause.trait_subject(&self.types, &self.decls)
							&& source.names(
								&self.types,
								&self.generic_frames,
								clause_subject,
								subject,
							) {
							stated.push((clause.ty, source.context));
						}
					}
				}
			}
			// About the reference or parameter itself, which only a scope's
			// clause names.
			None => {
				match tables.assumptions_readiness(env) {
					Readiness::Ready => {}
					Readiness::Pending => return Err(SolverError::Pending),
					Readiness::Overflowed => return Err(SolverError::Overflow),
				}
				for scope in tables.assumption_envs.chain(env) {
					for clause in
						tables.clauses.representable(scope.clauses.range())
					{
						if clause.constant == reference {
							stated.push((clause.ty, None));
						}
					}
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
		// An untyped `char` parameter or constant is always a valid `Char`.
		if ty == TypeIndex::CHAR
			&& self.types.const_param_type(reference)
				== Some(TypeIndex::CONST_CHAR)
		{
			return Ok(true);
		}
		if let Some(range) = self.concrete_types(env, ty).integer_range()
			&& self.proves_in_range(
				strings,
				env,
				reference,
				range.lowest,
				range.highest,
			)? {
			return Ok(true);
		}
		Ok(false)
	}

	/// Why the abstract constant `reference` names, of the typeset member
	/// values `members`, is not representable as `ty`; `None` when it is:
	/// every member's value is, or a representability clause in scope says
	/// so. A clause takes precedence, as it narrows the members a caller may
	/// pass.
	pub(super) fn abstract_constant_rejection(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		reference: TypeIndex,
		members: MemberValues,
		ty: TypeIndex,
	) -> Result<Option<RejectedValue>, SolverError> {
		let rejected = match members {
			MemberValues::Unknown => RejectedValue::Unknown,
			MemberValues::Closed(None) => return Ok(None),
			MemberValues::Closed(Some(MemberExtremes { least, greatest })) => {
				let range = self.concrete_types(env, ty).integer_range();
				let held = |member: MemberValue| {
					range.is_some_and(|range| range.contains(member.value))
				};
				match (held(least), held(greatest)) {
					(true, true) => return Ok(None),
					(false, _) => RejectedValue::ForMember(least),
					(true, false) => RejectedValue::ForMember(greatest),
				}
			}
		};
		if self.assumed_representable(strings, env, reference, ty)? {
			return Ok(None);
		}
		Ok(Some(rejected))
	}

	/// Whether `value` is representable as `target`: as `target`, or as every
	/// member the typesets an abstract `target` is bounded by share. The first
	/// type that cannot represent it is reported, `value` named as `what`
	/// says, the same wherever a constant meets a type, written as its value
	/// or by its name: in a body, as an array's length, as a constant
	/// argument, as a pattern. A concrete type of another kind (a `Bool` for
	/// an integer), or an open `target`, is `WrongKind`, for the caller to
	/// report as its own mismatch.
	pub(super) fn check_representable(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		target: TypeIndex,
		value: ExactValue,
		what: Represented<'_>,
		at: SourceSpan,
	) -> Result<(), NotRepresentable> {
		match self.concrete_types(env, target) {
			ConcreteTypes::Target(ty) => match self.holds(ty, value) {
				Ok(()) => Ok(()),
				Err(UnrepresentableValue::WrongKind) => {
					Err(NotRepresentable::WrongKind)
				}
				Err(reason) => {
					Err(NotRepresentable::Report(self.report_unrepresentable(
						strings, env, value, what, ty, reason, at,
					)))
				}
			},
			ConcreteTypes::Open => Err(NotRepresentable::WrongKind),
			ConcreteTypes::Closed(members) => {
				let Some(&member) = members
					.iter()
					.find(|member| self.holds(member.ty, value).is_err())
				else {
					return Ok(());
				};
				Err(NotRepresentable::Report(self.report_typeset_member(
					strings,
					env,
					self.describe_constant(value, what),
					target,
					member,
					at,
				)))
			}
		}
	}

	/// "constant `300`", "constant `BIG = 300`": `value`, named as `what`
	/// says.
	fn describe_constant(
		&self,
		value: ExactValue,
		what: Represented<'_>,
	) -> String {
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
		message
	}

	/// E2005, E2007, E2061, or E2062: `value`, named as `what` says, is not
	/// held by the concrete `ty`, for `reason`.
	fn report_unrepresentable(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		value: ExactValue,
		what: Represented<'_>,
		ty: TypeIndex,
		reason: UnrepresentableValue,
		at: SourceSpan,
	) -> Diagnostic<FileId> {
		let mut message = self.describe_constant(value, what);
		let ty = self.type_formatter_in(strings, env).display_type(ty);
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

	/// Why the concrete `ty` cannot represent `value`, of whichever kind it
	/// is.
	fn holds(
		&self,
		ty: TypeIndex,
		value: ExactValue,
	) -> Result<(), UnrepresentableValue> {
		match value {
			ExactValue::Integer(value) => {
				holds_integer(ty, value).map_err(|reason| match reason {
					UnrepresentableInteger::OutOfRange => {
						UnrepresentableValue::OutOfRange
					}
					UnrepresentableInteger::Inexact => {
						UnrepresentableValue::Inexact
					}
					UnrepresentableInteger::WrongKind => {
						UnrepresentableValue::WrongKind
					}
				})
			}
			ExactValue::Char(value) => holds_char(ty, u32::from(value))
				.map_err(|reason| match reason {
					UnrepresentableChar::OutOfRange => {
						UnrepresentableValue::OutOfRange
					}
					UnrepresentableChar::WrongKind => {
						UnrepresentableValue::WrongKind
					}
				}),
			ExactValue::Float(value) => self
				.read_float_literal(value, ty)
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
}

/// E2002: a value of type `found` is given at `at`, where `expected` is.
pub(super) fn report_mismatch(
	formatter: &super::format::TypeFormatter<'_>,
	at: SourceSpan,
	expected: TypeIndex,
	found: TypeIndex,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::TypeMistmatch.code())
		.with_message("type mismatch")
		.with_label(at.primary_label().with_message(format!(
			"expected `{}`, found `{}`",
			formatter.display_type(expected),
			formatter.display_type(found)
		)))
}

impl Semantics {
	/// E2033: `what` is not representable as `member` of `typeset`, one of
	/// the types the abstract `target` may be.
	pub(super) fn report_typeset_member(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		mut what: String,
		target: TypeIndex,
		member: TypesetMember,
		at: SourceSpan,
	) -> Diagnostic<FileId> {
		let formatter = self.type_formatter_in(strings, env);
		let member_name = formatter.display_type(member.ty);
		write!(
			what,
			" is not representable by every type `{}` may be",
			formatter.display_type(target)
		)
		.expect("writing to a String cannot fail");
		Diagnostic::error()
			.with_code(DiagnosticCode::TypesetBoundViolation.code())
			.with_message(what)
			.with_label(at.primary_label().with_message(format!(
				"cannot be represented as `{member_name}`"
			)))
			.with_label(self.typeset_member_label(strings, env, member))
	}

	/// "`u8` is a member of `Integer` here", where the typeset lists it.
	fn typeset_member_label(
		&self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		member: TypesetMember,
	) -> Label<FileId> {
		let decl = &self.decls.typesets[usize::from(member.typeset)];
		let typeset_name = strings
			.resolve(self.decls.item(decl.loc).name.inner)
			.unwrap();
		let member_name =
			self.type_formatter_in(strings, env).display_type(member.ty);
		let impl_decl = &self.decls.trait_impls[usize::from(member.impl_index)];
		SourceSpan::new(impl_decl.file_id, impl_decl.target_span)
			.secondary_label()
			.with_message(format!(
				"`{member_name}` is a member of `{typeset_name}` here"
			))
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
				"only an untyped constant (`int`, `float`, `char`) takes its type \
				 from where it is used",
			)
	}

	/// How a `const` clause names `read`, a reference to a constant that is
	/// no trait's: an impl's through its target as a root (`<Wrap<T>>::K`),
	/// a free one by its name.
	fn constant_clause_subject(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		read: TypeIndex,
	) -> String {
		let Type::ConstRef {
			constant,
			type_args,
		} = *self.types.resolve(read)
		else {
			unreachable!("a constant's clause names a reference")
		};
		let name = strings.resolve(self.decls.name(constant).inner).unwrap();
		let target = match self.decls.constants[usize::from(constant)].owner {
			MemberOwner::InherentImpl(index) => self.inherent_impls
				[usize::from(index)]
			.as_ref()
			.map(|signature| signature.target()),
			MemberOwner::TraitImpl(index) => self.trait_impls
				[usize::from(index)]
			.as_ref()
			.map(|signature| signature.target()),
			MemberOwner::Free | MemberOwner::Trait(_) => None,
		};
		let Some(target) = target else {
			return name.to_owned();
		};
		let args = ImplArgs::from_slice(self.types.list(type_args));
		let target = self.instantiate(target, &args);
		let target = self.type_formatter_in(strings, env).display_type(target);
		format!("<{target}>::{name}")
	}

	/// The constant `read` names is not representable as `ty`, which the
	/// entry `source` requires; `value` is what is known of its value here.
	pub(super) fn report_unrepresentable_constant(
		&mut self,
		strings: &StringInterner,
		env: AssumptionEnvIdx,
		reference: SourceSpan,
		read: TypeIndex,
		ty: TypeIndex,
		value: RejectedValue,
		source: Option<(RepresentableSource, GenericFrameOwner)>,
	) -> Diagnostic<FileId> {
		let (clause_subject, name) = match *self.types.resolve(read) {
			Type::ConstRef { constant, .. } => {
				let subject = match self.decls.constants[usize::from(constant)]
					.owner
				{
					MemberOwner::Trait(_) => None,
					_ => Some(self.constant_clause_subject(strings, env, read)),
				};
				let name = self.decls.name(constant).inner;
				(subject, strings.resolve(name).unwrap())
			}
			Type::GenericParam { name, .. } => {
				let name = strings.resolve(name).unwrap();
				(Some(name.to_owned()), name)
			}
			Type::IntValue { .. } | Type::CharValue(_) => (None, ""),
			_ => unreachable!(
				"an unrepresentable constant is read by a reference, \
				 parameter, or value"
			),
		};
		let formatter = self.type_formatter_in(strings, env);
		let (read, ty) =
			(formatter.display_type(read), formatter.display_type(ty));
		let label = match value {
			RejectedValue::Unknown => "its value is not known here".to_owned(),
			RejectedValue::Known(value) => {
				format!("its value `{value}` is out of range for `{ty}`")
			}
			RejectedValue::ForMember(MemberValue { member, value }) => {
				format!(
					"its value `{value}` for `{}` is out of range for `{ty}`",
					formatter.display_type(member.ty)
				)
			}
		};
		let mut diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::UnrepresentableConstant.code())
			.with_message(format!(
				"constant `{read}` cannot be represented as `{ty}`"
			))
			.with_label(reference.primary_label().with_message(label));
		if let RejectedValue::ForMember(MemberValue { member, .. }) = value {
			diagnostic = diagnostic
				.with_label(self.typeset_member_label(strings, env, member));
		}
		if let Some((source, owner)) = source {
			diagnostic = diagnostic.with_label(
				self.representable_span(source)
					.secondary_label()
					.with_message(match owner.name(&self.decls) {
						Some(owner) => format!(
							"required by this bound in `{}`",
							strings.resolve(owner.inner).unwrap()
						),
						None => "required by this bound".to_owned(),
					}),
			);
		}
		// A bound narrows the members a caller may pass, too.
		if !matches!(value, RejectedValue::Known(_)) {
			diagnostic = diagnostic.with_note(match clause_subject {
				None => format!(
					"state it in a bound: `Trait::{{ const {name}: {ty} }}`"
				),
				Some(subject) => {
					format!(
						"state it in a clause: `where (const {subject}: {ty})`"
					)
				}
			});
		}
		diagnostic
	}
}
