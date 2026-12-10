//! The parser: tokens to the AST, by recursive descent with a Pratt loop
//! for expressions. Every parse function that fails has reported why.

use std::borrow::Cow;

use codespan_reporting::diagnostic::{Diagnostic, Label};
use smallvec::{SmallVec, smallvec};
use string_interner::symbol::SymbolU32;

use super::lexer::{Lexer, Token};
use super::*;
use crate::{
	diagnostics::{DiagnosticCode, SourceSpan, TextOffset, TextSpan},
	vfs::{self, FileId},
};

fn report_unexpected_token(
	file_id: FileId,
	received: Spanned<Token>,
	expected: Token,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"expected `{}`, found `{}`",
			expected, received.inner
		))
		.with_label(
			Label::primary(file_id, received.span)
				.with_message(format!("expected `{}`", expected)),
		)
}

/// A `.` with no member after it. A keyword is named by its text, since it
/// is lexed as an identifier: `x.` on a line of its own is followed by the
/// next statement's `local`.
fn report_missing_member(
	file_id: FileId,
	received: Spanned<Token>,
	source: &str,
) -> Diagnostic<FileId> {
	let found = match received.inner {
		Token::Identifier => received.span.extract_str(source).to_string(),
		token => token.to_string(),
	};
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"expected a member name after `.`, found `{found}`"
		))
		.with_label(
			Label::primary(file_id, received.span)
				.with_message("expected a field or method name"),
		)
}

/// `report_unexpected_token` only ever names one expected token; right
/// after a path's `::`, the actual expected set is "another path segment,
/// or a pointer/slice/array sigil starting a memory tag" — reusing the same
/// code (this is still the same class of diagnostic, just with more than
/// one token that would have been accepted) rather than naming just `*`
/// and leaving out `&` and plain continuation.
fn report_expected_path_segment_or_memory_tag(
	file_id: FileId,
	received: Spanned<Token>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"expected a path segment or a pointer type after `::`, found `{}`",
			received.inner
		))
		.with_label(
			Label::primary(file_id, received.span)
				.with_message("expected an identifier, `*`, or `&` here"),
		)
}

/// A `use` followed by no path.
fn report_expected_use_path(
	file_id: FileId,
	received: Spanned<Token>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"expected a path after `use`, found `{}`",
			received.inner
		))
		.with_label(
			Label::primary(file_id, received.span)
				.with_message("expected a name here"),
		)
}

/// A `use` path's `::` followed by none of a name, `*` or `{`.
fn report_expected_use_segment(
	file_id: FileId,
	received: Spanned<Token>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"expected a name, `*` or `{{` after `::`, found `{}`",
			received.inner
		))
		.with_label(
			Label::primary(file_id, received.span)
				.with_message("expected a name, `*` or `{` here"),
		)
}

/// A missing `,` is an error; a missing `;` only a warning, since the
/// item after it starts unambiguously.
fn report_missing_separator(
	file_id: FileId,
	span: TextSpan,
	separator: Separator,
) -> Diagnostic<FileId> {
	let diagnostic = match separator {
		Separator::Comma => {
			Diagnostic::error().with_code(DiagnosticCode::MissingComma.code())
		}
		Separator::Semicolon => Diagnostic::warning()
			.with_code(DiagnosticCode::MissingSemicolon.code()),
	};
	diagnostic
		.with_message(format!("missing `{}`", separator.token()))
		.with_label(
			Label::primary(file_id, span)
				.with_message(format!("add `{}` here", separator.token())),
		)
}

fn report_unexpected_closer(
	file_id: FileId,
	closer: Spanned<Token>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"unexpected closing delimiter `{}`",
			closer.inner
		))
		.with_label(
			Label::primary(file_id, closer.span)
				.with_message("no matching opening delimiter"),
		)
}

/// Whether `token` closes a list with `close`: a `>>` closes an angle list,
/// the one around it closing at its second `>`.
fn closes(token: Token, close: Token) -> bool {
	token == close
		|| (close == Token::RightArrow && token == Token::DoubleRightArrow)
}

fn report_invalid_integer_literal(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidNumericLiteral.code())
		.with_message("invalid integer literal")
		.with_label(Label::primary(file_id, span))
}

fn report_invalid_float_literal(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidNumericLiteral.code())
		.with_message("invalid float literal")
		.with_label(Label::primary(file_id, span))
}

fn report_incomplete_binary_expression(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::IncompleteExpression.code())
		.with_message("incomplete binary expression")
		.with_label(Label::primary(file_id, span))
		.with_label(
			Label::secondary(file_id, span)
				.with_message("consider adding a right-hand side operand"),
		)
}

fn report_incomplete_unary_expression(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::IncompleteExpression.code())
		.with_message("incomplete unary expression")
		.with_label(Label::primary(file_id, span))
		.with_label(
			Label::secondary(file_id, span)
				.with_message("consider adding an operand"),
		)
}

/// A block-like expression (`if`, `match`, `loop`, `block`) met as an
/// operand: `operator` is the token that would take it, or `None` when it
/// is itself the operand an operator before it parsed.
fn report_block_like_operand(
	file_id: FileId,
	expression: Expression,
	span: TextSpan,
	operator: Option<TextSpan>,
) -> Diagnostic<FileId> {
	let keyword = match expression {
		Expression::IfElse { .. } => "if",
		Expression::Match { .. } => "match",
		Expression::Loop { .. } => "loop",
		_ => "block",
	};
	let diagnostic = Diagnostic::error()
		.with_code(DiagnosticCode::BlockLikeOperand.code())
		.with_message(format!("`{keyword}` cannot be an operand"));
	let diagnostic = match operator {
		Some(operator) => diagnostic
			.with_label(Label::primary(file_id, operator).with_message(
				format!("this operator would take the `{keyword}`"),
			))
			.with_label(
				Label::secondary(file_id, span)
					.with_message(format!("the `{keyword}` ends here")),
			),
		None => diagnostic.with_label(
			Label::primary(file_id, span)
				.with_message(format!("this `{keyword}` is an operand")),
		),
	};
	diagnostic
		.with_note(format!(
			"a block-like expression ends at its closing `}}`; wrap it in parentheses: `({keyword} ..)`"
		))
}

fn report_chained_comparisons(
	file_id: FileId,
	first_operator_span: TextSpan,
	second_operator_span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
        .with_code(DiagnosticCode::ChainedComparison.code())
        .with_message("comparison operators cannot be chained")
        .with_label(Label::primary(file_id, first_operator_span))
        .with_label(Label::primary(file_id, second_operator_span))
        .with_note("consider using logical operator like `&&` or `||` to split the comparisons or use parentheses to group them")
}

fn report_chained_assignments(
	file_id: FileId,
	first_operator_span: TextSpan,
	second_operator_span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::ChainedAssignment.code())
		.with_message("assignments cannot be chained")
		.with_label(Label::primary(file_id, first_operator_span))
		.with_label(Label::primary(file_id, second_operator_span))
		.with_note(
			"an assignment's value is `()`; write each assignment as its own statement",
		)
}

/// `local` in a pattern: a name binds by default, so the marker says
/// nothing.
fn report_redundant_local(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidBindingPattern.code())
		.with_message("`local` is not needed in a pattern")
		.with_label(Label::primary(file_id, span))
		.with_note("a name binds by default")
}

fn report_missing_binding(
	file_id: FileId,
	span: TextSpan,
	message: &str,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(message)
		.with_label(
			Label::primary(file_id, span).with_message(
				"a parameter, a field or a loop state needs a name",
			),
		)
		.with_note("write `name: Type`")
}

fn report_reserved_identifier(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::ReservedIdentifier.code())
		.with_message("cannot use keyword as identifier")
		.with_label(Label::primary(file_id, span))
}

fn report_self_path_root(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::ReservedIdentifier.code())
		.with_message("`self` cannot be used as a path root")
		.with_label(
			Label::primary(file_id, span)
				.with_message("`self` only names a method's receiver"),
		)
		.with_note("use `mod` to refer to the current module")
}

fn report_invalid_namespace(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidNamespace.code())
		.with_message("invalid namespace")
		.with_label(
			Label::primary(file_id, span)
				.with_message("namespace must be a valid identifier"),
		)
}

/// A second list of type arguments on one segment (`Box<u8>::<T = u8>`).
fn report_type_args_given_twice(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message("type arguments are already written on this name")
		.with_label(
			Label::primary(file_id, span)
				.with_message("a name takes one list of type arguments"),
		)
}

fn report_type_args_not_allowed(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::TypeArgumentsNotAllowed.code())
		.with_message("type arguments are not allowed here")
		.with_label(
			Label::primary(file_id, span).with_message(
				"only a path or a method name takes type arguments",
			),
		)
}

fn report_unknown_token(file_id: FileId, span: TextSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnknownToken.code())
		.with_message("unknown token")
		.with_label(
			Label::primary(file_id, span)
				.with_message("not valid in wx source"),
		)
}

/// A token in an impl header that the bound syntax `Target: Trait` invites
/// but an impl does not take: Rust's `impl Trait for Target`, or a second
/// trait (`+`).
fn report_impl_header_token(
	file_id: FileId,
	token: Spanned<Token>,
) -> Diagnostic<FileId> {
	let (message, note) = match token.inner {
		Token::Keyword(Keyword::For) => {
			("an impl names its type first", "write `impl Target: Trait`")
		}
		_ => (
			"an impl implements one trait",
			"write a separate impl for each trait",
		),
	};
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(message)
		.with_label(Label::primary(file_id, token.span))
		.with_note(note)
}

fn report_invalid_item(file_id: FileId, span: TextSpan) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidItem.code())
		.with_message("invalid item")
		.with_label(Label::primary(file_id, span))
}

/// `<...>` on an imported item: the host provides one item per import, so
/// there is nothing to instantiate.
fn report_imported_generics(
	file_id: FileId,
	params: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message("imported items cannot be generic")
		.with_label(Label::primary(file_id, params))
}

fn report_expected_expression(
	file_id: FileId,
	token: Spanned<Token>,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::UnexpectedToken.code())
		.with_message(format!(
			"expected an expression, found `{}`",
			token.inner
		))
		.with_label(
			Label::primary(file_id, token.span)
				.with_message("expected an expression"),
		)
}

fn report_missing_local_initializer(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::MissingLocalInitializer.code())
		.with_message("missing initial value for local variable")
		.with_note("example syntax: local x: i32 = 0")
		.with_label(Label::primary(file_id, span))
}

fn report_invalid_attribute(
	file_id: FileId,
	span: TextSpan,
) -> Diagnostic<FileId> {
	Diagnostic::error()
		.with_code(DiagnosticCode::InvalidAttribute.code())
		.with_message("invalid attribute")
		.with_label(
			Label::primary(file_id, span)
				.with_message("expected attribute name here"),
		)
}

impl TryFrom<Token> for BinaryOp {
	type Error = ();

	fn try_from(token: Token) -> Result<Self, Self::Error> {
		match token {
			// Arithmetic
			Token::Plus => Ok(BinaryOp::Add),
			Token::Minus => Ok(BinaryOp::Sub),
			Token::Star => Ok(BinaryOp::Mul),
			Token::Slash => Ok(BinaryOp::Div),
			Token::Percent => Ok(BinaryOp::Rem),
			// Relational
			Token::EqEq => Ok(BinaryOp::Eq),
			Token::BangEq => Ok(BinaryOp::NotEq),
			Token::LeftArrow => Ok(BinaryOp::Less),
			Token::LeftArrowEq => Ok(BinaryOp::LessEq),
			Token::RightArrow => Ok(BinaryOp::Greater),
			Token::RightArrowEq => Ok(BinaryOp::GreaterEq),
			// Logical
			Token::DoubleAmper => Ok(BinaryOp::And),
			Token::DoubleVbar => Ok(BinaryOp::Or),
			// Assignment
			Token::Eq => Ok(BinaryOp::Assign),
			Token::PlusEq => Ok(BinaryOp::AddAssign),
			Token::MinusEq => Ok(BinaryOp::SubAssign),
			Token::StarEq => Ok(BinaryOp::MulAssign),
			Token::SlashEq => Ok(BinaryOp::DivAssign),
			Token::PercentEq => Ok(BinaryOp::RemAssign),
			Token::AmperEq => Ok(BinaryOp::BitAndAssign),
			Token::VbarEq => Ok(BinaryOp::BitOrAssign),
			Token::CaretEq => Ok(BinaryOp::BitXorAssign),
			Token::DoubleLeftArrowEq => Ok(BinaryOp::LeftShiftAssign),
			Token::DoubleRightArrowEq => Ok(BinaryOp::RightShiftAssign),
			// Bitwise
			Token::Amper => Ok(BinaryOp::BitAnd),
			Token::Vbar => Ok(BinaryOp::BitOr),
			Token::Caret => Ok(BinaryOp::BitXor),
			Token::DoubleLeftArrow => Ok(BinaryOp::LeftShift),
			Token::DoubleRightArrow => Ok(BinaryOp::RightShift),
			_ => Err(()),
		}
	}
}

impl TryFrom<Token> for UnaryOp {
	type Error = ();

	fn try_from(kind: Token) -> Result<Self, Self::Error> {
		match kind {
			Token::Minus => Ok(UnaryOp::InvertSign),
			Token::Bang => Ok(UnaryOp::Not),
			Token::Caret => Ok(UnaryOp::BitNot),
			_ => Err(()),
		}
	}
}

/// A parsed `<Type as Trait>::` or `<Type>::`, before what follows it.
enum BracketedRoot {
	Qualified(QualifiedPathRoot),
	Grouped(TypeId),
}

/// A trait or typeset bound expression.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
pub(super) enum BindingPower {
	Default,
	Assignment,
	LogicalOr,
	LogicalAnd,
	BitwiseOr,
	BitwiseXor,
	BitwiseAnd,
	Comparison,
	BitwiseShift,
	Additive,
	Multiplicative,
	Unary,
	Postfix,
	Member,
}

impl From<BinaryOp> for BindingPower {
	fn from(operator: BinaryOp) -> Self {
		match operator {
			BinaryOp::Assign => BindingPower::Assignment,
			BinaryOp::AddAssign => BindingPower::Assignment,
			BinaryOp::SubAssign => BindingPower::Assignment,
			BinaryOp::MulAssign => BindingPower::Assignment,
			BinaryOp::DivAssign => BindingPower::Assignment,
			BinaryOp::RemAssign => BindingPower::Assignment,
			BinaryOp::BitAndAssign => BindingPower::Assignment,
			BinaryOp::BitOrAssign => BindingPower::Assignment,
			BinaryOp::BitXorAssign => BindingPower::Assignment,
			BinaryOp::LeftShiftAssign => BindingPower::Assignment,
			BinaryOp::RightShiftAssign => BindingPower::Assignment,

			BinaryOp::Or => BindingPower::LogicalOr,
			BinaryOp::And => BindingPower::LogicalAnd,

			BinaryOp::BitOr => BindingPower::BitwiseOr,
			BinaryOp::BitXor => BindingPower::BitwiseXor,
			BinaryOp::BitAnd => BindingPower::BitwiseAnd,

			BinaryOp::Eq => BindingPower::Comparison,
			BinaryOp::NotEq => BindingPower::Comparison,
			BinaryOp::Less => BindingPower::Comparison,
			BinaryOp::LessEq => BindingPower::Comparison,
			BinaryOp::Greater => BindingPower::Comparison,
			BinaryOp::GreaterEq => BindingPower::Comparison,

			BinaryOp::LeftShift => BindingPower::BitwiseShift,
			BinaryOp::RightShift => BindingPower::BitwiseShift,

			BinaryOp::Add => BindingPower::Additive,
			BinaryOp::Sub => BindingPower::Additive,

			BinaryOp::Mul => BindingPower::Multiplicative,
			BinaryOp::Div => BindingPower::Multiplicative,
			BinaryOp::Rem => BindingPower::Multiplicative,
		}
	}
}

pub struct Parser<'input> {
	source: &'input str,
	lexer: Lexer<'input>,
	strings: &'input mut StringInterner,
	file_id: FileId,
	ast: AstBuilder,
	diagnostics: Vec<Diagnostic<FileId>>,
	open_delimiters: OpenDelimiters,
}

/// Counts of currently open `(`, `{`, `[` delimiters, used to tell whether a
/// closing delimiter belongs to an enclosing construct or is stray.
#[derive(Default)]
struct OpenDelimiters([u32; 3]);

impl OpenDelimiters {
	fn open(&mut self, delimiter: Delimiter) {
		if let Some(slot) = delimiter.slot() {
			self.0[slot] += 1;
		}
	}

	fn close(&mut self, delimiter: Delimiter) {
		if let Some(slot) = delimiter.slot() {
			debug_assert!(self.0[slot] > 0);
			self.0[slot] -= 1;
		}
	}

	fn is_open(&self, delimiter: Delimiter) -> bool {
		delimiter.slot().is_some_and(|slot| self.0[slot] > 0)
	}
}

/// A paired single-character delimiter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Delimiter {
	Paren,
	Brace,
	Bracket,
	Angle,
}

impl Delimiter {
	fn open(self) -> Token {
		match self {
			Delimiter::Paren => Token::OpenParen,
			Delimiter::Brace => Token::OpenBrace,
			Delimiter::Bracket => Token::OpenBracket,
			Delimiter::Angle => Token::LeftArrow,
		}
	}

	fn close(self) -> Token {
		match self {
			Delimiter::Paren => Token::CloseParen,
			Delimiter::Brace => Token::CloseBrace,
			Delimiter::Bracket => Token::CloseBracket,
			Delimiter::Angle => Token::RightArrow,
		}
	}

	fn slot(self) -> Option<usize> {
		match self {
			Delimiter::Paren => Some(0),
			Delimiter::Brace => Some(1),
			Delimiter::Bracket => Some(2),
			Delimiter::Angle => None,
		}
	}

	fn from_close(token: Token) -> Option<Self> {
		match token {
			Token::CloseParen => Some(Delimiter::Paren),
			Token::CloseBrace => Some(Delimiter::Brace),
			Token::CloseBracket => Some(Delimiter::Bracket),
			_ => None,
		}
	}
}

/// The delimiter pair and item separator of a delimited list.
#[derive(Clone, Copy)]
struct Delimiters {
	pair: Delimiter,
	separator: Separator,
}

/// What separates the items of a delimited list.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Separator {
	Comma,
	Semicolon,
}

impl Separator {
	fn token(self) -> Token {
		match self {
			Separator::Comma => Token::Comma,
			Separator::Semicolon => Token::SemiColon,
		}
	}
}

impl Delimiters {
	/// An angle-bracketed list: type arguments or generic parameters.
	const ANGLES: Self = Self {
		pair: Delimiter::Angle,
		separator: Separator::Comma,
	};

	/// `( a, b )`
	const PARENS: Self = Self {
		pair: Delimiter::Paren,
		separator: Separator::Comma,
	};

	/// `{ a, b }`
	const BRACES: Self = Self {
		pair: Delimiter::Brace,
		separator: Separator::Comma,
	};

	/// `{ a; b }`
	const BLOCK: Self = Self {
		pair: Delimiter::Brace,
		separator: Separator::Semicolon,
	};
}

/// A delimited list as parsed: its items, its span, delimiters included,
/// and whether a separator follows the last item. Nearly every list has a
/// few items, kept inline until they are pushed to their column.
struct Delimited<T> {
	items: SmallVec<[Spanned<T>; 4]>,
	span: TextSpan,
	trailing: bool,
}

/// An item as its keyword's parser reads it: the item, and the scope its
/// header declares, which the tree keeps beside it ([`AST::item_scope`]).
struct ParsedItem {
	item: Item,
	scope: Option<ItemScope>,
}

impl From<Item> for ParsedItem {
	fn from(item: Item) -> Self {
		Self { item, scope: None }
	}
}

/// Most paths are a name or `module::name`; longer paths spill normally.
type PathSegments = SmallVec<[PathSegment; 2]>;

/// How a type path's segments end: after a segment, or at a `::` with no
/// segment after it, which its caller reads.
enum TypePathEnd {
	/// Ending after its last segment's type arguments.
	Complete {
		segments: PathSegments,
		end: TextOffset,
	},
	/// Ending at a `::`, already read, that no segment follows.
	Open {
		segments: PathSegments,
		colons: TextSpan,
	},
}

/// A loop's parameter as it is read, before the header splits its list
/// into parameters and initial values.
struct LoopParamItem {
	param: Spanned<FunctionParam>,
	initial: ExprId,
}

impl ListItem for LoopParamItem {}

/// What reads one item of a delimited list. Its `Err` means it has
/// reported, and the list skips to the next separator.
type ItemParser<T> = fn(&mut Parser) -> Result<Spanned<T>, ()>;

/// An item of a delimited list.
trait ListItem {
	/// Whether the item ends at a block-like expression's `}`, so the next
	/// one needs no separator before it, as a block-like expression is never
	/// an operand.
	fn ends_in_block(&self, _ast: &AstBuilder) -> bool {
		false
	}
}

impl ListItem for Statement {
	/// A `local` needs its `;` even when its value is block-like.
	fn ends_in_block(&self, ast: &AstBuilder) -> bool {
		match *self {
			Statement::Expression(expr) => {
				ast.exprs.kinds[usize::from(expr)].is_block_like()
			}
			Statement::LocalDefinition { .. } => false,
		}
	}
}

impl ListItem for MatchArm {
	fn ends_in_block(&self, ast: &AstBuilder) -> bool {
		match self.body {
			Branch::Block(_) => true,
			Branch::Expression(expr) => {
				ast.exprs.kinds[usize::from(expr)].is_block_like()
			}
		}
	}
}

impl ListItem for ItemNode {
	fn ends_in_block(&self, _ast: &AstBuilder) -> bool {
		self.item.ends_in_brace()
	}
}

impl ListItem for ExprId {}
impl ListItem for TypeId {}
impl ListItem for FunctionTypeParam {}
impl ListItem for NamedArgument {}
impl ListItem for GenericBinding {}
impl ListItem for PatternElement {}
impl ListItem for PatternFieldItem {}
impl ListItem for FunctionParam {}
impl ListItem for StructField {}
impl ListItem for EnumVariant {}
impl ListItem for ExportEntry {}
impl ListItem for ImportEntry {}
impl ListItem for UseTree {}
impl ListItem for Path {}
impl ListItem for GenericArgument {}
impl ListItem for NamedTypeArgument {}
impl ListItem for GenericParam {}
impl ListItem for WherePredicate {}

/// An entry of a named value list, `x: 1`: the label and its value expression.
struct NamedArgument {
	name: Spanned<SymbolU32>,
	value: ExprId,
}

/// An entry of a named type argument list, `T = u32`: the parameter's name
/// and the argument.
struct NamedTypeArgument {
	name: Spanned<SymbolU32>,
	value: GenericArgument,
}

impl<'ctx> Parser<'ctx> {
	pub fn parse(
		file_id: FileId,
		files: &'ctx vfs::Files,
		strings: &'ctx mut StringInterner,
	) -> Parsed {
		let source = &files.get(file_id).unwrap().source;
		let mut parser = Self {
			source,
			lexer: Lexer::new(source),
			strings,
			file_id,
			ast: AstBuilder::default(),
			diagnostics: Vec::new(),
			open_delimiters: OpenDelimiters::default(),
		};

		let mut items: Vec<Spanned<ItemNode>> = Vec::new();
		loop {
			let item_attrs = match Parser::parse_attributes(&mut parser) {
				Ok(attrs) => attrs,
				Err(_) => continue,
			};

			let start_token = parser.lexer.peek();
			if start_token.inner == Token::Eof {
				break;
			}
			if start_token.inner == Token::SemiColon {
				// TODO: report unnecessary semicolon
				parser.lexer.next();
				continue;
			}

			if !parser.starts_item(start_token)
				&& !parser.recover_from_invalid_item(start_token)
			{
				break;
			}

			match parser.parse_item(item_attrs) {
				Ok(item) => {
					// TODO: report a missing semicolon
					if !item.inner.ends_in_block(&parser.ast) {
						parser.lexer.next_if(Token::SemiColon);
					}
					items.push(item);
				}
				Err(_) => continue,
			}
		}
		let root = parser.ast.push_items(items);

		let Parser {
			lexer,
			ast,
			mut diagnostics,
			..
		} = parser;
		// Appended, in whatever position they land: nothing downstream reads
		// diagnostics positionally, and each one carries its own span.
		// `extend` over an exact-size iterator reserves once and moves each
		// `Diagnostic` — not a cheap thing to shuffle, holding an owned
		// message and two `Vec`s — exactly once.
		diagnostics.extend(
			lexer
				.unknown_spans
				.iter()
				.map(|span| report_unknown_token(file_id, *span)),
		);
		Parsed {
			ast: ast.finish(root),
			comments: CommentMap(lexer.comments.into_boxed_slice()),
			diagnostics,
		}
	}

	fn recover_from_invalid_item(
		&mut self,
		start_token: Spanned<Token>,
	) -> bool {
		let mut end_token = None;
		let found = loop {
			let token = self.lexer.peek();
			if token.inner == Token::Eof {
				break false;
			}
			if self.starts_item(token) {
				break true;
			}
			end_token = Some(self.lexer.next());
		};

		self.diagnostics.push(report_invalid_item(
			self.file_id,
			match end_token {
				Some(end_token) => {
					TextSpan::new(start_token.span.start, end_token.span.end)
				}
				None => start_token.span,
			},
		));

		found
	}

	/// Whether `token` starts an item: its keyword, or the `pub` before it.
	fn starts_item(&self, token: Spanned<Token>) -> bool {
		token.inner == Token::Keyword(Keyword::Pub)
			|| Self::item_handler(token).is_some()
	}

	/// An item, after the attributes written before it (`attributes`): the
	/// `pub`, if one is written, and the item itself. Whether the `pub` is
	/// allowed on the item is checking's question.
	fn parse_item(
		&mut self,
		attributes: List<Attribute>,
	) -> Result<Spanned<ItemNode>, ()> {
		let pub_at = self
			.lexer
			.next_if(Token::Keyword(Keyword::Pub))
			.map(|token| token.span.start);
		let token = self.lexer.peek();
		let Some(handler) = Self::item_handler(token) else {
			self.diagnostics
				.push(report_invalid_item(self.file_id, token.span));
			return Err(());
		};
		let item = handler(self)?;
		Ok(Spanned {
			inner: ItemNode {
				item: item.inner.item,
				prefix: ItemPrefix {
					attributes,
					pub_at,
					scope: item
						.inner
						.scope
						.map(|scope| self.ast.push_scope(scope)),
				},
			},
			span: item.span,
		})
	}

	fn item_handler(
		token: Spanned<Token>,
	) -> Option<fn(parser: &mut Parser) -> Result<Spanned<ParsedItem>, ()>>
	{
		let keyword = match token.inner {
			Token::Keyword(keyword) => Some(keyword),
			_ => None,
		};

		match keyword {
			Some(Keyword::Func) => Some(Parser::parse_function_definition_item),
			Some(Keyword::Global) => Some(Parser::parse_global_definition_item),
			Some(Keyword::Export) => Some(Parser::parse_export_item),
			Some(Keyword::Import) => Some(Parser::parse_import_block),
			Some(Keyword::Enum) => Some(Parser::parse_enum_item),
			Some(Keyword::Impl) => Some(Parser::parse_impl_item),
			Some(Keyword::Struct) => Some(Parser::parse_struct_item),
			Some(Keyword::Memory) => Some(Parser::parse_memory_item),
			Some(Keyword::Const) => Some(Parser::parse_const_item),
			Some(Keyword::Mod) => Some(Parser::parse_module_item),
			Some(Keyword::Use) => Some(Parser::parse_use_item),
			Some(Keyword::Package) => Some(Parser::parse_crate_item),
			Some(Keyword::Trait) => Some(Parser::parse_trait_item),
			Some(Keyword::Typeset) => Some(Parser::parse_typeset_item),
			Some(Keyword::Type) => Some(Parser::parse_type_alias_item),
			_ => None,
		}
	}

	#[inline]
	/// A delimited list: the opening token, the items, each followed by the
	/// separator (the last one optionally), and the closing token.
	fn separated<T: ListItem>(
		&mut self,
		delimiters: Delimiters,
		item: ItemParser<T>,
	) -> Result<Delimited<T>, ()> {
		let open = self.next_expect(delimiters.pair.open())?.span;
		Ok(self.separated_after(delimiters, open, item))
	}

	/// Whether `token` ends what encloses a list delimited by `delimiters`, so
	/// the list, left unclosed, stops before it: the end of the file, `;` (when
	/// not the list's own separator), or a closing delimiter whose opener is
	/// active outside this list.
	fn ends_enclosing(&self, token: Token, delimiters: Delimiters) -> bool {
		token == Token::Eof
			|| (token == Token::SemiColon
				&& delimiters.separator != Separator::Semicolon)
			|| Delimiter::from_close(token)
				.is_some_and(|d| self.open_delimiters.is_open(d))
	}

	/// Consumes and reports any closing delimiters that have no matching
	/// opener around the current position. Returns whether any were consumed.
	fn consume_stray_closers(&mut self) -> bool {
		let mut consumed = false;
		while Delimiter::from_close(self.lexer.peek().inner)
			.is_some_and(|d| !self.open_delimiters.is_open(d))
		{
			let stray = self.lexer.next();
			self.diagnostics
				.push(report_unexpected_closer(self.file_id, stray));
			consumed = true;
		}
		consumed
	}

	/// [`Parser::separated`], with the opening token at `open` consumed
	/// already. A missing separator is reported, unless the item before it
	/// ends in a block ([`ListItem::ends_in_block`]), and the list goes on;
	/// invalid punctuation is skipped to the next separator. An unconsumed
	/// keyword that cannot start an item, or an enclosing delimiter, closes
	/// the unfinished group and is left for its enclosing parser.
	fn separated_after<T: ListItem>(
		&mut self,
		delimiters: Delimiters,
		open: TextSpan,
		item: ItemParser<T>,
	) -> Delimited<T> {
		let mut items: SmallVec<[Spanned<T>; 4]> = SmallVec::new();
		let mut trailing = false;
		let close_token = delimiters.pair.close();
		self.open_delimiters.open(delimiters.pair);
		let close = loop {
			self.consume_stray_closers();
			if let Some(close) = self.next_if_close(close_token) {
				break close;
			}
			let token = self.lexer.peek();
			if self.ends_enclosing(token.inner, delimiters) {
				break self.report_unclosed(delimiters, open);
			}
			let parsed = match item(self) {
				Ok(parsed) => parsed,
				Err(()) => {
					// A rejected word can start an enclosing declaration.
					// Invalid punctuation still uses separator recovery.
					if matches!(token.inner, Token::Keyword(_))
						&& self.lexer.peek().span.start == token.span.start
					{
						break self.report_unclosed(delimiters, open);
					}
					self.skip_to_separator(delimiters);
					continue;
				}
			};
			let end = parsed.span.end;
			let needs = !parsed.inner.ends_in_block(&self.ast);
			items.push(parsed);
			trailing = false;

			let had_stray = self.consume_stray_closers();
			let next = self.lexer.peek().inner;
			if next == delimiters.separator.token() {
				self.lexer.next();
				trailing = true;
			} else if let Some(close) = self.next_if_close(close_token) {
				break close;
			} else if self.ends_enclosing(next, delimiters) {
				break self.report_unclosed(delimiters, open);
			} else if needs && !had_stray {
				self.diagnostics.push(report_missing_separator(
					self.file_id,
					TextSpan::new(end, end),
					delimiters.separator,
				));
			}
		};
		self.open_delimiters.close(delimiters.pair);
		Delimited {
			items,
			span: TextSpan::new(open.start, close.end),
			trailing,
		}
	}

	/// Consumes the token that closes a list with `close`, when it is next.
	/// The lexer reads `>>` as one token, so an angle list closing where the
	/// one around it does takes its first `>`, leaving the second.
	fn next_if_close(&mut self, close: Token) -> Option<TextSpan> {
		let token = self.lexer.peek().inner;
		if token == close {
			Some(self.lexer.next().span)
		} else if closes(token, close) {
			Some(self.lexer.split_double_right_arrow())
		} else {
			None
		}
	}

	/// After an item that failed (and reported): skips to the next
	/// separator, consumed, or to the list's end, left for the list. A group
	/// the item opened (`(u8, u16)`, `[u8]`) is skipped whole. A keyword that
	/// only starts an item stops it at any depth, left for the enclosing
	/// parser, so a group left open does not swallow the items after it.
	fn skip_to_separator(&mut self, delimiters: Delimiters) {
		let mut depth = 0u32;
		loop {
			let token = self.lexer.peek().inner;
			match token {
				Token::Eof
				| Token::Keyword(
					Keyword::Struct
					| Keyword::Enum
					| Keyword::Impl
					| Keyword::Trait
					| Keyword::Typeset
					| Keyword::Type
					| Keyword::Mod
					| Keyword::Use
					| Keyword::Import
					| Keyword::Export
					| Keyword::Global
					| Keyword::Memory,
				) => return,
				Token::OpenParen | Token::OpenBrace | Token::OpenBracket => {
					depth += 1;
				}
				Token::CloseParen | Token::CloseBrace | Token::CloseBracket
					if depth > 0 =>
				{
					depth -= 1;
				}
				_ if depth > 0 => {}
				_ if token == delimiters.separator.token() => {
					self.lexer.next();
					return;
				}
				Token::CloseParen
				| Token::CloseBrace
				| Token::CloseBracket
				| Token::SemiColon => return,
				_ if closes(token, delimiters.pair.close()) => return,
				_ => {}
			}
			self.lexer.next();
		}
	}

	fn push_unclosed_delimiter(
		&mut self,
		delimiter: Delimiter,
		open: TextOffset,
		next: Spanned<Token>,
	) {
		let open_span = TextSpan::new(open, open + 1);
		let diagnostic = Diagnostic::error()
			.with_code(DiagnosticCode::UnclosedDelimiter.code())
			.with_message(format!("unclosed delimiter `{}`", delimiter.open()));
		let diagnostic = if next.inner == Token::Eof {
			diagnostic.with_label(
				Label::primary(self.file_id, open_span).with_message(format!(
					"expected matching `{}`",
					delimiter.close()
				)),
			)
		} else {
			diagnostic
				.with_label(
					Label::primary(self.file_id, open_span)
						.with_message("opened here"),
				)
				.with_label(
					Label::secondary(self.file_id, next.span).with_message(
						format!(
							"expected `{}` before `{}`",
							delimiter.close(),
							next.inner
						),
					),
				)
		};
		self.diagnostics.push(diagnostic);
	}

	/// A list missing its closing delimiter: reported against its opener (and
	/// any mismatched closing delimiter), while the recovered AST span extends
	/// to the next token without consuming it so an editor cursor in trailing
	/// whitespace remains inside the list.
	fn report_unclosed(
		&mut self,
		delimiters: Delimiters,
		open: TextSpan,
	) -> TextSpan {
		let next = self.lexer.peek();
		self.push_unclosed_delimiter(delimiters.pair, open.start, next);
		TextSpan::empty_at(next.span.start)
	}

	/// A delimited list's items, written whole into the tree, spanned by
	/// its delimiters.
	fn push_delimited<T: BuildVec>(
		&mut self,
		list: Delimited<T>,
	) -> Spanned<List<T>> {
		Spanned {
			inner: self
				.ast
				.push_list(list.items.into_iter().map(|item| item.inner)),
			span: list.span,
		}
	}

	/// [`Parser::push_delimited`], for nodes kept with their spans.
	fn push_delimited_nodes<T: BuildColumn>(
		&mut self,
		list: Delimited<T>,
	) -> Spanned<List<T>> {
		Spanned {
			inner: self.ast.push_nodes(list.items),
			span: list.span,
		}
	}

	/// Whether the next token opens an angle bracket: `<`, or `<<` where the
	/// second `<` opens a qualified path inside (`Is<<A as B>::C>`). The
	/// lexer takes two adjacent `<` as one shift token; only a site where a
	/// shift cannot stand calls this.
	fn at_open_angle(&mut self) -> bool {
		matches!(
			self.lexer.peek().inner,
			Token::LeftArrow | Token::DoubleLeftArrow
		)
	}

	/// Consumes an opening `<`, splitting a `<<` so its second `<` is the
	/// next token (`at_open_angle`).
	fn expect_open_angle(&mut self) -> Result<TextSpan, ()> {
		match self.lexer.peek().inner {
			Token::DoubleLeftArrow => Ok(self.lexer.split_double_left_arrow()),
			_ => Ok(self.next_expect(Token::LeftArrow)?.span),
		}
	}

	fn next_expect(
		&mut self,
		expected_token: Token,
	) -> Result<Spanned<Token>, ()> {
		let token = self.lexer.peek();
		if token.inner == expected_token {
			Ok(self.lexer.next())
		} else {
			self.diagnostics.push(report_unexpected_token(
				self.file_id,
				token,
				expected_token,
			));
			Err(())
		}
	}

	#[inline]
	fn peek_keyword(&mut self) -> Option<Keyword> {
		match self.lexer.peek().inner {
			Token::Keyword(keyword) => Some(keyword),
			_ => None,
		}
	}

	/// Whether `token` is a path segment's identifier: an identifier, or
	/// `mod`, `package` or `super`, which are identifiers in any segment
	/// (`super::super::x`). Another keyword is the next statement's, after a
	/// path the user has not finished (`a::` on a line of its own, then
	/// `local ..`).
	fn is_segment_identifier(token: Token) -> bool {
		matches!(
			token,
			Token::Identifier
				| Token::Keyword(
					Keyword::Mod | Keyword::Package | Keyword::Super
				)
		)
	}

	/// Whether `token` starts a path: a segment identifier, or `Self` or `self`,
	/// which only a path's first segment may be.
	fn starts_path(token: Token) -> bool {
		Self::is_segment_identifier(token)
			|| matches!(
				token,
				Token::Keyword(Keyword::SelfLower | Keyword::SelfPascal)
			)
	}

	/// An identifier. A keyword is reported as reserved and read as the
	/// error name, as a missing one is, so what follows it is still parsed
	/// and nothing can refer to what it names. Where a keyword is an
	/// identifier (`Self`, `self`, a path's `mod`), the caller matches it
	/// and reads it as the symbol it spells.
	fn expect_identifier(&mut self) -> Result<Spanned<SymbolU32>, ()> {
		let token = self.lexer.next();
		let inner = match token.inner {
			Token::Identifier => self
				.strings
				.get_or_intern(token.span.extract_str(self.source)),
			Token::Keyword(_) => {
				self.diagnostics
					.push(report_reserved_identifier(self.file_id, token.span));
				Keyword::Error.symbol()
			}
			_ => {
				self.diagnostics.push(report_unexpected_token(
					self.file_id,
					token,
					Token::Identifier,
				));
				return Err(());
			}
		};
		Ok(Spanned {
			inner,
			span: token.span,
		})
	}

	/// A path's first segment: a segment identifier or `Self`. Where a path cannot
	/// name the receiver `self` (everywhere but an expression), `self::...`
	/// is reported as an invalid path root and recovered as `mod::...`, so
	/// downstream resolution does not cascade; bare `self` stays a reserved
	/// keyword.
	fn expect_path_root(&mut self) -> Result<Spanned<SymbolU32>, ()> {
		if self.lexer.peek().inner == Token::Keyword(Keyword::SelfPascal) {
			return Ok(Spanned {
				inner: Keyword::SelfPascal.symbol(),
				span: self.lexer.next().span,
			});
		}
		if self.lexer.peek().inner == Token::Keyword(Keyword::SelfLower) {
			let span = self.lexer.next().span;
			if self.lexer.peek().inner == Token::ColonColon {
				self.diagnostics
					.push(report_self_path_root(self.file_id, span));
				return Ok(Spanned {
					inner: Keyword::Mod.symbol(),
					span,
				});
			}
			self.diagnostics
				.push(report_reserved_identifier(self.file_id, span));
			return Ok(Spanned {
				inner: Keyword::SelfLower.symbol(),
				span,
			});
		}
		self.parse_segment_identifier()
	}

	fn parse_attributes(parser: &mut Parser) -> Result<List<Attribute>, ()> {
		let mut attrs = Vec::new();
		loop {
			if parser.lexer.peek().inner != Token::Hash {
				break;
			}
			let hash = parser.lexer.next().span;
			let open_bracket = parser.next_expect(Token::OpenBracket)?;
			let name_token = parser.lexer.peek();
			if !matches!(
				name_token.inner,
				Token::Identifier | Token::Keyword(_)
			) {
				parser.diagnostics.push(report_invalid_attribute(
					parser.file_id,
					name_token.span,
				));
				return Err(());
			}
			let name_span = parser.lexer.next().span;
			let name_symbol = parser
				.strings
				.get_or_intern(name_span.extract_str(parser.source));

			let value = if parser.lexer.peek().inner == Token::OpenBrace {
				parser.open_delimiters.open(Delimiter::Bracket);
				let named = parser.parse_named_arguments();
				parser.open_delimiters.close(Delimiter::Bracket);
				AttributeValue::Named(named?.inner)
			} else {
				AttributeValue::Word
			};

			let close_token = parser.lexer.peek();
			if close_token.inner != Token::CloseBracket {
				parser.push_unclosed_delimiter(
					Delimiter::Bracket,
					open_bracket.span.start,
					close_token,
				);
				return Err(());
			}
			let close = parser.lexer.next().span;
			attrs.push(Spanned {
				inner: Attribute {
					name: Spanned {
						inner: name_symbol,
						span: name_span,
					},
					value,
				},
				span: TextSpan::new(hash.start, close.end),
			});
		}
		Ok(parser.ast.push_nodes(attrs))
	}

	fn parse_function_param_item(
		parser: &mut Parser,
	) -> Result<Spanned<FunctionParam>, ()> {
		let start = parser.lexer.peek().span.start;
		let (binding, ty, end) = Parser::parse_binding_and_type(parser)?;
		Ok(Spanned {
			span: TextSpan::new(start, end),
			inner: FunctionParam { binding, ty },
		})
	}

	/// What a parameter or a struct field is written as: `binding (: Type)?`,
	/// a binding being `name` or `mut name`, and where its slot ends. A
	/// binding alone (`func log(i32)`) has no type, which is no error here:
	/// whether anything infers it is the checker's to say (E2036 in a
	/// signature, `notes/binders.md`). A slot whose
	/// name is missing, `_: u8` or a type alone (`(u8, u16)`, `*u8`), is
	/// reported and kept with a missing name ([`Binding::missing`]), so the
	/// item keeps its arity. Anything else where the binding or the `:` goes
	/// is reported, and the list's recovery skips the slot. A slot ends at a
	/// list's `,` or `)`, or at the `=` before a loop's parameter's initial
	/// value, wherever it is written. `self` is parsed
	/// like any name; the item it is in says whether it may stand there.
	fn parse_binding_and_type(
		parser: &mut Parser,
	) -> Result<(Binding, Option<TypeId>, TextOffset), ()> {
		let ends_slot = |token: Token| {
			matches!(token, Token::Comma | Token::CloseParen | Token::Eq)
		};
		let mut_at = matches!(parser.peek_keyword(), Some(Keyword::Mut))
			.then(|| parser.lexer.next().span.start);
		let token = parser.lexer.peek();
		let binding = match token.inner {
			Token::Identifier | Token::Keyword(Keyword::SelfLower) => {
				let span = parser.lexer.next().span;
				let name = Spanned {
					inner: parser
						.strings
						.get_or_intern(span.extract_str(parser.source)),
					span,
				};
				Binding { mut_at, name }
			}
			// `_: Type`: a parameter or a field is named, and a value is
			// dropped with the `_` pattern instead (`_ = name;`).
			Token::Keyword(Keyword::Underscore) => {
				parser.lexer.next();
				parser.diagnostics.push(report_missing_binding(
					parser.file_id,
					token.span,
					"expected a name, found `_`",
				));
				Binding::missing(mut_at, token.span.start)
			}
			// A type alone: kept, with its name missing.
			Token::Star
			| Token::Amper
			| Token::Bang
			| Token::OpenParen
			| Token::OpenBracket
			| Token::LeftArrow
			| Token::DoubleLeftArrow
			| Token::Keyword(Keyword::Func | Keyword::SelfPascal) => {
				let ty = parser.parse_type_expression()?;
				parser.diagnostics.push(report_missing_binding(
					parser.file_id,
					parser.ast.types.spans[usize::from(ty)],
					"expected a name before this type",
				));
				let end = parser.ast.types.spans[usize::from(ty)].end;
				return Ok((
					Binding::missing(mut_at, token.span.start),
					Some(ty),
					end,
				));
			}
			_ => {
				parser.diagnostics.push(report_missing_binding(
					parser.file_id,
					token.span,
					&format!("expected a name, found `{}`", token.inner),
				));
				return Err(());
			}
		};
		let Some(colon) = parser.lexer.next_if(Token::Colon) else {
			let next = parser.lexer.peek();
			if !ends_slot(next.inner) {
				parser.diagnostics.push(report_unexpected_token(
					parser.file_id,
					next,
					Token::Colon,
				));
				return Err(());
			}
			return Ok((binding, None, token.span.end));
		};
		let ty = match parser.parse_type_expression() {
			Ok(ty) => ty,
			// A type not written yet, where the entry ends (`y: )`, `y: ,`),
			// has been reported; it is kept as an error node spanning the gap
			// up to that token, so the binding is still declared. Anything
			// else there is a type written wrong, which the list's recovery
			// skips.
			Err(()) => {
				let token = parser.lexer.peek();
				if !ends_slot(token.inner) {
					return Err(());
				}
				parser.ast.push_type(
					TypeExpression::Error,
					TextSpan::new(colon.span.end, token.span.start),
				)
			}
		};
		let end = parser.ast.types.spans[usize::from(ty)].end;
		Ok((binding, Some(ty), end))
	}

	/// `func name<...>(params) -> Result`, and its scope, which the
	/// function's item keeps.
	fn parse_function_header(
		&mut self,
	) -> Result<(Spanned<FunctionHeader>, Option<ItemScope>), ()> {
		let fn_span = self.lexer.next();
		let name = self.expect_identifier()?;

		let scope = self.parse_optional_generics()?;

		let params = self
			.separated(Delimiters::PARENS, Parser::parse_function_param_item)?;
		let params = self.push_delimited_nodes(params);

		let result = self.parse_function_result()?;
		let mut scope = scope;
		let where_end = self.parse_optional_where(&mut scope)?;

		let span = TextSpan::new(
			fn_span.span.start,
			where_end.unwrap_or(match result {
				Some(result) => self.ast.types.spans[usize::from(result)].end,
				None => params.span.end,
			}),
		);

		Ok((
			Spanned {
				inner: FunctionHeader {
					name,
					params: params.inner,
					params_span: params.span,
					result,
				},
				span,
			},
			scope,
		))
	}

	/// Whether the next token starts a literal: a number, a char, a string,
	/// or `-` before a number.
	fn at_literal(&mut self) -> bool {
		matches!(
			self.lexer.peek().inner,
			Token::Int
				| Token::Char
				| Token::Float
				| Token::String
				| Token::Minus
		)
	}

	/// A literal, as a pattern compares with it or a constant argument gives
	/// it; the caller has checked `at_literal`.
	fn parse_literal(&mut self) -> Result<Spanned<Literal>, ()> {
		let token = self.lexer.next();
		let literal = match token.inner {
			Token::Int => Literal::Int(self.integer_literal(token.span)),
			Token::Char => Literal::Char,
			// A float has no single value to compare with and a string has
			// no equality at all, so a pattern can match neither — but that
			// is the checker's judgement, not the parser's: the literal is
			// read, and the rest of the file still parses.
			Token::Float => Literal::Float,
			Token::String => Literal::String,
			Token::Minus => {
				let number = self.lexer.next();
				let literal = match number.inner {
					Token::Int => {
						Literal::NegInt(self.integer_literal(number.span))
					}
					Token::Float => Literal::Float,
					// `-` must be followed by the number it negates.
					_ => {
						self.diagnostics.push(report_unexpected_token(
							self.file_id,
							number,
							Token::Int,
						));
						return Err(());
					}
				};
				return Ok(Spanned {
					inner: literal,
					span: TextSpan::new(token.span.start, number.span.end),
				});
			}
			_ => unreachable!("the caller checked `at_literal`"),
		};
		Ok(Spanned {
			inner: literal,
			span: token.span,
		})
	}

	/// Parse `<T, U: Bound1 + Bound2, const N: u32>` — generic parameter
	/// declarations.
	/// Generic parameters, `<T, U: Bound>`, when the next token opens them.
	/// An item's `<...>`, when written, the start of its scope.
	fn parse_optional_generics(&mut self) -> Result<Option<ItemScope>, ()> {
		if self.lexer.peek().inner != Token::LeftArrow {
			return Ok(None);
		}
		let Spanned { inner, span } = self.parse_generic_params()?;
		Ok(Some(ItemScope {
			params: Some(GenericParams { list: inner, span }),
			predicates: None,
		}))
	}

	/// An item's `where (Subject: Bound, ...)` at the end of its header,
	/// when written, added to its `scope`. Returns where it ends.
	fn parse_optional_where(
		&mut self,
		scope: &mut Option<ItemScope>,
	) -> Result<Option<TextOffset>, ()> {
		if self.peek_keyword() != Some(Keyword::Where) {
			return Ok(None);
		}
		let where_at = self.lexer.next().span.start;
		let predicates =
			self.separated(Delimiters::PARENS, Parser::parse_where_predicate)?;
		let Spanned { inner, span } = self.push_delimited_nodes(predicates);
		let predicates = Predicates {
			list: inner,
			span: TextSpan::new(where_at, span.end),
		};
		scope
			.get_or_insert(ItemScope {
				params: None,
				predicates: None,
			})
			.predicates = Some(predicates);
		Ok(Some(predicates.span.end))
	}

	/// `Subject: Bound`, the bound read as after a generic parameter.
	fn parse_where_predicate(
		parser: &mut Parser,
	) -> Result<Spanned<WherePredicate>, ()> {
		let subject = parser.parse_type_expression()?;
		let colon = parser.next_expect(Token::Colon)?;
		let bound = parser.parse_bounds_expression(colon.span.end)?;
		Ok(Spanned {
			inner: WherePredicate::Bound { subject, bound },
			span: TextSpan::new(
				parser.ast.types.spans[usize::from(subject)].start,
				parser.ast.bounds.spans[usize::from(bound)].end,
			),
		})
	}

	fn parse_generic_params(
		&mut self,
	) -> Result<Spanned<List<GenericParam>>, ()> {
		let list = self.separated(Delimiters::ANGLES, |parser| {
			parser.parse_generic_param()
		})?;
		Ok(self.push_delimited_nodes(list))
	}

	/// `T`, `T: Bound`, or `const N: u32`.
	fn parse_generic_param(&mut self) -> Result<Spanned<GenericParam>, ()> {
		let start = self.lexer.peek().span.start;
		let const_span = match self.peek_keyword() {
			Some(Keyword::Const) => Some(self.lexer.next().span),
			_ => None,
		};
		let name = self.expect_identifier()?;
		let (param, end) = match const_span {
			// A constant's type is always written: nothing else says what
			// its values are.
			Some(const_span) => {
				self.next_expect(Token::Colon)?;
				let ty = self.parse_type_expression()?;
				let end = self.ast.types.spans[usize::from(ty)].end;
				(
					GenericParam::Const {
						const_at: const_span.start,
						name,
						ty,
					},
					end,
				)
			}
			None => {
				let bounds = match self.lexer.next_if(Token::Colon) {
					Some(colon) => {
						Some(self.parse_bounds_expression(colon.span.end)?)
					}
					None => None,
				};
				let end = bounds.map_or(name.span.end, |bounds| {
					self.ast.bounds.spans[usize::from(bounds)].end
				});
				(GenericParam::Type { name, bounds }, end)
			}
		};
		Ok(Spanned {
			inner: param,
			span: TextSpan::new(start, end),
		})
	}

	/// Consumes a single closing `>` for an angle-bracket construct opened at
	/// `open_span`, splitting a `>>` token when the construct closes at the
	/// same position as an outer one (e.g. nested generics). Reports an
	/// unclosed-delimiter diagnostic and returns the current token's span
	/// without consuming it if `>` is missing.
	fn expect_close_angle(&mut self, open_span: TextSpan) -> TextSpan {
		let peeked = self.lexer.peek();
		if peeked.inner == Token::RightArrow {
			return self.lexer.next().span;
		}
		if peeked.inner == Token::DoubleRightArrow {
			return self.lexer.split_double_right_arrow();
		}
		self.push_unclosed_delimiter(Delimiter::Angle, open_span.start, peeked);
		peeked.span
	}

	/// `<Type1, 5, const SIZE>`, positional arguments after a type's name.
	fn parse_type_args(&mut self) -> Result<TypeArgs, ()> {
		let open = self.expect_open_angle()?;
		let list = self.separated_after(Delimiters::ANGLES, open, |parser| {
			parser.parse_type_argument()
		});
		Ok(TypeArgs {
			values: self
				.ast
				.push_list(list.items.into_iter().map(|value| value.inner)),
			labels: None,
			span: list.span,
		})
	}

	/// `<T = u32, N = 4>` after a `::`: arguments named by the parameters
	/// they are for, as an expression always writes them.
	fn parse_named_type_args(&mut self) -> Result<TypeArgs, ()> {
		let open = self.expect_open_angle()?;
		let list = self.separated_after(Delimiters::ANGLES, open, |parser| {
			parser.parse_named_type_argument()
		});
		Ok(TypeArgs {
			values: self
				.ast
				.push_list(list.items.iter().map(|entry| entry.inner.value)),
			labels: Some(
				self.ast
					.push_list(list.items.iter().map(|entry| entry.inner.name)),
			),
			span: list.span,
		})
	}

	/// `T = u32` in a named list. `T` alone is shorthand for `T = T`: the
	/// name is also its value, an identifier over the same span.
	fn parse_named_type_argument(
		&mut self,
	) -> Result<Spanned<NamedTypeArgument>, ()> {
		let name = self.expect_identifier()?;
		let value = if self.lexer.next_if(Token::Eq).is_some() {
			self.parse_type_argument()?
		} else {
			let value = self
				.ast
				.push_type(TypeExpression::Ident(name.inner), name.span);
			Spanned {
				inner: GenericArgument::Type(value),
				span: name.span,
			}
		};
		Ok(Spanned {
			inner: NamedTypeArgument {
				name,
				value: value.inner,
			},
			span: TextSpan::new(name.span.start, value.span.end),
		})
	}

	/// One type argument: a literal is a constant; anything else is parsed
	/// as a type expression and classified by what it names in one namespace.
	fn parse_type_argument(&mut self) -> Result<Spanned<GenericArgument>, ()> {
		if self.at_literal() {
			let constant = self.parse_const_argument()?;
			return Ok(Spanned {
				inner: GenericArgument::Const(constant),
				span: self.ast.consts.spans[usize::from(constant)],
			});
		}
		let ty = self.parse_type_expression()?;
		Ok(Spanned {
			inner: GenericArgument::Type(ty),
			span: self.ast.types.spans[usize::from(ty)],
		})
	}

	/// A constant: a literal, `_`, or a path naming one, written with a
	/// bracketed root (`<T as Array>::LEN`, `<[u8; 4]>::LEN`) or
	/// without.
	fn parse_const_argument(&mut self) -> Result<ConstId, ()> {
		if let Some(Keyword::Underscore) = self.peek_keyword() {
			let span = self.lexer.next().span;
			return Ok(self.ast.push_const(ConstArgument::Infer, span));
		}
		if self.at_open_angle() {
			let open_span = self.expect_open_angle()?;
			let (root, after) = self.parse_bracketed_root(open_span)?;
			// A name not written yet (`<T as Tr>::`) is reported and kept, so
			// the root is still resolved.
			let path = if Self::is_segment_identifier(self.lexer.peek().inner) {
				self.parse_value_path()?
			} else {
				let bad = self.lexer.peek();
				self.diagnostics
					.push(report_invalid_namespace(self.file_id, bad.span));
				self.push_path(smallvec![PathSegment::missing(after)])
			};
			let span =
				TextSpan::new(open_span.start, self.ast.path_span(path).end);
			let segments = path.segments;
			let kind = match root {
				BracketedRoot::Qualified(root) => {
					ConstArgument::QualifiedPath {
						root: self.ast.push_qualified_root(root),
						segments,
					}
				}
				BracketedRoot::Grouped(inner) => {
					ConstArgument::Grouped { inner, segments }
				}
			};
			return Ok(self.ast.push_const(kind, span));
		}
		if self.at_literal() {
			let literal = self.parse_literal()?;
			return Ok(self.ast.push_const(
				ConstArgument::Literal(literal.inner),
				literal.span,
			));
		}
		let path = Parser::parse_path(self)?;
		let span = AST::path_span(&path);
		let segments = self.ast.push_list(path);
		Ok(self.ast.push_const(ConstArgument::Path(segments), span))
	}

	/// An array's length, in a type or a repeat, after the `;` that ends at
	/// `after`: only a constant can be written there, so no `const` marker is
	/// accepted. A length not written yet (`[u8; ]`) is reported and kept as
	/// an error node spanning the gap up to the `]`, as a missing type is, so
	/// the array is kept too.
	fn parse_length(&mut self, after: TextOffset) -> Result<ConstId, ()> {
		let token = self.lexer.peek();
		if token.inner == Token::CloseBracket {
			self.diagnostics.push(report_unexpected_token(
				self.file_id,
				token,
				Token::Identifier,
			));
			return Ok(self.ast.push_const(
				ConstArgument::Error,
				TextSpan::new(after, token.span.start),
			));
		}
		self.parse_const_argument()
	}

	/// Parse `{ Name (: Bound)? (= Type)?, const N (: Type)? (= Const)? }`,
	/// the type-level binding block used by `::{ ... }` bounds and package
	/// instantiation (`package "dep" as dep { ... }`). Returns a `Spanned` whose
	/// span covers from `{` through `}`.
	/// A binding's `==`, which states an equality as a predicate does. A
	/// `=` in its place is reported and read as `==`, so the entry parses
	/// on.
	fn next_if_equality(&mut self) -> Option<Spanned<Token>> {
		match self.lexer.peek().inner {
			Token::EqEq => self.lexer.next_if(Token::EqEq),
			Token::Eq => {
				let token = self.lexer.next();
				self.diagnostics.push(report_unexpected_token(
					self.file_id,
					token,
					Token::EqEq,
				));
				Some(token)
			}
			_ => None,
		}
	}

	/// A binding's `==` where one is required (`next_if_equality`).
	fn expect_equality(&mut self) -> Result<Spanned<Token>, ()> {
		match self.next_if_equality() {
			Some(token) => Ok(token),
			None => self.next_expect(Token::EqEq),
		}
	}

	fn parse_generic_bindings(
		&mut self,
	) -> Result<Spanned<List<GenericBinding>>, ()> {
		let bindings =
			self.separated(Delimiters::BRACES, Parser::parse_generic_binding)?;
		Ok(self.push_delimited_nodes(bindings))
	}

	/// One entry of a type-level `{ .. }` binding block:
	/// `Name (: Bound)? (== Type)?` or `const NAME (: Type)? (== Const)?`,
	/// with at least one of `:` or `==` required. Incomplete entries
	/// (`{ Si }`, `{ Size == }`, `{ const }`, `{ const CAP }`,
	/// `{ const CAP == }`) are
	/// reported and kept with an error node spanning the gap so editor tooling
	/// still sees the name.
	fn parse_generic_binding(
		parser: &mut Parser,
	) -> Result<Spanned<GenericBinding>, ()> {
		let const_span = match parser.peek_keyword() {
			Some(Keyword::Const) => Some(parser.lexer.next().span),
			_ => None,
		};
		let ends_entry = |parser: &mut Parser| {
			matches!(
				parser.lexer.peek().inner,
				Token::Comma | Token::CloseBrace | Token::Eof
			)
		};
		let missing_type = |parser: &mut Parser, after: TextOffset| {
			let next = parser.lexer.peek().span.start;
			parser
				.ast
				.push_type(TypeExpression::Error, TextSpan::new(after, next))
		};
		let missing_const = |parser: &mut Parser, after: TextOffset| {
			let next = parser.lexer.peek().span.start;
			parser
				.ast
				.push_const(ConstArgument::Error, TextSpan::new(after, next))
		};
		let parse_type = |parser: &mut Parser, after: TextOffset| match parser
			.parse_type_expression()
		{
			Ok(ty) => Ok(ty),
			Err(()) if ends_entry(parser) => Ok(missing_type(parser, after)),
			Err(()) => Err(()),
		};
		let parse_const = |parser: &mut Parser, after: TextOffset| match parser
			.parse_const_argument()
		{
			Ok(constant) => Ok(constant),
			Err(()) if ends_entry(parser) => Ok(missing_const(parser, after)),
			Err(()) => Err(()),
		};

		// `const` with no name after it (`{ const }`) keeps the entry with the
		// error symbol as its name, spanning the gap, as a path's missing
		// segment does.
		let name = match const_span {
			Some(const_span) if ends_entry(parser) => {
				let token = parser.lexer.peek();
				parser.diagnostics.push(report_unexpected_token(
					parser.file_id,
					token,
					Token::Identifier,
				));
				Spanned {
					inner: Keyword::Error.symbol(),
					span: TextSpan::new(const_span.end, token.span.start),
				}
			}
			_ => parser.expect_identifier()?,
		};

		let colon = parser.lexer.next_if(Token::Colon);
		let (kind, end) = if colon.is_none() && ends_entry(parser) {
			// Reported once: a missing name already is.
			if name.inner != Keyword::Error.symbol() {
				let token = parser.lexer.peek();
				parser.diagnostics.push(report_unexpected_token(
					parser.file_id,
					token,
					Token::EqEq,
				));
			}
			let ty = missing_type(parser, name.span.end);
			let end = parser.ast.types.spans[usize::from(ty)].end;
			match const_span {
				None => (GenericBindingKind::TypeEquals(ty), end),
				Some(_) => (GenericBindingKind::ConstType(ty), end),
			}
		} else {
			match (const_span, colon) {
				(None, Some(colon)) => {
					let bound =
						parser.parse_bounds_expression(colon.span.end)?;
					if let Some(eq) = parser.next_if_equality() {
						let ty = parse_type(parser, eq.span.end)?;
						let end = parser.ast.types.spans[usize::from(ty)].end;
						(GenericBindingKind::TypeBoundEquals(bound, ty), end)
					} else {
						let end =
							parser.ast.bounds.spans[usize::from(bound)].end;
						(GenericBindingKind::TypeBound(bound), end)
					}
				}
				(None, None) => {
					let eq = parser.expect_equality()?;
					let ty = parse_type(parser, eq.span.end)?;
					let end = parser.ast.types.spans[usize::from(ty)].end;
					(GenericBindingKind::TypeEquals(ty), end)
				}
				(Some(_), Some(colon)) => {
					let ty = parse_type(parser, colon.span.end)?;
					if let Some(eq) = parser.next_if_equality() {
						let value = parse_const(parser, eq.span.end)?;
						let end =
							parser.ast.consts.spans[usize::from(value)].end;
						(GenericBindingKind::ConstTypeEquals(ty, value), end)
					} else {
						let end = parser.ast.types.spans[usize::from(ty)].end;
						(GenericBindingKind::ConstType(ty), end)
					}
				}
				(Some(_), None) => {
					let eq = parser.expect_equality()?;
					let value = parse_const(parser, eq.span.end)?;
					let end = parser.ast.consts.spans[usize::from(value)].end;
					(GenericBindingKind::ConstEquals(value), end)
				}
			}
		};

		Ok(Spanned {
			inner: GenericBinding { name, kind },
			span: TextSpan::new(
				const_span.map_or(name.span.start, |span| span.start),
				end,
			),
		})
	}

	/// Keep a result annotation whose type is not written yet, spanning the
	/// gap after `->`. Leave the body or declaration delimiter for the caller.
	fn parse_function_result(&mut self) -> Result<Option<TypeId>, ()> {
		let Some(arrow) = self.lexer.next_if(Token::MinusRightArrow) else {
			return Ok(None);
		};
		let token = self.lexer.peek();
		let ty = if matches!(
			token.inner,
			Token::OpenBrace
				| Token::SemiColon
				| Token::CloseBrace
				| Token::Eof
		) {
			self.diagnostics.push(report_unexpected_token(
				self.file_id,
				token,
				Token::Identifier,
			));
			self.ast.push_type(
				TypeExpression::Error,
				TextSpan::new(arrow.span.end, token.span.start),
			)
		} else {
			self.parse_type_expression()?
		};
		Ok(Some(ty))
	}

	fn parse_function_definition_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let (header, scope) = Parser::parse_function_header(parser)?;
		let body = if parser.lexer.peek().inner == Token::OpenBrace {
			Some(parser.parse_block()?)
		} else {
			None
		};
		let span = TextSpan::new(
			header.span.start,
			match body {
				Some(body) => parser.ast.blocks.spans[usize::from(body)].end,
				None => header.span.end,
			},
		);
		let item = Item::Function {
			header: header.inner,
			body,
		};
		Ok(Spanned {
			inner: ParsedItem { item, scope },
			span,
		})
	}

	/// A path written into the tree, spanned from its first name to its
	/// last.
	fn push_path(&mut self, segments: PathSegments) -> Path {
		Path {
			segments: self.ast.push_list(segments),
		}
	}

	/// Parse a path in expression/value position: a call-site path
	/// (`math::add`), a constructor path, a qualified-path-expression
	/// segment list. Type arguments are only ever named, after `::`
	/// (`::<T = u32>`): a bare `<` here would be ambiguous with the `<`/`>`
	/// comparison operators, so it's left untouched for the expression
	/// parser to consume. See `parse_type_path` for the type-directed twin,
	/// which also takes positional `<...>`, since type position has no such
	/// ambiguity to avoid.
	fn parse_value_path(&mut self) -> Result<Path, ()> {
		let first_ident = self.parse_segment_identifier()?;
		let mut segments: PathSegments =
			smallvec![PathSegment::new(first_ident)];

		while self.lexer.peek().inner == Token::ColonColon {
			self.lexer.next(); // consume `::`
			match self.lexer.peek().inner {
				Token::LeftArrow | Token::DoubleLeftArrow => {
					let type_args = self.parse_named_type_args()?;
					let id = self.ast.push_type_args(type_args);
					let last = segments.last_mut().unwrap();
					last.type_args = Some(id);
				}
				token if Self::is_segment_identifier(token) => {
					let ident = self.parse_segment_identifier()?;
					segments.push(PathSegment::new(ident));
				}
				_ => {
					// `::` consumed but no valid continuation — stop and let the caller handle it
					break;
				}
			}
		}

		Ok(self.push_path(segments))
	}

	/// Parse a path in a type-directed position: an ordinary type
	/// expression's name, a bound, a trait name, an impl target, or a
	/// typeset member. Every segment — including the first — may carry
	/// positional `<...>` generic arguments, or named ones after `::`
	/// (`::<T = u32>`; see `parse_value_path` for why only these are
	/// written in an expression). `::` continues to another segment
	/// regardless of whether the one just parsed carried args —
	/// `Vec<T>::Item` is a plain path here, same as `Vec::Item`.
	fn parse_type_path(&mut self) -> Result<Path, ()> {
		self.parse_type_path_ending().map(|(path, _)| path)
	}

	/// A type path and where it ends: after its last segment's type
	/// arguments, which its span leaves out.
	fn parse_type_path_ending(&mut self) -> Result<(Path, TextOffset), ()> {
		let (segments, end) = match self.parse_type_path_segments()? {
			TypePathEnd::Complete { segments, end } => (segments, end),
			TypePathEnd::Open { segments, colons } => {
				(self.missing_segment(segments, colons), colons.end)
			}
		};
		Ok((self.push_path(segments), end))
	}

	/// A type path's segments, up to a `::` that no segment follows, which
	/// is left to the caller: a bound reads its member group there, and
	/// anything else reports the missing segment.
	fn parse_type_path_segments(&mut self) -> Result<TypePathEnd, ()> {
		let mut ident = self.expect_path_root()?;
		let mut segments = PathSegments::new();
		loop {
			let mut segment = PathSegment::new(ident);
			let mut end = ident.span.end;
			if self.at_open_angle() {
				let args = self.parse_type_args()?;
				end = args.span.end;
				segment.type_args = Some(self.ast.push_type_args(args));
			}
			segments.push(segment);
			if self.lexer.peek().inner != Token::ColonColon {
				return Ok(TypePathEnd::Complete { segments, end });
			}
			let mut colons = self.lexer.next().span;
			if self.at_open_angle() {
				end = self.parse_named_type_args_onto(&mut segments)?;
				if self.lexer.peek().inner != Token::ColonColon {
					return Ok(TypePathEnd::Complete { segments, end });
				}
				colons = self.lexer.next().span;
			}
			if !Self::is_segment_identifier(self.lexer.peek().inner) {
				return Ok(TypePathEnd::Open { segments, colons });
			}
			ident = self.parse_segment_identifier()?;
		}
	}

	/// `<T = u32>` after a `::` in a type path, the named arguments of its
	/// last segment. A segment that already has arguments keeps them, and the
	/// second list is reported. Returns where the list ends.
	fn parse_named_type_args_onto(
		&mut self,
		segments: &mut PathSegments,
	) -> Result<TextOffset, ()> {
		let args = self.parse_named_type_args()?;
		let span = args.span;
		let last = segments.last_mut().unwrap();
		if last.type_args.is_none() {
			last.type_args = Some(self.ast.push_type_args(args));
		} else {
			self.diagnostics
				.push(report_type_args_given_twice(self.file_id, span));
		}
		Ok(span.end)
	}

	/// A `::` with no segment after it: reported, and kept as a missing
	/// segment, as in a type expression's path. The token after `::` is left
	/// for whatever it closes or starts.
	fn missing_segment(
		&mut self,
		mut segments: PathSegments,
		colons: TextSpan,
	) -> PathSegments {
		let bad = self.lexer.peek();
		self.diagnostics
			.push(report_invalid_namespace(self.file_id, bad.span));
		segments.push(PathSegment::missing(colons.end));
		segments
	}

	/// A single bound: a trait's path, then, after `::`, its members'
	/// constraints in braces: `Memory::{ Size == u32 }`.
	fn parse_bound(&mut self) -> Result<BoundId, ()> {
		let segments = match self.parse_type_path_segments()? {
			TypePathEnd::Open { segments, .. }
				if self.lexer.peek().inner == Token::OpenBrace =>
			{
				let path = self.push_path(segments);
				let path_span = self.ast.path_span(path);
				let bindings = self.parse_generic_bindings()?;
				let span = TextSpan::new(path_span.start, bindings.span.end);
				return Ok(self.ast.push_bound(
					BoundExpression::WithBindings {
						path: path.segments,
						bindings: bindings.inner,
						open_brace: bindings.span.start,
					},
					span,
				));
			}
			TypePathEnd::Open { segments, colons } => {
				self.missing_segment(segments, colons)
			}
			TypePathEnd::Complete { segments, .. } => segments,
		};
		let path = self.push_path(segments);
		let path_span = self.ast.path_span(path);
		Ok(self
			.ast
			.push_bound(BoundExpression::Path(path.segments), path_span))
	}

	/// `: Bound1 + Bound2`, when a `:` follows: what a type declared here
	/// satisfies (a type alias, a package type, an associated type).
	fn parse_optional_bounds(&mut self) -> Result<Option<BoundId>, ()> {
		match self.lexer.next_if(Token::Colon) {
			Some(colon) => {
				Ok(Some(self.parse_bounds_expression(colon.span.end)?))
			}
			None => Ok(None),
		}
	}

	/// Parse one or more `+`-separated bounds: `Bound1 + Bound2 + ...`,
	/// optionally led by a `+` (`+ Bound1 + Bound2`), so a long list can put
	/// each bound on its own line, `+` first. The leading `+` is layout, not
	/// meaning, and is not recorded: the formatter writes it when it breaks
	/// the list. Returns a single `BoundExpression` when only one bound is
	/// present, or `BoundExpression::BoundList` for two or more.
	/// `after` is where the `:` before the bounds ends. A bound not written
	/// yet, where what holds it ends (`trait X: {`, `<T: >`, `{ Size: }`),
	/// is reported and kept as an error node spanning the gap from there up
	/// to that token, as a missing type is, so what holds it is kept too.
	/// Anything else there is a bound written wrong, which the caller's
	/// recovery skips.
	fn parse_bounds_expression(
		&mut self,
		after: TextOffset,
	) -> Result<BoundId, ()> {
		let _ = self.lexer.next_if(Token::Plus);
		let token = self.lexer.peek();
		if matches!(
			token.inner,
			Token::OpenBrace
				| Token::CloseBrace
				| Token::RightArrow
				| Token::Comma
				| Token::SemiColon
				| Token::Eq
		) {
			self.diagnostics.push(report_unexpected_token(
				self.file_id,
				token,
				Token::Identifier,
			));
			return Ok(self.ast.push_bound(
				BoundExpression::Error,
				TextSpan::new(after, token.span.start),
			));
		}
		let first = self.parse_bound()?;
		if self.lexer.peek().inner != Token::Plus {
			return Ok(first);
		}
		let mut bounds: Vec<BoundId> = vec![first];
		while self.lexer.next_if(Token::Plus).is_some() {
			bounds.push(self.parse_bound()?);
		}
		let span = TextSpan::new(
			self.ast.bounds.spans[usize::from(bounds[0])].start,
			self.ast.bounds.spans[usize::from(*bounds.last().unwrap())].end,
		);
		let bounds = self.ast.push_list(bounds);
		Ok(self
			.ast
			.push_bound(BoundExpression::BoundList(bounds), span))
	}

	fn parse_type_expression(&mut self) -> Result<TypeId, ()> {
		let token = self.lexer.peek();
		match token.inner {
			Token::Star | Token::Amper => {
				self.parse_pointer_type_expression(None)
			}
			Token::Bang => {
				let span = self.lexer.next().span;
				Ok(self.ast.push_type(TypeExpression::Never, span))
			}
			Token::Keyword(Keyword::Underscore) => {
				let span = self.lexer.next().span;
				Ok(self.ast.push_type(TypeExpression::Infer, span))
			}
			Token::Keyword(Keyword::Func) => {
				Parser::parse_function_type_expression(self)
			}
			// Any other keyword is reported as reserved and read as a name.
			Token::Identifier | Token::Keyword(_) => {
				let first = self.expect_path_root()?;
				self.parse_type_path_from(first)
			}
			Token::OpenParen => self.parse_tuple_or_paren_type_expression(),
			Token::OpenBracket => self.parse_slice_type_expression(),
			// `<<A as B>::C as D>::E` opens two at once.
			Token::LeftArrow | Token::DoubleLeftArrow => {
				let open_span = self.expect_open_angle()?;
				self.parse_qualified_path_type_expression(open_span)
			}
			// No type starts here: reported, and the token is left for
			// whatever it closes or starts.
			_ => {
				self.diagnostics.push(report_unexpected_token(
					self.file_id,
					token,
					Token::Identifier,
				));
				Err(())
			}
		}
	}

	/// The rest of a type that starts with a path, its first identifier already
	/// consumed: a plain path, or a memory-tagged pointer type (`heap::*T`).
	/// Every segment, including the first, may carry bare `<...>` generic
	/// arguments (`Type<T>`, `module::Wrapper<T>`); `::` continues to another
	/// segment regardless of whether the one just parsed had arguments
	/// (`Vec<T>::Item` is a plain path, no bracket needed).
	fn parse_type_path_from(
		&mut self,
		first: Spanned<SymbolU32>,
	) -> Result<TypeId, ()> {
		if !self.at_open_angle() && self.lexer.peek().inner != Token::ColonColon
		{
			return Ok(self
				.ast
				.push_type(TypeExpression::Ident(first.inner), first.span));
		}
		let mut ident = first;
		let mut segments = PathSegments::new();
		let path_end = loop {
			let mut segment = PathSegment::new(ident);
			let mut end = ident.span.end;
			if self.at_open_angle() {
				let args = self.parse_type_args()?;
				end = args.span.end;
				segment.type_args = Some(self.ast.push_type_args(args));
			}
			segments.push(segment);
			if self.lexer.peek().inner != Token::ColonColon {
				break end;
			}
			let mut colons = self.lexer.next(); // consume `::`
			if self.at_open_angle() {
				end = self.parse_named_type_args_onto(&mut segments)?;
				if self.lexer.peek().inner != Token::ColonColon {
					break end;
				}
				colons = self.lexer.next();
			}
			let next = self.lexer.peek();
			match next.inner {
				token if Self::is_segment_identifier(token) => {
					ident = self.parse_segment_identifier()?;
				}
				Token::Star | Token::Amper => {
					// `::` consumed, followed by a pointer/slice/array sigil —
					// a memory-tagged type (`heap::*u8`), tagged with the path
					// built up so far.
					return self.parse_pointer_type_expression(Some(segments));
				}
				// A missing segment: reported, and kept, as in an
				// expression's path. The token after `::` is left for
				// whatever it closes or starts.
				_ => {
					let token = self.lexer.peek();
					self.diagnostics.push(
						report_expected_path_segment_or_memory_tag(
							self.file_id,
							token,
						),
					);
					segments.push(PathSegment::missing(colons.span.end));
					break colons.span.end;
				}
			}
		};

		let segments = self.ast.push_list(segments);
		Ok(self.ast.push_type(
			TypeExpression::Path(segments),
			TextSpan::new(first.span.start, path_end),
		))
	}

	/// Parse `<Type as Trait>::Item` (a trait-qualified path) or `<Type>::Item`
	/// (a bare bracketed self-type, no trait) — the opening `<` (whose span is
	/// `open_span`) has already been consumed.
	fn parse_qualified_path_type_expression(
		&mut self,
		open_span: TextSpan,
	) -> Result<TypeId, ()> {
		let (root, after) = self.parse_bracketed_root(open_span)?;
		// A name not written yet (`<T as Tr>::`) is reported and kept, so
		// the root is still resolved.
		let path = if Self::is_segment_identifier(self.lexer.peek().inner) {
			self.parse_type_path()?
		} else {
			let bad = self.lexer.peek();
			self.diagnostics
				.push(report_invalid_namespace(self.file_id, bad.span));
			self.push_path(smallvec![PathSegment::missing(after)])
		};
		let span = TextSpan::new(open_span.start, self.ast.path_span(path).end);
		let segments = path.segments;
		let kind = match root {
			BracketedRoot::Qualified(root) => TypeExpression::QualifiedPath {
				root: self.ast.push_qualified_root(root),
				segments,
			},
			BracketedRoot::Grouped(inner) => {
				TypeExpression::Grouped { inner, segments }
			}
		};
		Ok(self.ast.push_type(kind, span))
	}

	/// `<Type as Trait>::` or `<Type>::`, after its opening `<`
	/// (`open_span`), up to and including the `::`, with where that `::`
	/// ends. Which one it is hinges entirely on whether `as` follows the
	/// type.
	fn parse_bracketed_root(
		&mut self,
		open_span: TextSpan,
	) -> Result<(BracketedRoot, TextOffset), ()> {
		let self_type = self.parse_type_expression()?;
		let root = if matches!(self.peek_keyword(), Some(Keyword::As)) {
			self.lexer.next(); // consume `as`
			let trait_path = self.parse_type_path()?;
			let close_span = self.expect_close_angle(open_span);
			BracketedRoot::Qualified(QualifiedPathRoot {
				self_type,
				trait_path: trait_path.segments,
				span: TextSpan::new(open_span.start, close_span.end),
			})
		} else {
			self.expect_close_angle(open_span);
			BracketedRoot::Grouped(self_type)
		};
		let colons = self.next_expect(Token::ColonColon)?;
		Ok((root, colons.span.end))
	}

	/// Parses a leading `*`/`&` sigil (not yet consumed — the caller only
	/// peeks to route here) and the type it points at, a slice included
	/// (`*[T]`, `&[T; N]`). `memory` is the path already parsed before an
	/// explicit `heap::` tag, if any — its first segment's start becomes the
	/// whole expression's span start instead of the sigil's own, since the
	/// tag is written before it.
	fn parse_pointer_type_expression(
		&mut self,
		memory: Option<PathSegments>,
	) -> Result<TypeId, ()> {
		let sigil = self.lexer.next();
		let ownership = if sigil.inner == Token::Star {
			Ownership::Exclusive
		} else {
			Ownership::Shared
		};
		let start = memory
			.as_ref()
			.and_then(|segments| segments.first())
			.map_or(sigil.span.start, |segment| segment.ident.span.start);
		let memory = memory.map(|segments| self.ast.push_list(segments));

		let inner = self.parse_type_expression()?;
		let span =
			TextSpan::new(start, self.ast.types.spans[usize::from(inner)].end);
		Ok(self.ast.push_type(
			TypeExpression::Pointer {
				ownership,
				memory,
				inner,
			},
			span,
		))
	}

	/// Parses a slice or an array, `[T]` or `[T; N]`, from its `[` (not yet
	/// consumed).
	fn parse_slice_type_expression(&mut self) -> Result<TypeId, ()> {
		let open = self.lexer.next().span; // consume `[`
		self.open_delimiters.open(Delimiter::Bracket);
		let inner = self.parse_type_expression();
		self.open_delimiters.close(Delimiter::Bracket);
		let inner = inner?;
		let next = self.lexer.next();
		match next.inner {
			Token::CloseBracket => Ok(self.ast.push_type(
				TypeExpression::Slice { inner },
				TextSpan::new(open.start, next.span.end),
			)),
			Token::SemiColon => {
				let length = self.parse_length(next.span.end)?;
				let close_span = self.next_expect(Token::CloseBracket)?.span;
				Ok(self.ast.push_type(
					TypeExpression::Array { inner, length },
					TextSpan::new(open.start, close_span.end),
				))
			}
			_ => {
				self.diagnostics.push(report_unexpected_token(
					self.file_id,
					next,
					Token::CloseBracket,
				));
				Err(())
			}
		}
	}

	/// A type as a list item: its id, spanned as the type is.
	fn parse_type_item(parser: &mut Parser) -> Result<Spanned<TypeId>, ()> {
		let ty = parser.parse_type_expression()?;
		Ok(Spanned {
			inner: ty,
			span: parser.ast.types.spans[usize::from(ty)],
		})
	}

	fn parse_tuple_or_paren_type_expression(&mut self) -> Result<TypeId, ()> {
		let elements =
			self.separated(Delimiters::PARENS, Parser::parse_type_item)?;
		let elements = self.push_delimited(elements);
		Ok(self.ast.push_type(
			TypeExpression::Tuple {
				elements: elements.inner,
			},
			elements.span,
		))
	}

	fn parse_function_type_param(
		parser: &mut Parser,
	) -> Result<Spanned<FunctionTypeParam>, ()> {
		let ty = parser.parse_type_expression()?;
		// A bare identifier followed by `:` is a named parameter (`self: T`).
		let single_ident = match parser.ast.types.kinds[usize::from(ty)] {
			TypeExpression::Ident(inner) => Some(Spanned {
				inner,
				span: parser.ast.types.spans[usize::from(ty)],
			}),
			_ => None,
		};
		let (name, ty) = match single_ident {
			Some(name) if parser.lexer.next_if(Token::Colon).is_some() => {
				(Some(name), parser.parse_type_expression()?)
			}
			_ => (None, ty),
		};

		let ty_span = parser.ast.types.spans[usize::from(ty)];
		let span =
			TextSpan::new(name.map_or(ty_span, |n| n.span).start, ty_span.end);
		Ok(Spanned {
			inner: FunctionTypeParam { name, ty, span },
			span,
		})
	}

	fn parse_function_type_expression(&mut self) -> Result<TypeId, ()> {
		let func_keyword = self.lexer.next();
		let params = self
			.separated(Delimiters::PARENS, Parser::parse_function_type_param)?;
		let params = self.push_delimited(params);
		let list = params.inner;

		let result = match self.lexer.next_if(Token::MinusRightArrow) {
			Some(_) => Some(Parser::parse_type_expression(self)?),
			None => None,
		};
		let end = result.map_or(params.span.end, |result| {
			self.ast.types.spans[usize::from(result)].end
		});
		Ok(self.ast.push_type(
			TypeExpression::Function {
				params: list,
				params_span: params.span,
				result,
			},
			TextSpan::new(func_keyword.span.start, end),
		))
	}

	/// Whether `token` starts an expression: what [`Parser::parse_prefix`]
	/// reads. Declaration keywords are not expressions: leaving them for
	/// the enclosing parser lets unfinished groups preserve the next item.
	fn starts_expression(token: Token) -> bool {
		Self::starts_path(token)
			|| matches!(
				token,
				Token::Keyword(
					Keyword::Return
						| Keyword::If
						| Keyword::Loop
						| Keyword::Match
						| Keyword::Break
						| Keyword::Continue
						| Keyword::Underscore
						| Keyword::Block
				) | Token::Int
					| Token::Float
					| Token::String
					| Token::Char
					| Token::OpenBrace
					| Token::OpenParen
					| Token::OpenBracket
					| Token::LeftArrow
					| Token::DoubleLeftArrow
					| Token::Minus
					| Token::Bang
					| Token::Caret
			)
	}

	/// The expression an operand starts with, before any operator: a
	/// literal, a path, a prefix operator, a bracketed list or a block-like
	/// expression. The caller has checked [`Parser::starts_expression`].
	fn parse_prefix(&mut self) -> Result<ExprId, ()> {
		match self.lexer.peek().inner {
			Token::Keyword(Keyword::Return) => self.parse_return_expression(),
			Token::Keyword(Keyword::If) => self.parse_if_else_expression(),
			Token::Keyword(Keyword::Loop) => self.parse_loop_expression(),
			Token::Keyword(Keyword::Match) => self.parse_match_expression(),
			Token::Keyword(Keyword::Break) => self.parse_break_expression(),
			Token::Keyword(Keyword::Continue) => {
				self.parse_continue_expression()
			}
			Token::Keyword(Keyword::Underscore) => {
				self.parse_placeholder_expression()
			}
			Token::Keyword(Keyword::Block) => {
				self.parse_keyword_block_expression()
			}
			Token::Identifier | Token::Keyword(_) => {
				self.parse_path_expression()
			}
			Token::Int => self.parse_int_expression(),
			Token::Float => self.parse_float_expression(),
			Token::String => {
				let span = self.lexer.next().span;
				Ok(self.ast.push_expr(Expression::String, span))
			}
			Token::Char => {
				let span = self.lexer.next().span;
				Ok(self.ast.push_expr(Expression::Char, span))
			}
			Token::OpenBrace => self.parse_named_list_expression(),
			Token::OpenParen => self.parse_tuple_expression(),
			Token::OpenBracket => self.parse_array_expression(),
			// No shift stands where an operand starts: `<<T as A>::C as B>::f`.
			Token::LeftArrow | Token::DoubleLeftArrow => {
				self.parse_qualified_path_expression()
			}
			Token::Minus | Token::Bang | Token::Caret => {
				self.parse_unary_expression()
			}
			_ => unreachable!("the caller checked `starts_expression`"),
		}
	}

	/// How tightly `token` binds the operand before it, if it continues an
	/// expression: a binary operator, or a postfix call, index, `.` or `::`.
	fn infix_power(token: Token) -> Option<BindingPower> {
		Some(match token {
			Token::Eq
			| Token::PlusEq
			| Token::MinusEq
			| Token::StarEq
			| Token::SlashEq
			| Token::PercentEq
			| Token::AmperEq
			| Token::VbarEq
			| Token::CaretEq
			| Token::DoubleLeftArrowEq
			| Token::DoubleRightArrowEq => BindingPower::Assignment,
			Token::DoubleVbar => BindingPower::LogicalOr,
			Token::DoubleAmper => BindingPower::LogicalAnd,
			Token::Vbar => BindingPower::BitwiseOr,
			Token::Caret => BindingPower::BitwiseXor,
			Token::Amper => BindingPower::BitwiseAnd,
			Token::EqEq
			| Token::BangEq
			| Token::LeftArrow
			| Token::LeftArrowEq
			| Token::RightArrow
			| Token::RightArrowEq => BindingPower::Comparison,
			Token::DoubleLeftArrow | Token::DoubleRightArrow => {
				BindingPower::BitwiseShift
			}
			Token::Plus | Token::Minus => BindingPower::Additive,
			Token::Star | Token::Slash | Token::Percent => {
				BindingPower::Multiplicative
			}
			Token::OpenParen | Token::OpenBrace | Token::OpenBracket => {
				BindingPower::Postfix
			}
			Token::Dot | Token::ColonColon => BindingPower::Member,
			_ => return None,
		})
	}

	/// An expression. Like every parse function, it has reported whatever
	/// made it fail.
	fn parse_expression(
		&mut self,
		limit_bp: BindingPower,
	) -> Result<ExprId, ()> {
		let token = self.lexer.peek();
		if !Self::starts_expression(token.inner) {
			self.diagnostics
				.push(report_expected_expression(self.file_id, token));
			return Err(());
		}
		let mut left = self.parse_prefix()?;

		// A block-like expression is never an operand: it fills an
		// expression position whole and ends at its closing `}`, so no
		// operator continues it and none takes it without parentheses
		// (`(if (c) { f } else { g })(x)`). An assignment's value is a whole
		// position too, as a `local`'s initializer is (`x = if (c) { 1 } else
		// { 2 }`): only an operator binding tighter takes an operand. In a
		// statement list, what follows is the next statement: `if (c) { .. }
		// (a, b)` is two. Once that is reported, the operators are read as
		// before, so the caller sees one diagnostic and a whole expression.
		let kind = self.ast.exprs.kinds[usize::from(left)];
		if kind.is_block_like() {
			let token = self.lexer.peek();
			let span = self.ast.exprs.spans[usize::from(left)];
			if limit_bp > BindingPower::Assignment {
				self.diagnostics.push(report_block_like_operand(
					self.file_id,
					kind,
					span,
					None,
				));
			} else if Self::infix_power(token.inner)
				.is_some_and(|bp| bp > limit_bp)
				&& !Self::starts_expression(token.inner)
			{
				// A token that can only continue this expression; one that
				// can also start one (`(`, `[`, `-`) starts whatever comes
				// next, and one that binds no tighter than `limit_bp`
				// continues an enclosing expression instead.
				self.diagnostics.push(report_block_like_operand(
					self.file_id,
					kind,
					span,
					Some(token.span),
				));
			} else {
				return Ok(left);
			}
		}

		loop {
			let token = self.lexer.peek().inner;
			let power = match Self::infix_power(token) {
				Some(power) if power > limit_bp => power,
				_ => break,
			};
			left = match token {
				Token::OpenParen | Token::OpenBrace => {
					self.parse_call_expression(left)?
				}
				Token::OpenBracket => self.parse_index_expression(left)?,
				Token::Dot => self.parse_object_access_expression(left)?,
				Token::ColonColon => {
					self.parse_type_application_expression(left)?
				}
				_ => self.parse_binary_expression(left, power)?,
			};
		}
		Ok(left)
	}

	/// Parse `<Type as Trait>::item` (a trait-qualified path) or
	/// `<Type>::item` (a bare bracketed self-type, no trait) in expression
	/// position — the expression-side twin of
	/// `parse_qualified_path_type_expression`; see its doc comment for how
	/// the two forms are told apart. The opening `<` is not yet consumed.
	/// Ordinary postfix parsing (`Call`, `ObjectAccess`, `Index`) applies on
	/// top of the returned expression via the normal Pratt loop, so `<Type
	/// as Trait>::method(x)` needs no extra handling here.
	fn parse_qualified_path_expression(&mut self) -> Result<ExprId, ()> {
		let open_span = self.expect_open_angle()?;
		let (root, after) = self.parse_bracketed_root(open_span)?;
		// A name not written yet (`<T as Tr>::`) is reported and kept, so
		// the root is still resolved.
		let path = if Self::is_segment_identifier(self.lexer.peek().inner) {
			self.parse_value_path()?
		} else {
			let bad = self.lexer.peek();
			self.diagnostics
				.push(report_invalid_namespace(self.file_id, bad.span));
			self.push_path(smallvec![PathSegment::missing(after)])
		};
		let span = TextSpan::new(open_span.start, self.ast.path_span(path).end);
		let segments = path.segments;
		let kind = match root {
			BracketedRoot::Qualified(root) => Expression::QualifiedPath {
				root: self.ast.push_qualified_root(root),
				segments,
			},
			BracketedRoot::Grouped(inner) => {
				Expression::Grouped { inner, segments }
			}
		};
		Ok(self.ast.push_expr(kind, span))
	}

	fn parse_path_expression(&mut self) -> Result<ExprId, ()> {
		// The receiver `self` is a path of its own here; `self::` is
		// reported below.
		let first = match self.peek_keyword() {
			Some(Keyword::SelfLower) => Spanned {
				inner: Keyword::SelfLower.symbol(),
				span: self.lexer.next().span,
			},
			_ => self.expect_path_root()?,
		};

		if self.lexer.peek().inner != Token::ColonColon {
			return Ok(self
				.ast
				.push_expr(Expression::Ident(first.inner), first.span));
		}

		// Start the path with the first segment (no type args yet).
		let mut segments: PathSegments = smallvec![PathSegment::new(first)];

		// Where the last segment's type arguments end, when it has them: the
		// path goes on to there, as a method's do (`obj.m::<T>`).
		let mut args_end = None;
		while self.lexer.peek().inner == Token::ColonColon {
			let colons = self.lexer.next(); // consume `::`
			let next = self.lexer.peek();
			match next.inner {
				// `::<T = u8>`: the last segment's named type arguments
				Token::LeftArrow | Token::DoubleLeftArrow => {
					let type_args = self.parse_named_type_args()?;
					args_end = Some(type_args.span.end);
					let id = self.ast.push_type_args(type_args);
					let last = segments.last_mut().unwrap();
					last.type_args = Some(id);
					// Loop continues: next `::` starts a new segment.
				}
				// `::ident` — next path segment
				token if Self::is_segment_identifier(token) => {
					segments.push(PathSegment::new(
						self.parse_segment_identifier()?,
					));
					args_end = None;
				}
				// Anything else after `::` is a missing segment: reported,
				// and kept, so the path up to it is still resolved.
				_ => {
					let bad = self.lexer.peek();
					self.diagnostics
						.push(report_invalid_namespace(self.file_id, bad.span));
					segments.push(PathSegment::missing(colons.span.end));
					break;
				}
			}
		}

		if first.inner == Keyword::SelfLower.symbol() && segments.len() > 1 {
			self.diagnostics
				.push(report_self_path_root(self.file_id, first.span));
			segments[0].ident.inner = Keyword::Mod.symbol();
		}

		let mut span = AST::path_span(&segments);
		if let Some(end) = args_end {
			span.end = end;
		}
		let path = self.ast.push_list(segments);
		Ok(self.ast.push_expr(Expression::Path(path), span))
	}

	/// `{ name: expr, name, .. }`, braces included.
	fn parse_named_arguments(&mut self) -> Result<Spanned<NamedList>, ()> {
		let named =
			self.separated(Delimiters::BRACES, Parser::parse_named_argument)?;
		let labels = self
			.ast
			.push_list(named.items.iter().map(|entry| entry.inner.name));
		let values = self
			.ast
			.push_list(named.items.iter().map(|entry| entry.inner.value));
		Ok(Spanned {
			inner: NamedList { labels, values },
			span: named.span,
		})
	}

	/// `name: expr`, or the shorthand `name` for `name: name`: the name is
	/// also its value, an identifier over the same span. `self` is a name
	/// here, a method's receiver (`T::m{ self: x }`). A value not written
	/// yet after the `:` is reported and kept as an error node spanning the
	/// gap up to the next token, as a `local`'s is, so the name is still
	/// read.
	fn parse_named_argument(
		parser: &mut Parser,
	) -> Result<Spanned<NamedArgument>, ()> {
		// Declaration keywords belong to the enclosing parser; expression
		// keywords used as names still receive the reserved-name diagnostic.
		let token = parser.lexer.peek();
		if matches!(token.inner, Token::Keyword(_))
			&& !Self::starts_expression(token.inner)
		{
			parser.diagnostics.push(report_unexpected_token(
				parser.file_id,
				token,
				Token::Identifier,
			));
			return Err(());
		}
		let name = match parser.peek_keyword() {
			Some(Keyword::SelfLower) => Spanned {
				inner: Keyword::SelfLower.symbol(),
				span: parser.lexer.next().span,
			},
			_ => parser.expect_identifier()?,
		};
		let Some(colon) = parser.lexer.next_if(Token::Colon) else {
			let value = parser
				.ast
				.push_expr(Expression::Ident(name.inner), name.span);
			return Ok(Spanned {
				inner: NamedArgument { name, value },
				span: name.span,
			});
		};
		let token = parser.lexer.peek();
		let value = if Self::starts_expression(token.inner) {
			parser.parse_expression(BindingPower::Default)?
		} else {
			parser
				.diagnostics
				.push(report_expected_expression(parser.file_id, token));
			parser.ast.push_expr(
				Expression::Error,
				TextSpan::new(colon.span.end, token.span.start),
			)
		};
		Ok(Spanned {
			inner: NamedArgument { name, value },
			span: TextSpan::new(
				name.span.start,
				parser.ast.exprs.spans[usize::from(value)].end,
			),
		})
	}

	/// `{ name: value, shorthand }`: stored as an expression, with the
	/// destination that declares its names supplied only during checking.
	fn parse_named_list_expression(&mut self) -> Result<ExprId, ()> {
		let named = self.parse_named_arguments()?;
		Ok(self.ast.push_expr(
			Expression::NamedList {
				arguments: named.inner,
			},
			named.span,
		))
	}

	fn parse_object_access_expression(
		&mut self,
		object: ExprId,
	) -> Result<ExprId, ()> {
		let start = self.ast.exprs.spans[usize::from(object)].start;
		let dot = self.lexer.next(); // consume the dot
		let token = self.lexer.peek();
		let span = TextSpan::new(start, token.span.end);
		let (kind, span) = match token.inner {
			Token::Star => {
				self.lexer.next();
				(Expression::Deref { pointer: object }, span)
			}
			Token::Amper => {
				self.lexer.next();
				(Expression::AddressOf { value: object }, span)
			}
			// A keyword is never a member: `x.` on a line of its own is
			// followed by the next statement's `local`, `return`, ...
			Token::Identifier => {
				self.lexer.next();
				let member = self.ast.push_segment(PathSegment::new(Spanned {
					inner: self
						.strings
						.get_or_intern(token.span.extract_str(self.source)),
					span: token.span,
				}));
				(Expression::ObjectAccess { object, member }, span)
			}
			// `x.` with no member: reported, and kept as an access of a
			// missing one, so the object is still checked, and the token
			// after the dot is left to close or start whatever it does.
			_ => {
				self.diagnostics.push(report_missing_member(
					self.file_id,
					token,
					self.source,
				));
				let member =
					self.ast.push_segment(PathSegment::missing(dot.span.end));
				(
					Expression::ObjectAccess { object, member },
					TextSpan::new(start, dot.span.end),
				)
			}
		};
		Ok(self.ast.push_expr(kind, span))
	}

	fn parse_binary_expression(
		&mut self,
		left: ExprId,
		bp: BindingPower,
	) -> Result<ExprId, ()> {
		let operator_token = self.lexer.next();
		let operator = match BinaryOp::try_from(operator_token.inner) {
			Ok(operator) => operator,
			Err(_) => unreachable!(),
		};

		let token = self.lexer.peek();
		if !Self::starts_expression(token.inner) {
			self.diagnostics.push(report_incomplete_binary_expression(
				self.file_id,
				operator_token.span,
			));
			return Err(());
		}
		let right = self.parse_expression(bp)?;

		// Comparisons and assignments do not associate: neither grouping of
		// `a < b < c` or `a = b = c` means anything (a comparison is a `Bool`,
		// an assignment `()`), so a chain is an error rather than a grouping.
		// Operators parse left-grouped, so a chain is always in `left`;
		// written parentheses make a tuple, which is no chain.
		if let Expression::Binary {
			operator,
			operator_start,
			..
		} = self.ast.exprs.kinds[usize::from(left)]
			&& BindingPower::from(operator) == bp
		{
			let left_operator = TextSpan::new(
				operator_start,
				operator_start + operator.as_str().len() as u32,
			);
			match bp {
				BindingPower::Comparison => {
					self.diagnostics.push(report_chained_comparisons(
						self.file_id,
						left_operator,
						operator_token.span,
					));
				}
				BindingPower::Assignment => {
					self.diagnostics.push(report_chained_assignments(
						self.file_id,
						left_operator,
						operator_token.span,
					));
				}
				_ => {}
			}
		}

		let span = TextSpan::new(
			self.ast.exprs.spans[usize::from(left)].start,
			self.ast.exprs.spans[usize::from(right)].end,
		);
		Ok(self.ast.push_expr(
			Expression::Binary {
				operator,
				operator_start: operator_token.span.start,
				left,
				right,
			},
			span,
		))
	}

	/// The value of the integer literal at `span`, reported and read as `0`
	/// when it does not fit a `u64`.
	fn integer_literal(&mut self, span: TextSpan) -> u64 {
		let text = span.extract_str(self.source);
		let text = if text.contains('_') {
			Cow::Owned(text.replace('_', ""))
		} else {
			Cow::Borrowed(text)
		};
		let value = if let Some(rest) =
			text.strip_prefix("0b").or_else(|| text.strip_prefix("0B"))
		{
			u64::from_str_radix(rest, 2).ok()
		} else if let Some(rest) =
			text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"))
		{
			u64::from_str_radix(rest, 16).ok()
		} else {
			text.parse::<u64>().ok()
		};
		value.unwrap_or_else(|| {
			self.diagnostics
				.push(report_invalid_integer_literal(self.file_id, span));
			0
		})
	}

	fn parse_int_expression(&mut self) -> Result<ExprId, ()> {
		let token = self.lexer.next();
		debug_assert!(matches!(token.inner, Token::Int));
		let value = self.integer_literal(token.span);
		Ok(self.ast.push_expr(Expression::Int { value }, token.span))
	}

	fn parse_float_expression(&mut self) -> Result<ExprId, ()> {
		let token = self.lexer.next();
		debug_assert!(matches!(token.inner, Token::Float));

		// Syntactic validity only — `f64::from_str` and `f32::from_str` accept
		// the identical grammar, so this rejects a malformed token (`1e`,
		// `1e+`) without committing to a value. The literal's actual value is
		// preserved exactly in TIR. `coerce_float` checks representability;
		// evaluation and lowering convert at the concrete target width.
		if token.span.extract_str(self.source).parse::<f64>().is_err() {
			self.diagnostics
				.push(report_invalid_float_literal(self.file_id, token.span));
		}
		Ok(self.ast.push_expr(Expression::Float, token.span))
	}

	fn parse_return_expression(&mut self) -> Result<ExprId, ()> {
		let return_span = self.lexer.next().span;
		let token = self.lexer.peek();
		if !Self::starts_expression(token.inner) {
			return Ok(self
				.ast
				.push_expr(Expression::Return { value: None }, return_span));
		}
		let value = self.parse_expression(BindingPower::Default)?;
		let span = TextSpan::new(
			return_span.start,
			self.ast.exprs.spans[usize::from(value)].end,
		);
		Ok(self
			.ast
			.push_expr(Expression::Return { value: Some(value) }, span))
	}

	fn parse_break_expression(&mut self) -> Result<ExprId, ()> {
		let break_keyword = self.lexer.next();
		let label = self.parse_label();
		let token = self.lexer.peek();
		let value = if Self::starts_expression(token.inner) {
			Some(self.parse_expression(BindingPower::Default)?)
		} else {
			None
		};
		let end = match (label, value) {
			(_, Some(value)) => self.ast.exprs.spans[usize::from(value)].end,
			(Some(label), None) => label.span.end,
			(None, None) => break_keyword.span.end,
		};
		Ok(self.ast.push_expr(
			Expression::Break { label, value },
			TextSpan::new(break_keyword.span.start, end),
		))
	}

	/// `continue`, with an optional label and a complete next-state expression.
	fn parse_continue_expression(&mut self) -> Result<ExprId, ()> {
		let continue_keyword = self.lexer.next();
		let label = self.parse_label();
		let token = self.lexer.peek();
		let value = if Self::starts_expression(token.inner) {
			Some(self.parse_expression(BindingPower::Default)?)
		} else {
			None
		};
		let end = match (label, value) {
			(_, Some(value)) => self.ast.exprs.spans[usize::from(value)].end,
			(Some(label), None) => label.span.end,
			(None, None) => continue_keyword.span.end,
		};
		Ok(self.ast.push_expr(
			Expression::Continue { label, value },
			TextSpan::new(continue_keyword.span.start, end),
		))
	}

	/// An ordinary parenthesized expression list, including element
	/// ascriptions. Calls and control-flow subjects share this representation.
	fn parse_tuple_expression(&mut self) -> Result<ExprId, ()> {
		let elements =
			self.separated(Delimiters::PARENS, Parser::parse_element)?;
		let elements = self.push_delimited(elements);
		Ok(self.ast.push_expr(
			Expression::Tuple {
				elements: elements.inner,
			},
			elements.span,
		))
	}

	/// An element of a parenthesized list: an expression, or `value: Type`.
	fn parse_element(parser: &mut Parser) -> Result<Spanned<ExprId>, ()> {
		let value = parser.parse_expression(BindingPower::Default)?;
		let start = parser.ast.exprs.spans[usize::from(value)].start;
		let (id, end) = if parser.lexer.next_if(Token::Colon).is_none() {
			(value, parser.ast.exprs.spans[usize::from(value)].end)
		} else {
			let ty = parser.parse_type_expression()?;
			let span = TextSpan::new(
				start,
				parser.ast.types.spans[usize::from(ty)].end,
			);
			let id = parser
				.ast
				.push_expr(Expression::Ascription { value, ty }, span);
			(id, span.end)
		};
		Ok(Spanned {
			inner: id,
			span: TextSpan::new(start, end),
		})
	}

	fn parse_unary_expression(&mut self) -> Result<ExprId, ()> {
		let operator_token = self.lexer.next();
		let operator = match UnaryOp::try_from(operator_token.inner) {
			Ok(operator) => operator,
			Err(_) => unreachable!(),
		};

		let token = self.lexer.peek();
		if !Self::starts_expression(token.inner) {
			self.diagnostics.push(report_incomplete_unary_expression(
				self.file_id,
				operator_token.span,
			));
			return Err(());
		}
		let operand = self.parse_expression(BindingPower::Unary)?;
		let span = TextSpan::new(
			operator_token.span.start,
			self.ast.exprs.spans[usize::from(operand)].end,
		);
		Ok(self
			.ast
			.push_expr(Expression::Unary { operator, operand }, span))
	}

	/// `block :label { ... }`: a plain block in expression position. Blocks
	/// that belong to a construct (`if`, `loop`, a match arm, a function body)
	/// are parsed by it directly and need no keyword.
	fn parse_keyword_block_expression(&mut self) -> Result<ExprId, ()> {
		let keyword_span = self.lexer.next().span;
		let label = self.parse_label();
		let block = self.parse_block()?;
		let span = TextSpan::new(
			keyword_span.start,
			self.ast.blocks.spans[usize::from(block)].end,
		);
		Ok(self.ast.push_expr(Expression::Block { label, block }, span))
	}

	/// `:label` after `block`, a loop's keyword, `break` or `continue`. A `:`
	/// with no name after it is reported and keeps the error symbol at the
	/// empty span right after it, as a missing member does
	/// (`PathSegment::missing`); the token after it, a keyword included, is
	/// left for whatever it starts.
	fn parse_label(&mut self) -> Option<Spanned<SymbolU32>> {
		let colon = self.lexer.next_if(Token::Colon)?;
		let token = self.lexer.peek();
		if token.inner != Token::Identifier {
			self.diagnostics.push(report_unexpected_token(
				self.file_id,
				token,
				Token::Identifier,
			));
			return Some(Spanned {
				inner: Keyword::Error.symbol(),
				span: TextSpan::new(colon.span.end, colon.span.end),
			});
		}
		let span = self.lexer.next().span;
		Some(Spanned {
			inner: self.strings.get_or_intern(span.extract_str(self.source)),
			span,
		})
	}

	/// `{ statement; ... tail }`: the statements, and the expression written
	/// last without a `;`, which is the block's value. A block-like
	/// statement needs no `;` before the next one.
	fn parse_block(&mut self) -> Result<BlockId, ()> {
		let open = self.next_expect(Token::OpenBrace)?.span;
		let mut list = self.separated_after(
			Delimiters::BLOCK,
			open,
			Parser::parse_statement,
		);
		let tail = match list.items.last() {
			Some(&Spanned {
				inner: Statement::Expression(expr),
				..
			}) if !list.trailing => {
				list.items.pop();
				Some(expr)
			}
			_ => None,
		};
		let statements: SmallVec<[StmtId; 4]> = list
			.items
			.into_iter()
			.map(|statement| {
				self.ast.push_statement(statement.inner, statement.span)
			})
			.collect();
		let statements = self.ast.push_list(statements);
		Ok(self.ast.push_block(Block { statements, tail }, list.span))
	}

	/// One statement in a block: a `local`, or an expression.
	fn parse_statement(parser: &mut Parser) -> Result<Spanned<Statement>, ()> {
		if let Some(Keyword::Local) = parser.peek_keyword() {
			return Parser::parse_local_definition_statement(parser);
		}
		let expr = parser.parse_expression(BindingPower::Default)?;
		Ok(Spanned {
			inner: Statement::Expression(expr),
			span: parser.ast.exprs.spans[usize::from(expr)],
		})
	}

	fn parse_loop_expression(&mut self) -> Result<ExprId, ()> {
		let loop_keyword = self.lexer.next();
		let label = self.parse_label();
		let header = if self.lexer.peek().inner == Token::OpenBrace {
			None
		} else {
			self.parse_loop_header()?
		};
		let block = self.parse_block()?;
		let span = TextSpan::new(
			loop_keyword.span.start,
			self.ast.blocks.spans[usize::from(block)].end,
		);
		Ok(self.ast.push_expr(
			Expression::Loop {
				label,
				header,
				block,
			},
			span,
		))
	}

	/// A loop's parameters, `(a: u32 = 0, b = n)`, each read as a
	/// function's is, with its type optional, and then its initial value.
	/// `()` is no parameters at all, as no list is.
	fn parse_loop_header(&mut self) -> Result<Option<LoopHeaderId>, ()> {
		let list =
			self.separated(Delimiters::PARENS, Parser::parse_loop_param_item)?;
		if list.items.is_empty() {
			return Ok(None);
		}
		let span = list.span;
		let params = self
			.ast
			.push_nodes(list.items.iter().map(|item| item.inner.param));
		let initials = self
			.ast
			.push_list(list.items.into_iter().map(|item| item.inner.initial));
		Ok(Some(self.ast.push_loop_header(LoopHeader {
			params,
			initials,
			span,
		})))
	}

	/// `a: u32 = 0`. An initial value not written is reported and kept as an
	/// error node spanning the gap where it belongs.
	fn parse_loop_param_item(
		parser: &mut Parser,
	) -> Result<Spanned<LoopParamItem>, ()> {
		let param = Parser::parse_function_param_item(parser)?;
		let mut end = param.span.end;
		let assigned = parser.lexer.next_if(Token::Eq);
		if let Some(eq) = assigned {
			end = eq.span.end;
		}
		let token = parser.lexer.peek();
		let initial = if assigned.is_some()
			&& Self::starts_expression(token.inner)
		{
			parser.parse_expression(BindingPower::Default)?
		} else {
			parser.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::MissingLocalInitializer.code())
					.with_message(
						"missing initial value of the loop's parameter",
					)
					.with_note("example syntax: loop (i: u32 = 0) { .. }")
					.with_label(Label::primary(parser.file_id, token.span)),
			);
			parser.ast.push_expr(
				Expression::Error,
				TextSpan::new(end, token.span.start),
			)
		};
		let end = parser.ast.exprs.spans[usize::from(initial)].end;
		Ok(Spanned {
			span: TextSpan::new(param.span.start, end),
			inner: LoopParamItem { param, initial },
		})
	}

	fn parse_if_else_expression(&mut self) -> Result<ExprId, ()> {
		let if_keyword = self.lexer.next();
		let label = self.parse_label();
		let condition = self.parse_tuple_expression()?;
		let then_block = self.parse_block()?;
		let else_block = match self.peek_keyword() {
			Some(Keyword::Else) => {
				let _ = self.lexer.next();
				// `else if` nests an `if` in the else position; `else { .. }`
				// is the `if`'s own block.
				if matches!(self.peek_keyword(), Some(Keyword::If)) {
					Some(Branch::Expression(self.parse_if_else_expression()?))
				} else {
					Some(Branch::Block(self.parse_block()?))
				}
			}
			_ => None,
		};
		let end = match else_block {
			Some(Branch::Block(block)) => {
				self.ast.blocks.spans[usize::from(block)].end
			}
			Some(Branch::Expression(expr)) => {
				self.ast.exprs.spans[usize::from(expr)].end
			}
			None => self.ast.blocks.spans[usize::from(then_block)].end,
		};
		let span = TextSpan::new(if_keyword.span.start, end);
		// An `if` is no jump target: a label on it is reported, and the `if`
		// read without it.
		if let Some(label) = label {
			self.diagnostics.push(
				Diagnostic::error()
					.with_code(DiagnosticCode::LabelOnIf.code())
					.with_message("an `if` cannot be labelled")
					.with_label(
						Label::primary(self.file_id, label.span).with_message(
							"a label names a `block` or a `loop`",
						),
					)
					.with_note(
						"write it on a block around the `if`: `block :label { if .. }`",
					),
			);
		}
		Ok(self.ast.push_expr(
			Expression::IfElse {
				condition,
				then_block,
				else_block,
			},
			span,
		))
	}

	fn parse_match_expression(&mut self) -> Result<ExprId, ()> {
		let match_keyword = self.lexer.next();
		let scrutinee = self.parse_tuple_expression()?;
		let open = self.next_expect(Token::OpenBrace)?.span;
		// A block body is self-delimiting, so its trailing comma stays
		// optional, exactly as a block-like statement's separator does. Any
		// other body needs a comma before the next arm.
		let arms = self.separated_after(
			Delimiters::BRACES,
			open,
			Parser::parse_match_arm,
		);
		let arms = self.push_delimited(arms);
		let span = TextSpan::new(match_keyword.span.start, arms.span.end);
		Ok(self.ast.push_expr(
			Expression::Match {
				scrutinee,
				arms: arms.inner,
				open_brace: open.start,
			},
			span,
		))
	}

	/// `pattern => { .. }` or `pattern => expr`.
	fn parse_match_arm(parser: &mut Parser) -> Result<Spanned<MatchArm>, ()> {
		let pattern = Parser::parse_pattern(parser)?;
		let pattern_span = parser.ast.patterns.spans[usize::from(pattern)];
		let arrow = parser.lexer.next_if(Token::FatArrow);
		let token = parser.lexer.peek();
		if arrow.is_none() {
			parser.diagnostics.push(report_unexpected_token(
				parser.file_id,
				token,
				Token::FatArrow,
			));
		}
		// A braced body is the arm's own block; a bare expression must be
		// separated by a comma like a statement.
		let (body, end) = if token.inner == Token::OpenBrace {
			let block = parser.parse_block()?;
			(
				Branch::Block(block),
				parser.ast.blocks.spans[usize::from(block)].end,
			)
		} else if arrow.is_some() && Self::starts_expression(token.inner) {
			let expr = parser.parse_expression(BindingPower::Default)?;
			(
				Branch::Expression(expr),
				parser.ast.exprs.spans[usize::from(expr)].end,
			)
		} else {
			// Keep the pattern when the arm is still being written. Do not
			// consume a comma, enclosing delimiter, or the next arm's pattern.
			// An error body spans the gap where a body belongs, as a local's
			// missing initializer does, preserving semantic checking and LSP
			// queries for the parts that are present.
			if arrow.is_some() {
				parser
					.diagnostics
					.push(report_expected_expression(parser.file_id, token));
			}
			let start = arrow.map_or(pattern_span.end, |arrow| arrow.span.end);
			let expr = parser.ast.push_expr(
				Expression::Error,
				TextSpan::new(start, token.span.start),
			);
			(Branch::Expression(expr), token.span.start)
		};
		Ok(Spanned {
			inner: MatchArm { pattern, body },
			span: TextSpan::new(pattern_span.start, end),
		})
	}

	/// Handles `expr::<T = u8>` when `expr` is not a path (paths take their
	/// type arguments in `parse_path_expression`). Only a member
	/// (`obj.method::<T>`) accepts them; they join its segment, and the
	/// access, still the operand being read, ends after them.
	fn parse_type_application_expression(
		&mut self,
		left: ExprId,
	) -> Result<ExprId, ()> {
		let colons = self.lexer.next(); // consume `::`

		if self.at_open_angle() {
			let args = self.parse_named_type_args()?;
			return match self.ast.exprs.kinds[usize::from(left)] {
				Expression::ObjectAccess { member, .. }
					if self.ast.segments[usize::from(member)]
						.type_args
						.is_none() =>
				{
					let end = args.span.end;
					let id = self.ast.push_type_args(args);
					self.ast.segments[usize::from(member)].type_args = Some(id);
					self.ast.exprs.spans[usize::from(left)].end = end;
					Ok(left)
				}
				_ => {
					self.diagnostics.push(report_type_args_not_allowed(
						self.file_id,
						TextSpan::new(colons.span.start, args.span.end),
					));
					Err(())
				}
			};
		}

		// Only type arguments follow `::` here. What parsed before it is
		// kept, so an unfinished `x.` before a path on the next line
		// (`x.` then `host::f()`) still reads `x`'s member.
		let bad = self.lexer.peek();
		self.diagnostics
			.push(report_invalid_namespace(self.file_id, bad.span));
		Ok(left)
	}

	/// `callee(a, b)` or `callee{ x: a, y }`. A callee that names a
	/// method on an object makes it a method call.
	fn parse_call_expression(&mut self, callee: ExprId) -> Result<ExprId, ()> {
		let start = self.ast.exprs.spans[usize::from(callee)].start;
		let arguments = match self.lexer.peek().inner {
			Token::OpenParen => self.parse_tuple_expression()?,
			Token::OpenBrace => self.parse_named_list_expression()?,
			_ => unreachable!("a call starts with `(` or `{{`"),
		};
		let end = self.ast.exprs.spans[usize::from(arguments)].end;
		Ok(self.ast.push_expr(
			Expression::Call { callee, arguments },
			TextSpan::new(start, end),
		))
	}

	fn parse_array_expression(&mut self) -> Result<ExprId, ()> {
		let open_span = self.next_expect(Token::OpenBracket)?.span;
		self.open_delimiters.open(Delimiter::Bracket);
		let result = self.parse_array_body(open_span);
		self.open_delimiters.close(Delimiter::Bracket);
		result
	}

	fn parse_array_body(&mut self, open_span: TextSpan) -> Result<ExprId, ()> {
		if let Some(close) = self.lexer.next_if(Token::CloseBracket) {
			let span = TextSpan::new(open_span.start, close.span.end);
			return Ok(self.ast.push_expr(
				Expression::ArrayList {
					elements: List::EMPTY,
				},
				span,
			));
		}

		let first = self.parse_expression(BindingPower::Default)?;

		if let Some(semicolon) = self.lexer.next_if(Token::SemiColon) {
			let count = self.parse_length(semicolon.span.end)?;
			let close_span = self.next_expect(Token::CloseBracket)?.span;
			let span = TextSpan::new(open_span.start, close_span.end);
			return Ok(self.ast.push_expr(
				Expression::ArrayRepeat {
					value: first,
					count,
				},
				span,
			));
		}

		let mut elements = vec![first];
		while self.lexer.next_if(Token::Comma).is_some()
			&& self.lexer.peek().inner != Token::CloseBracket
		{
			let token = self.lexer.peek();
			match self.parse_expression(BindingPower::Default) {
				Ok(element) => elements.push(element),
				Err(()) if self.lexer.peek().span.start == token.span.start => {
					break;
				}
				Err(()) => return Err(()),
			}
		}

		let close_span = match self.lexer.next_if(Token::CloseBracket) {
			Some(close) => close.span,
			None => {
				let next = self.lexer.peek();
				self.push_unclosed_delimiter(
					Delimiter::Bracket,
					open_span.start,
					next,
				);
				TextSpan::empty_at(next.span.start)
			}
		};
		let span = TextSpan::new(open_span.start, close_span.end);
		let elements = self.ast.push_list(elements);
		Ok(self.ast.push_expr(Expression::ArrayList { elements }, span))
	}

	fn parse_index_expression(&mut self, object: ExprId) -> Result<ExprId, ()> {
		_ = self.lexer.next(); // consume `[`
		self.open_delimiters.open(Delimiter::Bracket);
		let index = self.parse_expression(BindingPower::Default);
		self.open_delimiters.close(Delimiter::Bracket);
		let index = index?;
		let close_span = self.next_expect(Token::CloseBracket)?.span;
		let span = TextSpan::new(
			self.ast.exprs.spans[usize::from(object)].start,
			close_span.end,
		);
		Ok(self
			.ast
			.push_expr(Expression::Index { object, index }, span))
	}

	/// `..`, or one element in the list.
	fn parse_pattern_element(
		parser: &mut Parser,
	) -> Result<Spanned<PatternElement>, ()> {
		if let Some(dot_dot) = parser.lexer.next_if(Token::DotDot) {
			return Ok(Spanned {
				inner: PatternElement::Rest(dot_dot.span.start),
				span: dot_dot.span,
			});
		}
		let pattern = Parser::parse_pattern(parser)?;
		Ok(Spanned {
			inner: PatternElement::Pattern(pattern),
			span: parser.ast.patterns.spans[usize::from(pattern)],
		})
	}

	/// `..`, `name` or `name: pat`.
	fn parse_pattern_field_item(
		parser: &mut Parser,
	) -> Result<Spanned<PatternFieldItem>, ()> {
		if let Some(dot_dot) = parser.lexer.next_if(Token::DotDot) {
			return Ok(Spanned {
				inner: PatternFieldItem::Rest(dot_dot.span.start),
				span: dot_dot.span,
			});
		}
		let name = parser.expect_identifier()?;
		let pattern = if parser.lexer.next_if(Token::Colon).is_some() {
			Some(Parser::parse_pattern(parser)?)
		} else {
			None
		};
		let end = pattern.map_or(name.span.end, |pattern| {
			parser.ast.patterns.spans[usize::from(pattern)].end
		});
		Ok(Spanned {
			inner: PatternFieldItem::Field(PatternField { name, pattern }),
			span: TextSpan::new(name.span.start, end),
		})
	}

	/// `{ field, other: pat, .. }`, braces included, as written.
	fn parse_pattern_fields(
		parser: &mut Parser,
	) -> Result<Spanned<List<PatternFieldItem>>, ()> {
		let fields = parser
			.separated(Delimiters::BRACES, Parser::parse_pattern_field_item)?;
		Ok(parser.push_delimited(fields))
	}

	/// The elements of a positional list, `(pat, .., pat)`, with the `(`
	/// at `open_span` consumed.
	fn parse_pattern_elements(
		parser: &mut Parser,
		open_span: TextSpan,
	) -> Result<Spanned<List<PatternElement>>, ()> {
		let elements = parser.separated_after(
			Delimiters::PARENS,
			open_span,
			Parser::parse_pattern_element,
		);
		Ok(parser.push_delimited(elements))
	}

	/// `(pat, .., pat)`.
	fn parse_tuple_pattern(parser: &mut Parser) -> Result<PatId, ()> {
		let open_span = parser.next_expect(Token::OpenParen)?.span;
		let elements = Parser::parse_pattern_elements(parser, open_span)?;
		Ok(parser.ast.push_pattern(
			Pattern::Destructure(Destructure::Tuple {
				elements: elements.inner,
			}),
			elements.span,
		))
	}

	/// `Path(pat, ..)` or `Path{ field, .. }`, with `path` consumed.
	fn parse_struct_pattern(
		parser: &mut Parser,
		path: Box<[PathSegment]>,
	) -> Result<PatId, ()> {
		let path_start = path.first().unwrap().ident.span.start;
		if parser.lexer.peek().inner == Token::OpenBrace {
			let fields = Parser::parse_pattern_fields(parser)?;
			let path = parser.ast.push_list(path);
			return Ok(parser.ast.push_pattern(
				Pattern::Destructure(Destructure::NamedStruct {
					path,
					fields: fields.inner,
					open_brace: fields.span.start,
				}),
				TextSpan::new(path_start, fields.span.end),
			));
		}
		let open_span = parser.next_expect(Token::OpenParen)?.span;
		let elements = Parser::parse_pattern_elements(parser, open_span)?;
		let path = parser.ast.push_list(path);
		Ok(parser.ast.push_pattern(
			Pattern::Destructure(Destructure::Struct {
				path,
				elements: elements.inner,
			}),
			TextSpan::new(path_start, elements.span.end),
		))
	}

	/// A path: one or more segments, `A::B`. As in an expression, it may
	/// start at `Self`, `mod`, `package`, or `super`.
	fn parse_path(parser: &mut Parser) -> Result<Box<[PathSegment]>, ()> {
		let first = parser.expect_path_root()?;
		let mut segments = vec![PathSegment::new(first)];

		while parser.lexer.peek().inner == Token::ColonColon {
			let colons = parser.lexer.next(); // consume `::`
			let next = parser.lexer.peek();
			match next.inner {
				// `::<T = u8>`: the last segment's named type arguments
				Token::LeftArrow | Token::DoubleLeftArrow => {
					let type_args = parser.parse_named_type_args()?;
					let id = parser.ast.push_type_args(type_args);
					let last = segments.last_mut().unwrap();
					last.type_args = Some(id);
				}
				// `::ident` — another path segment
				token if Self::is_segment_identifier(token) => {
					segments.push(PathSegment::new(
						parser.parse_segment_identifier()?,
					));
				}
				// A missing segment: reported, and kept, as in an
				// expression's path.
				_ => {
					let bad = parser.lexer.peek();
					parser.diagnostics.push(report_invalid_namespace(
						parser.file_id,
						bad.span,
					));
					segments.push(PathSegment::missing(colons.span.end));
					break;
				}
			}
		}

		Ok(segments.into())
	}

	/// A term that starts with a path: a struct pattern (`Path(..)`), a
	/// qualified path (a constant), or a single-segment name (a binding).
	fn parse_path_pattern(parser: &mut Parser) -> Result<PatId, ()> {
		let segments = Parser::parse_path(parser)?;

		if matches!(
			parser.lexer.peek().inner,
			Token::OpenParen | Token::OpenBrace
		) {
			return Parser::parse_struct_pattern(parser, segments);
		}

		// A single segment with no type arguments is a name, and a name
		// binds; anything longer is a path, and a path is a constant.
		let span = AST::path_span(&segments);
		let kind = match &*segments {
			[segment] if segment.type_args.is_none() => Pattern::Binding {
				mutable: false,
				name: segment.ident,
			},
			_ => Pattern::Constant {
				path: parser.ast.push_list(segments),
			},
		};
		Ok(parser.ast.push_pattern(kind, span))
	}

	/// `const P`: a name marked `const` compares with the constant of that
	/// name instead of binding it. Only a path can be marked: a literal is
	/// a comparison already, and a destructure has no name to mark.
	fn parse_const_pattern(
		parser: &mut Parser,
		const_span: TextSpan,
	) -> Result<PatId, ()> {
		let path = Parser::parse_path(parser)?;
		// The marker is required for an unqualified name and optional for a
		// qualified path. Both denote the same constant pattern.
		let span = TextSpan::new(
			const_span.start,
			path.last().unwrap().ident.span.end,
		);
		let path = parser.ast.push_list(path);
		Ok(parser.ast.push_pattern(Pattern::Constant { path }, span))
	}

	/// A pattern, alternatives included: `|` joins them.
	fn parse_pattern(parser: &mut Parser) -> Result<PatId, ()> {
		let first = Parser::parse_primary(parser)?;
		if parser.lexer.peek().inner != Token::Vbar {
			return Ok(first);
		}
		let mut alternatives = vec![first];
		while parser.lexer.next_if(Token::Vbar).is_some() {
			alternatives.push(Parser::parse_primary(parser)?);
		}
		let span = TextSpan::new(
			parser.ast.patterns.spans[usize::from(first)].start,
			parser.ast.patterns.spans
				[usize::from(*alternatives.last().unwrap())]
			.end,
		);
		let alternatives = parser.ast.push_list(alternatives);
		Ok(parser.ast.push_pattern(Pattern::Or(alternatives), span))
	}

	/// One term of a pattern. What it is follows from its own shape: a
	/// literal compares with that value, a qualified path with that
	/// constant, and a name binds — unless `const` says it is a constant.
	fn parse_primary(parser: &mut Parser) -> Result<PatId, ()> {
		let token = parser.lexer.peek();
		match token.inner {
			Token::OpenParen => Parser::parse_tuple_pattern(parser),
			Token::Int
			| Token::Char
			| Token::Float
			| Token::String
			| Token::Minus => {
				let literal = parser.parse_literal()?;
				Ok(parser.ast.push_pattern(
					Pattern::Literal(literal.inner),
					literal.span,
				))
			}
			Token::Keyword(Keyword::Underscore) => {
				let span = parser.lexer.next().span;
				Ok(parser.ast.push_pattern(Pattern::Wildcard, span))
			}
			Token::Keyword(Keyword::Mut) => {
				let mut_span = parser.lexer.next().span;
				let name = parser.expect_identifier()?;
				Ok(parser.ast.push_pattern(
					Pattern::Binding {
						mutable: true,
						name,
					},
					TextSpan::new(mut_span.start, name.span.end),
				))
			}
			Token::Keyword(Keyword::Const) => {
				let const_span = parser.lexer.next().span;
				Parser::parse_const_pattern(parser, const_span)
			}
			Token::Keyword(Keyword::Local) => {
				let span = parser.lexer.next().span;
				parser
					.diagnostics
					.push(report_redundant_local(parser.file_id, span));
				Err(())
			}
			Token::Identifier | Token::Keyword(_) => {
				Parser::parse_path_pattern(parser)
			}
			_ => {
				let token = parser.lexer.next();
				parser.diagnostics.push(report_unexpected_token(
					parser.file_id,
					token,
					Token::Identifier,
				));
				Err(())
			}
		}
	}

	fn parse_local_definition_statement(
		parser: &mut Parser,
	) -> Result<Spanned<Statement>, ()> {
		let local_keyword = parser.lexer.next();

		let pattern = Parser::parse_pattern(parser)?;
		let mut end = parser.ast.patterns.spans[usize::from(pattern)].end;

		// A part not written yet (`local x: `, `local x: T`, `local x = `) is
		// reported and kept as an error node, as a parameter's missing type
		// is: the statement and what is written of it stay, and the token
		// that follows is left for whatever it closes or starts. The node
		// spans the gap where the part belongs, up to that token, so a
		// position there is in it (what completion reads).
		let ty = match parser.lexer.next_if(Token::Colon) {
			Some(colon) => {
				let ty = match parser.parse_type_expression() {
					Ok(ty) => ty,
					Err(()) => {
						let gap = TextSpan::new(
							colon.span.end,
							parser.lexer.peek().span.start,
						);
						parser.ast.push_type(TypeExpression::Error, gap)
					}
				};
				end = parser.ast.types.spans[usize::from(ty)].end;
				Some(ty)
			}
			None => None,
		};

		let assigned = parser.lexer.next_if(Token::Eq);
		if let Some(eq) = assigned {
			end = eq.span.end;
		}
		let token = parser.lexer.peek();
		let value =
			if assigned.is_some() && Self::starts_expression(token.inner) {
				parser.parse_expression(BindingPower::Default)?
			} else {
				parser.diagnostics.push(report_missing_local_initializer(
					parser.file_id,
					token.span,
				));
				parser.ast.push_expr(
					Expression::Error,
					TextSpan::new(end, token.span.start),
				)
			};

		let span = TextSpan::new(
			local_keyword.span.start,
			parser.ast.exprs.spans[usize::from(value)].end,
		);
		Ok(Spanned {
			inner: Statement::LocalDefinition { pattern, ty, value },
			span,
		})
	}

	fn parse_global_definition_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let global_keyword = parser.lexer.next();
		let mut_at = match parser.peek_keyword() {
			Some(Keyword::Mut) => Some(parser.lexer.next().span.start),
			_ => None,
		};

		let name = parser.expect_identifier()?;

		let ty = match parser.lexer.next_if(Token::Colon) {
			Some(_) => Some(parser.parse_type_expression()?),
			None => None,
		};

		// Left out, checking asks for it, as for any item's body.
		let value = if parser.lexer.next_if(Token::Eq).is_some() {
			Some(parser.parse_expression(BindingPower::Default)?)
		} else {
			None
		};

		let end = match (value, ty) {
			(Some(value), _) => parser.ast.exprs.spans[usize::from(value)].end,
			(None, Some(ty)) => parser.ast.types.spans[usize::from(ty)].end,
			(None, None) => name.span.end,
		};
		let span = TextSpan::new(global_keyword.span.start, end);
		Ok(Spanned {
			inner: Item::Global {
				mut_at,
				name,
				ty,
				value,
			}
			.into(),
			span,
		})
	}

	fn parse_const_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let const_span = parser.lexer.next().span;
		let Spanned {
			inner: name_symbol,
			span: name_span,
		} = parser.expect_identifier()?;

		// Either may be left out: a trait's constant leaves its value to the
		// impls, an impl's takes its type from the trait, and checking asks
		// for what nothing else gives.
		let ty = if parser.lexer.next_if(Token::Colon).is_some() {
			Some(parser.parse_type_expression()?)
		} else {
			None
		};
		let value = if parser.lexer.next_if(Token::Eq).is_some() {
			Some(parser.parse_expression(BindingPower::Default)?)
		} else {
			None
		};

		let end = match (value, ty) {
			(Some(value), _) => parser.ast.exprs.spans[usize::from(value)].end,
			(None, Some(ty)) => parser.ast.types.spans[usize::from(ty)].end,
			(None, None) => name_span.end,
		};
		let span = TextSpan::new(const_span.start, end);
		Ok(Spanned {
			inner: Item::Const {
				name: Spanned {
					inner: name_symbol,
					span: name_span,
				},
				ty,
				value,
			}
			.into(),
			span,
		})
	}

	fn parse_placeholder_expression(&mut self) -> Result<ExprId, ()> {
		let span = self.lexer.next().span;
		Ok(self.ast.push_expr(Expression::Placeholder, span))
	}

	fn parse_export_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let export_keyword = parser.lexer.next();

		if parser.lexer.peek().inner != Token::OpenBrace {
			let entry = Parser::parse_export_entry(parser)?;
			let span = TextSpan::new(export_keyword.span.start, entry.span.end);
			return Ok(Spanned {
				inner: Item::Export { entry: entry.inner }.into(),
				span,
			});
		}

		let entries =
			parser.separated(Delimiters::BRACES, Parser::parse_export_entry)?;
		let entries = parser.push_delimited(entries);

		let span = TextSpan::new(export_keyword.span.start, entries.span.end);

		Ok(Spanned {
			inner: Item::ExportBlock {
				export_at: export_keyword.span.start,
				entries: entries.inner,
			}
			.into(),
			span,
		})
	}

	fn parse_export_entry(
		parser: &mut Parser,
	) -> Result<Spanned<ExportEntry>, ()> {
		let name = parser.expect_identifier()?;

		let alias = if matches!(parser.peek_keyword(), Some(Keyword::As)) {
			parser.lexer.next();
			Some(parser.next_expect(Token::String)?.span)
		} else {
			None
		};

		let span = match alias {
			Some(alias) => TextSpan::new(name.span.start, alias.end),
			None => name.span,
		};

		Ok(Spanned {
			inner: ExportEntry { name, alias },
			span,
		})
	}

	fn parse_enum_item(parser: &mut Parser) -> Result<Spanned<ParsedItem>, ()> {
		let enum_span = parser.lexer.next().span;

		let Spanned {
			inner: name_symbol,
			span: name_span,
		} = parser.expect_identifier()?;

		// The repr is written as a struct's fields, `enum Ordering(pub i8)`.
		// What each part may be on an enum is the checker's to say.
		let repr = if parser.lexer.peek().inner == Token::OpenParen {
			let fields = parser
				.separated(Delimiters::PARENS, Parser::parse_struct_field)?;
			parser.push_delimited_nodes(fields).inner
		} else {
			List::EMPTY
		};

		// An enum is closed: its variants are all its values. A `..` once made
		// it open; it is reported and skipped, pointing at the form that
		// replaced it.
		let variants = parser.separated(
			Delimiters::BRACES,
			|parser: &mut Parser| -> Result<Spanned<EnumVariant>, ()> {
				if let Some(dots) = parser.lexer.next_if(Token::DotDot) {
					parser.diagnostics.push(
						Diagnostic::error()
							.with_code(DiagnosticCode::RestInEnumBody.code())
							.with_message("an enum body lists variants only")
							.with_label(
								Label::primary(parser.file_id, dots.span)
									.with_message(
										"an enum's variants are all its values",
									),
							)
							.with_note(
								"for named values of a wider type, write a struct \
								 holding it with constants in its impl: \
								 `struct Name(pub value: Type);` and \
								 `impl Name { pub const A: Self = Self(0); }`",
							),
					);
					return Err(());
				}
				let Spanned {
					inner: name_symbol,
					span: name_token_span,
				} = parser.expect_identifier()?;

				let (value, span) = if parser.lexer.next_if(Token::Eq).is_some()
				{
					let expr =
						parser.parse_expression(BindingPower::Default)?;
					let span = TextSpan::new(
						name_token_span.start,
						parser.ast.exprs.spans[usize::from(expr)].end,
					);
					(Some(expr), span)
				} else {
					(None, name_token_span)
				};

				Ok(Spanned {
					inner: EnumVariant {
						name: Spanned {
							inner: name_symbol,
							span: name_token_span,
						},
						value,
					},
					span,
				})
			},
		)?;
		let variants = parser.push_delimited_nodes(variants);

		let span = TextSpan::new(enum_span.start, variants.span.end);

		Ok(Spanned {
			inner: Item::Enum {
				repr,
				name: Spanned {
					inner: name_symbol,
					span: name_span,
				},
				variants: variants.inner,
			}
			.into(),
			span,
		})
	}

	/// `impl Target { ... }` or `impl Target: Trait { ... }`, the trait
	/// written as in a bound on `Target`. The block may be left out
	/// (`impl Errno: Eq;`), which means the same as an empty one; the item
	/// then ends at its header, and a `;` follows it.
	fn parse_impl_item(parser: &mut Parser) -> Result<Spanned<ParsedItem>, ()> {
		let impl_span = parser.lexer.next().span;

		let scope = parser.parse_optional_generics()?;

		let (target, target_end) = parser.parse_impl_header_path(
			scope
				.and_then(|scope| scope.params)
				.map_or(impl_span, |params| params.span)
				.end,
		)?;
		parser.reject_in_impl_header(&[Token::Keyword(Keyword::For)])?;
		let (trait_name, header_end) = match parser.lexer.next_if(Token::Colon)
		{
			Some(colon) => {
				let (trait_name, end) =
					parser.parse_impl_header_path(colon.span.end)?;
				parser.reject_in_impl_header(&[Token::Plus])?;
				(Some(trait_name), end)
			}
			None => (None, target_end),
		};
		let mut scope = scope;
		let header_end = parser
			.parse_optional_where(&mut scope)?
			.unwrap_or(header_end);

		let (open_brace, items, end) =
			if parser.lexer.peek().inner == Token::OpenBrace {
				let items = parser.parse_body()?;
				(Some(items.span.start), items.inner, items.span.end)
			} else {
				(None, List::EMPTY, header_end)
			};

		let span = TextSpan::new(impl_span.start, end);
		let item = match trait_name {
			Some(trait_name) => Item::TraitImpl {
				trait_name,
				target,
				open_brace,
				items,
			},
			None => Item::InherentImpl {
				target,
				open_brace,
				items,
			},
		};
		Ok(Spanned {
			inner: ParsedItem { item, scope },
			span,
		})
	}

	/// The target or the trait of an impl header, whose text starts at
	/// `after`. One not written yet (`impl Point: ` and then the block, its
	/// `;`, or the next item) is reported and kept as a missing name over the
	/// gap, which ends the header, so the impl is still read, and completed
	/// there.
	fn parse_impl_header_path(
		&mut self,
		after: TextOffset,
	) -> Result<(Path, TextOffset), ()> {
		// Another keyword is reported as reserved and read as a name, as in
		// any path, unless it starts the next item.
		let token = self.lexer.peek();
		if Self::starts_path(token.inner)
			|| matches!(token.inner, Token::Keyword(_))
				&& !self.starts_item(token)
		{
			return self.parse_type_path_ending();
		}
		self.diagnostics.push(report_unexpected_token(
			self.file_id,
			token,
			Token::Identifier,
		));
		let gap = TextSpan::new(after, token.span.start);
		Ok((
			self.push_path(smallvec![PathSegment::missing_in(gap)]),
			gap.end,
		))
	}

	/// Reports the next token if it is one of `rejected`, the tokens a bound
	/// takes there and an impl header does not ([`report_impl_header_token`]).
	fn reject_in_impl_header(&mut self, rejected: &[Token]) -> Result<(), ()> {
		if !rejected.contains(&self.lexer.peek().inner) {
			return Ok(());
		}
		let token = self.lexer.next();
		self.diagnostics
			.push(report_impl_header_token(self.file_id, token));
		Err(())
	}

	fn parse_trait_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let trait_span = parser.lexer.next().span;

		let name = parser.expect_identifier()?;

		let supertraits: Option<BoundId> =
			match parser.lexer.next_if(Token::Colon) {
				Some(colon) => {
					Some(parser.parse_bounds_expression(colon.span.end)?)
				}
				None => None,
			};
		let mut scope = None;
		parser.parse_optional_where(&mut scope)?;

		let items = parser.parse_body()?;

		let span = TextSpan::new(trait_span.start, items.span.end);
		Ok(Spanned {
			inner: ParsedItem {
				item: Item::Trait {
					name,
					supertraits,
					items: items.inner,
				},
				scope,
			},
			span,
		})
	}

	fn parse_typeset_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let typeset_span = parser.lexer.next().span; // consume `typeset`

		let name = parser.expect_identifier()?;

		// Optional bound clause: `typeset Name: A + B { .. }` — mirrors a
		// trait's supertrait list. The `::{ .. }` bindings a single bound
		// may carry are handled by `parse_bounds_expression`; the members
		// brace that follows is unambiguous because that never continues past
		// a `+`.
		let bounds: Option<BoundId> = match parser.lexer.next_if(Token::Colon) {
			Some(colon) => {
				Some(parser.parse_bounds_expression(colon.span.end)?)
			}
			None => None,
		};

		let members =
			parser.separated(Delimiters::BRACES, |parser: &mut Parser| {
				let path = parser.parse_type_path()?;
				let span = parser.ast.path_span(path);
				Ok(Spanned { inner: path, span })
			})?;
		let members = parser.push_delimited(members);

		let span = TextSpan::new(typeset_span.start, members.span.end);
		Ok(Spanned {
			inner: Item::TypeSet {
				name,
				bounds,
				members: members.inner,
			}
			.into(),
			span,
		})
	}

	fn parse_struct_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let struct_span = parser.lexer.next().span;

		let Spanned {
			inner: name_symbol,
			span: name_span,
		} = parser.expect_identifier()?;

		let scope = parser.parse_optional_generics()?;

		let name = Spanned {
			inner: name_symbol,
			span: name_span,
		};

		// Fields are written in parentheses. A braced list is the old record
		// form: reported, and read the same way so the rest still parses.
		let delimiters = if parser.lexer.peek().inner == Token::OpenBrace {
			let brace = parser.lexer.peek();
			parser.diagnostics.push(
				Diagnostic::error()
					.with_code(
						DiagnosticCode::StructFieldsNeedParentheses.code(),
					)
					.with_message("struct fields are written in parentheses")
					.with_label(
						Label::primary(parser.file_id, brace.span)
							.with_message("expected `(`"),
					)
					.with_note("write `struct Name(field: Type, ...);`"),
			);
			Delimiters::BRACES
		} else {
			Delimiters::PARENS
		};
		let fields =
			parser.separated(delimiters, Parser::parse_struct_field)?;
		let fields = parser.push_delimited_nodes(fields);
		let mut scope = scope;
		let end = parser
			.parse_optional_where(&mut scope)?
			.unwrap_or(fields.span.end);

		let span = TextSpan::new(struct_span.start, end);
		Ok(Spanned {
			inner: ParsedItem {
				item: Item::Struct {
					name,
					fields: fields.inner,
				},
				scope,
			},
			span,
		})
	}

	/// `[pub] name: Type`, the slot a parameter is (`parse_binding_and_type`).
	fn parse_struct_field(
		parser: &mut Parser,
	) -> Result<Spanned<StructField>, ()> {
		let start = parser.lexer.peek().span.start;
		let pub_at = matches!(parser.peek_keyword(), Some(Keyword::Pub))
			.then(|| parser.lexer.next().span.start);
		let (binding, ty, end) = Parser::parse_binding_and_type(parser)?;
		Ok(Spanned {
			span: TextSpan::new(start, end),
			inner: StructField {
				pub_at,
				binding,
				ty,
			},
		})
	}

	/// Parse `type Name = TypeExpr;` or `type Name<T> = TypeExpr;`.
	fn parse_type_alias_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let type_span = parser.lexer.next().span;

		let Spanned {
			inner: name_symbol,
			span: name_span,
		} = parser.expect_identifier()?;

		let scope = parser.parse_optional_generics()?;
		let bounds = parser.parse_optional_bounds()?;
		// Without a body it is a trait's associated type, left to its impls,
		// or a bodiless `#[intrinsic] type Name;`; checking reports any other.
		let body = if parser.lexer.next_if(Token::Eq).is_some() {
			Some(parser.parse_type_expression()?)
		} else {
			None
		};

		let end = match (body, bounds) {
			(Some(body), _) => parser.ast.types.spans[usize::from(body)].end,
			(None, Some(bounds)) => {
				parser.ast.bounds.spans[usize::from(bounds)].end
			}
			(None, None) => name_span.end,
		};
		let mut scope = scope;
		let end = parser.parse_optional_where(&mut scope)?.unwrap_or(end);
		let span = TextSpan::new(type_span.start, end);
		Ok(Spanned {
			inner: ParsedItem {
				item: Item::TypeAlias {
					name: Spanned {
						inner: name_symbol,
						span: name_span,
					},
					bounds,
					body,
				},
				scope,
			},
			span,
		})
	}

	fn parse_memory_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let memory_span = parser.lexer.next().span;

		let name = parser.expect_identifier()?;

		parser.next_expect(Token::Colon)?;
		let size = parser.parse_type_expression()?;

		let span = TextSpan::new(
			memory_span.start,
			parser.ast.types.spans[usize::from(size)].end,
		);
		Ok(Spanned {
			inner: Item::Memory { name, size }.into(),
			span,
		})
	}

	fn parse_global_import_declaration(
		&mut self,
	) -> Result<Spanned<ImportDeclaration>, ()> {
		let keyword_span = self.lexer.next().span;
		let mut_at = match self.peek_keyword() {
			Some(Keyword::Mut) => Some(self.lexer.next().span.start),
			_ => None,
		};

		let Spanned {
			inner: name_symbol,
			span: name_span,
		} = self.expect_identifier()?;
		let name = Spanned {
			inner: name_symbol,
			span: name_span,
		};

		let _ = self.next_expect(Token::Colon)?;
		let type_expr = self.parse_type_expression()?;
		let span = TextSpan::new(
			keyword_span.start,
			self.ast.types.spans[usize::from(type_expr)].end,
		);

		Ok(Spanned {
			inner: ImportDeclaration::Global {
				mut_at,
				name,
				ty: type_expr,
			},
			span,
		})
	}

	fn parse_memory_import_declaration(
		&mut self,
	) -> Result<Spanned<ImportDeclaration>, ()> {
		let keyword_span = self.lexer.next().span;
		let name = self.expect_identifier()?;
		let _ = self.next_expect(Token::Colon)?;
		let size = self.parse_type_expression()?;
		let span = TextSpan::new(
			keyword_span.start,
			self.ast.types.spans[usize::from(size)].end,
		);
		Ok(Spanned {
			inner: ImportDeclaration::Memory { name, size },
			span,
		})
	}

	fn parse_import_entry(
		parser: &mut Parser,
	) -> Result<Spanned<ImportEntry>, ()> {
		let pub_at = matches!(parser.peek_keyword(), Some(Keyword::Pub))
			.then(|| parser.lexer.next().span.start);
		let external_name = match parser.lexer.next_if(Token::String) {
			Some(string) => {
				parser.next_expect(Token::Colon)?;
				Some(string.span)
			}
			None => None,
		};
		let token = parser.lexer.peek();
		let keyword = parser.peek_keyword();
		// An entry with a field name starts at it.
		let entry_span = |span: TextSpan| match external_name {
			Some(name) => TextSpan::new(name.start, span.end),
			None => span,
		};
		match keyword {
			Some(Keyword::Use) => {
				// A `use` imports nothing from the host, so no field names it.
				if let Some(name) = external_name {
					parser.diagnostics.push(
						report_invalid_item(parser.file_id, name).with_message(
							"a `use` item has no host field name",
						),
					);
				}
				let use_span = parser.lexer.next().span;
				let start = pub_at.unwrap_or(use_span.start);
				let tree = Self::parse_use_root(parser, use_span)?;
				Ok(Spanned {
					span: TextSpan::new(start, tree.span.end),
					inner: ImportEntry::Use {
						pub_at,
						tree: parser.ast.push_node(tree.inner, tree.span),
					},
				})
			}
			Some(Keyword::Func) => {
				let (header, scope) = parser.parse_function_header()?;
				if let Some(params) = scope.and_then(|scope| scope.params) {
					parser.diagnostics.push(report_imported_generics(
						parser.file_id,
						params.span,
					));
				}
				Ok(Spanned {
					inner: ImportEntry::Declaration {
						pub_at,
						external_name,
						declaration: ImportDeclaration::Function {
							func_at: header.span.start,
							header: header.inner,
							scope: scope
								.map(|scope| parser.ast.push_scope(scope)),
						},
					},
					span: entry_span(header.span),
				})
			}
			Some(Keyword::Global) => parser
				.parse_global_import_declaration()
				.map(|decl| Spanned {
					inner: ImportEntry::Declaration {
						pub_at,
						external_name,
						declaration: decl.inner,
					},
					span: entry_span(decl.span),
				}),
			Some(Keyword::Memory) => parser
				.parse_memory_import_declaration()
				.map(|decl| Spanned {
					inner: ImportEntry::Declaration {
						pub_at,
						external_name,
						declaration: decl.inner,
					},
					span: entry_span(decl.span),
				}),
			_ => {
				parser
					.diagnostics
					.push(report_invalid_item(parser.file_id, token.span));
				Err(())
			}
		}
	}

	/// A braced body of items: a module's, an impl's or a trait's.
	fn parse_body(&mut self) -> Result<Spanned<List<Item>>, ()> {
		let Delimited { items, span, .. } =
			self.separated(Delimiters::BLOCK, Parser::parse_module_body_item)?;
		Ok(Spanned {
			inner: self.ast.push_items(items),
			span,
		})
	}

	fn parse_module_body_item(
		parser: &mut Parser,
	) -> Result<Spanned<ItemNode>, ()> {
		let attributes =
			Parser::parse_attributes(parser).unwrap_or(List::EMPTY);
		parser.parse_item(attributes)
	}

	fn parse_module_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let module_span = parser.lexer.next().span; // consume `mod`

		let Spanned {
			inner: name_symbol,
			span: name_span,
		} = parser.expect_identifier()?;

		if parser.lexer.peek().inner == Token::OpenBrace {
			let items = parser.parse_body()?;

			let span = TextSpan::new(module_span.start, items.span.end);
			Ok(Spanned {
				inner: Item::Module {
					name: Spanned {
						inner: name_symbol,
						span: name_span,
					},
					items: items.inner,
					braces: items.span,
				}
				.into(),
				span,
			})
		} else {
			Ok(Spanned {
				inner: Item::ModuleDeclaration {
					name: Spanned {
						inner: name_symbol,
						span: name_span,
					},
				}
				.into(),
				span: TextSpan::new(module_span.start, name_span.end),
			})
		}
	}

	fn parse_use_item(parser: &mut Parser) -> Result<Spanned<ParsedItem>, ()> {
		let use_span = parser.lexer.next().span; // consume `use`

		// The trailing `;` is deliberately left for the caller: top-level
		// items are separated by `SemiColon` at the group level (see
		// `parse_module_item`).
		let tree = Self::parse_use_root(parser, use_span)?;
		let span = TextSpan::new(use_span.start, tree.span.end);
		let tree = parser.ast.push_node(tree.inner, tree.span);
		Ok(Spanned {
			span,
			inner: Item::Use { tree }.into(),
		})
	}

	/// The tree after `use`. With no path (`use ;`), reported, and kept as
	/// a leaf named with the error symbol over the gap up to the next token,
	/// which is left alone. A keyword other than a path's own starts the
	/// next item, as after a `.`. A `*` or `{` is a path written wrong, not
	/// one not written yet, and is an error of its own.
	fn parse_use_root(
		parser: &mut Parser,
		use_span: TextSpan,
	) -> Result<Spanned<UseTree>, ()> {
		let token = parser.lexer.peek();
		if token.inner == Token::Keyword(Keyword::Package) {
			let package_span = parser.lexer.next().span;
			if parser.lexer.peek().inner == Token::OpenParen {
				return Self::parse_use_package(parser, package_span);
			}
			let segment = Spanned {
				inner: Keyword::Package.symbol(),
				span: package_span,
			};
			return Self::parse_use_tree_after(parser, segment);
		}
		if Self::starts_path(token.inner)
			|| matches!(token.inner, Token::Star | Token::OpenBrace)
		{
			return Self::parse_use_tree(parser);
		}
		parser
			.diagnostics
			.push(report_expected_use_path(parser.file_id, token));
		let missing = Spanned {
			inner: Keyword::Error.symbol(),
			span: TextSpan::new(use_span.end, token.span.start),
		};
		Ok(Spanned {
			inner: UseTree::Name {
				segment: missing,
				alias: None,
			},
			span: missing.span,
		})
	}

	/// `package("name")` or `package("name")::<M = heap>` at the root of a `use`
	/// tree, followed by `as alias`, `::path`, `::{ .. }`, or `::*`. The
	/// `package` keyword has already been consumed and `(` is next.
	fn parse_use_package(
		parser: &mut Parser,
		package_span: TextSpan,
	) -> Result<Spanned<UseTree>, ()> {
		_ = parser.lexer.next(); // consume "("
		let package = parser.next_expect(Token::String)?.span;
		let Ok(close_paren) = parser.next_expect(Token::CloseParen) else {
			let missing = Spanned {
				inner: Keyword::Error.symbol(),
				span: TextSpan::new(package.end, package.end),
			};
			return Ok(Spanned {
				inner: UseTree::Package {
					package,
					type_args: None,
					rest: UsePackageRest::Alias(missing),
				},
				span: TextSpan::new(package_span.start, package.end),
			});
		};
		let close_paren = close_paren.span;

		let mut type_args = None;
		let mut head_end = close_paren.end;
		let mut pending_colons = None;

		if parser.lexer.peek().inner == Token::ColonColon {
			let colons = parser.lexer.next();
			if parser.at_open_angle() {
				let args = parser.parse_named_type_args()?;
				head_end = args.span.end;
				type_args = Some(parser.ast.push_type_args(args));
			} else {
				pending_colons = Some(colons);
			}
		}

		let colons = pending_colons.or_else(|| {
			(parser.lexer.peek().inner == Token::ColonColon)
				.then(|| parser.lexer.next())
		});
		if let Some(colons) = colons {
			let token = parser.lexer.peek();
			let (rest, end) = match token.inner {
				Token::Star => {
					(UsePackageRest::Glob, parser.lexer.next().span.end)
				}
				Token::OpenBrace => {
					let branches = parser
						.separated(Delimiters::BRACES, Self::parse_use_tree)?;
					let branches = parser.push_delimited_nodes(branches);
					(
						UsePackageRest::Group {
							branches: branches.inner,
							braces: branches.span,
						},
						branches.span.end,
					)
				}
				token if Self::is_segment_identifier(token) => {
					let rest = Self::parse_use_tree(parser)?;
					let end = rest.span.end;
					let rest = parser.ast.push_node(rest.inner, rest.span);
					(UsePackageRest::Path(rest), end)
				}
				_ => {
					parser.diagnostics.push(report_expected_use_segment(
						parser.file_id,
						token,
					));
					let at = colons.span.end;
					let missing = Spanned {
						inner: Keyword::Error.symbol(),
						span: TextSpan::new(at, at),
					};
					let rest = parser.ast.push_node(
						UseTree::Name {
							segment: missing,
							alias: None,
						},
						missing.span,
					);
					(UsePackageRest::Path(rest), at)
				}
			};
			return Ok(Spanned {
				inner: UseTree::Package {
					package,
					type_args,
					rest,
				},
				span: TextSpan::new(package_span.start, end),
			});
		}

		let token = parser.lexer.peek();
		if token.inner == Token::Keyword(Keyword::As) {
			_ = parser.lexer.next(); // consume "as"
			let alias = parser.expect_identifier()?;
			return Ok(Spanned {
				inner: UseTree::Package {
					package,
					type_args,
					rest: UsePackageRest::Alias(alias),
				},
				span: TextSpan::new(package_span.start, alias.span.end),
			});
		}

		parser.diagnostics.push(
			Diagnostic::error()
				.with_code(DiagnosticCode::MissingPackageAlias.code())
				.with_message(
					"a package import requires an `as` alias or a `::` path",
				)
				.with_label(
					SourceSpan::new(parser.file_id, token.span)
						.primary_label()
						.with_message("expected `as <name>` or `::` here"),
				),
		);
		let missing = Spanned {
			inner: Keyword::Error.symbol(),
			span: TextSpan::new(head_end, head_end),
		};
		Ok(Spanned {
			inner: UseTree::Package {
				package,
				type_args,
				rest: UsePackageRest::Alias(missing),
			},
			span: TextSpan::new(package_span.start, head_end),
		})
	}

	/// A path segment's identifier ([`Self::is_segment_identifier`]). Any
	/// other keyword is reported as reserved and read as the identifier it
	/// spells.
	fn parse_segment_identifier(&mut self) -> Result<Spanned<SymbolU32>, ()> {
		match self.lexer.peek().inner {
			token @ Token::Keyword(keyword)
				if Self::is_segment_identifier(token) =>
			{
				Ok(Spanned {
					inner: keyword.symbol(),
					span: self.lexer.next().span,
				})
			}
			_ => self.expect_identifier(),
		}
	}

	/// One node of a `use` tree, recursing on `::` and `{ .. }`.
	///
	/// `a::b` is left-nested as `Path{a, Path{b, ..}}` rather than collected
	/// into a flat prefix + leaf, because a `Group` can appear at any depth
	/// (`a::{b::{c, d}, e}`) — there is no single prefix to collect.
	fn parse_use_tree(parser: &mut Parser) -> Result<Spanned<UseTree>, ()> {
		let segment = parser.expect_path_root()?;
		Self::parse_use_tree_after(parser, segment)
	}

	fn parse_use_tree_after(
		parser: &mut Parser,
		segment: Spanned<SymbolU32>,
	) -> Result<Spanned<UseTree>, ()> {
		let token = parser.lexer.peek();
		if token.inner == Token::ColonColon {
			let colons = parser.lexer.next();
			let token = parser.lexer.peek();
			match token.inner {
				Token::Star => {
					let span = TextSpan::new(
						segment.span.start,
						parser.lexer.next().span.end,
					);
					return Ok(Spanned {
						inner: UseTree::Glob { segment },
						span,
					});
				}
				Token::OpenBrace => {
					let branches = parser
						.separated(Delimiters::BRACES, Self::parse_use_tree)?;
					let branches = parser.push_delimited_nodes(branches);
					let span =
						TextSpan::new(segment.span.start, branches.span.end);
					return Ok(Spanned {
						inner: UseTree::Group {
							segment,
							branches: branches.inner,
							braces: branches.span,
						},
						span,
					});
				}
				token if Self::is_segment_identifier(token) => {
					let rest = Parser::parse_use_tree(parser)?;
					let span = TextSpan::new(segment.span.start, rest.span.end);
					let rest = parser.ast.push_node(rest.inner, rest.span);
					return Ok(Spanned {
						inner: UseTree::Path { segment, rest },
						span,
					});
				}
				// A missing name: reported, and kept as the error symbol, so
				// the prefix is still resolved. The token is left alone.
				_ => {
					parser.diagnostics.push(report_expected_use_segment(
						parser.file_id,
						token,
					));
					let at = colons.span.end;
					let missing = Spanned {
						inner: Keyword::Error.symbol(),
						span: TextSpan::new(at, at),
					};
					let rest = parser.ast.push_node(
						UseTree::Name {
							segment: missing,
							alias: None,
						},
						missing.span,
					);
					return Ok(Spanned {
						inner: UseTree::Path { segment, rest },
						span: TextSpan::new(segment.span.start, at),
					});
				}
			}
		}

		let alias = if token.inner == Token::Keyword(Keyword::As) {
			_ = parser.lexer.next(); // consume "as"
			Some(parser.expect_identifier()?)
		} else {
			None
		};
		let span = TextSpan::new(
			segment.span.start,
			match alias {
				Some(alias) => alias.span.end,
				None => segment.span.end,
			},
		);
		Ok(Spanned {
			inner: UseTree::Name { segment, alias },
			span,
		})
	}

	/// `package const` or `package type`.
	fn parse_crate_item(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let package_span = parser.lexer.next().span;
		let (item, scope, end) = match parser.peek_keyword() {
			Some(Keyword::Const) => {
				parser.lexer.next();
				let name = parser.expect_identifier()?;
				parser.next_expect(Token::Colon)?;
				let ty = parser.parse_type_expression()?;
				let (default, end) =
					if parser.lexer.next_if(Token::Eq).is_some() {
						let value = parser.parse_const_argument()?;
						let end =
							parser.ast.consts.spans[usize::from(value)].end;
						(Some(value), end)
					} else {
						(None, parser.ast.types.spans[usize::from(ty)].end)
					};
				(
					Item::PackageConst {
						package_at: package_span.start,
						name,
						ty,
						default,
					},
					None,
					end,
				)
			}
			Some(Keyword::Type) => {
				parser.lexer.next();
				let name = parser.expect_identifier()?;
				let name_span = name.span;
				let scope = parser.parse_optional_generics()?;
				let bounds = parser.parse_optional_bounds()?;
				let (default, end) =
					if parser.lexer.next_if(Token::Eq).is_some() {
						let body = parser.parse_type_expression()?;
						let end = parser.ast.types.spans[usize::from(body)].end;
						(Some(body), end)
					} else {
						let end = match bounds {
							Some(bounds) => {
								parser.ast.bounds.spans[usize::from(bounds)].end
							}
							None => name_span.end,
						};
						(None, end)
					};
				let mut scope = scope;
				let end =
					parser.parse_optional_where(&mut scope)?.unwrap_or(end);
				(
					Item::PackageType {
						package_at: package_span.start,
						name,
						bounds,
						default,
					},
					scope,
					end,
				)
			}
			_ => {
				let token = parser.lexer.peek();
				parser
					.diagnostics
					.push(report_invalid_item(parser.file_id, token.span));
				return Err(());
			}
		};
		Ok(Spanned {
			inner: ParsedItem { item, scope },
			span: TextSpan::new(package_span.start, end),
		})
	}

	fn parse_import_block(
		parser: &mut Parser,
	) -> Result<Spanned<ParsedItem>, ()> {
		let import_keyword = parser.lexer.next();
		let external_span = parser.next_expect(Token::String)?.span;
		let external_name = external_span;

		let token = parser.lexer.peek();
		let internal_name = match token.inner {
			Token::Keyword(Keyword::As) => {
				_ = parser.lexer.next(); // consume "as"
				parser.expect_identifier()?
			}
			_ => {
				parser.diagnostics.push(
					Diagnostic::error()
						.with_code(DiagnosticCode::MissingImportAlias.code())
						.with_message("import requires an `as` alias")
						.with_label(
							SourceSpan::new(parser.file_id, token.span)
								.primary_label()
								.with_message("expected `as <name>` here"),
						),
				);

				let recovery_point = token.span.start;
				Spanned {
					inner: Keyword::Error.symbol(),
					span: TextSpan::new(recovery_point, recovery_point),
				}
			}
		};

		let items =
			parser.separated(Delimiters::BLOCK, Parser::parse_import_entry)?;
		let items = parser.push_delimited_nodes(items);

		let span = TextSpan::new(import_keyword.span.start, items.span.end);

		Ok(Spanned {
			inner: Item::Import {
				external_name,
				internal_name,
				entries: items.inner,
				braces: items.span,
			}
			.into(),
			span,
		})
	}
}
