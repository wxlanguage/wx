//! What the parser reports, kept as the data each report needs. Building
//! the renderable [`Diagnostic`] is a separate step, done once a file id is
//! known.

use codespan_reporting::diagnostic::{Diagnostic, Label};

use super::lexer::Token;
use super::parser::{Delimiter, Separator};
use super::{Expression, Keyword, Spanned};
use crate::{
	diagnostics::{DiagnosticCode, TextOffset, TextSpan},
	vfs::FileId,
};

#[derive(Clone, Copy)]
pub enum SyntaxDiagnostic {
	UnexpectedToken {
		received: Spanned<Token>,
		expected: Token,
	},
	/// A `.` with no member after it.
	MissingMember {
		received: Spanned<Token>,
	},
	/// After a path's `::`, where another segment or a pointer/slice/array
	/// sigil starting a memory tag would have been accepted.
	ExpectedPathSegmentOrMemoryTag {
		received: Spanned<Token>,
	},
	/// A `use` followed by no path.
	ExpectedUsePath {
		received: Spanned<Token>,
	},
	/// A `use` path's `::` followed by none of a name, `*` or `{`.
	ExpectedUseSegment {
		received: Spanned<Token>,
	},
	/// A missing `,` is an error; a missing `;` only a warning, since the
	/// item after it starts unambiguously.
	MissingSeparator {
		span: TextSpan,
		separator: Separator,
	},
	UnexpectedCloser {
		closer: Spanned<Token>,
	},
	UnclosedDelimiter {
		delimiter: Delimiter,
		open: TextOffset,
		next: Spanned<Token>,
	},
	InvalidIntegerLiteral {
		span: TextSpan,
	},
	InvalidFloatLiteral {
		span: TextSpan,
	},
	IncompleteBinaryExpression {
		span: TextSpan,
	},
	IncompleteUnaryExpression {
		span: TextSpan,
	},
	/// A block-like expression met as an operand: `operator` is the token
	/// that would take it, or `None` when it is itself the operand an
	/// operator before it parsed.
	BlockLikeOperand {
		block: BlockLike,
		span: TextSpan,
		operator: Option<TextSpan>,
	},
	ChainedComparisons {
		first_operator: TextSpan,
		second_operator: TextSpan,
	},
	ChainedAssignments {
		first_operator: TextSpan,
		second_operator: TextSpan,
	},
	/// `local` in a pattern: a name binds by default, so the marker says
	/// nothing.
	RedundantLocal {
		span: TextSpan,
	},
	MissingBinding {
		span: TextSpan,
		found: BindingFound,
	},
	ReservedIdentifier {
		span: TextSpan,
	},
	SelfPathRoot {
		span: TextSpan,
	},
	InvalidNamespace {
		span: TextSpan,
	},
	/// A second list of type arguments on one segment (`Box<u8>::<T = u8>`).
	TypeArgsGivenTwice {
		span: TextSpan,
	},
	TypeArgsNotAllowed {
		span: TextSpan,
	},
	UnknownToken {
		span: TextSpan,
	},
	/// A token in an impl header that the bound syntax `Target: Trait`
	/// invites but an impl does not take: Rust's `impl Trait for Target`, or
	/// a second trait (`+`).
	ImplHeaderToken {
		token: Spanned<Token>,
	},
	InvalidItem {
		span: TextSpan,
	},
	/// A host field name on an imported `use`, which imports nothing from
	/// the host.
	HostFieldNameOnUse {
		span: TextSpan,
	},
	/// `<...>` on an imported item: the host provides one item per import,
	/// so there is nothing to instantiate.
	ImportedGenerics {
		params: TextSpan,
	},
	ExpectedExpression {
		token: Spanned<Token>,
	},
	MissingLocalInitializer {
		span: TextSpan,
	},
	MissingLoopParameterInitializer {
		span: TextSpan,
	},
	InvalidAttribute {
		span: TextSpan,
	},
	/// An `if` is no jump target.
	LabelOnIf {
		label: TextSpan,
	},
	/// A `..` in an enum body, which once made the enum open.
	RestInEnumBody {
		span: TextSpan,
	},
	/// A braced field list, the old record form.
	StructFieldsNeedParentheses {
		brace: TextSpan,
	},
	MissingPackageAlias {
		span: TextSpan,
	},
	MissingImportAlias {
		span: TextSpan,
	},
}

/// The kind of a block-like expression, named by its keyword.
#[derive(Clone, Copy)]
pub enum BlockLike {
	If,
	Match,
	Loop,
	Block,
}

impl BlockLike {
	pub(super) fn of(expression: Expression) -> Self {
		match expression {
			Expression::IfElse { .. } => BlockLike::If,
			Expression::Match { .. } => BlockLike::Match,
			Expression::Loop { .. } => BlockLike::Loop,
			_ => BlockLike::Block,
		}
	}

	fn keyword(self) -> &'static str {
		match self {
			BlockLike::If => "if",
			BlockLike::Match => "match",
			BlockLike::Loop => "loop",
			BlockLike::Block => "block",
		}
	}
}

/// What stood where a binding's name was expected.
#[derive(Clone, Copy)]
pub enum BindingFound {
	Token(Token),
	Type,
}

impl SyntaxDiagnostic {
	pub fn is_error(&self) -> bool {
		!matches!(
			self,
			Self::MissingSeparator {
				separator: Separator::Semicolon,
				..
			}
		)
	}

	/// `source` is the text of the file `file_id` names, the one parsed.
	pub fn diagnostic(
		self,
		file_id: FileId,
		source: &str,
	) -> Diagnostic<FileId> {
		match self {
			Self::UnexpectedToken { received, expected } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message(format!(
					"expected `{}`, found `{}`",
					expected, received.inner
				))
				.with_label(
					Label::primary(file_id, received.span)
						.with_message(format!("expected `{}`", expected)),
				),
			// A keyword is named by its text, since it is lexed as an
			// identifier: `x.` on a line of its own is followed by the next
			// statement's `local`.
			Self::MissingMember { received } => {
				let found = match received.inner {
					Token::Identifier => {
						received.span.extract_str(source).to_string()
					}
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
			Self::ExpectedPathSegmentOrMemoryTag { received } => {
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
			Self::ExpectedUsePath { received } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message(format!(
					"expected a path after `use`, found `{}`",
					received.inner
				))
				.with_label(
					Label::primary(file_id, received.span)
						.with_message("expected a name here"),
				),
			Self::ExpectedUseSegment { received } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message(format!(
					"expected a name, `*` or `{{` after `::`, found `{}`",
					received.inner
				))
				.with_label(
					Label::primary(file_id, received.span)
						.with_message("expected a name, `*` or `{` here"),
				),
			Self::MissingSeparator { span, separator } => {
				let diagnostic = match separator {
					Separator::Comma => Diagnostic::error()
						.with_code(DiagnosticCode::MissingComma.code()),
					Separator::Semicolon => Diagnostic::warning()
						.with_code(DiagnosticCode::MissingSemicolon.code()),
				};
				diagnostic
					.with_message(format!("missing `{}`", separator.token()))
					.with_label(Label::primary(file_id, span).with_message(
						format!("add `{}` here", separator.token()),
					))
			}
			Self::UnexpectedCloser { closer } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message(format!(
					"unexpected closing delimiter `{}`",
					closer.inner
				))
				.with_label(
					Label::primary(file_id, closer.span)
						.with_message("no matching opening delimiter"),
				),
			Self::UnclosedDelimiter {
				delimiter,
				open,
				next,
			} => {
				let open_span = TextSpan::new(open, open + 1);
				let diagnostic = Diagnostic::error()
					.with_code(DiagnosticCode::UnclosedDelimiter.code())
					.with_message(format!(
						"unclosed delimiter `{}`",
						delimiter.open()
					));
				if next.inner == Token::Eof {
					diagnostic.with_label(
						Label::primary(file_id, open_span).with_message(
							format!("expected matching `{}`", delimiter.close()),
						),
					)
				} else {
					diagnostic
						.with_label(
							Label::primary(file_id, open_span)
								.with_message("opened here"),
						)
						.with_label(
							Label::secondary(file_id, next.span).with_message(
								format!(
									"expected `{}` before `{}`",
									delimiter.close(),
									next.inner
								),
							),
						)
				}
			}
			Self::InvalidIntegerLiteral { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidNumericLiteral.code())
				.with_message("invalid integer literal")
				.with_label(Label::primary(file_id, span)),
			Self::InvalidFloatLiteral { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidNumericLiteral.code())
				.with_message("invalid float literal")
				.with_label(Label::primary(file_id, span)),
			Self::IncompleteBinaryExpression { span } => Diagnostic::error()
				.with_code(DiagnosticCode::IncompleteExpression.code())
				.with_message("incomplete binary expression")
				.with_label(Label::primary(file_id, span))
				.with_label(
					Label::secondary(file_id, span).with_message(
						"consider adding a right-hand side operand",
					),
				),
			Self::IncompleteUnaryExpression { span } => Diagnostic::error()
				.with_code(DiagnosticCode::IncompleteExpression.code())
				.with_message("incomplete unary expression")
				.with_label(Label::primary(file_id, span))
				.with_label(
					Label::secondary(file_id, span)
						.with_message("consider adding an operand"),
				),
			Self::BlockLikeOperand {
				block,
				span,
				operator,
			} => {
				let keyword = block.keyword();
				let diagnostic = Diagnostic::error()
					.with_code(DiagnosticCode::BlockLikeOperand.code())
					.with_message(format!("`{keyword}` cannot be an operand"));
				let diagnostic = match operator {
					Some(operator) => diagnostic
						.with_label(
							Label::primary(file_id, operator).with_message(
								format!(
									"this operator would take the `{keyword}`"
								),
							),
						)
						.with_label(
							Label::secondary(file_id, span).with_message(
								format!("the `{keyword}` ends here"),
							),
						),
					None => diagnostic.with_label(
						Label::primary(file_id, span).with_message(format!(
							"this `{keyword}` is an operand"
						)),
					),
				};
				diagnostic.with_note(format!(
					"a block-like expression ends at its closing `}}`; wrap it in parentheses: `({keyword} ..)`"
				))
			}
			Self::ChainedComparisons {
				first_operator,
				second_operator,
			} => Diagnostic::error()
				.with_code(DiagnosticCode::ChainedComparison.code())
				.with_message("comparison operators cannot be chained")
				.with_label(Label::primary(file_id, first_operator))
				.with_label(Label::primary(file_id, second_operator))
				.with_note("consider using logical operator like `&&` or `||` to split the comparisons or use parentheses to group them"),
			Self::ChainedAssignments {
				first_operator,
				second_operator,
			} => Diagnostic::error()
				.with_code(DiagnosticCode::ChainedAssignment.code())
				.with_message("assignments cannot be chained")
				.with_label(Label::primary(file_id, first_operator))
				.with_label(Label::primary(file_id, second_operator))
				.with_note(
					"an assignment's value is `()`; write each assignment as its own statement",
				),
			Self::RedundantLocal { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidBindingPattern.code())
				.with_message("`local` is not needed in a pattern")
				.with_label(Label::primary(file_id, span))
				.with_note("a name binds by default"),
			Self::MissingBinding { span, found } => {
				let message = match found {
					BindingFound::Token(token) => {
						format!("expected a name, found `{token}`")
					}
					BindingFound::Type => {
						"expected a name before this type".to_string()
					}
				};
				Diagnostic::error()
					.with_code(DiagnosticCode::UnexpectedToken.code())
					.with_message(message)
					.with_label(Label::primary(file_id, span).with_message(
						"a parameter, a field or a loop state needs a name",
					))
					.with_note("write `name: Type`")
			}
			Self::ReservedIdentifier { span } => Diagnostic::error()
				.with_code(DiagnosticCode::ReservedIdentifier.code())
				.with_message("cannot use keyword as identifier")
				.with_label(Label::primary(file_id, span)),
			Self::SelfPathRoot { span } => Diagnostic::error()
				.with_code(DiagnosticCode::ReservedIdentifier.code())
				.with_message("`self` cannot be used as a path root")
				.with_label(
					Label::primary(file_id, span)
						.with_message("`self` only names a method's receiver"),
				)
				.with_note("use `mod` to refer to the current module"),
			Self::InvalidNamespace { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidNamespace.code())
				.with_message("invalid namespace")
				.with_label(
					Label::primary(file_id, span)
						.with_message("namespace must be a valid identifier"),
				),
			Self::TypeArgsGivenTwice { span } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message("type arguments are already written on this name")
				.with_label(
					Label::primary(file_id, span)
						.with_message("a name takes one list of type arguments"),
				),
			Self::TypeArgsNotAllowed { span } => Diagnostic::error()
				.with_code(DiagnosticCode::TypeArgumentsNotAllowed.code())
				.with_message("type arguments are not allowed here")
				.with_label(Label::primary(file_id, span).with_message(
					"only a path or a method name takes type arguments",
				)),
			Self::UnknownToken { span } => Diagnostic::error()
				.with_code(DiagnosticCode::UnknownToken.code())
				.with_message("unknown token")
				.with_label(
					Label::primary(file_id, span)
						.with_message("not valid in wx source"),
				),
			Self::ImplHeaderToken { token } => {
				let (message, note) = match token.inner {
					Token::Keyword(Keyword::For) => (
						"an impl names its type first",
						"write `impl Target: Trait`",
					),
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
			Self::InvalidItem { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidItem.code())
				.with_message("invalid item")
				.with_label(Label::primary(file_id, span)),
			Self::HostFieldNameOnUse { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidItem.code())
				.with_message("a `use` item has no host field name")
				.with_label(Label::primary(file_id, span)),
			Self::ImportedGenerics { params } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message("imported items cannot be generic")
				.with_label(Label::primary(file_id, params)),
			Self::ExpectedExpression { token } => Diagnostic::error()
				.with_code(DiagnosticCode::UnexpectedToken.code())
				.with_message(format!(
					"expected an expression, found `{}`",
					token.inner
				))
				.with_label(
					Label::primary(file_id, token.span)
						.with_message("expected an expression"),
				),
			Self::MissingLocalInitializer { span } => Diagnostic::error()
				.with_code(DiagnosticCode::MissingLocalInitializer.code())
				.with_message("missing initial value for local variable")
				.with_note("example syntax: local x: i32 = 0")
				.with_label(Label::primary(file_id, span)),
			Self::MissingLoopParameterInitializer { span } => {
				Diagnostic::error()
					.with_code(DiagnosticCode::MissingLocalInitializer.code())
					.with_message("missing initial value of the loop's parameter")
					.with_note("example syntax: loop (i: u32 = 0) { .. }")
					.with_label(Label::primary(file_id, span))
			}
			Self::InvalidAttribute { span } => Diagnostic::error()
				.with_code(DiagnosticCode::InvalidAttribute.code())
				.with_message("invalid attribute")
				.with_label(
					Label::primary(file_id, span)
						.with_message("expected attribute name here"),
				),
			Self::LabelOnIf { label } => Diagnostic::error()
				.with_code(DiagnosticCode::LabelOnIf.code())
				.with_message("an `if` cannot be labelled")
				.with_label(
					Label::primary(file_id, label)
						.with_message("a label names a `block` or a `loop`"),
				)
				.with_note(
					"write it on a block around the `if`: `block :label { if .. }`",
				),
			Self::RestInEnumBody { span } => Diagnostic::error()
				.with_code(DiagnosticCode::RestInEnumBody.code())
				.with_message("an enum body lists variants only")
				.with_label(
					Label::primary(file_id, span)
						.with_message("an enum's variants are all its values"),
				)
				.with_note(
					"for named values of a wider type, write a struct \
					 holding it with constants in its impl: \
					 `struct Name(pub value: Type);` and \
					 `impl Name { pub const A: Self = Self(0); }`",
				),
			Self::StructFieldsNeedParentheses { brace } => Diagnostic::error()
				.with_code(DiagnosticCode::StructFieldsNeedParentheses.code())
				.with_message("struct fields are written in parentheses")
				.with_label(
					Label::primary(file_id, brace).with_message("expected `(`"),
				)
				.with_note("write `struct Name(field: Type, ...);`"),
			Self::MissingPackageAlias { span } => Diagnostic::error()
				.with_code(DiagnosticCode::MissingPackageAlias.code())
				.with_message(
					"a package import requires an `as` alias or a `::` path",
				)
				.with_label(
					Label::primary(file_id, span)
						.with_message("expected `as <name>` or `::` here"),
				),
			Self::MissingImportAlias { span } => Diagnostic::error()
				.with_code(DiagnosticCode::MissingImportAlias.code())
				.with_message("import requires an `as` alias")
				.with_label(
					Label::primary(file_id, span)
						.with_message("expected `as <name>` here"),
				),
		}
	}
}
