//! The syntax tree, as written: what the parser produces and what the
//! checker and the formatter read. The lexer and the parser are its two
//! submodules.

use string_interner::symbol::SymbolU32;

// Compatibility exports for existing compiler consumers.
pub use crate::symbols::{Keyword, StringInterner};

use std::marker::PhantomData;

use crate::{
	diagnostics::{TextOffset, TextSpan},
	index::index_newtype,
};

mod lexer;
mod parser;
#[cfg(test)]
mod printer;
mod syntax_diagnostic;
#[cfg(test)]
mod tests;

#[cfg(feature = "bench")]
#[doc(hidden)]
pub use lexer::bench_lex_to_eof;
pub use parser::Parser;
pub use syntax_diagnostic::SyntaxDiagnostic;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CommentKind {
	Line,
	Doc,
}

#[derive(Clone, Copy)]
pub struct Comment {
	pub span: TextSpan,
	pub kind: CommentKind,
}

pub struct CommentMap(pub Box<[Comment]>);

/// What parsing a file gives, kept apart by who reads it: the tree, which
/// the checker reads; the comments, which only the formatter and the editor
/// do; and what the parser reported.
pub struct Parsed {
	pub ast: AST,
	pub comments: CommentMap,
	pub diagnostics: Vec<SyntaxDiagnostic>,
}

impl CommentMap {
	/// Returns all comments whose spans fall entirely within `[start, end)`.
	pub fn between(&self, start: TextOffset, end: TextOffset) -> &[Comment] {
		let lo = self.0.partition_point(|c| c.span.end <= start);
		let hi = self.0.partition_point(|c| c.span.start < end);
		&self.0[lo..hi]
	}

	/// The doc comment of the declaration whose name is written at `name`:
	/// the `///` lines directly above the line holding it, attribute lines
	/// between them skipped, each without its `///` and one space after it.
	/// `source` is the text this map was lexed from.
	pub fn documentation(
		&self,
		source: &str,
		name: TextOffset,
	) -> Option<String> {
		let mut lines = Vec::new();
		let mut line_start =
			source[..usize::from(name)].rfind('\n').map_or(0, |i| i + 1);
		while line_start > 0 {
			let previous =
				source[..line_start - 1].rfind('\n').map_or(0, |i| i + 1);
			let line = &source[previous..line_start - 1];
			let indent = line.len() - line.trim_start().len();
			let first = TextOffset::from((previous + indent) as u32);
			match self.starting_at(first) {
				Some(comment) if comment.kind == CommentKind::Doc => {
					let text = &source[usize::from(comment.span.start) + 3
						..usize::from(comment.span.end)];
					let text = text.trim_end();
					lines.push(text.strip_prefix(' ').unwrap_or(text));
				}
				_ if line.trim_start().starts_with("#[") => {}
				_ => break,
			}
			line_start = previous;
		}
		if lines.is_empty() {
			return None;
		}
		lines.reverse();
		Some(lines.join("\n"))
	}

	/// The comment that starts at exactly `offset`.
	fn starting_at(&self, offset: TextOffset) -> Option<&Comment> {
		let index = self.0.partition_point(|c| c.span.start < offset);
		self.0.get(index).filter(|c| c.span.start == offset)
	}
}

#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum BinaryOp {
	// Arithmetic
	Add,
	Sub,
	Mul,
	Div,
	Rem,
	// Comparison
	Eq,
	NotEq,
	Less,
	LessEq,
	Greater,
	GreaterEq,
	// Logical
	And,
	Or,
	// Assignment
	Assign,
	AddAssign,
	SubAssign,
	MulAssign,
	DivAssign,
	RemAssign,
	BitAndAssign,
	BitOrAssign,
	BitXorAssign,
	LeftShiftAssign,
	RightShiftAssign,
	// Bitwise
	BitAnd,
	BitOr,
	BitXor,
	LeftShift,
	RightShift,
}

impl BinaryOp {
	pub const fn as_str(&self) -> &'static str {
		match self {
			BinaryOp::Add => "+",
			BinaryOp::Sub => "-",
			BinaryOp::Mul => "*",
			BinaryOp::Div => "/",
			BinaryOp::Rem => "%",
			BinaryOp::Eq => "==",
			BinaryOp::NotEq => "!=",
			BinaryOp::Less => "<",
			BinaryOp::LessEq => "<=",
			BinaryOp::Greater => ">",
			BinaryOp::GreaterEq => ">=",
			BinaryOp::And => "&&",
			BinaryOp::Or => "||",
			BinaryOp::Assign => "=",
			BinaryOp::AddAssign => "+=",
			BinaryOp::SubAssign => "-=",
			BinaryOp::MulAssign => "*=",
			BinaryOp::DivAssign => "/=",
			BinaryOp::RemAssign => "%=",
			BinaryOp::BitAndAssign => "&=",
			BinaryOp::BitOrAssign => "|=",
			BinaryOp::BitXorAssign => "^=",
			BinaryOp::LeftShiftAssign => "<<=",
			BinaryOp::RightShiftAssign => ">>=",
			BinaryOp::BitAnd => "&",
			BinaryOp::BitOr => "|",
			BinaryOp::BitXor => "^",
			BinaryOp::LeftShift => "<<",
			BinaryOp::RightShift => ">>",
		}
	}
}

impl std::fmt::Display for BinaryOp {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		write!(f, "{}", self.as_str())
	}
}

#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum UnaryOp {
	InvertSign,
	Not,
	BitNot,
}

impl UnaryOp {
	pub fn as_str(&self) -> &'static str {
		match self {
			UnaryOp::InvertSign => "-",
			UnaryOp::Not => "!",
			UnaryOp::BitNot => "^",
		}
	}
}

impl std::fmt::Display for UnaryOp {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		write!(f, "{}", self.as_str())
	}
}

#[derive(Clone)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Spanned<T> {
	pub inner: T,
	pub span: TextSpan,
}

impl<T: Copy> Copy for Spanned<T> {}

/// How a borrow accesses its operand: `&` (shared) or `&mut` (exclusive).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum BorrowMode {
	Shared,
	Exclusive,
}

/// An expression, in its file's [`AST`]: children by id, lists by
/// [`List`], its span in the column beside it.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Expression {
	Error,
	/// `1`. Always the raw, non-negative magnitude as written — `-1` is a
	/// separate `Unary { InvertSign, .. }` node wrapping this, never folded
	/// in here. Stored as `u64` (not `i64`) so the full range a literal can
	/// validly denote — up to `u64::MAX` directly, or up to `i64::MIN`'s
	/// magnitude when negated — is representable before a concrete target
	/// type decides the final signed/unsigned interpretation.
	Int {
		value: u64,
	},
	/// `1.0` / `3.4e2`. Carries no payload — the text is recovered from the
	/// span and parsed against the *resolved target type* in TIR
	/// (`coerce_float`), because the correct rounding (f32 vs f64)
	/// isn't known until then. Same span-only treatment as `Char` / `String`.
	Float,
	/// `-{expr}`; the operator is where the expression starts
	/// ([`AST::operator_span`]).
	Unary {
		operator: UnaryOp,
		operand: ExprId,
	},
	/// `{expr} + {expr}`; the operator is written at `operator_start`
	/// ([`AST::operator_span`]).
	Binary {
		operator: BinaryOp,
		operator_start: TextOffset,
		left: ExprId,
		right: ExprId,
	},
	/// `{expr}(a, b)` or `{expr}{ x: a, y }`: a call, or the
	/// construction of a struct. `arguments` is its argument list
	/// ([`AST::argument_list`]). A callee that is an
	/// [`Expression::ObjectAccess`] makes it a method call (`x.m::<T>(a)`);
	/// a parenthesized one, `(x.f)(a)`, is a call of the field's value.
	Call {
		callee: ExprId,
		arguments: ExprId,
	},
	/// `{ x: a, y }`: a list by name, the named form of a
	/// [`Expression::Tuple`]. Its names mean something only as a call's
	/// arguments or a `continue`'s direct operand, where a declaration gives
	/// them; TIR reports one anywhere else. Its span includes its braces.
	NamedList {
		arguments: NamedList,
	},
	/// `{expr}.{member}`, or `{expr}.{member}::<...>`: the type arguments
	/// are only meaningful when it is called, which makes it a method
	/// call; the checker rejects them on a field.
	ObjectAccess {
		object: ExprId,
		member: SegmentId,
	},
	/// `{expr}.*`
	Deref {
		pointer: ExprId,
	},
	/// `{expr}.&` or `{expr}.&mut` — borrows the address of a memory place.
	AddressOf {
		value: ExprId,
		mode: BorrowMode,
	},
	/// `&{expr}` or `&mut {expr}` — borrows a place as a value view.
	Borrow {
		mode: BorrowMode,
		operand: ExprId,
	},
	/// `return {expr}`
	Return {
		value: Option<ExprId>,
	},
	/// `block :label { ... }`: a block written with its keyword, which an
	/// unlabelled `break` leaves. Its span starts at the keyword. The braces a
	/// construct owns (an `else` branch's, a match arm's) are a
	/// `Branch::Block`, not this.
	Block {
		label: Option<Spanned<SymbolU32>>,
		block: BlockId,
	},
	/// `break (:{label})? {expr}?`
	Break {
		label: Option<Spanned<SymbolU32>>,
		value: Option<ExprId>,
	},
	/// `if ({expr}) { ... } else ...`; the condition is a written
	/// [`Expression::Tuple`]. An `else` is a block
	/// (`Branch::Block`) or another `if` (`Branch::Expression`).
	IfElse {
		condition: ExprId,
		then_block: BlockId,
		else_block: Option<Branch>,
	},
	/// `match ({expr}) { {pattern} => { ... }, ... }`; the scrutinee is a
	/// written [`Expression::Tuple`].
	Match {
		scrutinee: ExprId,
		arms: List<MatchArm>,
		/// Start of the arm list, including when no arm is written yet.
		open_brace: TextOffset,
	},
	/// `continue (:{label})? {expr}?`: a branch to the loop it restarts.
	/// The operand is its next state, or a [`Expression::NamedList`] giving
	/// that state by parameter name. Without one its state is `()`.
	Continue {
		label: Option<Spanned<SymbolU32>>,
		value: Option<ExprId>,
	},
	/// `loop :label { ... }`, or `loop :label (p: T = e) { ... }` with
	/// parameters ([`LoopHeader`]).
	Loop {
		label: Option<Spanned<SymbolU32>>,
		header: Option<LoopHeaderId>,
		block: BlockId,
	},
	/// `_` — discard in value position (e.g. `_ = expr;`)
	Placeholder,
	/// Raw quoted string text is recovered from the expression span.
	String,
	/// 'a' — raw source text (including quotes) is recovered from span
	Char,
	/// A single bare identifier with no `::` or type arguments: `x`, `foo`,
	/// `self`. Its span is the expression's own span, avoiding a `PathSegment`
	/// allocation for the common case.
	Ident(SymbolU32),
	/// A `::` separated or parameterized path: `module::Point`,
	/// `Point::<T = i32>`.
	Path(List<PathSegment>),
	/// `<Type as Trait>::item` — a qualified path pinning down exactly
	/// which trait's item is meant. Composes with the usual postfix grammar
	/// (`Call`, `ObjectAccess`, `Index`) like any other primary expression,
	/// e.g. `<Type as Trait>::method(x)`.
	QualifiedPath {
		root: QualifiedRootId,
		segments: List<PathSegment>,
	},
	/// `<Type>::item` — a bare bracketed type used as a path root, with no
	/// trait qualification. Distinct from `QualifiedPath`: this doesn't
	/// disambiguate anything (it resolves exactly like the unbracketed
	/// `Type::item` would), it's purely for self-types that can't be
	/// written as a plain path segment (e.g. `<[T]>::method()`).
	Grouped {
		inner: TypeId,
		segments: List<PathSegment>,
	},
	/// `(a, b, c)`, `(a)`, `(a,)` or `()`: any parenthesized list, as
	/// written, a call's positional arguments included. One element is that
	/// element, which TIR unwraps.
	Tuple {
		elements: List<ExprId>,
	},
	/// `value: Type`, an element of a parenthesized list (`(5: i32)`,
	/// `f(x: u8, y)`) checked against the type it is written with. It
	/// converts nothing.
	Ascription {
		value: ExprId,
		ty: TypeId,
	},
	/// `[a, b, c]`
	ArrayList {
		elements: List<ExprId>,
	},
	/// `[value; count]`; the count is a length, a literal or a constant.
	ArrayRepeat {
		value: ExprId,
		count: ConstId,
	},
	/// `expr[index]`
	Index {
		object: ExprId,
		index: ExprId,
	},
	/// `static::<M> value`: places a compile-time value in static storage of
	/// container `M`.
	Static {
		container: TypeId,
		value: ExprId,
	},
}

const _: () = assert!(size_of::<Expression>() <= 24);

/// A call's arguments, by position or by name.
#[derive(Clone, Copy)]
pub enum ArgumentList<'a> {
	Positional(&'a [ExprId]),
	Named(NamedList),
}

/// A list of named values, `{ x: a, y }`: `labels[i]` names `values[i]`.
/// A shorthand `y` stores the identifier expression `y` over the label's span
/// ([`AST::is_shorthand`]).
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct NamedList {
	pub labels: List<Spanned<SymbolU32>>,
	pub values: List<ExprId>,
}

impl NamedList {
	pub fn len(self) -> usize {
		self.values.len()
	}

	pub fn is_empty(self) -> bool {
		self.values.is_empty()
	}
}

/// A loop's parameters, `(a: u32 = 0, b = n)` between its label and its
/// body: the loop body's parameter list, each written as a function's
/// parameter is with its type optional, and the value it starts with,
/// `initials[i]` for `params[i]` (`notes/loop-bindings.md`). The parser
/// writes both lists, as long as each other.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct LoopHeader {
	pub params: List<FunctionParam>,
	pub initials: List<ExprId>,
	/// The parentheses, `(` through `)`.
	pub span: TextSpan,
}

/// One arm of a `match` expression: `{pattern} => { ... }` or
/// `{pattern} => expr`. The pattern
/// says what each of its terms is on its own: a name binds, a literal
/// compares with that value, a qualified path with that constant.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct MatchArm {
	pub pattern: PatId,
	pub body: Branch,
}

/// What an `else` or a match arm runs: the construct's own braces, or an
/// expression (an arm's `=> x`, an `else if`). The braces are not a
/// `block { .. }`: no `break` leaves them.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Branch {
	Block(BlockId),
	Expression(ExprId),
}

/// A block's statements, as written between its braces: each statement in
/// order, and the expression written last without a `;`, which is the
/// block's value.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Block {
	pub statements: List<StmtId>,
	/// The last expression, written without `;`: the block's value.
	pub tail: Option<ExprId>,
}

/// One segment of a `::` path, with the type arguments written on it:
/// `Point`, `Point<i32>` or `Point::<T = i32>`.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct PathSegment {
	pub ident: Spanned<SymbolU32>,
	/// `None` when the segment writes no list; read with
	/// [`AST::segment_type_args`].
	pub type_args: Option<TypeArgsId>,
}

const _: () = assert!(size_of::<PathSegment>() <= 16);

/// The type argument list a path segment writes, in one of two forms that
/// never mix: by position, `Box<u32>`, or by the parameter's name,
/// `Box::<T = u32>`, which may leave a parameter out in an expression, to
/// be inferred. Either way the arguments are `values`, in written order;
/// named ones also have `labels`, one per value at the same index, in the
/// label list any named list writes its names to.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct TypeArgs {
	pub values: List<GenericArgument>,
	/// The parameter each value is for; `None` when written by position.
	pub labels: Option<List<Spanned<SymbolU32>>>,
	/// From the `<` to the `>`, or to where a list left unclosed stops.
	pub span: TextSpan,
}

impl PathSegment {
	/// A segment with no type argument list.
	pub fn new(ident: Spanned<SymbolU32>) -> Self {
		Self {
			ident,
			type_args: None,
		}
	}

	/// The name a member access or a path is missing (`x.` or `a::`, with no
	/// name after it): the error symbol, at the empty span right after the
	/// `.` or `::`. The parser has reported it, so a lookup of it is silent.
	fn missing(at: TextOffset) -> Self {
		Self::missing_in(TextSpan::new(at, at))
	}

	/// The name a path is missing where only whitespace stands for it
	/// (`impl Point: ` before its `{`): the error symbol over that gap, so
	/// a cursor anywhere in it is at the name.
	fn missing_in(gap: TextSpan) -> Self {
		Self::new(Spanned {
			inner: Keyword::Error.symbol(),
			span: gap,
		})
	}

	/// Whether no name is written here: the parser reported it already.
	pub fn is_missing(&self) -> bool {
		self.ident.inner == Keyword::Error.symbol()
	}
}

/// A parsed, non-empty `::`-separated path — `i32`, `module::Type`,
/// `Point<i32>` — where an item names a type or a trait.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Path {
	pub segments: List<PathSegment>,
}

impl Path {
	/// Where the path is written, from its first segment's name to its
	/// last's, not including any trailing type arguments.
	pub fn span(self, ast: &AST) -> TextSpan {
		AST::path_span(ast.list(self.segments))
	}
}

/// The `<Type as Trait>` clause of a qualified path (`<Type as
/// Trait>::item`) — its own struct so the whole bracketed clause, the site
/// of a "trait not implemented" error, carries one precise span (exactly
/// `<self_type as trait_path>`, not including the trailing `::item`) rather
/// than that span having to be reconstructed from separately-threaded
/// pieces at every diagnostic call site.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct QualifiedPathRoot {
	pub self_type: TypeId,
	pub trait_path: List<PathSegment>,
	pub span: TextSpan,
}

/// A trait or typeset bound expression.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum BoundExpression {
	/// A bound the parser expected and did not find (`trait X: {`).
	Error,
	/// `Trait` or `module::Trait`
	Path(List<PathSegment>),
	/// `Memory::{ Size == u32, Size: UnsignedInt }`: a trait bound with
	/// constraints on its associated items.
	WithBindings {
		path: List<PathSegment>,
		bindings: List<GenericBinding>,
		/// Where the `{` is; the bound's span ends at the `}`.
		open_brace: TextOffset,
	},
	/// `Bound1 + Bound2 + Bound3` — multiple bounds joined by `+`.
	BoundList(List<BoundId>),
}

impl Expression {
	pub fn is_block_like(&self) -> bool {
		matches!(
			self,
			Expression::Block { .. }
				| Expression::IfElse { .. }
				| Expression::Loop { .. }
				| Expression::Match { .. }
		)
	}

	/// `break`, `continue` or `return`: control leaves, so no value reaches
	/// the enclosing block.
	pub fn is_jump(&self) -> bool {
		matches!(
			self,
			Expression::Break { .. }
				| Expression::Continue { .. }
				| Expression::Return { .. }
		)
	}
}

/// A generic parameter declaration: a type, `T` or `T: Bound1 + Bound2`, or
/// a constant, `const N: Type`.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum GenericParam {
	/// A type, with its trait bounds. `None` = unconstrained.
	Type {
		name: Spanned<SymbolU32>,
		bounds: Option<BoundId>,
	},
	/// `const N: Type`, a constant of type `ty`.
	Const {
		const_at: TextOffset,
		name: Spanned<SymbolU32>,
		ty: TypeId,
	},
}

impl GenericParam {
	pub fn name(&self) -> Spanned<SymbolU32> {
		match self {
			Self::Type { name, .. } | Self::Const { name, .. } => *name,
		}
	}
}

/// One generic argument — a type or a constant. In a positional `<...>` list,
/// what it is follows from its own shape: a literal is a constant, and anything
/// else is a type unless `const` marks it as a constant (`const SIZE`).
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum GenericArgument {
	Type(TypeId),
	Const(ConstId),
}

/// A constant argument: `5`, `-1`, `'a'`, or a constant's path. An array's
/// length can also be `_`, left to its context.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ConstArgument {
	Literal(Literal),
	/// A constant named by its path.
	Named(ConstPath),
	Infer,
	/// A length the parser expected and did not find (`[u8; ]`), spanning
	/// the gap up to the `]`.
	Error,
}

/// The path naming a constant: `N`, `Wrap::<T = u8>::K`,
/// `<T as Array>::LEN`, `<[u8; 4]>::LEN`. Its span is its argument's.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ConstPath {
	/// A single bare name with no `::` or type arguments: `N`, `PAGE`,
	/// avoiding a `PathSegment` allocation for the common case.
	Ident(SymbolU32),
	Path(List<PathSegment>),
	/// `<Type as Trait>::NAME`.
	QualifiedPath {
		root: QualifiedRootId,
		segments: List<PathSegment>,
	},
	/// `<Type>::NAME`, for a type no path names (`<heap::*[u8; 4]>::SIZE`).
	Grouped {
		inner: TypeId,
		segments: List<PathSegment>,
	},
}

/// A parameter of a function type, `func(i32, self: T)`, named or not.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct FunctionTypeParam {
	pub name: Option<Spanned<SymbolU32>>,
	pub ty: TypeId,
	pub span: TextSpan,
}

/// One entry of a type-level `{ .. }` binding block (`::{ .. }`, package
/// instantiation `package "dep" as dep { .. }`, or named generic arguments):
/// `Name (: Bound)? (= Type)?` or `const NAME (: Type)? (= Const)?`, with at
/// least one of `:` or `=` present. Stored in a [`Column`] so each entry
/// carries its full span (from `const` or `name` through the end of the RHS).
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct GenericBinding {
	pub name: Spanned<SymbolU32>,
	pub kind: GenericBindingKind,
}

/// A comparison operator in a constant clause (`const L < Self::LANES`,
/// `const N >= 4`, `const N == 4`). `!=` is excluded so clauses stay a system
/// of intervals and difference constraints.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ConstCompareOp {
	Eq,
	Lt,
	Le,
	Gt,
	Ge,
}

impl ConstCompareOp {
	pub const fn as_str(self) -> &'static str {
		match self {
			Self::Eq => "==",
			Self::Lt => "<",
			Self::Le => "<=",
			Self::Gt => ">",
			Self::Ge => ">=",
		}
	}

	pub const fn flip(self) -> Self {
		match self {
			Self::Eq => Self::Eq,
			Self::Lt => Self::Gt,
			Self::Le => Self::Ge,
			Self::Gt => Self::Lt,
			Self::Ge => Self::Le,
		}
	}

	pub const fn eval(self, lhs: i128, rhs: i128) -> bool {
		match self {
			Self::Eq => lhs == rhs,
			Self::Lt => lhs < rhs,
			Self::Le => lhs <= rhs,
			Self::Gt => lhs > rhs,
			Self::Ge => lhs >= rhs,
		}
	}
}

impl std::fmt::Display for ConstCompareOp {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		f.write_str(self.as_str())
	}
}

/// What a [`GenericBinding`] states. The `const` keyword alone tells a
/// constant's entry from a type's, and the 6 variants guarantee that at least
/// one of `:` or a comparison operator is always present.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum GenericBindingKind {
	/// `Size: UnsignedInt`
	TypeBound(BoundId),
	/// `Size == u32`
	TypeEquals(TypeId),
	/// `Size: UnsignedInt == u32`
	TypeBoundEquals(BoundId, TypeId),
	/// `const LEN: u32`
	ConstType(TypeId),
	/// `const LEN == 4`, `const LANES >= 4`
	ConstCompare(ConstCompareOp, ConstId),
	/// `const LEN: u32 == 4`, `const LANES: u32 >= 4`
	ConstTypeCompare(TypeId, ConstCompareOp, ConstId),
}

const _: () = assert!(size_of::<GenericBinding>() <= 24);

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum TypeExpression {
	/// A type the parser expected and did not find, already reported; it
	/// resolves to `ERROR` without a word.
	Error,
	/// `_` — explicit inference placeholder; type-resolution context decides
	/// whether it is an `InferVar` or is rejected as `ERROR`.
	Infer,
	/// `!`, the type of an expression that never produces a value.
	Never,
	/// A single bare type name with no `::` or generic arguments: `i32`, `T`,
	/// `Self`. Its span is the type's own span, avoiding a `PathSegment`
	/// allocation for the common case.
	Ident(SymbolU32),
	/// `module::Type`, `Point<i32>`, `module::Wrapper<T>` — a `::` separated
	/// or parameterized path; any segment (including the first) may carry bare
	/// `<...>` generic arguments. Turbofish is never accepted in type
	/// position, only in expression position (see `parse_value_path`).
	Path(List<PathSegment>),
	/// `(T, U, V)`, `(T)`, `(T,)` or `()`: any parenthesized list, as
	/// written. One element is that type, which TIR unwraps.
	Tuple { elements: List<TypeId> },
	/// `func(i32, i32) -> i32`
	Function {
		params: List<FunctionTypeParam>,
		/// The parentheses, `(` through `)`.
		params_span: TextSpan,
		result: Option<TypeId>,
	},
	/// `*u8`; `heap::*u8` names the memory it points into, and
	/// `heap::*[u8]` is a pointer to the slice `[u8]`. The parser accepts
	/// an untagged pointer and the type checker reports it, since a pointer
	/// always needs its memory. The tag is carried on the pointer itself
	/// (rather than as a separate wrapper node) so only a pointer can ever
	/// be tagged, a constraint the parser otherwise has to enforce by hand
	/// against an arbitrary inner type expression.
	Pointer {
		memory: Option<List<PathSegment>>,
		inner: TypeId,
	},
	/// `[u8]`, a slice: a run of values in no memory, held by a pointer.
	Slice { inner: TypeId },
	/// `[u8; 5]` or `[u8; N]`, an array: a slice of a known length.
	Array {
		inner: TypeId,
		/// A literal or a constant, as a constant argument is.
		length: ConstId,
	},
	/// `<Type as Trait>::Item` — a qualified path that pins down exactly
	/// which trait's item is meant, disambiguating a name that would
	/// otherwise be ambiguous (or first-match) across multiple bounds/impls
	/// on `self_type`.
	QualifiedPath {
		root: QualifiedRootId,
		segments: List<PathSegment>,
	},
	/// `<Type>::Item` — a bare bracketed type used as a path root, with no
	/// trait qualification. See `Expression::Grouped` for why this is kept
	/// distinct from `QualifiedPath` rather than making its `trait_path`
	/// optional.
	Grouped {
		inner: TypeId,
		segments: List<PathSegment>,
	},
	/// `const 1`, `const L`, `const Self::LANES` — the zero-sized singleton
	/// type inhabited only by that compile-time constant.
	Const(ConstId),
	/// `&{place} Type` or `&mut{place} Type`: a borrow of `place` whose
	/// value is a `Type`; without a type (`&{place}`), the place's own.
	/// `origin` is the place as written, names only: a root (`p`, `self`,
	/// `_`, `static`), then fields (`p.a.b`), each with its span. It stands for the
	/// whole value at that place, and for a pointer, the memory reached
	/// through it as well: no borrow depends on a pointer's value alone.
	Borrow {
		mode: BorrowMode,
		origin: List<Spanned<SymbolU32>>,
		content: Option<TypeId>,
	},
}

const _: () = assert!(size_of::<TypeExpression>() <= 24);
const _: () = assert!(size_of::<ConstArgument>() <= 24);
const _: () = assert!(size_of::<BoundExpression>() <= 24);

/// A pattern, as written. What each term *is* follows from its own shape:
/// a name binds, a literal compares with that value, a qualified path
/// compares with that constant — and `const` marks the one case that is
/// ambiguous, a single-segment name that should compare with a constant
/// instead of binding.
///
/// The parser resolves every term while parsing, so a name reaches the AST
/// already decided — a [`Pattern::Binding`] or a [`Pattern::Constant`] —
/// and never as something a later stage has to reinterpret.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Pattern {
	/// `_`
	Wildcard,
	/// `name`, `mut name`, `&name` or `&mut name`: how it binds, as a
	/// parameter is written. A binding with a modifier starts at it, so
	/// its span gives it back ([`AST::pattern_modifier`]).
	Binding {
		modifier: ModifierKind,
		name: Spanned<SymbolU32>,
	},
	/// A constant, named by a path: `const MAX`, `Ordering::Less`,
	/// `Self::LIMIT`. A path of one segment can only be a constant the
	/// author marked with `const`; a longer one names a constant already.
	Constant {
		path: List<PathSegment>,
	},
	/// `0`, `-1`, `'a'`
	Literal(Literal),
	/// `A | B | C`
	Or(List<PatId>),
	Destructure(Destructure),
	/// A pattern the parser could not read: the diagnostic is already out,
	/// and nothing here can be checked.
	Error,
}

/// Destructuring; each of its children is a pattern of its own.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Destructure {
	/// `(a, .., z)`
	Tuple { elements: List<PatternElement> },
	/// `Name(pat, ..)` or `module::Name(pat, ..)`, written exactly as its
	/// construction is (`Name(1, 2)`), so a pattern and a value read the same
	/// way.
	Struct {
		path: List<PathSegment>,
		elements: List<PatternElement>,
	},
	/// `Name{ field, mut other as alias, tag = 0, .. }`; `open_brace` is
	/// where its `{` starts.
	NamedStruct {
		path: List<PathSegment>,
		fields: List<PatternFieldItem>,
		open_brace: TextOffset,
	},
}

/// One entry of a positional list, exactly as written: how many `..` there
/// are and where is a semantic question TIR answers, not a parse-time
/// assumption.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum PatternElement {
	Pattern(PatId),
	/// `..`, starting here ([`rest_span`]).
	Rest(TextOffset),
}

/// One entry of a named list, exactly as written; see [`PatternElement`].
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum PatternFieldItem {
	Field(PatternField),
	/// `..`, starting here ([`rest_span`]).
	Rest(TextOffset),
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct PatternField {
	pub name: Spanned<SymbolU32>,
	pub kind: PatternFieldKind,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum PatternFieldKind {
	/// `[mut] field` or `[mut] field as alias`: binds the field to a local of
	/// its own name or `alias`.
	Binding {
		mut_at: Option<TextOffset>,
		alias: Option<Spanned<SymbolU32>>,
	},
	/// `field = pat`: matches the field against a nested pattern.
	Pattern(PatId),
}

impl PatternField {
	pub fn pattern(&self) -> Option<PatId> {
		match self.kind {
			PatternFieldKind::Pattern(pattern) => Some(pattern),
			PatternFieldKind::Binding { .. } => None,
		}
	}

	pub fn start(&self) -> TextOffset {
		match self.kind {
			PatternFieldKind::Binding {
				mut_at: Some(mut_at),
				..
			} => mut_at,
			_ => self.name.span.start,
		}
	}
}

const _: () = assert!(size_of::<Pattern>() <= 24);

/// A literal written where a value is compared or given as a type
/// argument: a pattern's, or a constant argument's.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Literal {
	/// `1`; the value is the number itself.
	Int(u64),
	/// `-1`; the value is the magnitude, and the sign is the variant that
	/// holds it — a negative literal is a literal of its own, not a
	/// positive one with a sign attached.
	NegInt(u64),
	/// `'a'`, decoded from the literal's span as a char expression is.
	Char,
	/// `1.5` — the text is recovered from the span, as an expression's
	/// float is. A float has no single value to compare with, so a
	/// pattern refuses it.
	Float,
	/// `"hi"` — the raw text is recovered from the span, as an
	/// expression's string is. A string has no equality, so a pattern
	/// refuses it.
	String,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Statement {
	/// `{expr};`, or a block-like expression with its `;` left out.
	Expression(ExprId),
	/// `local <pattern> [: type] = {expr}`
	LocalDefinition {
		pattern: PatId,
		ty: Option<TypeId>,
		value: ExprId,
	},
}

/// The span of a `..` rest written starting `at`: [`Keyword::span_at`] for
/// the one fixed token that is not a keyword.
pub fn rest_span(at: TextOffset) -> TextSpan {
	TextSpan::new(at, at + 2)
}

/// How a binding is modified before its name: plain (`x`), reassignable
/// (`mut x`), shared borrow (`&x`), or exclusive borrow (`&mut x`).
/// These four states are mutually exclusive: a borrowed binding is never
/// itself reassignable.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum BindingModifier {
	None,
	Mut(TextOffset),
	Shared(TextOffset),
	Exclusive(TextSpan),
}

/// A [`BindingModifier`] without where it is written, for a pattern, whose
/// span starts at it.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ModifierKind {
	None,
	Mut,
	Shared,
	Exclusive,
}

impl BindingModifier {
	pub fn mut_span(self) -> Option<TextSpan> {
		match self {
			Self::Mut(at) => Some(Keyword::Mut.span_at(at)),
			Self::None | Self::Shared(_) | Self::Exclusive(_) => None,
		}
	}

	pub fn borrow(self) -> Option<Spanned<BorrowMode>> {
		match self {
			Self::Shared(at) => Some(Spanned {
				inner: BorrowMode::Shared,
				span: TextSpan::new(at, at + 1),
			}),
			Self::Exclusive(span) => Some(Spanned {
				inner: BorrowMode::Exclusive,
				span,
			}),
			Self::None | Self::Mut(_) => None,
		}
	}
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
/// What a parameter or a field is bound to, written before its `:`: `name`,
/// `mut name`, `&name`, or `&mut name`. There is no `_`: a parameter's or a
/// field's name is part of its item's interface (a call or a construction by
/// name, `.name`), and a value is dropped with the `_` pattern instead.
pub struct Binding {
	pub modifier: BindingModifier,
	pub name: Spanned<SymbolU32>,
}

impl Binding {
	/// The name a slot is missing (`_: u8`, or a type alone, `(u8, u16)`):
	/// the error symbol, at the empty span where the name goes. The parser
	/// has reported it, so the slot is kept, unnamed, and nothing reports it
	/// again.
	pub fn missing(modifier: BindingModifier, at: TextOffset) -> Self {
		Self {
			modifier,
			name: Spanned {
				inner: Keyword::Error.symbol(),
				span: TextSpan::new(at, at),
			},
		}
	}

	pub fn mut_span(self) -> Option<TextSpan> {
		self.modifier.mut_span()
	}

	pub fn borrow(self) -> Option<Spanned<BorrowMode>> {
		self.modifier.borrow()
	}

	/// Whether no name is written here: the parser reported it already.
	pub fn is_missing(&self) -> bool {
		self.name.inner == Keyword::Error.symbol()
	}
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
/// A parameter, written like a struct field: `binding: Type`. The receiver
/// is `self: Type` (or `&self: Type` / `&mut self: Type`).
pub struct FunctionParam {
	pub binding: Binding,
	/// `None` when none is written: inferred where something gives it,
	/// reported in a signature (`notes/binders.md`).
	pub ty: Option<TypeId>,
}

/// The payload of an attribute.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum AttributeValue {
	/// `#[inline]` — name only, no payload.
	Word,
	/// `#[memory_limits{ min_pages = 1, max_pages = 10 }]` — arguments by name.
	/// What each value may be is the attribute's to say, where it is resolved.
	Named(NamedList),
}

/// A single attribute on an item, e.g. `#[inline]` or
/// `#[memory_limits{ min_pages = 1 }]`.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Attribute {
	pub name: Spanned<SymbolU32>,
	pub value: AttributeValue,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
/// A function's header after `func`: an item function's `func` starts its
/// item's span, and an imported one's is written beside it.
pub struct FunctionHeader {
	pub name: Spanned<SymbolU32>,
	pub params: List<FunctionParam>,
	/// The parentheses, `(` through `)`.
	pub params_span: TextSpan,
	pub result: Option<TypeId>,
}

/// One node of a `use` tree. `use a::b::*` is
/// `Path{a, Path{b, Glob}}`; `use a::{b, c::*}` is `Path{a, Group[Name{b},
/// Path{c, Glob}]}`.
///
/// The two leaf kinds resolve at different times, which is why they stay
/// distinct all the way into TIR rather than collapsing into one "import"
/// node: a `Glob` has to be registered during prescan (`lookup_global_symbol`
/// consults `wildcard_imports` throughout Phase 2, so one registered later
/// would be invisible to earlier lookups), while a `Name` *cannot* be
/// resolved that early — files are prescanned in order, so `use math::add;`
/// in `main.wx` runs before `math.wx`'s items exist.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum UseTree {
	/// `*` — every visible name in the namespace walked to so far.
	Glob { segment: Spanned<SymbolU32> },
	/// A single imported name, optionally renamed: `add`, `add as plus`.
	Name {
		segment: Spanned<SymbolU32>,
		alias: Option<Spanned<SymbolU32>>,
	},
	/// One `::`-separated segment and whatever follows it.
	Path {
		segment: Spanned<SymbolU32>,
		rest: UseTreeId,
	},
	/// `{ .. }` — several subtrees sharing the prefix walked to so far.
	Group {
		segment: Spanned<SymbolU32>,
		branches: List<UseTree>,
		/// The braces, `{` through `}`.
		braces: TextSpan,
	},
	/// `package("name")` or `package("name")::<M = heap>`: a dependency package
	/// as the root of a `use` tree, followed by `as alias`, `::path`, `::{ .. }`,
	/// or `::*`.
	Package {
		/// The raw quoted manifest key, decoded where it is resolved.
		package: TextSpan,
		/// Named package arguments `::<M = heap, CAP = 64>`, if written.
		type_args: Option<TypeArgsId>,
		/// What follows `package("name")` (and any arguments).
		rest: UsePackageRest,
	},
}

/// What follows `package("name")` at the root of a `use` tree.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum UsePackageRest {
	/// `use package("x") as y;`
	Alias(Spanned<SymbolU32>),
	/// `use package("x")::foo;` or `use package("x")::foo::{a, b};`
	Path(UseTreeId),
	/// `use package("x")::{a, b};`
	Group {
		branches: List<UseTree>,
		/// The braces, `{` through `}`.
		braces: TextSpan,
	},
	/// `use package("x")::*;`
	Glob,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct ExportEntry {
	pub name: Spanned<SymbolU32>,
	/// The span of the raw quoted external name.
	pub alias: Option<TextSpan>,
}

impl ExportEntry {
	/// The entry as written: its name through its alias.
	pub fn span(&self) -> TextSpan {
		let end = self.alias.map_or(self.name.span.end, |alias| alias.end);
		TextSpan::new(self.name.span.start, end)
	}
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ImportDeclaration {
	Function {
		func_at: TextOffset,
		header: FunctionHeader,
		/// Its `<...>` and `where (...)`, when either is written; an
		/// import's parameters are reported.
		scope: Option<ItemScopeId>,
	},
	Global {
		mut_at: Option<TextOffset>,
		name: Spanned<SymbolU32>,
		ty: TypeId,
	},
	Memory {
		name: Spanned<SymbolU32>,
		size: TypeId,
	},
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum ImportEntry {
	Declaration {
		/// A `pub` written before it, which checking rejects: only a `use`
		/// in an import block re-exports.
		pub_at: Option<TextOffset>,
		/// The field the host provides it as, a string literal as written
		/// (`"Log": func log(..)`); its own name when left out.
		external_name: Option<TextSpan>,
		declaration: ImportDeclaration,
	},
	/// A source-level import/re-export, not an entity imported from the host.
	Use {
		pub_at: Option<TextOffset>,
		tree: UseTreeId,
	},
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct EnumVariant {
	pub name: Spanned<SymbolU32>,
	pub value: Option<ExprId>,
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum Item {
	/// `func f(..) { .. }`, or `func f(..);` with no body: a trait's function
	/// that impls provide, or one provided by the host or as an intrinsic.
	/// Checking reports a missing body where one is needed.
	Function {
		header: FunctionHeader,
		body: Option<BlockId>,
	},
	PackageConst {
		package_at: TextOffset,
		name: Spanned<SymbolU32>,
		ty: TypeId,
		/// `package const N: u32 = 64;`: default when an application leaves
		/// this parameter out.
		default: Option<ConstId>,
	},
	PackageType {
		package_at: TextOffset,
		name: Spanned<SymbolU32>,
		/// `package type X: Ord;`: what every argument for it satisfies.
		bounds: Option<BoundId>,
		/// `package type X: Ord = u32;`: default when an application leaves
		/// this parameter out.
		default: Option<TypeId>,
	},
	Global {
		mut_at: Option<TextOffset>,
		name: Spanned<SymbolU32>,
		ty: Option<TypeId>,
		/// Its initial value; checking reports one left out.
		value: Option<ExprId>,
	},
	Export {
		entry: ExportEntry,
	},
	ExportBlock {
		/// Where the `export` keyword starts.
		export_at: TextOffset,
		entries: List<ExportEntry>,
	},
	Import {
		external_name: TextSpan,
		internal_name: Spanned<SymbolU32>,
		entries: List<ImportEntry>,
		/// The braces, `{` through `}`.
		braces: TextSpan,
	},
	Enum {
		/// The repr, written as a struct's fields: `(i8)`, `(pub value: i8)`.
		/// Empty when no parentheses are written. Several fields are a wider
		/// repr, parsed for the day it is implemented.
		repr: List<StructField>,
		name: Spanned<SymbolU32>,
		variants: List<EnumVariant>,
	},
	/// `impl Type { ... }`, or `impl Type;`. Its members are items, parsed
	/// as anywhere: checking takes a `Function`, a `Const` with its value
	/// and a `TypeAlias` with its body, and reports any other.
	InherentImpl {
		target: Path,
		/// Where `{` starts when the block is written (even if empty); the
		/// item's span ends at `}`. `None` for `impl Type;`, which has no
		/// members, as an empty block.
		open_brace: Option<TextOffset>,
		items: List<Item>,
	},
	/// `impl Type: Trait { ... }` / `impl<T> Type<T>: Trait { ... }`,
	/// or `impl Type: Eq;`, with members as an inherent impl's.
	TraitImpl {
		/// Plain path to the trait, e.g. `module::Trait`.
		trait_name: Path,
		target: Path,
		/// As for an inherent impl: `None` when the block is left out.
		open_brace: Option<TextOffset>,
		items: List<Item>,
	},
	/// `struct Point(x: i32, y: i32);`, `struct Pair(i32, i32);` — one form
	/// for every struct. A field's name is optional, field by field, like its
	/// `pub`; a struct is constructed by a call, by position always and by
	/// name when every field has one.
	Struct {
		name: Spanned<SymbolU32>,
		fields: List<StructField>,
	},
	Memory {
		name: Spanned<SymbolU32>,
		size: TypeId,
	},
	/// `const N: T = value`. Only a trait's constant may leave out its value,
	/// which impls then provide; checking reports a missing one elsewhere.
	Const {
		name: Spanned<SymbolU32>,
		ty: Option<TypeId>,
		value: Option<ExprId>,
	},
	Module {
		name: Spanned<SymbolU32>,
		items: List<Item>,
		/// The braces, `{` through `}`.
		braces: TextSpan,
	},
	ModuleDeclaration {
		name: Spanned<SymbolU32>,
	},
	Trait {
		name: Spanned<SymbolU32>,
		/// Supertrait bounds: `trait X: Y + Z { ... }`.  `None` = no bounds.
		supertraits: Option<BoundId>,
		/// Its members, as items: a `Function`, its body a default, which
		/// impls must provide when it has none; a `Const` with
		/// its type, its value a default; a `TypeAlias`, its bounds what
		/// every impl's type satisfies and its body a default. Checking
		/// reports any other kind.
		items: List<Item>,
	},
	/// `typeset Name: A + B { T1, T2, ... }` — a closed compile-time set of
	/// concrete types. The optional bound clause after `:` applies to every
	/// member: each member must satisfy `A + B`, and a body generic over the
	/// typeset may rely on those bounds. `None` = no bounds required.
	TypeSet {
		name: Spanned<SymbolU32>,
		bounds: Option<BoundId>,
		members: List<Path>,
	},
	/// `use math::add;`, `use math::*;`, `use math::{trig::sin, ops::*};` —
	/// brings names from another namespace into this one.
	Use {
		tree: UseTreeId,
	},
	/// `type Name = TypeExpr;` or `type Name<T> = TypeExpr;` — a transparent
	/// alias. `body` is `None` only for a bodiless `#[intrinsic] type Name;`
	/// declaration (primitives).
	TypeAlias {
		name: Spanned<SymbolU32>,
		/// `type X: Ord = u32;`: what the aliased type must satisfy, checked
		/// where the alias is declared. The alias stays transparent.
		bounds: Option<BoundId>,
		body: Option<TypeId>,
	},
}

#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct StructField {
	pub pub_at: Option<TextOffset>,
	/// Its `mut` lets a write change the field in place; an enum's repr
	/// rejects it.
	pub binding: Binding,
	/// `None` when none is written, which a signature reports.
	pub ty: Option<TypeId>,
}

impl Item {
	/// Whether the item ends at its own `}`, so no `;` follows it. The
	/// formatter puts a blank line around such an item; between items that end
	/// in `;` it keeps the author's.
	pub fn ends_in_brace(&self) -> bool {
		match self {
			Item::Function { body, .. } => body.is_some(),
			Item::ExportBlock { .. }
			| Item::Import { .. }
			| Item::Enum { .. }
			| Item::Module { .. }
			| Item::Trait { .. }
			| Item::TypeSet { .. } => true,
			Item::Global { .. }
			| Item::Export { .. }
			| Item::Const { .. }
			| Item::PackageConst { .. }
			| Item::PackageType { .. }
			| Item::Memory { .. }
			| Item::ModuleDeclaration { .. }
			| Item::TypeAlias { .. }
			| Item::Struct { .. }
			| Item::Use { .. } => false,
			Item::InherentImpl { open_brace, .. }
			| Item::TraitImpl { open_brace, .. } => open_brace.is_some(),
		}
	}
}

index_newtype!(
	/// An item, in its file's [`AST`].
	ItemId
);
index_newtype!(
	/// A node of a `use` tree, in its file's [`AST`].
	UseTreeId
);
index_newtype!(
	/// A variant of an enum body, in its file's [`AST`].
	EnumVariantId
);
index_newtype!(
	/// An entry of an import block, in its file's [`AST`].
	ImportEntryId
);
index_newtype!(
	/// A type expression, in its file's [`AST`].
	TypeId
);
index_newtype!(
	/// A constant argument (a length, a `const` type argument), in its
	/// file's [`AST`].
	ConstId
);
index_newtype!(
	/// A bound, in its file's [`AST`].
	BoundId
);
index_newtype!(
	/// The `<Type as Trait>` of a qualified path, in its file's [`AST`].
	QualifiedRootId
);
index_newtype!(
	/// A loop's state, in its file's [`AST`].
	LoopHeaderId
);
index_newtype!(
	/// An item's scope, in its file's [`AST`].
	ItemScopeId
);
index_newtype!(
	/// A path segment's type arguments, in its file's [`AST`].
	TypeArgsId
);
index_newtype!(
	/// A pattern, in its file's [`AST`].
	PatId
);
index_newtype!(
	/// An expression, in its file's [`AST`].
	ExprId
);
index_newtype!(
	/// A statement, in its file's [`AST`].
	StmtId
);
index_newtype!(
	/// A block, `{ ... }`, in its file's [`AST`].
	BlockId
);
index_newtype!(
	/// One path segment, in its file's [`AST`]: a member's name.
	SegmentId
);

/// A run of one of the [`AST`]'s lists, read with [`AST::list`]: the
/// segments of a path, the arguments of a segment, the elements of a tuple
/// type. A list is written once, whole, so its items are contiguous.
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct List<T> {
	start: u32,
	len: u32,
	#[cfg_attr(any(debug_assertions, test), serde(skip))]
	of: PhantomData<T>,
}

impl<T> Clone for List<T> {
	fn clone(&self) -> Self {
		*self
	}
}

impl<T> Copy for List<T> {}

impl<T> List<T> {
	pub const EMPTY: Self = Self {
		start: 0,
		len: 0,
		of: PhantomData,
	};

	pub fn len(self) -> usize {
		self.len as usize
	}

	pub fn is_empty(self) -> bool {
		self.len == 0
	}

	fn range(self) -> std::ops::Range<usize> {
		self.start as usize..(self.start + self.len) as usize
	}
}

/// A named argument list whose entries may be written as shorthands
/// ([`AST::is_shorthand`]), where a single name stands for both label and
/// value.
pub trait NamedArgs: Copy {
	fn labels(self) -> Option<List<Spanned<SymbolU32>>>;
	fn value_span(self, ast: &AST, at: usize) -> TextSpan;
}

impl NamedArgs for TypeArgs {
	fn labels(self) -> Option<List<Spanned<SymbolU32>>> {
		self.labels
	}

	fn value_span(self, ast: &AST, at: usize) -> TextSpan {
		ast.generic_argument_span(ast.list(self.values)[at])
	}
}

impl NamedArgs for NamedList {
	fn labels(self) -> Option<List<Spanned<SymbolU32>>> {
		Some(self.labels)
	}

	fn value_span(self, ast: &AST, at: usize) -> TextSpan {
		ast.expr_span(ast.list(self.values)[at])
	}
}

/// What an [`AST`] holds in a list, read with [`AST::list`].
pub trait Listed: Sized {
	fn store(ast: &AST) -> &[Self];
}

/// A list's items in a [`Column`], each with its span, read with
/// [`AST::spanned`].
pub trait InColumn: Listed {
	fn spans(ast: &AST) -> &[TextSpan];
}

/// A node in a [`Column`] that is addressed on its own, by its position.
pub trait Identified: InColumn {
	type Id: Copy;
	#[doc(hidden)]
	fn id(index: u32) -> Self::Id;
}

/// Where the parser writes a list kept in a plain vector.
trait BuildVec: Sized {
	fn vec_mut(builder: &mut AstBuilder) -> &mut Vec<Self>;
}

/// Where the parser writes a list or a node kept in a column.
trait BuildColumn: Sized {
	fn column_mut(builder: &mut AstBuilder) -> &mut ColumnBuilder<Self>;
}

macro_rules! listed {
	($($item:ty => $field:ident),+ $(,)?) => {
		$(impl Listed for $item {
			fn store(ast: &AST) -> &[Self] {
				&ast.$field
			}
		}
		impl BuildVec for $item {
			fn vec_mut(builder: &mut AstBuilder) -> &mut Vec<Self> {
				&mut builder.$field
			}
		})+
	};
}

macro_rules! columns {
	($($item:ty => $field:ident),+ $(,)?) => {
		$(impl Listed for $item {
			fn store(ast: &AST) -> &[Self] {
				&ast.$field.kinds
			}
		}
		impl InColumn for $item {
			fn spans(ast: &AST) -> &[TextSpan] {
				&ast.$field.spans
			}
		}
		impl BuildColumn for $item {
			fn column_mut(builder: &mut AstBuilder) -> &mut ColumnBuilder<Self> {
				&mut builder.$field
			}
		})+
	};
}

macro_rules! identified {
	($($item:ty => $id:ident),+ $(,)?) => {
		$(impl Identified for $item {
			type Id = $id;
			fn id(index: u32) -> $id {
				$id::new(index)
			}
		})+
	};
}

listed! {
	PathSegment => segments,
	GenericArgument => type_args,
	Spanned<SymbolU32> => labels,
	TypeId => type_lists,
	BoundId => bound_lists,
	FunctionTypeParam => function_type_params,
	PatId => pat_lists,
	PatternElement => pattern_elements,
	PatternFieldItem => pattern_fields,
	ExprId => expr_lists,
	StmtId => stmt_lists,
	MatchArm => arms,
	ExportEntry => export_entries,
	Path => paths,
}

columns! {
	UseTree => use_trees,
	GenericParam => generic_params,
	WherePredicate => where_predicates,
	GenericBinding => generic_bindings,
	FunctionParam => function_params,
	StructField => struct_fields,
	EnumVariant => enum_variants,
	ImportEntry => import_entries,
	Attribute => attributes,
}

impl Listed for Item {
	fn store(ast: &AST) -> &[Self] {
		&ast.items.kinds
	}
}

impl InColumn for Item {
	fn spans(ast: &AST) -> &[TextSpan] {
		&ast.items.spans
	}
}

identified! {
	Item => ItemId,
	UseTree => UseTreeId,
	EnumVariant => EnumVariantId,
	ImportEntry => ImportEntryId,
}

/// What every kind of item may have, so no kind carries its own: the
/// attributes and the `pub` written before it, and the scope its header
/// opens. Whether each is allowed on the item is checking's question.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct ItemPrefix {
	pub attributes: List<Attribute>,
	/// Where the `pub` starts, if one is written.
	pub pub_at: Option<TextOffset>,
	/// Its `<...>` and `where (...)`, when either is written, read with
	/// [`AST::item_scope`].
	pub scope: Option<ItemScopeId>,
}

/// The scope an item's header opens for its signature and body: the
/// parameters it declares, `<T: Bound, const N: u32>`, and what its
/// `where (T: Bound, ...)` assumes, about them or about names already in
/// scope. Kept apart from the item, its prefix pointing to it, so only an
/// item that writes either pays for it.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct ItemScope {
	/// Its `<...>`, when written.
	pub params: Option<GenericParams>,
	/// Its `where (...)`, when written.
	pub predicates: Option<Predicates>,
}

/// An item's `<T: Bound, const N: u32>`.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct GenericParams {
	pub list: List<GenericParam>,
	/// `<` through `>`.
	pub span: TextSpan,
}

/// An item's `where (T: Bound, ...)`.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub struct Predicates {
	pub list: List<WherePredicate>,
	/// `where` through `)`.
	pub span: TextSpan,
}

/// One assumption of a `where (...)` clause.
#[derive(Clone, Copy)]
#[cfg_attr(any(debug_assertions, test), derive(Debug, serde::Serialize))]
pub enum WherePredicate {
	/// `Subject: Bound`, the bound written as after a parameter.
	Bound { subject: TypeId, bound: BoundId },
	/// `const CONSTANT: Type`: the constant's value is representable as the
	/// type.
	/// `constant` is always `ConstArgument::Named`: the parser reads a path
	/// there.
	Representable { constant: ConstId, ty: TypeId },
	/// `const LHS op RHS`: `==`, `<`, `<=`, `>`, `>=` between integer
	/// constants. `lhs` is always `ConstArgument::Named`; `rhs` is a literal
	/// or a named constant path.
	Compare {
		lhs: ConstId,
		op: ConstCompareOp,
		rhs: ConstId,
	},
}

/// An item as the parser reads it, with its prefix.
struct ItemNode {
	item: Item,
	prefix: ItemPrefix,
}

/// The items, as a [`Column`] with one more column of their prefixes, so no
/// kind of item carries its own.
struct ItemColumn {
	kinds: Box<[Item]>,
	spans: Box<[TextSpan]>,
	prefixes: Box<[ItemPrefix]>,
}

/// An [`ItemColumn`] while the parser writes it.
#[derive(Default)]
struct ItemColumnBuilder {
	kinds: Vec<Item>,
	spans: Vec<TextSpan>,
	prefixes: Vec<ItemPrefix>,
}

impl ItemColumnBuilder {
	/// Appends a list of items, each column grown at most once for it: the
	/// list's length is exactly how many entries each gains.
	fn extend(
		&mut self,
		nodes: impl IntoIterator<
			Item = Spanned<ItemNode>,
			IntoIter: ExactSizeIterator,
		>,
	) {
		let nodes = nodes.into_iter();
		self.kinds.reserve(nodes.len());
		self.spans.reserve(nodes.len());
		self.prefixes.reserve(nodes.len());
		for node in nodes {
			self.kinds.push(node.inner.item);
			self.spans.push(node.span);
			self.prefixes.push(node.inner.prefix);
		}
	}

	fn finish(self) -> ItemColumn {
		ItemColumn {
			kinds: self.kinds.into_boxed_slice(),
			spans: self.spans.into_boxed_slice(),
			prefixes: self.prefixes.into_boxed_slice(),
		}
	}
}

/// A column of nodes of one kind, each with its span; a node's id is its
/// position.
pub struct Column<K> {
	pub kinds: Box<[K]>,
	pub spans: Box<[TextSpan]>,
}

/// A [`Column`] while the parser writes it.
struct ColumnBuilder<K> {
	kinds: Vec<K>,
	spans: Vec<TextSpan>,
}

impl<K> Default for ColumnBuilder<K> {
	fn default() -> Self {
		Self {
			kinds: Vec::new(),
			spans: Vec::new(),
		}
	}
}

impl<K> ColumnBuilder<K> {
	fn push(&mut self, kind: K, span: TextSpan) -> u32 {
		let index = u32::try_from(self.kinds.len()).unwrap();
		self.kinds.push(kind);
		self.spans.push(span);
		index
	}

	fn finish(self) -> Column<K> {
		Column {
			kinds: self.kinds.into_boxed_slice(),
			spans: self.spans.into_boxed_slice(),
		}
	}
}

/// One file's syntax tree: every node lives in a column addressed by id (a
/// child before its parent), and every list is a [`List`], its items
/// contiguous (`notes/ast-arena-plan.md`). The file's own items are
/// [`AST::root`]. It is read only; the parser writes an [`AstBuilder`] and
/// finishes it into one, each vector fitted to its contents.
pub struct AST {
	/// The items written at the top of the file.
	pub root: List<Item>,
	types: Column<TypeExpression>,
	consts: Column<ConstArgument>,
	bounds: Column<BoundExpression>,
	patterns: Column<Pattern>,
	pub exprs: Column<Expression>,
	stmts: Column<Statement>,
	blocks: Column<Block>,
	qualified_roots: Box<[QualifiedPathRoot]>,
	loop_headers: Box<[LoopHeader]>,
	scopes: Box<[ItemScope]>,
	type_arg_lists: Box<[TypeArgs]>,
	segments: Box<[PathSegment]>,
	type_args: Box<[GenericArgument]>,
	/// The names of named lists' entries, each list's alongside its values.
	labels: Box<[Spanned<SymbolU32>]>,
	type_lists: Box<[TypeId]>,
	bound_lists: Box<[BoundId]>,
	function_type_params: Box<[FunctionTypeParam]>,
	pat_lists: Box<[PatId]>,
	pattern_elements: Box<[PatternElement]>,
	pattern_fields: Box<[PatternFieldItem]>,
	expr_lists: Box<[ExprId]>,
	stmt_lists: Box<[StmtId]>,
	arms: Box<[MatchArm]>,
	items: ItemColumn,
	use_trees: Column<UseTree>,
	generic_params: Column<GenericParam>,
	where_predicates: Column<WherePredicate>,
	generic_bindings: Column<GenericBinding>,
	function_params: Column<FunctionParam>,
	struct_fields: Column<StructField>,
	enum_variants: Column<EnumVariant>,
	import_entries: Column<ImportEntry>,
	attributes: Column<Attribute>,
	export_entries: Box<[ExportEntry]>,
	paths: Box<[Path]>,
}

/// An [`AST`] while the parser writes it.
#[derive(Default)]
struct AstBuilder {
	types: ColumnBuilder<TypeExpression>,
	consts: ColumnBuilder<ConstArgument>,
	bounds: ColumnBuilder<BoundExpression>,
	patterns: ColumnBuilder<Pattern>,
	exprs: ColumnBuilder<Expression>,
	stmts: ColumnBuilder<Statement>,
	blocks: ColumnBuilder<Block>,
	qualified_roots: Vec<QualifiedPathRoot>,
	loop_headers: Vec<LoopHeader>,
	scopes: Vec<ItemScope>,
	type_arg_lists: Vec<TypeArgs>,
	segments: Vec<PathSegment>,
	type_args: Vec<GenericArgument>,
	labels: Vec<Spanned<SymbolU32>>,
	type_lists: Vec<TypeId>,
	bound_lists: Vec<BoundId>,
	function_type_params: Vec<FunctionTypeParam>,
	pat_lists: Vec<PatId>,
	pattern_elements: Vec<PatternElement>,
	pattern_fields: Vec<PatternFieldItem>,
	expr_lists: Vec<ExprId>,
	stmt_lists: Vec<StmtId>,
	arms: Vec<MatchArm>,
	items: ItemColumnBuilder,
	use_trees: ColumnBuilder<UseTree>,
	generic_params: ColumnBuilder<GenericParam>,
	where_predicates: ColumnBuilder<WherePredicate>,
	generic_bindings: ColumnBuilder<GenericBinding>,
	function_params: ColumnBuilder<FunctionParam>,
	struct_fields: ColumnBuilder<StructField>,
	enum_variants: ColumnBuilder<EnumVariant>,
	import_entries: ColumnBuilder<ImportEntry>,
	attributes: ColumnBuilder<Attribute>,
	export_entries: Vec<ExportEntry>,
	paths: Vec<Path>,
}

impl AstBuilder {
	/// Where `path` is written, as [`Path::span`] reads it from the tree.
	fn path_span(&self, path: Path) -> TextSpan {
		AST::path_span(&self.segments[path.segments.range()])
	}

	fn finish(self, root: List<Item>) -> AST {
		AST {
			root,
			types: self.types.finish(),
			consts: self.consts.finish(),
			bounds: self.bounds.finish(),
			patterns: self.patterns.finish(),
			exprs: self.exprs.finish(),
			stmts: self.stmts.finish(),
			blocks: self.blocks.finish(),
			qualified_roots: self.qualified_roots.into_boxed_slice(),
			loop_headers: self.loop_headers.into_boxed_slice(),
			scopes: self.scopes.into_boxed_slice(),
			type_arg_lists: self.type_arg_lists.into_boxed_slice(),
			segments: self.segments.into_boxed_slice(),
			type_args: self.type_args.into_boxed_slice(),
			labels: self.labels.into_boxed_slice(),
			type_lists: self.type_lists.into_boxed_slice(),
			bound_lists: self.bound_lists.into_boxed_slice(),
			function_type_params: self.function_type_params.into_boxed_slice(),
			pat_lists: self.pat_lists.into_boxed_slice(),
			pattern_elements: self.pattern_elements.into_boxed_slice(),
			pattern_fields: self.pattern_fields.into_boxed_slice(),
			expr_lists: self.expr_lists.into_boxed_slice(),
			stmt_lists: self.stmt_lists.into_boxed_slice(),
			arms: self.arms.into_boxed_slice(),
			items: self.items.finish(),
			use_trees: self.use_trees.finish(),
			generic_params: self.generic_params.finish(),
			where_predicates: self.where_predicates.finish(),
			generic_bindings: self.generic_bindings.finish(),
			function_params: self.function_params.finish(),
			struct_fields: self.struct_fields.finish(),
			enum_variants: self.enum_variants.finish(),
			import_entries: self.import_entries.finish(),
			attributes: self.attributes.finish(),
			export_entries: self.export_entries.into_boxed_slice(),
			paths: self.paths.into_boxed_slice(),
		}
	}

	fn push_type(&mut self, kind: TypeExpression, span: TextSpan) -> TypeId {
		TypeId::new(self.types.push(kind, span))
	}

	fn push_const(&mut self, kind: ConstArgument, span: TextSpan) -> ConstId {
		ConstId::new(self.consts.push(kind, span))
	}

	fn push_bound(&mut self, kind: BoundExpression, span: TextSpan) -> BoundId {
		BoundId::new(self.bounds.push(kind, span))
	}

	fn push_pattern(&mut self, kind: Pattern, span: TextSpan) -> PatId {
		PatId::new(self.patterns.push(kind, span))
	}

	fn push_expr(&mut self, kind: Expression, span: TextSpan) -> ExprId {
		ExprId::new(self.exprs.push(kind, span))
	}

	fn push_statement(&mut self, kind: Statement, span: TextSpan) -> StmtId {
		StmtId::new(self.stmts.push(kind, span))
	}

	fn push_block(&mut self, block: Block, span: TextSpan) -> BlockId {
		BlockId::new(self.blocks.push(block, span))
	}

	fn push_segment(&mut self, segment: PathSegment) -> SegmentId {
		let id = SegmentId::new(u32::try_from(self.segments.len()).unwrap());
		self.segments.push(segment);
		id
	}

	fn push_qualified_root(
		&mut self,
		root: QualifiedPathRoot,
	) -> QualifiedRootId {
		let id = QualifiedRootId::new(
			u32::try_from(self.qualified_roots.len()).unwrap(),
		);
		self.qualified_roots.push(root);
		id
	}

	fn push_loop_header(&mut self, header: LoopHeader) -> LoopHeaderId {
		debug_assert_eq!(header.params.len(), header.initials.len());
		let id =
			LoopHeaderId::new(u32::try_from(self.loop_headers.len()).unwrap());
		self.loop_headers.push(header);
		id
	}

	fn push_scope(&mut self, scope: ItemScope) -> ItemScopeId {
		let id = ItemScopeId::new(u32::try_from(self.scopes.len()).unwrap());
		self.scopes.push(scope);
		id
	}

	fn push_type_args(&mut self, args: TypeArgs) -> TypeArgsId {
		let id =
			TypeArgsId::new(u32::try_from(self.type_arg_lists.len()).unwrap());
		self.type_arg_lists.push(args);
		id
	}

	/// Writes `items` as one list, contiguous: a list's items are all parsed
	/// before it is written, so a nested list never lands inside it.
	fn push_list<T: BuildVec>(
		&mut self,
		items: impl IntoIterator<Item = T>,
	) -> List<T> {
		let store = T::vec_mut(self);
		let start = u32::try_from(store.len()).unwrap();
		store.extend(items);
		let len = u32::try_from(store.len()).unwrap() - start;
		List {
			start,
			len,
			of: PhantomData,
		}
	}

	/// [`AstBuilder::push_list`], for nodes kept with their spans.
	/// The items of a file or a module's block, each with what is written
	/// before it.
	fn push_items(
		&mut self,
		nodes: impl IntoIterator<
			Item = Spanned<ItemNode>,
			IntoIter: ExactSizeIterator,
		>,
	) -> List<Item> {
		let start = u32::try_from(self.items.kinds.len()).unwrap();
		self.items.extend(nodes);
		let len = u32::try_from(self.items.kinds.len()).unwrap() - start;
		List {
			start,
			len,
			of: PhantomData,
		}
	}

	fn push_nodes<T: BuildColumn>(
		&mut self,
		nodes: impl IntoIterator<Item = Spanned<T>>,
	) -> List<T> {
		let column = T::column_mut(self);
		let start = u32::try_from(column.kinds.len()).unwrap();
		for node in nodes {
			column.push(node.inner, node.span);
		}
		let len = u32::try_from(column.kinds.len()).unwrap() - start;
		List {
			start,
			len,
			of: PhantomData,
		}
	}

	/// One node of a column addressed on its own, outside any list (a
	/// `use` tree's rest).
	fn push_node<T: Identified + BuildColumn>(
		&mut self,
		node: T,
		span: TextSpan,
	) -> T::Id {
		T::id(T::column_mut(self).push(node, span))
	}
}

impl AST {
	pub fn ty(&self, id: TypeId) -> TypeExpression {
		self.types.kinds[usize::from(id)]
	}

	pub fn type_span(&self, id: TypeId) -> TextSpan {
		self.types.spans[usize::from(id)]
	}

	pub fn constant(&self, id: ConstId) -> ConstArgument {
		self.consts.kinds[usize::from(id)]
	}

	pub fn const_span(&self, id: ConstId) -> TextSpan {
		self.consts.spans[usize::from(id)]
	}

	pub fn bound(&self, id: BoundId) -> BoundExpression {
		self.bounds.kinds[usize::from(id)]
	}

	pub fn bound_span(&self, id: BoundId) -> TextSpan {
		self.bounds.spans[usize::from(id)]
	}

	pub fn pattern(&self, id: PatId) -> Pattern {
		self.patterns.kinds[usize::from(id)]
	}

	pub fn pattern_span(&self, id: PatId) -> TextSpan {
		self.patterns.spans[usize::from(id)]
	}

	/// The modifier of a binding pattern, where it is written: the pattern
	/// starts at it. `None` for any other pattern.
	pub fn pattern_modifier(&self, id: PatId) -> BindingModifier {
		let Pattern::Binding { modifier, .. } = self.pattern(id) else {
			return BindingModifier::None;
		};
		let start = self.pattern_span(id).start;
		match modifier {
			ModifierKind::None => BindingModifier::None,
			ModifierKind::Mut => BindingModifier::Mut(start),
			ModifierKind::Shared => BindingModifier::Shared(start),
			ModifierKind::Exclusive => BindingModifier::Exclusive(
				TextSpan::new(start, start + "&mut".len() as u32),
			),
		}
	}

	/// The `mut` of a binding written with one.
	pub fn pattern_mut_span(&self, id: PatId) -> Option<TextSpan> {
		self.pattern_modifier(id).mut_span()
	}

	pub fn expr(&self, id: ExprId) -> Expression {
		self.exprs.kinds[usize::from(id)]
	}

	pub fn expr_span(&self, id: ExprId) -> TextSpan {
		self.exprs.spans[usize::from(id)]
	}

	pub fn statement(&self, id: StmtId) -> Statement {
		self.stmts.kinds[usize::from(id)]
	}

	/// A branch's span: its braces, or its expression's.
	pub fn branch_span(&self, branch: Branch) -> TextSpan {
		match branch {
			Branch::Block(block) => self.block_span(block),
			Branch::Expression(expr) => self.expr_span(expr),
		}
	}

	pub fn statement_span(&self, id: StmtId) -> TextSpan {
		self.stmts.spans[usize::from(id)]
	}

	pub fn block(&self, id: BlockId) -> Block {
		self.blocks.kinds[usize::from(id)]
	}

	/// A block's span, its braces; a block with none written (an `if`
	/// labelled by mistake, read as the block around it) spans its tail.
	pub fn block_span(&self, id: BlockId) -> TextSpan {
		self.blocks.spans[usize::from(id)]
	}

	pub fn segment(&self, id: SegmentId) -> PathSegment {
		self.segments[usize::from(id)]
	}

	/// Where a unary or binary expression's operator is written.
	pub fn operator_span(&self, id: ExprId) -> TextSpan {
		let (start, text) = match self.expr(id) {
			Expression::Unary { operator, .. } => {
				(self.expr_span(id).start, operator.as_str())
			}
			Expression::Binary {
				operator,
				operator_start,
				..
			} => (operator_start, operator.as_str()),
			_ => unreachable!("only an operator expression has an operator"),
		};
		TextSpan::new(start, start + text.len() as u32)
	}

	/// The argument list `arguments` of a call.
	pub fn argument_list(&self, arguments: ExprId) -> ArgumentList<'_> {
		match self.expr(arguments) {
			Expression::Tuple { elements } => {
				ArgumentList::Positional(self.list(elements))
			}
			Expression::NamedList { arguments } => {
				ArgumentList::Named(arguments)
			}
			_ => unreachable!("an argument list is a tuple or a named list"),
		}
	}

	/// Where a call's argument list is written, including its delimiters.
	pub fn arguments_span(&self, arguments: ExprId) -> TextSpan {
		self.expr_span(arguments)
	}

	pub fn qualified_root(&self, id: QualifiedRootId) -> QualifiedPathRoot {
		self.qualified_roots[usize::from(id)]
	}

	pub fn loop_header(&self, id: LoopHeaderId) -> LoopHeader {
		self.loop_headers[usize::from(id)]
	}

	pub fn list<T: Listed>(&self, list: List<T>) -> &[T] {
		&T::store(self)[list.range()]
	}

	/// A list's items, each with its span.
	pub fn spanned<'a, T: InColumn + Copy + 'a>(
		&'a self,
		list: List<T>,
	) -> impl ExactSizeIterator<Item = Spanned<T>> + 'a {
		let range = list.range();
		T::store(self)[range.clone()]
			.iter()
			.zip(&T::spans(self)[range])
			.map(|(&inner, &span)| Spanned { inner, span })
	}

	/// The spans of a list's items, in the list's order.
	pub fn spans<T: InColumn>(&self, list: List<T>) -> &[TextSpan] {
		&T::spans(self)[list.range()]
	}

	/// A list's items by id.
	pub fn ids<T: Identified>(
		&self,
		list: List<T>,
	) -> impl ExactSizeIterator<Item = T::Id> + use<T> {
		(list.start..list.start + list.len).map(T::id)
	}

	pub fn item(&self, id: ItemId) -> Item {
		self.items.kinds[usize::from(id)]
	}

	pub fn item_span(&self, id: ItemId) -> TextSpan {
		self.items.spans[usize::from(id)]
	}

	/// What is written before the item: its attributes and its `pub`.
	pub fn item_prefix(&self, id: ItemId) -> ItemPrefix {
		self.items.prefixes[usize::from(id)]
	}

	/// The scope the item's header opens, if it writes `<...>` or
	/// `where (...)`.
	pub fn item_scope(&self, id: ItemId) -> Option<ItemScope> {
		self.item_prefix(id)
			.scope
			.map(|scope| self.scopes[usize::from(scope)])
	}

	/// What `id` names.
	pub fn scope(&self, id: ItemScopeId) -> ItemScope {
		self.scopes[usize::from(id)]
	}

	/// The item's generic parameters: none if it writes no `<...>`.
	pub fn generic_params(&self, id: ItemId) -> List<GenericParam> {
		self.item_scope(id)
			.and_then(|scope| scope.params)
			.map_or(List::EMPTY, |params| params.list)
	}

	pub fn enum_variant(&self, id: EnumVariantId) -> EnumVariant {
		self.enum_variants.kinds[usize::from(id)]
	}

	pub fn import_entry(&self, id: ImportEntryId) -> ImportEntry {
		self.import_entries.kinds[usize::from(id)]
	}

	pub fn use_tree(&self, id: UseTreeId) -> UseTree {
		self.use_trees.kinds[usize::from(id)]
	}

	pub fn use_tree_span(&self, id: UseTreeId) -> TextSpan {
		self.use_trees.spans[usize::from(id)]
	}

	pub fn generic_argument_span(&self, argument: GenericArgument) -> TextSpan {
		match argument {
			GenericArgument::Type(ty) => self.type_span(ty),
			GenericArgument::Const(constant) => self.const_span(constant),
		}
	}

	pub fn type_args(&self, id: TypeArgsId) -> TypeArgs {
		self.type_arg_lists[usize::from(id)]
	}

	/// The type arguments written on `segment`, if it writes a list.
	pub fn segment_type_args(&self, segment: &PathSegment) -> Option<TypeArgs> {
		segment.type_args.map(|id| self.type_args(id))
	}

	/// The arguments `segment` writes, none when it writes no list.
	pub fn type_arg_values(
		&self,
		segment: &PathSegment,
	) -> List<GenericArgument> {
		self.segment_type_args(segment)
			.map_or(List::EMPTY, |args| args.values)
	}

	/// Where `segment` is written, from its name to the end of its type
	/// argument list.
	pub fn segment_span(&self, segment: &PathSegment) -> TextSpan {
		let end = self
			.segment_type_args(segment)
			.map_or(segment.ident.span.end, |args| args.span.end);
		TextSpan::new(segment.ident.span.start, end)
	}

	/// Where a segment's type arguments are written, from the first to the
	/// last; the list itself when it writes none, and empty at the end of
	/// the segment's name when it writes no list.
	pub fn type_args_span(&self, segment: &PathSegment) -> TextSpan {
		let Some(args) = self.segment_type_args(segment) else {
			return TextSpan::new(
				segment.ident.span.end,
				segment.ident.span.end,
			);
		};
		let values = self.list(args.values);
		let (Some(&first), Some(&last)) = (values.first(), values.last())
		else {
			return args.span;
		};
		let start = match args.labels {
			Some(labels) => self.list(labels)[0].span.start,
			None => self.generic_argument_span(first).start,
		};
		TextSpan::new(start, self.generic_argument_span(last).end)
	}

	/// Whether the named argument at `at` in `args` is a shorthand (`T` for
	/// `T = T`, or `x` for `x: x`): its value is written over its label's
	/// span, the one name standing for both. `false` for a positional
	/// argument.
	pub fn is_shorthand(&self, args: impl NamedArgs, at: usize) -> bool {
		args.labels().is_some_and(|labels| {
			self.list(labels)[at].span == args.value_span(self, at)
		})
	}

	/// The span of a non-empty path, from its first segment's name to its
	/// last's, not including trailing type arguments.
	pub fn path_span(segments: &[PathSegment]) -> TextSpan {
		TextSpan::new(
			segments.first().unwrap().ident.span.start,
			segments.last().unwrap().ident.span.end,
		)
	}
}
