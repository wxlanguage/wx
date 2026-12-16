use codespan_reporting::diagnostic::Diagnostic;
use indoc::indoc;

use super::lexer::*;
use super::parser::*;
use super::printer::Printer;
use super::*;
use crate::diagnostics::DiagnosticCode;
use crate::testing::DiagnosticView;
use crate::vfs::{FileId, FileOrigin, Files};

/// A single parsed file, kept together with the [`Files`] its spans point
/// into so diagnostics can be rendered with source context.
///
/// Parser tests deliberately skip the package machinery — no core, no
/// `CompilationUnit` — because nothing here needs it, and every extra stage
/// would be another way for a test to fail for reasons it is not about.
struct TestCase {
	strings: StringInterner,
	files: Files,
	file_id: FileId,
	ast: AST,
	diagnostics: Vec<Diagnostic<FileId>>,
}

impl TestCase {
	fn new(source: &str) -> Self {
		// Keywords pre-interned, as every compilation's interner is: the
		// parser names some by `Keyword::symbol` (`self` alone is `self:
		// Self`).
		let mut strings = Keyword::create_interner();
		let mut files = Files::new();
		let file_id = files
			.add("main.wx".to_string(), source.to_string(), FileOrigin::Local)
			.unwrap();
		let parsed = Parser::parse(source, &mut strings);
		TestCase {
			strings,
			files,
			file_id,
			ast: parsed.ast,
			diagnostics: parsed
				.diagnostics
				.into_iter()
				.map(|diagnostic| diagnostic.diagnostic(file_id, source))
				.collect(),
		}
	}

	/// Everything the parser reported. See [`DiagnosticView`] for the
	/// assertions; prefer them over poking at `diagnostics` directly, since
	/// they render the offending source when they fail.
	fn diagnostics(&self) -> DiagnosticView<'_> {
		DiagnosticView::new("parse", &self.diagnostics, &self.files)
	}

	/// Resolves an interned symbol, so assertions can name things rather than
	/// compare opaque `SymbolU32` integers.
	fn name(&self, symbol: SymbolU32) -> &str {
		self.strings
			.resolve(symbol)
			.expect("symbol was interned by this parse")
	}

	/// The header of the function item at `index`.
	/// The generic parameters item `index` declares.
	fn generic_params(&self, index: usize) -> List<GenericParam> {
		self.ast
			.generic_params(self.ast.ids(self.ast.root).nth(index).unwrap())
	}

	fn function_header(&self, index: usize) -> &FunctionHeader {
		let Item::Function { header, .. } = self.item(index) else {
			panic!(
				"item {index} is {}, not a function",
				item_kind(self.item(index))
			)
		};

		header
	}

	/// The printer over this file's tree.
	fn printer(&self) -> Printer<'_> {
		let source = &self.files.get(self.file_id).unwrap().source;
		Printer::new(&self.ast, &self.strings, source)
	}

	/// An expression on one line, as an S-expression: `a + b * c` is
	/// `(+ a (* b c))`.
	///
	/// Precedence and associativity are claims about *tree shape*, and a
	/// nest of `matches!` states that shape far less clearly than the shape
	/// itself does.
	fn shape(&self, expr: ExprId) -> String {
		self.printer().expr(expr).flat()
	}

	/// A pattern on one line, naming every node, so what each term is
	/// shows: a binding is `x`, a constant `(const x)`.
	fn pattern(&self, pattern: PatId) -> String {
		self.printer().pattern(pattern).flat()
	}

	/// The whole file, one item to a paragraph, as a snapshot shows it.
	fn tree(&self) -> String {
		let items = self.printer().file();
		let items = items.iter().map(|item| item.pretty(80));
		items.collect::<Vec<_>>().join("\n\n") + "\n"
	}

	/// Every `local` pattern in function `index`, rendered.
	fn local_patterns(&self, index: usize) -> Vec<String> {
		self.function_block(index)
			.iter()
			.filter_map(|entry| match *entry {
				Entry::Statement(Statement::LocalDefinition {
					pattern,
					..
				}) => Some(self.pattern(pattern)),
				_ => None,
			})
			.collect()
	}

	/// Every arm pattern of the match that is function `index`'s first
	/// statement, rendered.
	fn arm_patterns(&self, index: usize) -> Vec<String> {
		let Expression::Match { arms, .. } =
			self.statement_expression(&self.function_block(index), 0)
		else {
			panic!("expected a match")
		};
		self.ast
			.list(arms)
			.iter()
			.map(|arm| self.pattern(arm.pattern))
			.collect()
	}

	fn item(&self, index: usize) -> &Item {
		&self.ast.list(self.ast.root)[index]
	}

	/// Where the `pub` before item `index` starts, if one is written.
	fn item_pub_at(&self, index: usize) -> Option<TextOffset> {
		let id = self.ast.ids(self.ast.root).nth(index).unwrap();
		self.ast.item_prefix(id).pub_at
	}

	/// The attributes written before item `index`.
	fn item_attributes(&self, index: usize) -> &[Attribute] {
		let id = self.ast.ids(self.ast.root).nth(index).unwrap();
		self.ast.list(self.ast.item_prefix(id).attributes)
	}

	/// The source text item `index`'s span covers.
	fn item_source(&self, index: usize) -> &str {
		let span = self.ast.spans(self.ast.root)[index];
		let source = &self.files.get(self.file_id).unwrap().source;
		&source[u32::from(span.start) as usize..u32::from(span.end) as usize]
	}

	/// The entries of function `index`'s block; see [`TestCase::entries`].
	fn function_block(&self, index: usize) -> Vec<Entry> {
		let Item::Function {
			body: Some(block), ..
		} = self.item(index)
		else {
			panic!(
				"item {index} is {}, not a function",
				item_kind(self.item(index))
			)
		};

		self.entries(*block)
	}

	/// A block's entries as written: its statements, then its tail.
	fn entries(&self, block: BlockId) -> Vec<Entry> {
		let Block { statements, tail } = self.ast.block(block);
		let statements = self.ast.list(statements).iter();
		statements
			.map(|&statement| Entry::Statement(self.ast.statement(statement)))
			.chain(tail.map(Entry::Tail))
			.collect()
	}

	/// The expression entry `index` is, a statement's or the tail.
	fn entry_expr(&self, entries: &[Entry], index: usize) -> ExprId {
		match entries[index] {
			Entry::Statement(Statement::Expression(expr))
			| Entry::Tail(expr) => expr,
			Entry::Statement(_) => panic!("expected expression statement"),
		}
	}

	fn statement_expression(
		&self,
		entries: &[Entry],
		index: usize,
	) -> Expression {
		self.ast.expr(self.entry_expr(entries, index))
	}

	fn local_definition_value(
		&self,
		entries: &[Entry],
		index: usize,
	) -> Expression {
		self.ast.expr(self.local_value(entries, index))
	}

	/// The value of the `local` entry `index` is.
	fn local_value(&self, entries: &[Entry], index: usize) -> ExprId {
		let Entry::Statement(Statement::LocalDefinition { value, .. }) =
			entries[index]
		else {
			panic!("expected local definition")
		};
		value
	}

	fn struct_fields(&self, index: usize) -> &[StructField] {
		let Item::Struct { fields, .. } = self.item(index) else {
			panic!(
				"item {index} is {}, not a struct",
				item_kind(self.item(index))
			)
		};

		self.ast.list(*fields)
	}
}

/// Parses `expression` as the whole body of a function and renders its shape.
/// See [`TestCase::shape`].
fn shape_of(expression: &str) -> String {
	let case = TestCase::new(&format!("func f() {{ {expression} }}"));
	case.diagnostics().assert_none();
	case.shape(case.entry_expr(&case.function_block(0), 0))
}

/// Names an item variant, so a failed destructure says what was actually
/// parsed instead of only what was wanted.
fn item_kind(item: &Item) -> &'static str {
	match item {
		Item::Function { body: Some(_), .. } => "a function",
		Item::Function { body: None, .. } => "a function declaration",
		Item::PackageConst { .. } => "a package constant",
		Item::PackageType { .. } => "a package type",
		Item::Global { .. } => "a global",
		Item::Export { .. } => "an export",
		Item::ExportBlock { .. } => "an export block",
		Item::Import { .. } => "an import block",
		Item::Enum { .. } => "an enum",
		Item::InherentImpl { .. } => "an inherent impl",
		Item::TraitImpl { .. } => "a trait impl",
		Item::Struct { .. } => "a struct",
		Item::Memory { .. } => "a memory",
		Item::Const { .. } => "a const",
		Item::Module { .. } => "an inline module",
		Item::ModuleDeclaration { .. } => "a module declaration",
		Item::Trait { .. } => "a trait",
		Item::TypeSet { .. } => "a typeset",
		Item::Use { .. } => "a use",
		Item::TypeAlias { .. } => "a type alias",
	}
}

fn bounds(param: &GenericParam) -> Option<BoundId> {
	match *param {
		GenericParam::Type { bounds, .. } => bounds,
		GenericParam::Const { .. } => None,
	}
}

/// The type arguments of the call that statement `index` of the first
/// function is, rendered by kind: `type`, `literal` or the constant path.
fn call_type_args(case: &TestCase, index: usize) -> Vec<String> {
	let Expression::Call { callee, .. } =
		case.statement_expression(&case.function_block(0), index)
	else {
		panic!("expected a call")
	};
	let Expression::Path(segments) = case.ast.expr(callee) else {
		panic!("expected a path callee")
	};
	case.ast
		.list(case.ast.type_arg_values(&case.ast.list(segments)[0]))
		.iter()
		.map(|&arg| match arg {
			GenericArgument::Type(_) => "type".to_string(),
			GenericArgument::Const(constant) => {
				match case.ast.constant(constant) {
					ConstArgument::Literal(_) => "literal".to_string(),
					ConstArgument::Infer => "_".to_string(),
					ConstArgument::Error => "<error>".to_string(),
					ConstArgument::Named(ConstPath::Ident(name)) => {
						case.name(name).to_string()
					}
					ConstArgument::Named(ConstPath::Path(path)) => case
						.ast
						.list(path)
						.iter()
						.map(|segment| case.name(segment.ident.inner))
						.collect::<Vec<_>>()
						.join("::"),
					ConstArgument::Named(
						ConstPath::QualifiedPath { .. }
						| ConstPath::Grouped { .. },
					) => "rooted".to_string(),
				}
			}
		})
		.collect()
}

fn local_definition_pattern(entries: &[Entry], index: usize) -> PatId {
	let Entry::Statement(Statement::LocalDefinition { pattern, .. }) =
		entries[index]
	else {
		panic!("expected local definition")
	};
	pattern
}

/// An entry of a block, as written: a statement, or its tail.
#[derive(Clone, Copy)]
enum Entry {
	Statement(Statement),
	Tail(ExprId),
}

// ── Top-level items ──────────────────────────────────────────────────────────

#[test]
fn test_top_level_items() {
	// Every item form, and a body using every kind of statement, so the
	// snapshot shows how each one parses.
	let case = TestCase::new(indoc! {r#"
        #[inline]
        pub func add<T: Add + Copy, const N: u32>(a: T, mut b: T, d: u8, c: u16) -> T {
            local x: i32 = 1;
            local (p, mut q) = pair;
            local Point{ x, y as py, .. } = point;
            f(a, (b: u8));
            g{ value = 1, x };
            point.inner.&.*[0] = [0; 4];
            local items = [1, 2, -3];
            local text = "hi\n";
            local letter = 'a';
            local ratio = 1.5;
            local call = Wrap::<u8>::new(x).get::<T>();
            local qualified = <T as Shape>::SIDES + <heap::*[u8]>::len(s);
            if (a < b) { return a; } else if (c) { x } else { _ = y; }
            block :outer {
                loop :inner {
                    match (n) {
                        0 | 1 => break :outer x,
                        const MAX => continue :inner,
                        Pair(a, ..) => { f(a) },
                        _ => break,
                    }
                }
            }
            a + b * 2
        }
        func declared(a: heap::*[u8]) -> !;
        #[intrinsic]
        pub func clz(value: u32) -> u32;
        package const SIZE: u32;
        pub package type Pointer<M>;
        #[memory_limits{ min_pages = 1, max_pages = 10 }]
        memory heap: u32;
        global mut counter: i32 = 0;
        const MAX: i32 = 100;
        struct Point(pub x: i32, y: i32);
        pub struct Pair<T>(a: T, pub mut flag: u8);
        enum Color(value: u8) { Red, Green = 1, Blue }
        import "env" as env {
            "Log": func log(message: heap::*[u8]);
            global mut ticks: u64;
            memory shared: u32;
            pub use super::Point;
        }
        export { add, MAX as "max" }
        export counter;
        mod inner { pub struct Unit(); }
        mod outer;
        pub use package("math") as math;
        trait Shape: Display + Memory::{ Size == u32 } {
            type Size: PointerSize;
            type Default = u32;
            const SIDES: u32;
            const CORNERS: u32 = 4;
            func area(self: Self) -> f32;
            func double(self: Self) -> f32 { self.area() * 2.0 }
        }
        impl<T> Pair<T> {
            pub const ZERO: u8 = 0;
            pub func first(self: Self) -> T { local Pair(a, _) = self; a }
        }
        impl Point: Shape {
            type Size = u32;
            const SIDES: u32 = 4;
            func area(self: Self) -> f32 { 1.0 }
        }
        pub typeset Int: Copy { u8, u16, u32 }
        use math::{add as plus, trig::*};
        type Bytes<M: Memory> = M::*[u8; 4];
        type Callback = func(x: u32, u8) -> (u32, u64);
    "#});
	case.diagnostics().assert_none();
	insta::assert_snapshot!(case.tree());
}

#[test]
fn test_enum_repr_after_name() {
	let case = TestCase::new(indoc! {"
        enum Status(value: i32) {
            Foo,
            Bar,
        }
    "});

	case.diagnostics().assert_none();

	let Item::Enum {
		repr,
		name,
		variants,
		..
	} = case.item(0)
	else {
		panic!("expected enum item")
	};

	assert_eq!(case.strings.resolve(name.inner), Some("Status"));
	assert!(matches!(
		case.ast.list(*repr).first().map(|repr| case.ast.ty(repr.ty.unwrap())),
		Some(TypeExpression::Ident(name))
			if case.strings.resolve(name) == Some("i32")
	));
	assert_eq!(variants.len(), 2);
}

#[test]
fn test_function_mut_param() {
	// mut on a parameter; mut local with compound assignment
	let source = indoc! {"
        func sum_down(mut n: i32) -> i32 {
            local mut acc: i32 = 0;
            acc += n;
            acc
        }
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();

	let param = &case.ast.list(case.function_header(0).params)[0];
	let Binding { modifier, name } = param.binding;
	assert_eq!(case.name(name.inner), "n");
	assert!(
		modifier.mut_span().is_some(),
		"`mut n` should record a mut span"
	);

	// `mut` on a local lives on its binding pattern, not on the statement
	let statements = case.function_block(0);
	let pattern = local_definition_pattern(&statements, 0);
	let Pattern::Binding { name, .. } = case.ast.pattern(pattern) else {
		panic!("expected a binding pattern")
	};
	assert_eq!(case.name(name.inner), "acc");
	assert_eq!(
		case.ast
			.pattern_mut_span(pattern)
			.map(std::ops::Range::from),
		Some(source.find("mut acc").unwrap()..source.find(" acc").unwrap()),
		"`local mut acc` should record its `mut`"
	);
}

#[test]
fn test_fn_pointer_param() {
	// func(…) -> … as a parameter type
	let case = TestCase::new(indoc! {"
        func apply(f: func(i32) -> i32, x: i32) -> i32 {
            f(x)
        }
    "});
	case.diagnostics().assert_none();

	let param = &case.ast.list(case.function_header(0).params)[0];
	let ty = case.ast.ty(param.ty.unwrap());
	let TypeExpression::Function { params, result, .. } = ty else {
		panic!("expected a function type, got {ty:?}")
	};
	assert_eq!(params.len(), 1);
	assert!(result.is_some(), "`-> i32` should be recorded");
}

/// What the pointer type `ty` points at.
fn pointee(ast: &AST, ty: TypeExpression) -> TypeExpression {
	let TypeExpression::Pointer { inner, .. } = ty else {
		panic!("expected a pointer type, got {ty:?}")
	};
	ast.ty(inner)
}

#[test]
fn a_slice_is_a_type_of_its_own() {
	let case = TestCase::new("const S: [u8; 5] = \"hello\"; type T = [u32];");
	case.diagnostics().assert_none();
	let Item::Const { ty: Some(ty), .. } = case.item(0) else {
		panic!("expected a constant")
	};
	assert!(matches!(case.ast.ty(*ty), TypeExpression::Array { .. }));
	let Item::TypeAlias {
		body: Some(body), ..
	} = case.item(1)
	else {
		panic!("expected a type alias")
	};
	assert!(matches!(case.ast.ty(*body), TypeExpression::Slice { .. }));
}

/// The type each `type` alias of `case` stands for, printed.
fn alias_bodies(case: &TestCase) -> Vec<String> {
	case.ast
		.ids(case.ast.root)
		.filter_map(|item| match case.ast.item(item) {
			Item::TypeAlias {
				body: Some(body), ..
			} => Some(case.printer().ty(body)),
			_ => None,
		})
		.collect()
}

#[test]
fn a_borrow_type_names_its_origin_place_in_braces() {
	let case = TestCase::new(indoc! {"
        type A = &{p} u8;
        type B = &mut{p.a.b} heap::*u8;
        type C = &{self};
        type D = &{_};
        type E = Encoder<&mut{buf}, u8>;
        type F = &{a} &{b} u8;
        type G = & mut { p . a }u32;
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		alias_bodies(&case),
		[
			"&{p} u8",
			"&mut{p.a.b} heap::*u8",
			"&{self}",
			"&{_}",
			"Encoder<&mut{buf}, u8>",
			"&{a} &{b} u8",
			"&mut{p.a} u32",
		]
	);
	let Item::TypeAlias {
		body: Some(body), ..
	} = case.item(1)
	else {
		panic!("expected a type alias")
	};
	let TypeExpression::Borrow { mode, origin, .. } = case.ast.ty(*body) else {
		panic!("expected a borrow type")
	};
	assert_eq!(mode, BorrowMode::Exclusive);
	let origin = case.ast.list(origin);
	assert_eq!(
		origin
			.iter()
			.map(|n| case.name(n.inner))
			.collect::<Vec<_>>(),
		["p", "a", "b"]
	);
	// Each name keeps its own span, for diagnostics about one step.
	let source = &case.files.get(case.file_id).unwrap().source;
	assert_eq!(origin[2].span.extract_str(source), "b");
}

#[test]
fn a_borrow_type_without_content_ends_where_no_type_starts() {
	let case = TestCase::new(indoc! {"
        func f(&p: Pair) -> &{p} { p }
        func g<T>(&p: T) -> &{p} where (T: Eq) { p }
        func h(&p: Pair) -> &{p} Pair { p }
    "});
	case.diagnostics().assert_none();
	let results = (0..3)
		.map(|at| case.printer().ty(case.function_header(at).result.unwrap()))
		.collect::<Vec<_>>();
	assert_eq!(results, ["&{p}", "&{p}", "&{p} Pair"]);
}

#[test]
fn a_borrow_origin_is_names_only() {
	// A malformed origin fails its type, and the item is skipped, as for
	// another malformed type (`[u8 x]`).
	for source in [
		"type T = &{} u8;",
		"type T = &{p.} u8;",
		"type T = &{p.*} u8;",
		"type T = &{p[0]} u8;",
		"type T = &{f(x)} u8;",
		"type T = &{a, b} u8;",
		"type T = &p u8;",
	] {
		TestCase::new(source).diagnostics().assert_codes(&[
			DiagnosticCode::UnexpectedToken,
			DiagnosticCode::InvalidItem,
		]);
	}
}

#[test]
fn test_type_expression_forms() {
	let case = TestCase::new(indoc! {"
        struct TypeForms(
            ptr: *u8,
            slice: *[u8],
            array: *[u8; 4],
            tuple: (i32, u32),
            namespaced: math::Number,
        );
    "});

	case.diagnostics().assert_none();
	let Item::Struct { fields, .. } = case.item(0) else {
		panic!("expected struct item")
	};

	assert!(matches!(
		Some(case.ast.ty(case.ast.list(*fields)[0].ty.unwrap())),
		Some(TypeExpression::Pointer { .. })
	));
	assert!(matches!(
		pointee(
			&case.ast,
			case.ast.ty(case.ast.list(*fields)[1].ty.unwrap())
		),
		TypeExpression::Slice { .. }
	));
	let TypeExpression::Array { length, .. } = pointee(
		&case.ast,
		case.ast.ty(case.ast.list(*fields)[2].ty.unwrap()),
	) else {
		panic!("expected a pointer to an array")
	};
	assert!(matches!(
		case.ast.constant(length),
		ConstArgument::Literal(Literal::Int(4))
	));
	assert!(matches!(
		Some(case.ast.ty(case.ast.list(*fields)[3].ty.unwrap())),
		Some(TypeExpression::Tuple { elements }) if elements.len() == 2
	));
	assert!(matches!(
		Some(case.ast.ty(case.ast.list(*fields)[4].ty.unwrap())),
		Some(TypeExpression::Path(p)) if p.len() == 2
	));
}

#[test]
fn test_impl() {
	// impl block with an attribute and a pub method
	let case = TestCase::new(indoc! {"
        impl i32 {
            #[inline]
            pub func double(self: Self) -> i32 {
                self * 2
            }
        }
    "});
	case.diagnostics().assert_none();

	let Item::InherentImpl { items, .. } = case.item(0) else {
		panic!("item 0 is {}, not an impl", item_kind(case.item(0)))
	};
	assert_eq!(items.len(), 1);
	let member = case.ast.ids(*items).next().unwrap();
	let Item::Function { header, .. } = case.ast.item(member) else {
		panic!("expected a method")
	};
	let ItemPrefix {
		pub_at, attributes, ..
	} = case.ast.item_prefix(member);
	assert_eq!(case.name(header.name.inner), "double");
	assert!(pub_at.is_some(), "`pub func` should record a pub span");
	assert_eq!(attributes.len(), 1);
	assert_eq!(case.name(case.ast.list(attributes)[0].name.inner), "inline");
}

#[test]
fn test_impl_trait_for_type() {
	// impl Type: Trait — trait implementation block
	let case = TestCase::new(indoc! {"
        impl Point: Drawable {
            func draw(self: Self) {
                draw_point(self.x, self.y)
            }
        }
    "});
	case.diagnostics().assert_none();

	let Item::TraitImpl {
		trait_name,
		target,
		items,
		..
	} = case.item(0)
	else {
		panic!("item 0 is {}, not a trait impl", item_kind(case.item(0)))
	};
	assert_eq!(trait_name.segments.len(), 1);
	assert_eq!(
		case.name(case.ast.list(trait_name.segments)[0].ident.inner),
		"Drawable"
	);
	assert_eq!(
		case.name(case.ast.list(target.segments)[0].ident.inner),
		"Point"
	);
	assert_eq!(items.len(), 1);
}

#[test]
fn an_impl_may_leave_out_its_block() {
	// `impl Errno: Eq;` is an impl without members, as `{}` is; it ends at
	// its header, type arguments included, and a `;` follows it.
	let case = TestCase::new(indoc! {"
        impl<T: Eq> Pair<T>: Eq;
        impl Errno;
        impl Errno: Eq {}
    "});
	case.diagnostics().assert_none();
	let Item::TraitImpl {
		open_brace, items, ..
	} = case.item(0)
	else {
		panic!("item 0 is {}, not a trait impl", item_kind(case.item(0)))
	};
	assert_eq!((*open_brace, items.len()), (None, 0));
	assert_eq!(
		case.item_source(0),
		"impl<T: Eq> Pair<T>: Eq",
		"the item ends at its trait's type arguments"
	);
	let Item::InherentImpl { open_brace, .. } = case.item(1) else {
		panic!("item 1 is {}, not an impl", item_kind(case.item(1)))
	};
	assert_eq!(*open_brace, None);
	let Item::TraitImpl { open_brace, .. } = case.item(2) else {
		panic!("item 2 is {}, not a trait impl", item_kind(case.item(2)))
	};
	assert!(open_brace.is_some());
}

#[test]
fn an_impl_header_takes_its_type_then_one_trait() {
	// `Target: Trait` is spelled like a bound, but an impl proves one trait:
	// a second one is reported at the token, as is Rust's trait-first order.
	for (source, token, saying) in [
		("impl Tr for X {}", "for", "an impl names its type first"),
		("impl X: A + B {}", "+", "an impl implements one trait"),
	] {
		let case = TestCase::new(source);
		case.diagnostics().assert_error_with(
			DiagnosticCode::UnexpectedToken,
			|diagnostic| {
				assert_eq!(diagnostic.message, saying, "{source}");
				let at = source.find(token).unwrap();
				assert_eq!(
					diagnostic.labels[0].range,
					at..at + token.len(),
					"{source}"
				);
			},
		);
	}
}

#[test]
fn members_parse_as_any_item() {
	// An impl's and a trait's members are read as items anywhere are, with
	// no rule of their own: what each body takes, and what a member must
	// write there, is checking's question.
	for source in [
		"impl P { func f(); func g() {} }",
		"impl P { const N: u32; func g() {} }",
		"impl P { type A; func g() {} }",
		"impl P { struct S(x: i32); func g() {} }",
		"trait T { const N = 1; func g(); }",
		"trait T { global G: u32 = 0; func g(); }",
		"const X: u32; func g() {}",
	] {
		let case = TestCase::new(source);
		case.diagnostics().assert_none();
		let items = match case.item(0) {
			Item::InherentImpl { items, .. } | Item::Trait { items, .. } => {
				case.ast.list(*items)
			}
			_ => case.ast.list(case.ast.root),
		};
		let Item::Function { header, .. } = items.last().unwrap() else {
			panic!("{source}: expected `g` last")
		};
		assert_eq!(case.name(header.name.inner), "g", "{source}");
	}
}

#[test]
fn an_impl_keeps_a_trait_not_written_yet() {
	// `impl Point: ` while typing: reported once, and kept as a missing name
	// over the gap where the trait goes, with the block still read.
	let source = "impl Point:  { func f() {} }";
	let case = TestCase::new(source);
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let Item::TraitImpl {
		trait_name, items, ..
	} = case.item(0)
	else {
		panic!("item 0 is {}, not a trait impl", item_kind(case.item(0)))
	};
	let segments = case.ast.list(trait_name.segments);
	assert!(segments.len() == 1 && segments[0].is_missing());
	let gap = source.find(':').unwrap() + 1..source.find('{').unwrap();
	assert_eq!(
		segments[0].ident.span,
		TextSpan::from(gap.start as u32..gap.end as u32)
	);
	assert_eq!(items.len(), 1);
}

#[test]
fn an_impl_without_a_block_wants_a_semicolon() {
	// Like any item that does not end in `}`: the next item still starts
	// without its `;`, which a module's block warns about.
	let case = TestCase::new("impl Errno: Eq\nstruct Errno(code: u16);");
	case.diagnostics().assert_none();
	assert!(matches!(case.item(1), Item::Struct { .. }));
	let case =
		TestCase::new("mod m { impl Errno: Eq\nstruct Errno(code: u16); }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingSemicolon]);
}

#[test]
fn test_function_name_cannot_be_a_keyword() {
	// A function's name is a name like any other item's: a keyword is
	// reported as reserved, once, and the rest of the function is still read.
	for source in [
		"func memory() {}",
		"func local(x: u32) -> u32 { x }",
		"trait T { func loop(self: Self); }",
		"impl P { func match() {} }",
		"import \"env\" as env { func global(); }",
	] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
	}
}

#[test]
fn test_impl_placeholder_is_rejected_by_parser() {
	let case = TestCase::new("impl _ {}");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
}

#[test]
fn test_impl_target_must_be_a_path() {
	let case = TestCase::new("impl (Point) {}");
	assert_eq!(
		case.diagnostics[0].code.as_deref(),
		Some(DiagnosticCode::UnexpectedToken.code())
	);
}

#[test]
fn test_typeset_member_must_be_a_path() {
	let case = TestCase::new("typeset Bad { (i32, i32) }");
	assert_eq!(
		case.diagnostics[0].code.as_deref(),
		Some(DiagnosticCode::UnexpectedToken.code())
	);
}

#[test]
fn test_trait_items() {
	let case = TestCase::new(indoc! {"
        trait Widget: Drawable + Sized {
            const SIZE: u32;

            func render(self: Self);

            #[inline]
            func grow(self: Self, delta: u32) -> u32 {
                delta
            }
        }
    "});
	case.diagnostics().assert_none();

	let Item::Trait {
		name,
		supertraits,
		items,
		..
	} = case.item(0)
	else {
		panic!("item 0 is {}, not a trait", item_kind(case.item(0)))
	};
	assert_eq!(case.name(name.inner), "Widget");
	assert!(
		supertraits.is_some(),
		"`: Drawable + Sized` should be recorded"
	);
	assert_eq!(items.len(), 3);

	let Item::Const { name, .. } = &case.ast.list(*items)[0] else {
		panic!("expected an associated const")
	};
	assert_eq!(case.name(name.inner), "SIZE");

	// `render` is abstract, `grow` carries a default body
	// `render` is a declaration, which impls provide
	let Item::Function { header, body: None } = &case.ast.list(*items)[1]
	else {
		panic!("`func render(self: Self);` has no default body")
	};
	assert_eq!(case.name(header.name.inner), "render");

	let grow = case.ast.ids(*items).nth(2).unwrap();
	let Item::Function {
		header,
		body: Some(_),
	} = case.ast.item(grow)
	else {
		panic!("`grow` has a default body")
	};
	assert_eq!(case.name(header.name.inner), "grow");
	assert_eq!(case.ast.item_prefix(grow).attributes.len(), 1);
}

/// The `pub` has to survive parsing even where it is an error, or the
/// formatter — which rebuilds source from the AST alone — deletes it.
#[test]
fn test_pub_on_impl_assoc_type_is_recorded() {
	let case = TestCase::new(indoc! {"
        impl Button: Widget {
            pub type Assoc = u32;
        }
    "});

	let Item::TraitImpl { items, .. } = case.item(0) else {
		panic!("expected trait impl item")
	};
	let member = case.ast.ids(*items).next().unwrap();
	assert!(matches!(case.ast.item(member), Item::TypeAlias { .. }));
	assert!(case.ast.item_prefix(member).pub_at.is_some());
}

#[test]
fn test_pub_memory_and_global_record_pub() {
	let case = TestCase::new(indoc! {"
        pub memory MEM: u32;
        pub global mut G: u32 = 0;
        memory PRIVATE: u32;
    "});

	case.diagnostics().assert_none();
	assert!(
		matches!(case.item(0), Item::Memory { .. }),
		"item 0 is {}, not a memory",
		item_kind(case.item(0))
	);
	assert!(case.item_pub_at(0).is_some());
	assert!(
		matches!(case.item(1), Item::Global { .. }),
		"item 1 is {}, not a global",
		item_kind(case.item(1))
	);
	assert!(case.item_pub_at(1).is_some());
	assert!(
		matches!(case.item(2), Item::Memory { .. }),
		"item 2 is {}, not a memory",
		item_kind(case.item(2))
	);
	assert!(case.item_pub_at(2).is_none());
}

#[test]
fn test_pub_import_records_pub() {
	let case = TestCase::new(indoc! {r#"
        pub import "env" as public_env {
            func ping();
        }
        import "env" as private_env {
            func secret();
        }
    "#});

	case.diagnostics().assert_none();
	assert!(
		matches!(case.item(0), Item::Import { .. }),
		"item 0 is {}, not an import block",
		item_kind(case.item(0))
	);
	assert!(case.item_pub_at(0).is_some());
	assert!(
		matches!(case.item(1), Item::Import { .. }),
		"item 1 is {}, not an import block",
		item_kind(case.item(1))
	);
	assert!(case.item_pub_at(1).is_none());
}

#[test]
fn test_bare_glob_with_no_path_reports_unexpected_token() {
	// `*` needs at least one namespace segment before it — `parse_use_tree`
	// always parses an identifier first, so a lone `*` right after `use`
	// (or `pub use`) is a plain parse error, not a valid "glob the current
	// scope" form.
	let case = TestCase::new(indoc! {"
        use *;
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
}

#[test]
fn test_pub_use_reexports_without_diagnostic() {
	let case = TestCase::new(indoc! {"
        pub use foo::*;
    "});

	case.diagnostics().assert_none();
	assert!(
		matches!(case.item(0), Item::Use { .. }),
		"expected use item"
	);
	assert!(case.item_pub_at(0).is_some());
}

/// Every `use` form the grammar accepts, in one snapshot — the tree shape
/// is the part worth pinning, since resolution reads it structurally.
#[test]
fn test_use_tree_forms() {
	let case = TestCase::new(indoc! {"
        use math::*;
        use math::add;
        use math::add as plus;
        use math::{add, sub};
        use math::{trig::{sin, cos}, ops::*};
        use a::b::c::d;
    "});

	case.diagnostics().assert_none();
	insta::assert_snapshot!(case.tree());
}

#[test]
fn test_export_alias() {
	let case = TestCase::new(indoc! {"
        func add(a: i32, b: i32) -> i32 { a + b }
        export { add as \"wasm_add\" }
    "});
	case.diagnostics().assert_none();

	let Item::ExportBlock { entries, .. } = case.item(1) else {
		panic!("item 1 is {}, not an export block", item_kind(case.item(1)))
	};
	assert_eq!(entries.len(), 1);
	let entry = &case.ast.list(*entries)[0];
	assert_eq!(case.name(entry.name.inner), "add");
	let alias = entry
		.alias
		.expect("`as \"wasm_add\"` should record an alias");
	assert_eq!(
		alias.extract_str(&case.files.get(case.file_id).unwrap().source),
		r#""wasm_add""#
	);
}

#[test]
fn single_exports_preserve_raw_aliases_and_use_item_separators() {
	let source = indoc! {"
        export foo
        export foo;
        export foo as \"line\\n\"
        export foo as \"line\\n\";

        func foo() {
        }
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	assert_eq!(case.ast.root.len(), 5);
	assert!(case.strings.get("line\n").is_none());

	for (index, item) in case.ast.spanned(case.ast.root).take(4).enumerate() {
		let Item::Export { entry, .. } = item.inner else {
			panic!("expected single export");
		};
		assert_eq!(case.name(entry.name.inner), "foo");
		if index < 2 {
			assert!(entry.alias.is_none());
			assert_eq!(entry.span().extract_str(source), "foo");
			assert_eq!(item.span.extract_str(source), "export foo");
		} else {
			assert_eq!(entry.alias.unwrap().extract_str(source), "\"line\\n\"");
			assert_eq!(entry.span().extract_str(source), "foo as \"line\\n\"");
			assert_eq!(
				item.span.extract_str(source),
				"export foo as \"line\\n\""
			);
		}
	}
	assert!(matches!(case.item(4), Item::Function { .. }));
}

// ── Expressions ──────────────────────────────────────────────────────────────

#[test]
fn test_literals() {
	// float, char, and string literals (int is covered everywhere else)
	let case = TestCase::new(indoc! {"
        func f() {
            local a = 2.75;
            local b = 'z';
            local c = \"hello\";
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);

	assert!(
		matches!(
			case.local_definition_value(&statements, 0),
			Expression::Float
		),
		"expected a float literal"
	);
	// Literal contents are recovered from spans and interpreted in TIR.
	assert!(matches!(
		case.local_definition_value(&statements, 1),
		Expression::Char
	));
	assert!(matches!(
		case.local_definition_value(&statements, 2),
		Expression::String
	));
}

#[test]
fn test_if_else() {
	let case = TestCase::new(indoc! {"
        func sign(x: i32) -> i32 {
            if (x > 0) {
                1
            } else {
                0
            }
        }
    "});
	case.diagnostics().assert_none();

	let statements = case.function_block(0);
	let Expression::IfElse {
		condition,
		then_block,
		else_block,
	} = case.statement_expression(&statements, 0)
	else {
		panic!("expected an if/else")
	};
	assert!(matches!(case.ast.expr(condition), Expression::Tuple { .. }));
	assert_eq!(case.shape(condition), "(tuple (> x 0))");
	assert_eq!(case.entries(then_block).len(), 1);
	// `else if` nests an `if` in the else position; the checker and lowering
	// both expect either a block or a nested `if` there.
	let else_block = else_block.expect("`else` should be recorded");
	assert!(matches!(else_block, Branch::Block(_)));
}

#[test]
fn test_else_if_nests_an_if_in_the_else_position() {
	let case = TestCase::new(indoc! {"
        func sign(x: i32) -> i32 {
            if (x > 0) { 1 }
            else if (x < 0) { -1 }
            else { 0 }
        }
    "});
	case.diagnostics().assert_none();

	let statements = case.function_block(0);
	let Expression::IfElse { else_block, .. } =
		case.statement_expression(&statements, 0)
	else {
		panic!("expected an if/else")
	};
	let Some(Branch::Expression(else_if)) = else_block else {
		panic!("expected the else position to hold a nested if")
	};
	let Expression::IfElse { else_block, .. } = case.ast.expr(else_if) else {
		panic!("expected the else position to hold a nested if")
	};
	assert!(
		matches!(else_block, Some(Branch::Block(_))),
		"the nested if's own else must still be a block"
	);
}

#[test]
fn control_flow_subjects_are_ordinary_tuple_expressions() {
	for (source, expected) in [
		("if (ready: Bool) {}", "(if (tuple (: ready Bool)) (block))"),
		("if () {}", "(if (tuple) (block))"),
		("if (a, b) {}", "(if (tuple a b) (block))"),
		(
			"match (value: Ordering) {}",
			"(match (tuple (: value Ordering)))",
		),
		("match (a, b) {}", "(match (tuple a b))"),
		(
			"if (valid{ value }) { work(); }",
			"(if (tuple (call valid (named value))) (block (; (call work))))",
		),
		(
			"match (Point{ x, y }.classify()) { _ => 0 }",
			"(match (tuple (call (. (call Point (named x y)) classify))) (=> _ 0))",
		),
	] {
		assert_eq!(shape_of(source), expected, "{source}");
	}
}

#[test]
fn control_flow_subjects_require_written_parentheses() {
	for body in ["if ready {}", "match value {}", "if { ready } {}"] {
		TestCase::new(&format!("func f() {{ {body} }}"))
			.diagnostics()
			.assert_error_saying("expected `(`");
	}
}

#[test]
fn named_calls_are_postfix_expressions_not_block_like_statements() {
	for (source, expected) in [
		("Point{ x, y }", "(call Point (named x y))"),
		("Point { x, y }", "(call Point (named x y))"),
		(
			"Point{ x, y }.translate{ dx, dy }.x",
			"(. (call (. (call Point (named x y)) translate) (named dx dy)) x)",
		),
		(
			"factory(){ value }[0]",
			"(index (call (call factory) (named value)) 0)",
		),
		("add{ a, b } * 2", "(* (call add (named a b)) 2)"),
		(
			"outer{ inner = Point{ x, y } }",
			"(call outer (named (inner (call Point (named x y)))))",
		),
	] {
		assert_eq!(shape_of(source), expected, "{source}");
	}
	let case = TestCase::new("func f() { Point{ x, y }; next(); }");
	case.diagnostics().assert_none();
	let entries = case.function_block(0);
	assert_eq!(entries.len(), 2);
	assert!(!case.statement_expression(&entries, 0).is_block_like());
}

#[test]
fn branch_operands_share_ordinary_expression_parsing() {
	for keyword in ["return", "break", "continue"] {
		for (operand, expected) in [
			("", ""),
			("x + 1", " (+ x 1)"),
			("(x + 1) * 2", " (* (tuple (+ x 1)) 2)"),
			("(a, b)", " (tuple a b)"),
			("{ a, b }", " (named a b)"),
		] {
			assert_eq!(
				shape_of(&format!("{keyword} {operand}")),
				format!("({keyword}{expected})"),
			);
		}
	}
}

#[test]
fn test_match_int_literal_patterns() {
	let case = TestCase::new(indoc! {"
        func sign(x: i32) -> i32 {
            match (x) {
                0 => { 0 },
                1 | 2 => { 1 },
                _ => { -1 },
            }
        }
    "});
	case.diagnostics().assert_none();

	let statements = case.function_block(0);
	let Expression::Match { scrutinee, .. } =
		case.statement_expression(&statements, 0)
	else {
		panic!("expected a match")
	};
	assert_eq!(case.shape(scrutinee), "(tuple x)");
	assert_eq!(case.arm_patterns(0), ["0", "(| 1 2)", "_"]);
}

#[test]
fn test_match_arm_bodies_may_be_expressions_or_blocks() {
	let case = TestCase::new(indoc! {"
        func f(x: i32) -> i32 {
            match (x) {
                0 => 10,
                1 => { local y: i32 = 20; y },
                _ => x + 1,
            }
        }
    "});
	case.diagnostics().assert_none();

	let Expression::Match { arms, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a match")
	};
	let body = |at: usize| case.ast.list(arms)[at].body;
	let expression = |at: usize| match body(at) {
		Branch::Expression(expr) => case.ast.expr(expr),
		Branch::Block(_) => panic!("expected arm {at} to be an expression"),
	};
	assert!(matches!(expression(0), Expression::Int { .. }));
	assert!(matches!(body(1), Branch::Block(_)));
	assert!(matches!(expression(2), Expression::Binary { .. }));
}

#[test]
fn a_written_block_is_not_a_constructs_own() {
	// `block { .. }` is a block expression wherever it is written; the braces
	// an arm or an `else` owns are the construct's own.
	let case = TestCase::new(indoc! {"
        func f(x: i32) -> i32 {
            match (x) {
                0 => block { 1 },
                _ => { 2 },
            }
        }
    "});
	case.diagnostics().assert_none();
	let Expression::Match { arms, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a match")
	};
	let arms = case.ast.list(arms);
	let Branch::Expression(written) = arms[0].body else {
		panic!("a written `block` is an expression")
	};
	assert!(matches!(case.ast.expr(written), Expression::Block { .. }));
	assert!(matches!(arms[1].body, Branch::Block(_)));
}

#[test]
fn test_a_match_arm_expression_body_needs_a_separator() {
	let case = TestCase::new(indoc! {"
        func f(x: i32) -> i32 {
            match (x) {
                0 => 10
                _ => 20,
            }
        }
    "});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingComma]);
}

#[test]
fn test_match_enum_variant_patterns() {
	let case = TestCase::new(indoc! {"
        enum FileDescriptor(value: u8) {
            StdIn,
            StdOut,
            StdErr,
        }

        func name(fd: FileDescriptor) -> u8 {
            match (fd) {
                FileDescriptor::StdIn => { 0 },
                FileDescriptor::StdOut => { 1 },
                FileDescriptor::StdErr => { 2 },
            }
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.arm_patterns(1),
		[
			"(const FileDescriptor::StdIn)",
			"(const FileDescriptor::StdOut)",
			"(const FileDescriptor::StdErr)",
		]
	);
}

#[test]
fn test_match_missing_arrow_recovers_with_diagnostic() {
	let case = TestCase::new(indoc! {"
        func f(x: i32) -> i32 {
            match (x) {
                0 { 1 },
                _ => { 0 },
            }
        }
    "});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	assert_eq!(case.arm_patterns(0), ["0", "_"]);
	let Expression::Match { arms, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a match");
	};
	assert!(
		case.ast
			.list(arms)
			.iter()
			.all(|arm| matches!(arm.body, Branch::Block(_)))
	);
}

#[test]
fn unfinished_match_arms_keep_patterns_and_enclosing_delimiters() {
	for unfinished in ["Point{}", "Point{},", "Point{} =>", "Point{} =>,"] {
		let source = format!(
			"func f(p: Point) {{ match (p) {{ {unfinished} }}; after(); }}\nfunc following() {{}}"
		);
		let case = TestCase::new(&source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		assert_eq!(case.ast.list(case.ast.root).len(), 2, "{source}");
		assert_eq!(case.arm_patterns(0), ["(Point (named))"], "{source}");
		let statements = case.function_block(0);
		let Expression::Match { arms, .. } =
			case.statement_expression(&statements, 0)
		else {
			panic!("expected a match in {source}");
		};
		let [arm] = case.ast.list(arms) else {
			panic!("expected the unfinished arm in {source}");
		};
		let Branch::Expression(body) = arm.body else {
			panic!("expected an error expression in {source}");
		};
		assert!(matches!(case.ast.expr(body), Expression::Error), "{source}");
		assert_eq!(
			case.shape(case.entry_expr(&statements, 1)),
			"(call after)",
			"{source}"
		);
	}
}

#[test]
fn an_unfinished_match_arm_preserves_the_following_arm() {
	for unfinished in ["Point{},", "Point{} =>,"] {
		let case = TestCase::new(&format!(
			"func f(p: Point) {{ match (p) {{ {unfinished} _ => (), }} }}"
		));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		assert_eq!(case.arm_patterns(0), ["(Point (named))", "_"]);
	}
}

#[test]
fn an_unfinished_match_arm_survives_at_end_of_file() {
	for unfinished in ["Point{}", "Point{} =>"] {
		let case = TestCase::new(&format!(
			"func f(p: Point) {{ match (p) {{ {unfinished}"
		));
		case.diagnostics().assert_codes(&[
			DiagnosticCode::UnexpectedToken,
			DiagnosticCode::UnclosedDelimiter,
			DiagnosticCode::UnclosedDelimiter,
		]);
		assert_eq!(case.arm_patterns(0), ["(Point (named))"]);
	}
}

#[test]
fn test_loop_break_label() {
	// labeled loop, break with label and a value, continue
	let case = TestCase::new(indoc! {"
        func first_positive(mut n: i32) -> i32 {
            loop :result {
                if (n > 0) {
                    break :result n;
                }
                n += 1;
                continue;
            }
        }
    "});
	case.diagnostics().assert_none();

	// the loop carries its own label
	let statements = case.function_block(0);
	let Expression::Loop { label, block, .. } =
		case.statement_expression(&statements, 0)
	else {
		panic!("expected a loop")
	};
	assert_eq!(case.name(label.expect("a labelled loop").inner), "result");
	let statements = case.entries(block);

	// `break :result n` carries both a label and a value
	let Expression::IfElse { then_block, .. } =
		case.statement_expression(&statements, 0)
	else {
		panic!("expected an if")
	};
	let Expression::Break { label, value } =
		case.statement_expression(&case.entries(then_block), 0)
	else {
		panic!("expected a break")
	};
	assert_eq!(
		case.name(label.expect("`break :result` should record a label").inner),
		"result"
	);
	assert!(value.is_some(), "`break :result n` should record a value");

	assert!(matches!(
		case.statement_expression(&statements, 2),
		Expression::Continue { .. }
	));
}

#[test]
fn a_loop_takes_parameters_after_its_label() {
	assert_eq!(
		shape_of("loop (i: u32 = 0) { i + 1 }"),
		"(loop (params (= (i u32) 0)) (+ i 1))"
	);
	assert_eq!(
		shape_of("loop :rows (mut a: u32 = 0, b = n) { (b, a) }"),
		"(loop :rows (params (= (mut a u32) 0) (= (b) n)) (tuple b a))"
	);
	assert_eq!(
		shape_of("loop (at: _ = start + 1,) { }"),
		"(loop (params (= (at _) (+ start 1))))"
	);
	// An initial value may be block-like: the list's `)` ends it.
	assert_eq!(
		shape_of("loop (i = block { 0 }) { }"),
		"(loop (params (= (i) (block 0))))"
	);
	// No parameters are no list.
	assert_eq!(shape_of("loop () { }"), "(loop)");
	assert_eq!(shape_of("loop :l { }"), "(loop :l)");
}

/// The parameters are a parameter list's: a type alone or `_` is no name,
/// a pattern is no parameter, and the list is in parentheses.
#[test]
fn a_loops_parameters_are_not_patterns() {
	for (body, message) in [
		("loop (_: u32 = 0) { }", "expected a name, found `_`"),
		(
			"loop (*u8 = p, a: u8 = 1) { }",
			"expected a name before this type",
		),
		("loop (Point(x, y) = p) { }", "expected `:`, found `(`"),
		("loop (0 = 0) { }", "expected a name, found `integer`"),
		("loop i: u32 = 0 { }", "expected `(`, found `identifier`"),
	] {
		let case = TestCase::new(&format!("func f() {{ {body} }}"));
		case.diagnostics().assert_error_saying(message);
	}
}

#[test]
fn continue_takes_a_complete_next_state_expression() {
	assert_eq!(shape_of("continue i + 1"), "(continue (+ i 1))");
	assert_eq!(shape_of("continue(i + 1)"), "(continue (tuple (+ i 1)))");
	assert_eq!(shape_of("continue(i, 0)"), "(continue (tuple i 0))");
	assert_eq!(shape_of("continue :rows row"), "(continue :rows row)");
	assert_eq!(
		shape_of("continue :rows(row)"),
		"(continue :rows (tuple row))"
	);
	assert_eq!(
		shape_of("continue :rows { row = row + 1 }"),
		"(continue :rows (named (row (+ row 1))))"
	);
	assert_eq!(
		shape_of("continue (i + 1) * 2"),
		"(continue (* (tuple (+ i 1)) 2))"
	);
	assert_eq!(shape_of("continue next()"), "(continue (call next))");
	assert_eq!(shape_of("continue()"), "(continue (tuple))");
	assert_eq!(shape_of("continue :rows"), "(continue :rows)");
	assert_eq!(shape_of("continue"), "(continue)");
}

#[test]
fn a_named_list_is_an_expression_on_its_own() {
	assert_eq!(
		shape_of("{ i = i + 1, total }"),
		"(named (i (+ i 1)) total)"
	);
	assert_eq!(shape_of("{}"), "(named)");
	// Parentheses are ordinary grouping, not an alternate named-call syntax.
	assert_eq!(shape_of("({ a = 1 })"), "(tuple (named (a 1)))");
	assert_eq!(shape_of("f({ a = 1 })"), "(call f (named (a 1)))");
	let case = TestCase::new("func f() { f({ a = 1 }) }");
	case.diagnostics().assert_none();
	let Expression::Call { arguments, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a call")
	};
	assert!(matches!(
		case.ast.argument_list(arguments),
		ArgumentList::Positional([_])
	));
}

#[test]
fn a_loop_parameter_without_an_initial_value_is_reported() {
	for body in [
		"loop (i: u32) { }",
		"loop (i = ) { }",
		"loop (i, j = 0) { }",
	] {
		let case = TestCase::new(&format!("func f() {{ {body} }}"));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::MissingLocalInitializer]);
	}
}

#[test]
fn a_label_is_written_after_its_keyword() {
	// The form before the keyword is gone: the `:` cannot follow a statement.
	for body in ["outer: loop {}", "target: value", "std::io:"] {
		let case = TestCase::new(&format!("func f() {{ {body} }}"));
		case.diagnostics()
			.assert_error(DiagnosticCode::UnexpectedToken);
	}

	let case = TestCase::new("func f() { loop :outer {} block :found {} }");
	case.diagnostics().assert_none();
	let statements = case.function_block(0);
	let Expression::Loop {
		label: Some(outer), ..
	} = case.statement_expression(&statements, 0)
	else {
		panic!("expected a labelled loop")
	};
	let Expression::Block {
		label: Some(found), ..
	} = case.statement_expression(&statements, 1)
	else {
		panic!("expected a labelled block")
	};
	assert_eq!(case.name(outer.inner), "outer");
	assert_eq!(case.name(found.inner), "found");
}

#[test]
fn a_missing_expression_is_reported_once_where_it_was_expected() {
	for (body, code) in [
		("(:)", DiagnosticCode::UnexpectedToken),
		("f(a, :)", DiagnosticCode::UnexpectedToken),
		("break 1 +", DiagnosticCode::IncompleteExpression),
		("return -", DiagnosticCode::IncompleteExpression),
		("local x = ;", DiagnosticCode::MissingLocalInitializer),
		// The operand is what is missing, not the initializer.
		("local x = 1 + ;", DiagnosticCode::IncompleteExpression),
	] {
		let case = TestCase::new(&format!("func f() {{ {body} }}"));
		case.diagnostics().assert_codes(&[code]);
	}
	// Where a value is optional, nothing is missing.
	let case = TestCase::new("func f() { loop { break; } return }");
	case.diagnostics().assert_none();
}

#[test]
fn a_labelled_if_is_reported_and_read_without_its_label() {
	let case =
		TestCase::new("func f(c: bool) -> u8 { if :l (c) { 1 } else { 2 } }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::LabelOnIf]);
	assert!(matches!(
		case.statement_expression(&case.function_block(0), 0),
		Expression::IfElse { .. }
	));
}

#[test]
fn an_element_of_a_parenthesized_list_may_be_ascribed() {
	assert_eq!(shape_of("(5: i32)"), "(tuple (: 5 i32))");
	assert_eq!(
		shape_of("(a: u8, -1: i8, b)"),
		"(tuple (: a u8) (: (u- 1) i8) b)"
	);
	assert_eq!(shape_of("f(x: u32, y)"), "(call f (: x u32) y)");
	// The ascription covers the whole element.
	assert_eq!(shape_of("(a + b: u64)"), "(tuple (: (+ a b) u64))");
	// A type ends at the list's `,` or `)`, so `<` opens its arguments.
	assert_eq!(
		shape_of("(x: m::Wrap<u8>, y)"),
		"(tuple (: x m::Wrap<u8>) y)"
	);
	// A labelled block is still a value of an element.
	let case = TestCase::new("func f() { (block :l { break :l 1 }: u8) }");
	case.diagnostics().assert_none();
}

#[test]
fn an_ascription_is_only_an_element() {
	let case = TestCase::new("func f() { local x = 5: i32; }");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
	// Inside braces, `=` names an argument, not `:` (and not an ascription).
	let case = TestCase::new("func f() { g{ x = 1 } }");
	case.diagnostics().assert_none();
	let Expression::Call { arguments, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a call")
	};
	assert!(matches!(
		case.ast.argument_list(arguments),
		ArgumentList::Named(_)
	));
	let case = TestCase::new("func f() { g{ x: 1 } }");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
}

impl TestCase {
	/// A named call's callee expression and arguments.
	fn named_call(&self, expression: Expression) -> (Expression, NamedList) {
		let Expression::Call { callee, arguments } = expression else {
			panic!("expected a call")
		};
		let ArgumentList::Named(arguments) = self.ast.argument_list(arguments)
		else {
			panic!("expected a named call")
		};
		(self.ast.expr(callee), arguments)
	}

	/// A positional argument list's arguments.
	fn positional(&self, arguments: ExprId) -> &[ExprId] {
		let ArgumentList::Positional(arguments) =
			self.ast.argument_list(arguments)
		else {
			panic!("expected positional arguments")
		};
		arguments
	}
}

#[test]
fn a_named_argument_with_no_value_keeps_its_name() {
	// `a =` with no value: the error node spans the gap up to the `,`, and
	// the rest of the list is read.
	let source = "func f() { g{ a = , b = 1 } }";
	let case = TestCase::new(source);
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let (_, arguments) =
		case.named_call(case.statement_expression(&case.function_block(0), 0));
	assert_eq!(arguments.len(), 2);
	let values = case.ast.list(arguments.values);
	assert!(!case.ast.is_shorthand(arguments, 0));
	assert!(matches!(case.ast.expr(values[0]), Expression::Error));
	assert_eq!(case.ast.expr_span(values[0]).extract_str(source), " ");
	assert!(!case.ast.is_shorthand(arguments, 1));
}

#[test]
fn a_call_keeps_the_span_of_its_delimiters() {
	let source = "func f() { g(1, 2); h{ a = 1 }; }";
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let statements = case.function_block(0);
	let arguments = |at: usize| {
		let Expression::Call { arguments, .. } =
			case.ast.expr(case.entry_expr(&statements, at))
		else {
			panic!("expected a call")
		};
		case.ast.arguments_span(arguments).extract_str(source)
	};
	assert_eq!(arguments(0), "(1, 2)");
	assert_eq!(arguments(1), "{ a = 1 }");
}

#[test]
fn test_named_call() {
	// explicit names, shorthand ({ x } == { x = x }), an empty named list, and
	// a struct constructed by position
	let case = TestCase::new(indoc! {"
        func make(x: i32, y: i32) {
            local full  = Point{ x = x, y = y };
            local short = Point{ x, y };
            local empty = f{};
            local unit  = Unit();
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);
	let call = |index: usize| {
		case.named_call(case.local_definition_value(&statements, index))
	};

	// explicit `x = x` is not shorthand; shorthand `x` is
	let (callee, explicit) = call(0);
	let Expression::Ident(name) = callee else {
		panic!("expected an identifier callee")
	};
	assert_eq!(case.name(name), "Point");
	assert!((0..explicit.len()).all(|at| !case.ast.is_shorthand(explicit, at)));

	let (_, shorthand) = call(1);
	assert!(
		(0..shorthand.len()).all(|at| case.ast.is_shorthand(shorthand, at)),
		"`Point{{ x, y }}` is shorthand"
	);
	let names: Vec<&str> = case
		.ast
		.list(shorthand.labels)
		.iter()
		.map(|label| case.name(label.inner))
		.collect();
	assert_eq!(names, ["x", "y"]);

	assert!(call(2).1.is_empty());
	// No arguments at all is the positional form.
	assert!(matches!(
		case.local_definition_value(&statements, 3),
		Expression::Call { arguments, .. }
			if case.positional(arguments).is_empty()
	));
}

#[test]
fn named_list_shorthand_stores_an_ident_over_the_labels_span() {
	let case = TestCase::new("func f(x: i32) { g{ x, y = x }; }");
	case.diagnostics().assert_none();
	let (_, arguments) =
		case.named_call(case.statement_expression(&case.function_block(0), 0));
	let labels = case.ast.list(arguments.labels);
	let values = case.ast.list(arguments.values);
	assert_eq!(labels.len(), 2);
	assert_eq!(values.len(), 2);

	assert!(case.ast.is_shorthand(arguments, 0));
	assert_eq!(case.ast.expr_span(values[0]), labels[0].span);
	assert!(matches!(
		case.ast.expr(values[0]),
		Expression::Ident(name) if name == labels[0].inner
	));

	assert!(!case.ast.is_shorthand(arguments, 1));
	assert_ne!(case.ast.expr_span(values[1]), labels[1].span);
}

#[test]
fn test_named_method_call_and_turbofish() {
	let case = TestCase::new(indoc! {"
        func make(x: f32, y: f32, o: Obj) {
            local p = Point::<f32>{ x = x, y = y };
            o.move_to{ x, y };
        }
    "});
	case.diagnostics().assert_none();
	let stmts = case.function_block(0);
	let (callee, arguments) =
		case.named_call(case.local_definition_value(&stmts, 0));
	let Expression::Path(path) = callee else {
		panic!("expected a path callee")
	};
	let path = case.ast.list(path);
	// the turbofish binds to the final segment: `Point::<f32>`
	assert_eq!(path.len(), 1);
	assert_eq!(case.ast.type_arg_values(&path[0]).len(), 1);
	assert_eq!(arguments.len(), 2);

	let Expression::Call { callee, arguments } =
		case.statement_expression(&stmts, 1)
	else {
		panic!("expected a named method call")
	};
	let ArgumentList::Named(arguments) = case.ast.argument_list(arguments)
	else {
		panic!("expected a named method call")
	};
	let Expression::ObjectAccess { member, .. } = case.ast.expr(callee) else {
		panic!("expected a method as the callee")
	};
	assert_eq!(case.name(case.ast.segment(member).ident.inner), "move_to");
	assert_eq!(arguments.len(), 2);
}

#[test]
fn a_receiver_is_given_by_name_as_self() {
	// `self` names a method's receiver; any other keyword is no name.
	let case = TestCase::new(indoc! {"
        func f(s: S) {
            S::m{ self = s, n = 1 };
            S::m{ self };
        }
    "});
	case.diagnostics().assert_none();
	let stmts = case.function_block(0);
	for index in 0..2 {
		let (_, arguments) =
			case.named_call(case.statement_expression(&stmts, index));
		assert_eq!(case.name(case.ast.list(arguments.labels)[0].inner), "self");
	}

	let case = TestCase::new("func f() { g{ loop = 1 }; }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
}

#[test]
fn named_lists_inside_positional_arguments_remain_expressions() {
	assert_eq!(shape_of("g({ a = 1 }, 2)"), "(call g (named (a 1)) 2)");
	assert_eq!(shape_of("g(1, { a = 2 })"), "(call g 1 (named (a 2)))");
}

#[test]
fn a_plain_block_is_written_with_its_keyword() {
	let case = TestCase::new(indoc! {"
        func f() -> i32 {
            local x = block { 1 };
            block { x; }
            block :outer { break :outer; }
            if (true) { x } else { 2 }
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);
	assert!(matches!(
		case.local_definition_value(&statements, 0),
		Expression::Block { .. }
	));
	assert!(matches!(
		case.statement_expression(&statements, 1),
		Expression::Block { .. }
	));
	assert!(matches!(
		case.statement_expression(&statements, 2),
		Expression::Block { label: Some(_), .. }
	));

	// Bare braces are a named list, not an executable block.
	let case = TestCase::new("func f() { local x = { value = 1 }; }");
	case.diagnostics().assert_none();
	assert!(matches!(
		case.local_definition_value(&case.function_block(0), 0),
		Expression::NamedList { .. }
	));
}

#[test]
fn an_enum_repr_is_written_as_a_struct_field() {
	let case = TestCase::new(indoc! {"
        enum A(value: i8) { X = 0 }
        pub enum B(pub value: i8) { X = 0 }
    "});
	case.diagnostics().assert_none();
	let repr = |index| {
		let Item::Enum { repr, .. } = case.item(index) else {
			panic!("expected enum item")
		};
		case.ast.list(*repr)[0]
	};
	assert_eq!(case.name(repr(0).binding.name.inner), "value");
	assert!(repr(0).pub_at.is_none());
	assert!(repr(1).pub_at.is_some());
}

#[test]
fn a_mut_enum_repr_is_parsed_as_written() {
	// Whether it means anything is the checker's to say (E2109).
	let case = TestCase::new("enum E(mut value: i8) { X = 0 }");
	case.diagnostics().assert_none();
	let Item::Enum { repr, variants, .. } = case.item(0) else {
		panic!("expected enum item")
	};
	assert!(case.ast.list(*repr)[0].binding.mut_span().is_some());
	assert_eq!(variants.len(), 1);
}

#[test]
fn an_enum_repr_may_list_several_fields() {
	// A wider repr, which the checker does not support yet.
	let case = TestCase::new("enum Direction(dx: i8, dy: i8) { Up = (0, -1) }");
	case.diagnostics().assert_none();
	let Item::Enum { repr, .. } = case.item(0) else {
		panic!("expected enum item")
	};
	assert_eq!(repr.len(), 2);
}

#[test]
fn an_enum_repr_after_a_colon_is_not_read() {
	let case = TestCase::new("enum Status: i32 { Foo }");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);

	let case = TestCase::new("enum Status(i32 { Foo }");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
}

#[test]
fn struct_declarations_still_use_parenthesized_fields() {
	let case = TestCase::new("struct Point { x: i32, y: i32 };");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::StructFieldsNeedParentheses]);
	assert_eq!(case.struct_fields(0).len(), 2);
}

/// A parameter and a field are both written `binding: Type`, a binding
/// being `name` or `mut name`.
#[test]
fn parameters_and_fields_share_the_slot_grammar() {
	let case = TestCase::new(indoc! {"
        func f(a: i32, mut d: heap::*u8) {}
        struct S(a: i32, mut d: heap::*u8, pub mut e: i32);
        struct Unit();
    "});
	case.diagnostics().assert_none();
	let describe = |binding: Binding| {
		format!(
			"{}{}",
			if binding.mut_span().is_some() {
				"mut "
			} else {
				""
			},
			case.name(binding.name.inner)
		)
	};
	let params: Vec<_> = case
		.ast
		.list(case.function_header(0).params)
		.iter()
		.map(|param| describe(param.binding))
		.collect();
	assert_eq!(params, ["a", "mut d"]);
	let fields = case.struct_fields(1);
	let names: Vec<_> =
		fields.iter().map(|field| describe(field.binding)).collect();
	assert_eq!(names, ["a", "mut d", "mut e"]);
	assert!(fields[2].pub_at.is_some());
	assert!(matches!(
		case.ast.ty(fields[1].ty.unwrap()),
		TypeExpression::Pointer { .. }
	));
	assert!(case.struct_fields(2).is_empty());
}

/// `self` is a binding like any other: its type is written.
#[test]
fn the_receiver_is_written_with_its_type() {
	let case = TestCase::new(indoc! {"
        func a(self: Self) {}
        func b(mut self: heap::*Self) {}
    "});
	case.diagnostics().assert_none();
	for index in 0..2 {
		let param = &case.ast.list(case.function_header(index).params)[0];
		let Binding { modifier, name } = param.binding;
		assert_eq!(case.name(name.inner), "self");
		assert_eq!(modifier.mut_span().is_some(), index == 1);
	}
}

/// A slot starts with a binding: a lone identifier is one, its type left
/// out, which is no parse error (a signature reports it, a loop header
/// infers it); a type is not one, and neither is `_`, in a parameter and in
/// a field alike. Each is reported once.
#[test]
fn a_slot_starts_with_a_binding_and_its_type() {
	for source in [
		"func f(self) {}",
		"func f(mut self) {}",
		"func f(i32) {}",
		"func f(mut x) {}",
		"struct S(i32);",
	] {
		TestCase::new(source).diagnostics().assert_none();
	}
	for (source, message) in [
		("func f(heap::*u8) {}", "expected `:`, found `::`"),
		("func f(*u8) {}", "expected a name before this type"),
		("func f(mut *u8) {}", "expected a name before this type"),
		("func f(_: u32) {}", "expected a name, found `_`"),
		("struct S(pub _: u32);", "expected a name, found `_`"),
		("struct S([u8]);", "expected a name before this type"),
	] {
		let case = TestCase::new(source);
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		diagnostics.assert_error_saying(message);
	}
}

/// A slot whose name is missing, `_: u8` or a type alone, is kept with the
/// missing name, so the item keeps its arity; `=` starts no binding and no
/// type, so its slot is skipped, and the next one is read.
#[test]
fn a_slot_missing_its_name_is_kept() {
	let case = TestCase::new("func f(_: u8, (u8, u16), = 1, d: u32) {}");
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::UnexpectedToken,
	]);
	let params = case.ast.list(case.function_header(0).params);
	assert_eq!(params.len(), 3);
	assert!(params[0].binding.is_missing() && params[1].binding.is_missing());
	assert!(matches!(
		case.ast.ty(params[1].ty.unwrap()),
		TypeExpression::Tuple { .. }
	));
	assert_eq!(case.name(params[2].binding.name.inner), "d");
}

/// A failed list item skips a group it opens whole, and stops at a keyword
/// that only starts an item, so a group left open keeps what follows.
#[test]
fn a_failed_list_item_is_skipped_up_to_the_next_item() {
	let case = TestCase::new(indoc! {"
        func f(= (a, b), c: u32) {}
        func g(= (a, b
        struct S(x: u32);
    "});
	let params = case.ast.list(case.function_header(0).params);
	assert_eq!(params.len(), 1);
	assert_eq!(case.name(params[0].binding.name.inner), "c");
	assert_eq!(case.struct_fields(2).len(), 1);
}

/// A binding written without its type keeps its name and has no type, and
/// the parameters after it are read.
#[test]
fn a_binding_without_a_type_is_kept_without_one() {
	let case = TestCase::new("func f(self, mut x, y: i32, z: _) {}");
	case.diagnostics().assert_none();
	let params = case.ast.list(case.function_header(0).params);
	let names: Vec<_> = params
		.iter()
		.map(|param| case.name(param.binding.name.inner))
		.collect();
	assert_eq!(names, ["self", "x", "y", "z"]);
	assert!(params[..2].iter().all(|param| param.ty.is_none()));
	assert!(matches!(
		case.ast.ty(params[3].ty.unwrap()),
		TypeExpression::Infer
	));
	assert_eq!(
		case.ast.function_params.spans[..2],
		[TextSpan::from(7..11), TextSpan::from(13..18)]
	);
}

/// Parentheses always make a `Tuple`, of the elements written (a trailing
/// comma adds none); what one element means is TIR's.
#[test]
fn test_parenthesized_lists_are_tuples_as_written() {
	let case = TestCase::new(indoc! {"
        func shapes(x: i32, y: i32) {
            local grouped = (x);
            local single = (x,);
            local pair = (x, y,);
        }
    "});

	case.diagnostics().assert_none();
	let statements = case.function_block(0);
	for (index, count) in [(0, 1), (1, 1), (2, 2)] {
		assert!(matches!(
			case.local_definition_value(&statements, index),
			Expression::Tuple { elements } if elements.len() == count
		));
	}
}

#[test]
fn test_call_field_namespace() {
	// function call, field access, namespace access, unary ops
	let case = TestCase::new(indoc! {"
        func ops(x: i32, p: Point) -> i32 {
            local neg   = -x;
            local inv   = ^x;
            local field = p.x;
            local ns    = console::log;
            add(field, neg)
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);

	let unary = |index: usize| {
		let Expression::Unary { operator, .. } =
			case.local_definition_value(&statements, index)
		else {
			panic!("expected a unary expression")
		};
		operator
	};
	assert_eq!(unary(0), UnaryOp::InvertSign);
	assert_eq!(unary(1), UnaryOp::BitNot);

	// `p.x` is field access; `console::log` is a two-segment path — the
	// distinction between `.` and `::` is settled here, not in TIR
	let Expression::ObjectAccess { member, .. } =
		case.local_definition_value(&statements, 2)
	else {
		panic!("expected field access")
	};
	assert_eq!(case.name(case.ast.segment(member).ident.inner), "x");

	assert_eq!(case.shape(case.local_value(&statements, 3)), "console::log");

	let Expression::Call { arguments, .. } =
		case.statement_expression(&statements, 4)
	else {
		panic!("expected a call")
	};
	assert_eq!(case.positional(arguments).len(), 2);
}

#[test]
fn test_operator_precedence() {
	let case = TestCase::new(indoc! {"
        func f(a: i32, b: i32, c: i32) -> i32 {
            a + b * c
        }
    "});

	let statements = case.function_block(0);
	let Expression::Binary { right, .. } =
		case.statement_expression(&statements, 0)
	else {
		panic!("expected outer binary expression")
	};
	assert!(
		matches!(
			case.ast.expr(right),
			Expression::Binary {
				operator: BinaryOp::Mul,
				..
			}
		),
		"expected multiplication on the right-hand side of addition"
	);
}

#[test]
fn test_left_associativity() {
	let case = TestCase::new(indoc! {"
        func f(a: i32, b: i32, c: i32) -> i32 {
            a - b - c
        }
    "});

	let statements = case.function_block(0);
	let Expression::Binary { left, operator, .. } =
		case.statement_expression(&statements, 0)
	else {
		panic!("expected outer binary expression")
	};
	assert_eq!(operator, BinaryOp::Sub);
	assert!(
		matches!(
			case.ast.expr(left),
			Expression::Binary {
				operator: BinaryOp::Sub,
				..
			}
		),
		"expected subtraction to associate to the left"
	);
}

#[test]
fn test_chained_member_access() {
	// member access is left-associative: p.x.y  =>  (p.x).y
	// a call result can be immediately accessed:  p.foo().z  =>  (p.foo()).z
	let case = TestCase::new(indoc! {"
        func f(p: Point) {
            local a = p.x.y;
            local b = p.foo().z;
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);

	let Expression::ObjectAccess { object, member } =
		case.local_definition_value(&statements, 0)
	else {
		panic!("expected object access")
	};
	let name = |member| case.name(case.ast.segment(member).ident.inner);
	assert_eq!(name(member), "y");
	let Expression::ObjectAccess { member: inner, .. } = case.ast.expr(object)
	else {
		panic!("`p.x.y` should nest as `(p.x).y`")
	};
	assert_eq!(name(inner), "x");

	let Expression::ObjectAccess { object, member } =
		case.local_definition_value(&statements, 1)
	else {
		panic!("expected object access")
	};
	assert_eq!(name(member), "z");
	assert!(
		matches!(
			case.ast.expr(object),
			Expression::Call { callee, .. }
				if matches!(case.ast.expr(callee), Expression::ObjectAccess { .. })
		),
		"`p.foo().z` should access the method call's result"
	);
}

#[test]
fn test_address_of() {
	// ptr.*.& — address-of; value is Deref.
	let case = TestCase::new(indoc! {"
        func f(ptr: *i32) {
            local a = ptr.*.&;
        }
    "});
	case.diagnostics().assert_none();
	let stmts = case.function_block(0);
	let expr = case.local_definition_value(&stmts, 0);
	let Expression::AddressOf {
		value,
		mode: BorrowMode::Shared,
	} = expr
	else {
		panic!("expected shared AddressOf, got {expr:?}");
	};
	assert!(
		matches!(case.ast.expr(value), Expression::Deref { .. }),
		"expected Deref as AddressOf operand"
	);
}

#[test]
fn test_address_of_through_field() {
	// ptr.*.field.& — address-of a field: AddressOf > ObjectAccess > Deref
	let case = TestCase::new(indoc! {"
        func f(ptr: *Point) {
            local a = ptr.*.x.&;
        }
    "});
	case.diagnostics().assert_none();
	let stmts = case.function_block(0);
	let expr = case.local_definition_value(&stmts, 0);
	let Expression::AddressOf {
		value,
		mode: BorrowMode::Shared,
	} = expr
	else {
		panic!("expected shared AddressOf, got {expr:?}");
	};
	let Expression::ObjectAccess { object, .. } = case.ast.expr(value) else {
		panic!("expected ObjectAccess inside AddressOf");
	};
	assert!(
		matches!(case.ast.expr(object), Expression::Deref { .. }),
		"expected Deref as root of field place"
	);
}

#[test]
fn test_borrow_params_and_expressions() {
	let case = TestCase::new(indoc! {"
		func f(&a: A, &mut b: B, c: C) {
			local x = &a;
			local y = &mut b.field;
			local p = b.field.&mut;
		}
	"});
	case.diagnostics().assert_none();

	let Item::Function { header, .. } = case.item(0) else {
		panic!("expected function");
	};
	let params = case.ast.list(header.params);
	assert_eq!(params.len(), 3);
	assert_eq!(
		params[0].binding.borrow().map(|b| b.inner),
		Some(BorrowMode::Shared)
	);
	assert_eq!(
		params[1].binding.borrow().map(|b| b.inner),
		Some(BorrowMode::Exclusive)
	);
	assert!(params[2].binding.borrow().is_none());

	let stmts = case.function_block(0);
	assert!(matches!(
		case.local_definition_value(&stmts, 0),
		Expression::Borrow {
			mode: BorrowMode::Shared,
			..
		}
	));
	assert!(matches!(
		case.local_definition_value(&stmts, 1),
		Expression::Borrow {
			mode: BorrowMode::Exclusive,
			..
		}
	));
	assert!(matches!(
		case.local_definition_value(&stmts, 2),
		Expression::AddressOf {
			mode: BorrowMode::Exclusive,
			..
		}
	));
}

#[test]
fn short_and_long_paths_preserve_every_segment() {
	for path in ["a", "a::b", "a::b::c", "a::b::c::d::e"] {
		let source = format!("func f() {{ local n = {path}; }}");
		let case = TestCase::new(&source);
		case.diagnostics().assert_none();
		let statements = case.function_block(0);
		let actual = match case.local_definition_value(&statements, 0) {
			Expression::Ident(name) => case.name(name).to_string(),
			Expression::Path(segments) => case
				.ast
				.list(segments)
				.iter()
				.map(|segment| case.name(segment.ident.inner))
				.collect::<Vec<_>>()
				.join("::"),
			_ => panic!("expected an ident or path"),
		};
		assert_eq!(actual, path);

		let source = format!("func f(p: {path}::*u8) {{}}");
		let case = TestCase::new(&source);
		case.diagnostics().assert_none();
		let memory = case
			.ast
			.types
			.kinds
			.iter()
			.find_map(|ty| match ty {
				TypeExpression::Pointer { memory, .. } => *memory,
				_ => None,
			})
			.expect("a memory-tagged pointer");
		let actual: Vec<_> = case
			.ast
			.list(memory)
			.iter()
			.map(|segment| case.name(segment.ident.inner))
			.collect();
		assert_eq!(actual.join("::"), path);
	}
}

#[test]
fn integer_separators_preserve_values_in_every_radix() {
	for (plain, separated, expected) in [
		("1000000", "1_000_000", 1_000_000),
		("0xdeadbeef", "0xde_ad_be_ef", 0xdead_beef),
		("0XFFFFFFFFFFFFFFFF", "0XFFFF_FFFF_FFFF_FFFF", u64::MAX),
		("0b10100101", "0b1010_0101", 0b1010_0101),
		("0B11110000", "0B1111_0000", 0b1111_0000),
		(
			"18446744073709551615",
			"18_446_744_073_709_551_615",
			u64::MAX,
		),
	] {
		for literal in [plain, separated] {
			let source = format!("func f() {{ local n = {literal}; }}");
			let case = TestCase::new(&source);
			case.diagnostics().assert_none();
			let statements = case.function_block(0);
			assert!(matches!(
				case.local_definition_value(&statements, 0),
				Expression::Int { value } if value == expected
			));
		}
	}
}

#[test]
fn test_numeric_literal_forms() {
	let case = TestCase::new(indoc! {"
        func f() {
            local hex    = 0xFF;
            local binary = 0b1010;
            local sep    = 1_000_000;
        }
    "});

	let statements = case.function_block(0);
	assert_eq!(statements.len(), 3);
	assert!(matches!(
		case.local_definition_value(&statements, 0),
		Expression::Int { value: 255 }
	));
	assert!(matches!(
		case.local_definition_value(&statements, 1),
		Expression::Int { value: 10 }
	));
	assert!(matches!(
		case.local_definition_value(&statements, 2),
		Expression::Int { value: 1_000_000 }
	));
}

#[test]
fn test_scientific_notation_float_literals() {
	let case = TestCase::new(indoc! {"
        func f() {
            local plain  = 1e10;
            local dot    = 3.4e2;
            local plus   = 1e+5;
            local minus  = 1.5e-3;
            local upper  = 2E3;
        }
    "});

	case.diagnostics().assert_none();
	let statements = case.function_block(0);
	assert_eq!(statements.len(), 5);
	// Each `…e…` form parses cleanly as a single float expression; the lexer
	// commits the whole span to one `Float` token (the tricky run-into-EOF
	// case is `test_scientific_notation_literal_at_end_of_input_is_float`). The
	// value is assembled in TIR — see `test_scientific_notation_float_values`.
	for i in 0..statements.len() {
		assert!(
			matches!(
				case.local_definition_value(&statements, i),
				Expression::Float
			),
			"statement {i} should parse as a float literal"
		);
	}
}

#[test]
fn test_scientific_notation_literal_at_end_of_input_is_float() {
	// Regression: the exponent scanner must commit to Float even when the
	// digits run straight into EOF with no following token to stop the
	// scan — a dot-less mantissa like `1e5` would otherwise fall through
	// to the `seen_dot` check and lex as a (bogus) Int.
	for src in ["1e5", "2E3", "1e+5", "1e", "1E-"] {
		let tok = Lexer::new(src).advance();
		assert!(tok.inner == Token::Float, "`{src}` should lex as Float");
		assert_eq!(tok.span.end - tok.span.start, src.len() as u32);
	}
}

#[test]
fn test_line_comments_end_before_crlf() {
	for (src, kind, end) in [
		("// c\r\nx", CommentKind::Line, 4),
		("/// d\r\nx", CommentKind::Doc, 5),
		("// a\rb\nx", CommentKind::Line, 6),
	] {
		let mut lexer = Lexer::new(src);
		assert!(lexer.next().inner == Token::Identifier, "{src:?}");
		let [comment] = lexer.comments[..] else {
			panic!("{src:?} should record one comment");
		};
		assert!(comment.kind == kind, "{src:?}");
		assert_eq!(u32::from(comment.span.end), end, "{src:?}");
	}
}

/// The doc comment of the declaration whose name is the first `name` in
/// `source`.
fn documentation(source: &str, name: &str) -> Option<String> {
	let mut strings = Keyword::create_interner();
	let parsed = Parser::parse(source, &mut strings);
	let at = source.find(name).expect("the name is in the source");
	parsed
		.comments
		.documentation(source, TextOffset::from(at as u32))
}

#[test]
fn documentation_joins_the_doc_lines_above_skipping_attributes() {
	let source = indoc! {"
        // Not documentation: a line comment ends the block.
        /// Adds two numbers.
        ///
        ///  Keeps a second space.
        #[inline]
            pub func add(a: i32, b: i32) -> i32 { a + b }
    "};
	assert_eq!(
		documentation(source, "add").as_deref(),
		Some("Adds two numbers.\n\n Keeps a second space.")
	);
}

#[test]
fn documentation_ends_at_a_blank_line_and_reads_crlf_lines() {
	let blank = "/// Detached.\n\nfunc f() {}\n";
	assert_eq!(documentation(blank, "f()"), None);
	let crlf = "/// One.\r\n/// Two.\r\nfunc f() {}\r\n";
	assert_eq!(documentation(crlf, "f()").as_deref(), Some("One.\nTwo."));
}

#[test]
fn documentation_is_only_a_comment_the_lexer_recorded() {
	// The line above `T` starts with `///`, but it ends a string literal
	// that spans lines, so `T` has no documentation.
	let source =
		"const S: [u8; 15] = \"first\n/// inner\";\nconst T: u8 = 0;\n";
	assert_eq!(documentation(source, "T:"), None);
}

// ── Patterns ─────────────────────────────────────────────────────────────────

#[test]
fn test_pattern_simple_binding() {
	let case = TestCase::new(indoc! {"
        func f(v: i32) {
            local x = v;
            local mut y = v;
            local _ = v;
            local &s = &v;
            local &mut e = &mut y;
            local (&a, &mut b) = (&v, &mut y);
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.local_patterns(0),
		[
			"x",
			"(mut y)",
			"_",
			"(& s)",
			"(&mut e)",
			"(tuple (& a) (&mut b))"
		]
	);
}

#[test]
fn test_pattern_tuple_destructuring() {
	let case = TestCase::new(indoc! {"
        func f(pair: (i32, i32)) {
            local (a, b) = pair;
            local (mut c, _) = pair;
            local (x, (y, z)) = pair;
            local (a, ..) = pair;
            local (.., z) = pair;
            local (a, .., z) = pair;
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.local_patterns(0),
		[
			"(tuple a b)",
			"(tuple (mut c) _)",
			"(tuple x (tuple y z))",
			"(tuple a ..)",
			"(tuple .. z)",
			"(tuple a .. z)",
		]
	);
}

#[test]
fn test_pattern_struct_destructuring() {
	let case = TestCase::new(indoc! {"
        func f(p: Point) {
            local Point{ x, y } = p;
            local Point{ mut x, y as b } = p;
            local Point{ mut x as a, y = 0 } = p;
            local geom::Point{ x, .. } = p;
            local Point(a, ..) = p;
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.local_patterns(0),
		[
			"(Point (named x y))",
			"(Point (named (mut x) (y b)))",
			"(Point (named (x (mut a)) (y 0)))",
			"(geom::Point (named x ..))",
			"(Point a ..)",
		]
	);
}

/// A struct pattern with braces keeps where its `{` starts, which tells the
/// room inside them from the path before.
#[test]
fn a_named_struct_pattern_keeps_its_open_brace() {
	let source = "func f(p: Point) {\n    local Point{ x } = p;\n}\n";
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let pattern = local_definition_pattern(&case.function_block(0), 0);
	let Pattern::Destructure(Destructure::NamedStruct { open_brace, .. }) =
		case.ast.pattern(pattern)
	else {
		panic!("expected a struct pattern with braces")
	};
	assert_eq!(usize::from(open_brace), source.find("{ x }").unwrap());
}

#[test]
fn a_pattern_path_starts_where_an_expression_path_can() {
	// `Self`, `crate` and `super` lead a path, and `super` continues one;
	// any other keyword is no name.
	let case = TestCase::new(indoc! {"
        func f(p: Point) {
            local Self(a, ..) = p;
            local package::geom::Point{ x, .. } = p;
            local super::super::Point(b, ..) = p;
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.local_patterns(0),
		[
			"(Self a ..)",
			"(package::geom::Point (named x ..))",
			"(super::super::Point b ..)",
		]
	);

	let case = TestCase::new("func f(p: P) { local loop(a) = p; }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
}

#[test]
fn test_pattern_rests_are_kept_as_written() {
	// More than one `..` is a semantic error, not a syntax one: the parser
	// keeps every rest where it was written and leaves the judgement to TIR.
	let case = TestCase::new(indoc! {"
        func f(p: Point) {
            local (.., a, ..) = p;
            local Point(.., ..) = p;
            local Point{ .., x, .. } = p;
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.local_patterns(0),
		[
			"(tuple .. a ..)",
			"(Point .. ..)",
			"(Point (named .. x ..))"
		]
	);
}

#[test]
fn test_pattern_terms_say_what_they_are() {
	// A literal compares with that value, a qualified path with that
	// constant, and a name binds — unless `const` says it is a constant.
	let case = TestCase::new(indoc! {"
        func f(p: Point) {
            match (p) {
                Point(0, 0) => {},
                Point(x, const MAX) => {},
                Point(x, 0) => {},
                Point(-1, 'a' | true) => {},
                (mut x, _) => {},
                Point{ x, y = const MAX } => {},
                x => {},
            }
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.arm_patterns(0),
		[
			"(Point 0 0)",
			"(Point x (const MAX))",
			"(Point x 0)",
			"(Point -1 (| 'a' true))",
			"(tuple (mut x) _)",
			"(Point (named x (y (const MAX))))",
			"x",
		]
	);
}

#[test]
fn test_pattern_const_marks_a_name_as_a_constant() {
	// `const` is the one marker left: a single-segment name that should
	// compare with a constant rather than bind.
	let case = TestCase::new(indoc! {"
        func f(x: i32) {
            match (x) {
                const MAX => {},
                const MAX | const MIN => {},
            }
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.arm_patterns(0),
		["(const MAX)", "(| (const MAX) (const MIN))"]
	);
}

#[test]
fn test_pattern_const_is_optional_on_qualified_paths_without_a_warning() {
	let case = TestCase::new(indoc! {"
        func f(x: i32) {
            match (x) {
                const Ordering::Less => {},
                const Point::LIMIT => {},
                const limits::Point::LIMIT => {},
                const MAX => {},
            }
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		case.arm_patterns(0),
		[
			"(const Ordering::Less)",
			"(const Point::LIMIT)",
			"(const limits::Point::LIMIT)",
			"(const MAX)"
		]
	);
}

#[test]
fn test_pattern_a_literal_is_a_test() {
	// A literal cannot bind, so it is a comparison on its own: no marker
	// is needed to say what it means.
	for pattern in ["0", "-1", "'a'", "true"] {
		let case = TestCase::new(&format!(
			"func f(x: i32) {{ match (x) {{ {pattern} => {{}} }} }}"
		));
		case.diagnostics().assert_none();
	}
}

#[test]
fn test_pattern_const_takes_a_path_and_nothing_else() {
	// Only a path can be marked: a literal is a comparison already, and a
	// destructure has no name to mark.
	for (pattern, code) in [
		("const 0", DiagnosticCode::UnexpectedToken),
		("const (1, 2)", DiagnosticCode::UnexpectedToken),
		("const _", DiagnosticCode::ReservedIdentifier),
		("const mut y", DiagnosticCode::ReservedIdentifier),
	] {
		let case = TestCase::new(&format!(
			"func f(x: i32) {{ match (x) {{ {pattern} => {{}} }} }}"
		));
		case.diagnostics().assert_error(code);
	}
}

#[test]
fn test_pattern_local_is_not_needed() {
	// A name binds by default, so `local` says nothing in a pattern.
	let case = TestCase::new("func f(x: i32) { local local y = x; }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::InvalidBindingPattern]);
	case.diagnostics()
		.assert_error_saying("`local` is not needed in a pattern");
}

#[test]
fn test_pattern_a_float_or_string_is_read() {
	// The parser reads them; whether they can be matched is the checker's
	// judgement, so the rest of the file still parses.
	for pattern in ["1.5", "-1.5", "\"hi\""] {
		let case = TestCase::new(&format!(
			"func f(x: i32) {{ match (x) {{ {pattern} => {{}} }} }}"
		));
		case.diagnostics().assert_none();
	}
}

#[test]
fn test_pattern_with_type_annotation() {
	let case = TestCase::new(indoc! {"
        func f(pair: (i32, i32)) {
            local (a, b): (i32, i32) = pair;
        }
    "});
	case.diagnostics().assert_none();
	let stmts = case.function_block(0);

	let Entry::Statement(Statement::LocalDefinition { ty, .. }) = stmts[0]
	else {
		panic!("expected local definition")
	};
	assert_eq!(case.local_patterns(0), ["(tuple a b)"]);
	assert!(ty.is_some(), "type annotation should be present");
}

// ── Diagnostics ──────────────────────────────────────────────────────────────

#[test]
fn test_missing_semicolon_warns_but_parses() {
	let case = TestCase::new(indoc! {"
        func f(x: i32) -> i32 {
            local y: i32 = x
            y
        }
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingSemicolon]);
	assert_eq!(case.function_block(0).len(), 2);
}

#[test]
fn test_unclosed_delimiter() {
	let case = TestCase::new(indoc! {"
        func f() {
            local x: i32 = 1;
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnclosedDelimiter]);
	assert_eq!(case.function_block(0).len(), 1);
}

#[test]
fn unclosed_delimiter_points_at_opener_and_stopping_token() {
	let source = indoc! {"
        func cos(self: f64) -> f64 {
            cos::cos((self)
        }
    "};
	let case = TestCase::new(source);

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnclosedDelimiter]);
	let diag = &case.diagnostics[0];
	assert_eq!(diag.message, "unclosed delimiter `(`");

	let open_paren = source.find("cos::cos(").unwrap() + "cos::cos".len();
	let close_brace = source.rfind('}').unwrap();

	assert_eq!(diag.labels.len(), 2);
	assert_eq!(diag.labels[0].range, open_paren..open_paren + 1);
	assert_eq!(diag.labels[0].message, "opened here");
	assert_eq!(diag.labels[1].range, close_brace..close_brace + 1);
	assert_eq!(diag.labels[1].message, "expected `)` before `}`");
}

#[test]
fn unclosed_delimiter_at_eof_anchors_on_opener() {
	let source = indoc! {"
        func f() {
            local x: i32 = 1;
    "};
	let case = TestCase::new(source);

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnclosedDelimiter]);
	let diag = &case.diagnostics[0];
	assert_eq!(diag.message, "unclosed delimiter `{`");

	let open_brace = source.find('{').unwrap();
	assert_eq!(diag.labels.len(), 1);
	assert_eq!(diag.labels[0].range, open_brace..open_brace + 1);
	assert_eq!(diag.labels[0].message, "expected matching `}`");
}

#[test]
fn stray_closing_delimiter_recovers_without_closing_enclosing_block() {
	let source = indoc! {"
        func sin(self: f32) -> f32 {
            sinf::sinf(self))
        }
        func after() -> i32 { 1 }
    "};
	let case = TestCase::new(source);

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let diag = &case.diagnostics[0];
	assert_eq!(diag.message, "unexpected closing delimiter `)`");
	let stray = source.find("))").unwrap() + 1;
	assert_eq!(diag.labels[0].range, stray..stray + 1);
	assert_eq!(case.function_block(0).len(), 1);
	assert_eq!(case.name(case.function_header(1).name.inner), "after");

	let case = TestCase::new(indoc! {"
        func sin(self: f32) -> f32 {
            local x = sinf::sinf(self));
            x
        }
    "});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	assert_eq!(case.function_block(0).len(), 2);
}

#[test]
fn test_invalid_function_param_type_reports_parse_error() {
	// `=` may end a slot (before a loop parameter's initial value), so `x` is
	// kept with an error type, and
	// the list reports the `=` it does not expect.
	let case = TestCase::new(indoc! {"
        func f(x: =) {}
    "});

	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::MissingComma,
		DiagnosticCode::UnexpectedToken,
	]);
	let params = case.ast.list(case.function_header(0).params);
	assert_eq!(params.len(), 1);
	assert!(matches!(
		case.ast.ty(params[0].ty.unwrap()),
		TypeExpression::Error
	));
}

#[test]
fn test_invalid_integer_literal() {
	let case = TestCase::new(indoc! {"
        func f() -> i32 {
            99999999999999999999
        }
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::InvalidNumericLiteral]);
	assert!(matches!(
		case.statement_expression(&case.function_block(0), 0),
		Expression::Int { value: 0 }
	));
}

#[test]
fn test_invalid_float_literal_empty_exponent() {
	// `1e` and `1e+` still lex as a single (malformed) Float token rather
	// than backtracking to split off `e`/`e+` as a separate identifier —
	// see the comment on `Lexer::consume_number`'s exponent handling.
	let case = TestCase::new(indoc! {"
        func f() -> f32 {
            1e
        }
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::InvalidNumericLiteral]);
	assert!(matches!(
		case.statement_expression(&case.function_block(0), 0),
		Expression::Float
	));
}

#[test]
fn test_incomplete_expression() {
	let case = TestCase::new(indoc! {"
        func binary() -> i32 { 1 + }
        func unary()  -> i32 { -   }
    "});

	case.diagnostics().assert_codes(&[
		DiagnosticCode::IncompleteExpression,
		DiagnosticCode::IncompleteExpression,
	]);
	assert!(case.function_block(0).is_empty());
	assert!(case.function_block(1).is_empty());
}

#[test]
fn test_reserved_identifier() {
	let case = TestCase::new(indoc! {"
        func f() {
            local func = 1;
        }
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
	assert_eq!(case.function_block(0).len(), 1);
}

#[test]
fn test_invalid_attribute_and_namespace_diagnostics() {
	let case = TestCase::new(indoc! {"
        #[123]
        func attr() {}

        func namespace_error(x: i32, y: i32) {
            (x + y)::value
        }
    "});

	// The expression before `::` is kept, and the name after it read on as
	// a statement of its own, missing its `;`.
	case.diagnostics().assert_codes(&[
		DiagnosticCode::InvalidAttribute,
		DiagnosticCode::InvalidItem,
		DiagnosticCode::InvalidNamespace,
		DiagnosticCode::MissingSemicolon,
	]);
	assert_eq!(case.ast.root.len(), 2);
	assert!(matches!(case.item(0), Item::Function { .. }));
}

#[test]
fn test_missing_initializer() {
	// A local needs its value where it is written; a global, like any
	// item's body, is checking's to ask for.
	let case = TestCase::new(indoc! {"
        func f() {
            local x: i32
        }
        global y: i32;
    "});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingLocalInitializer]);
	assert_eq!(case.ast.root.len(), 2);
	// The local is kept, its value an error node.
	let [statement] = *case.function_block(0) else {
		panic!("expected the local to be kept");
	};
	assert!(matches!(
		statement,
		Entry::Statement(Statement::LocalDefinition { value, .. })
			if matches!(case.ast.expr(value), Expression::Error)
	));
	assert!(matches!(case.item(1), Item::Global { value: None, .. }));
}

#[test]
fn test_missing_comma_between_struct_fields_warns_but_parses() {
	let case = TestCase::new(indoc! {"
        struct Pair(
            left: i32
            right: i32,
        );
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingComma]);
	assert_eq!(case.struct_fields(0).len(), 2);
}

#[test]
fn test_module_pub_items_and_associated_types() {
	let case = TestCase::new(indoc! {"
        pub mod math {
            pub func zero() -> i32 {
                0
            }
        }

        pub struct Counter(
            value: i32,
        );

        pub trait Iterator {
            type Item: Show + Clone;
            func next(self: Self) -> Self::Item;
        }

        impl Range: Iterator {
            type Item = i32;

            func next(self: Self) -> Self::Item {
                0
            }
        }
    "});

	case.diagnostics().assert_none();

	let Item::Module { items, .. } = case.item(0) else {
		panic!("expected public module")
	};
	assert!(case.item_pub_at(0).is_some());
	let function = case.ast.ids(*items).next().unwrap();
	assert!(matches!(case.ast.item(function), Item::Function { .. }));
	assert!(case.ast.item_prefix(function).pub_at.is_some());

	assert!(
		matches!(case.item(1), Item::Struct { .. }),
		"expected public struct"
	);
	assert!(case.item_pub_at(1).is_some());

	let Item::Trait {
		items: trait_items, ..
	} = case.item(2)
	else {
		panic!("expected public trait")
	};
	assert!(case.item_pub_at(2).is_some());
	assert!(matches!(
		case.ast.list(*trait_items)[0],
		Item::TypeAlias { ref bounds, .. }
			if matches!(
				bounds.map(|b| case.ast.bound(b)),
				Some(BoundExpression::BoundList(list)) if list.len() == 2
			)
	));

	let Item::TraitImpl {
		items: impl_items, ..
	} = case.item(3)
	else {
		panic!("expected trait impl")
	};
	assert!(matches!(
		case.ast.list(*impl_items)[0],
		Item::TypeAlias { body: Some(_), .. }
	));
}

#[test]
fn test_external_module_item() {
	let case = TestCase::new("mod math;");

	case.diagnostics().assert_none();

	let Item::ModuleDeclaration { name, .. } = case.item(0) else {
		panic!("expected external module")
	};

	assert!(case.item_pub_at(0).is_none());
	assert_eq!(case.strings.resolve(name.inner), Some("math"));
}

#[test]
fn test_package_instances() {
	let case = TestCase::new(indoc! {"
        use package(\"math\") as math;
        pub use package(\"math\") as math2;
    "});

	case.diagnostics().assert_none();

	let Item::Use { tree } = *case.item(0) else {
		panic!("expected a use item, got {}", item_kind(case.item(0)))
	};
	let UseTree::Package {
		package,
		type_args,
		rest: UsePackageRest::Alias(alias),
	} = case.ast.use_tree(tree)
	else {
		panic!("expected a package use");
	};
	assert!(case.item_pub_at(0).is_none());
	assert!(type_args.is_none());
	assert!(!case.item(0).ends_in_brace());
	assert_eq!(
		package.extract_str(&case.files.get(case.file_id).unwrap().source),
		"\"math\"",
		"the key stays as written, quotes included"
	);
	assert_eq!(case.strings.resolve(alias.inner), Some("math"));

	let Item::Use { tree } = *case.item(1) else {
		panic!("expected a use item, got {}", item_kind(case.item(1)))
	};
	let UseTree::Package {
		type_args,
		rest: UsePackageRest::Alias(alias),
		..
	} = case.ast.use_tree(tree)
	else {
		panic!("expected a package use");
	};
	assert!(case.item_pub_at(1).is_some());
	assert!(type_args.is_none());
	assert_eq!(case.strings.resolve(alias.inner), Some("math2"));
}

#[test]
fn test_package_instance_with_named_generic_args() {
	let case = TestCase::new(indoc! {"
        use package(\"alloc\")::<
            M = heap,
            CAP = 64,
            MAX = LIMIT,
            Slice = heap::*[u8; 4],
        > as alloc;
        pub use package(\"empty\")::<> as empty;
        use package(\"alloc\")::<M = heap>::{Vec, Box};
        func after() {}
    "});

	case.diagnostics().assert_none();

	let Item::Use { tree } = *case.item(0) else {
		panic!("expected a use item");
	};
	let UseTree::Package {
		type_args: Some(args_id),
		rest: UsePackageRest::Alias(alias),
		..
	} = case.ast.use_tree(tree)
	else {
		panic!("expected a package use with arguments");
	};
	assert_eq!(case.strings.resolve(alias.inner), Some("alloc"));
	let args = case.ast.type_args(args_id);
	let labels = case.ast.list(args.labels.unwrap());
	let values = case.ast.list(args.values);
	assert_eq!(labels.len(), 4);
	assert_eq!(values.len(), 4);
	assert_eq!(case.name(labels[0].inner), "M");
	assert!(matches!(values[0], GenericArgument::Type(_)));
	assert_eq!(case.name(labels[1].inner), "CAP");
	assert!(matches!(values[1], GenericArgument::Const(_)));
	assert_eq!(case.name(labels[2].inner), "MAX");
	assert!(matches!(values[2], GenericArgument::Type(_)));
	assert_eq!(case.name(labels[3].inner), "Slice");
	assert!(matches!(values[3], GenericArgument::Type(_)));

	let Item::Use { tree } = *case.item(1) else {
		panic!("expected empty-args package use");
	};
	let UseTree::Package {
		type_args: Some(empty_id),
		rest: UsePackageRest::Alias(alias),
		..
	} = case.ast.use_tree(tree)
	else {
		panic!("expected empty-args package use");
	};
	assert!(case.item_pub_at(1).is_some());
	assert_eq!(case.strings.resolve(alias.inner), Some("empty"));
	assert!(
		case.ast
			.list(case.ast.type_args(empty_id).values)
			.is_empty()
	);

	let Item::Use { tree } = *case.item(2) else {
		panic!("expected package use group");
	};
	assert!(matches!(
		case.ast.use_tree(tree),
		UseTree::Package {
			type_args: Some(_),
			rest: UsePackageRest::Group { .. },
			..
		}
	));

	assert!(matches!(case.item(3), Item::Function { .. }));
}

#[test]
fn test_package_instance_named_args_error_recovery() {
	// Missing alias after `::<...>` still parses the arguments.
	let missing_alias = TestCase::new("use package(\"alloc\")::<M = heap>;");
	missing_alias
		.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingPackageAlias]);
	let Item::Use { tree } = *missing_alias.item(0) else {
		panic!("expected use item");
	};
	let UseTree::Package {
		type_args: Some(args_id),
		..
	} = missing_alias.ast.use_tree(tree)
	else {
		panic!("expected package use with recovered arguments");
	};
	assert_eq!(
		missing_alias
			.ast
			.list(missing_alias.ast.type_args(args_id).values)
			.len(),
		1
	);

	// Unclosed `<` reports an error.
	let unclosed = TestCase::new("use package(\"alloc\")::<M = heap");
	assert!(!unclosed.diagnostics.is_empty());
}

#[test]
fn generic_binding_supports_combined_constraint_and_value() {
	let case = TestCase::new(
		"func f<M: Memory::{ Size: UnsignedInt == u32, const ALIGN: u32 == 8 }>() {}",
	);
	case.diagnostics().assert_none();
	assert!(matches!(case.item(0), Item::Function { .. }));
	let GenericParam::Type {
		bounds: Some(bound),
		..
	} = case.ast.list(case.generic_params(0))[0]
	else {
		panic!("expected bounded type param");
	};
	let BoundExpression::WithBindings { bindings, .. } = case.ast.bound(bound)
	else {
		panic!("expected WithBindings");
	};
	let entries = case.ast.list(bindings);
	assert_eq!(entries.len(), 2);
	assert!(matches!(
		entries[0].kind,
		GenericBindingKind::TypeBoundEquals(_, _)
	));
	assert!(matches!(
		entries[1].kind,
		GenericBindingKind::ConstTypeCompare(_, ConstCompareOp::Eq, _)
	));
}

/// A bound reads its members' constraints after `::`, in braces; a `::`
/// followed by anything else, in a bound or a type, is a missing segment,
/// reported and kept.
#[test]
fn a_bound_constrains_its_members_after_colons() {
	let case = TestCase::new("func f<M: core::Memory::{ Size == u32 }>() {}");
	case.diagnostics().assert_none();
	let GenericParam::Type {
		bounds: Some(bound),
		..
	} = case.ast.list(case.generic_params(0))[0]
	else {
		panic!("expected a bounded type parameter");
	};
	let BoundExpression::WithBindings { path, bindings, .. } =
		case.ast.bound(bound)
	else {
		panic!("expected the bound's member group");
	};
	assert_eq!(case.ast.list(path).len(), 2);
	assert_eq!(case.ast.list(bindings).len(), 1);

	// Missing after `::`, before the parameters close.
	let case = TestCase::new("func f<M: core::>() {}");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::InvalidNamespace]);
	let GenericParam::Type {
		bounds: Some(bound),
		..
	} = case.ast.list(case.generic_params(0))[0]
	else {
		panic!("expected a bounded type parameter");
	};
	let BoundExpression::Path(path) = case.ast.bound(bound) else {
		panic!("expected a path bound");
	};
	assert_eq!(case.ast.list(path).len(), 2);

	// A type's `::` before a body is a missing segment, not a member group:
	// the body is still the function's.
	let case = TestCase::new("func f() -> core:: {}");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	assert!(matches!(case.item(0), Item::Function { body: Some(_), .. }));
}

/// A segment's type arguments, rendered as written: `T = type` for a named
/// one, `T` for a shorthand, `type` or `literal` for a positional one.
fn rendered_type_args(case: &TestCase, segment: &PathSegment) -> Vec<String> {
	let values =
		case.ast
			.list(case.ast.type_arg_values(segment))
			.iter()
			.map(|&arg| match arg {
				GenericArgument::Type(_) => "type",
				GenericArgument::Const(_) => "literal",
			});
	let args = case.ast.segment_type_args(segment);
	match args.and_then(|args| args.labels) {
		None => values.map(str::to_string).collect(),
		Some(labels) => case
			.ast
			.list(labels)
			.iter()
			.zip(values)
			.enumerate()
			.map(|(at, (label, value))| {
				let label = case.name(label.inner);
				if case.ast.is_shorthand(args.unwrap(), at) {
					label.to_string()
				} else {
					format!("{label} = {value}")
				}
			})
			.collect(),
	}
}

/// The first segment of the callee of statement `index`, a call, in the
/// first function.
fn call_segment_at(case: &TestCase, index: usize) -> PathSegment {
	let Expression::Call { callee, .. } =
		case.statement_expression(&case.function_block(0), index)
	else {
		panic!("expected a call")
	};
	let Expression::Path(segments) = case.ast.expr(callee) else {
		panic!("expected a path callee")
	};
	case.ast.list(segments)[0]
}

/// The segments of the type alias at `index`.
fn alias_segments(case: &TestCase, index: usize) -> Vec<PathSegment> {
	let Item::TypeAlias {
		body: Some(body), ..
	} = case.item(index)
	else {
		panic!("expected a type alias with a body")
	};
	let TypeExpression::Path(segments) = case.ast.ty(*body) else {
		panic!("expected a path type")
	};
	case.ast.list(segments).to_vec()
}

/// In a type, `<…>` after a name is positional and `::<…>` is named, and
/// the path goes on after either. `T` alone is shorthand for `T = T`. A
/// name takes one list.
#[test]
fn a_type_names_its_arguments_after_colons() {
	let case = TestCase::new(indoc! {"
		type A = Pair::<B = u8, A = 4>::Item;
		type B = Pair<u8, 4>::Item;
		type C = Pair<u8>::<A = u8>;
		type D = Pair::<A, B = A>;
	"});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	case.diagnostics()
		.assert_error_saying("type arguments are already written on this name");
	let named = alias_segments(&case, 0);
	assert_eq!(named.len(), 2);
	assert_eq!(
		rendered_type_args(&case, &named[0]),
		["B = type", "A = literal"]
	);
	let positional = alias_segments(&case, 1);
	assert_eq!(
		rendered_type_args(&case, &positional[0]),
		["type", "literal"]
	);
	// The second list is dropped; the first is kept.
	let twice = alias_segments(&case, 2);
	assert_eq!(rendered_type_args(&case, &twice[0]), ["type"]);
	// The shorthand's value is the path `A`, at its label.
	let shorthand = alias_segments(&case, 3);
	assert_eq!(rendered_type_args(&case, &shorthand[0]), ["A", "B = type"]);
}

/// In an expression, type arguments are only named, after `::`, as a
/// type's named ones are: a bare name is a shorthand, and an argument
/// written without a name is reported where its name should be.
#[test]
fn an_expression_names_its_type_arguments() {
	let case = TestCase::new("func f() { id::<T = u8, U, N = 4>(1); }");
	case.diagnostics().assert_none();
	assert_eq!(
		rendered_type_args(&case, &call_segment_at(&case, 0)),
		["T = type", "U", "N = literal"]
	);

	let case = TestCase::new("func f() { id::<4>(1); }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
}

/// A list still being typed ends where what encloses it does, reported
/// once as unclosed, and keeps what it read, along with where it stopped:
/// the path and the code after it are kept too.
#[test]
fn an_unclosed_type_argument_list_keeps_what_it_read() {
	let source = "type X = Pair::<A = u8;\nfunc g() {}";
	let case = TestCase::new(source);
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnclosedDelimiter]);
	let segment = alias_segments(&case, 0)[0];
	assert_eq!(rendered_type_args(&case, &segment), ["A = type"]);
	let at = |text: &str| TextOffset::from(source.find(text).unwrap() as u32);
	assert_eq!(
		case.ast.segment_type_args(&segment).unwrap().span,
		TextSpan::new(at("<"), at(";"))
	);
	assert!(matches!(case.item(1), Item::Function { .. }));

	// Two arguments without a comma between them: the comma is reported,
	// and the list goes on to its `>`.
	let case = TestCase::new("type X = Pair<u8 u16>;");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingComma]);
	assert_eq!(
		rendered_type_args(&case, &alias_segments(&case, 0)[0]),
		["type", "type"]
	);
}

/// A package instance is an item like any other, so it is not limited to the
/// package root.
#[test]
fn test_package_instance_in_a_nested_module() {
	let case = TestCase::new(indoc! {"
        mod outer {
            mod inner {
                pub use package(\"math\") as math;
            }
        }
    "});

	case.diagnostics().assert_none();
	let Item::Module { items, .. } = case.item(0) else {
		panic!("expected a module")
	};
	let Item::Module { items, .. } = &case.ast.list(*items)[0] else {
		panic!("expected a nested module")
	};
	let instance = case.ast.ids(*items).next().unwrap();
	assert!(matches!(
		case.ast.item(instance),
		Item::Use { tree } if matches!(case.ast.use_tree(tree), UseTree::Package { .. })
	));
	assert!(case.ast.item_prefix(instance).pub_at.is_some());
}

#[test]
fn test_package_instance_requires_an_alias() {
	let case = TestCase::new("use package(\"math\");");

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingPackageAlias]);
}

/// Assignment does not associate, as comparison does not: an assignment's
/// value is `()`, so neither `(a = b) = c` nor `a = (b = c)` means anything
/// (the latter would even check, for an `a` of type `()`).
#[test]
fn chained_assignments_are_an_error() {
	for source in ["a = b = c", "a += b += c", "a = b += c", "a = b = c = d"] {
		TestCase::new(&format!("func f() {{ {source} }}"))
			.diagnostics()
			.assert_error(DiagnosticCode::ChainedAssignment);
	}
	TestCase::new("func f() { a = b = c }")
		.diagnostics()
		.assert_codes(&[DiagnosticCode::ChainedAssignment]);
	// Written parentheses are a tuple, not a chain: what they assign to is
	// the checker's to judge.
	assert_eq!(shape_of("(a = b) = c"), "(= (tuple (= a b)) c)");
	assert_eq!(shape_of("a = (b = c)"), "(= a (tuple (= b c)))");
	// One mistake, one diagnostic: the second `=` continues the assignment,
	// not the `if`.
	TestCase::new("func f() { x = if (c) { 1 } else { 2 } = y }")
		.diagnostics()
		.assert_codes(&[DiagnosticCode::ChainedAssignment]);
}

#[test]
fn test_chained_comparison_error() {
	let case = TestCase::new(indoc! {"
        func f(a: i32, b: i32, c: i32) -> bool {
            a < b < c
        }
    "});

	case.diagnostics()
		.assert_codes(&[DiagnosticCode::ChainedComparison]);
	let Expression::Binary { left, operator, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected outer comparison")
	};
	assert_eq!(operator, BinaryOp::Less);
	assert!(matches!(
		case.ast.expr(left),
		Expression::Binary {
			operator: BinaryOp::Less,
			..
		}
	));
}

// ── Generics ─────────────────────────────────────────────────────────────────

#[test]
fn test_generic_signatures() {
	let case = TestCase::new(indoc! {"
        func zip<T, U: Show + Clone, V: Scalable>(left: T, middle: U, right: V) -> U {
            middle
        }
    "});
	case.diagnostics().assert_none();

	let header = case.function_header(0);
	let params: Vec<&str> = case
		.ast
		.list(case.generic_params(0))
		.iter()
		.map(|param| case.name(param.name().inner))
		.collect();
	assert_eq!(params, ["T", "U", "V"]);
	// only the bounded ones carry a bound expression
	let bounded: Vec<bool> = case
		.ast
		.list(case.generic_params(0))
		.iter()
		.map(|param| bounds(param).is_some())
		.collect();
	assert_eq!(bounded, [false, true, true]);
	assert_eq!(header.params.len(), 3);
	assert!(header.result.is_some());
}

/// Every item's header may end in `where (...)`, before its body or `;`,
/// with or without generic parameters.
#[test]
fn a_where_clause_ends_every_items_header() {
	let case = TestCase::new(indoc! {"
        func f<T>(x: T) -> T where (T: Eq + Hash) { x }
        func g() where (Self: Eq);
        struct Pair<T>(a: T, b: T) where (T: Eq);
        trait Show: Format where (Self: StackValue) {
            func shown<M: Memory>(self: M::*Self) where (Self: Slice::{ Value: Sized });
        }
        impl<T> Pair<T>: Show where (T: Show) {}
        impl<T> Pair<T> where (T: Eq);
        type Same<T> = Pair<T> where (T: Eq);
        package type Item where (Item: Eq);
        import \"env\" as env {
            func log(x: i32) where (Self: Eq);
        }
    "});
	case.diagnostics().assert_none();
	insta::assert_snapshot!(case.tree());
}

/// `const C: T` in a `where (...)` is a constant's clause, spanned from
/// `const` through its type, beside a bound.
#[test]
fn a_constant_clause_is_a_where_predicate() {
	let source = indoc! {"
        func f<T>() where (const <Wrap<T>>::K: u8, T: Eq) {}
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let text = |span: TextSpan| span.extract_str(source);
	let id = case.ast.ids(case.ast.root).next().unwrap();
	let predicates = case.ast.item_scope(id).unwrap().predicates.unwrap();
	let spans: Vec<&str> = case
		.ast
		.spans(predicates.list)
		.iter()
		.map(|&s| text(s))
		.collect();
	assert_eq!(spans, ["const <Wrap<T>>::K: u8", "T: Eq"]);
	let WherePredicate::Representable { constant, ty } =
		case.ast.list(predicates.list)[0]
	else {
		panic!("a constant's clause");
	};
	assert_eq!(text(case.ast.const_span(constant)), "<Wrap<T>>::K");
	assert_eq!(text(case.ast.type_span(ty)), "u8");
}

/// A constant's clause narrows a named constant, so only a path is read
/// there: a literal or `_` is a syntax error.
#[test]
fn a_constant_clause_names_its_constant_by_a_path() {
	TestCase::new("func f() where (const 4: u8) {}")
		.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
	TestCase::new("func f() where (const _: u8) {}")
		.diagnostics()
		.assert_error(DiagnosticCode::ReservedIdentifier);
}

#[test]
fn const_comparison_predicates_parse_in_where_and_bindings() {
	let source = indoc! {"
        func f<V: Vector::{ const LANES >= 4, const LANES: u32 <= 16 }, const L: u32>()
            where (const L >= 0, const L <<V as Vector>::LANES, const L == 2, const L > -1) {}
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let id = case.ast.ids(case.ast.root).next().unwrap();
	let predicates = case.ast.item_scope(id).unwrap().predicates.unwrap();
	let ops: Vec<ConstCompareOp> = case
		.ast
		.list(predicates.list)
		.iter()
		.map(|p| match *p {
			WherePredicate::Compare { op, .. } => op,
			_ => panic!("expected comparison predicate"),
		})
		.collect();
	assert_eq!(
		ops,
		[
			ConstCompareOp::Ge,
			ConstCompareOp::Lt,
			ConstCompareOp::Eq,
			ConstCompareOp::Gt,
		]
	);
}

/// A clause is kept apart from the parameters, each with its own span, and
/// an item writing only the clause has a scope without parameters.
#[test]
fn a_where_clause_and_parameters_are_each_spanned() {
	let source = indoc! {"
        func f<M: Memory>() where (Self: Slice::{ Value: Sized }, M: Eq) {}
        func g() where (Self: Eq) {}
        func h<T>() {}
        func k() {}
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let text = |span: TextSpan| span.extract_str(source);
	let scope = |index: usize| {
		let id = case.ast.ids(case.ast.root).nth(index).unwrap();
		case.ast.item_scope(id)
	};

	let both = scope(0).unwrap();
	assert_eq!(text(both.params.unwrap().span), "<M: Memory>");
	let predicates = both.predicates.unwrap();
	assert_eq!(
		text(predicates.span),
		"where (Self: Slice::{ Value: Sized }, M: Eq)"
	);
	let spans: Vec<&str> = case
		.ast
		.spans(predicates.list)
		.iter()
		.map(|&s| text(s))
		.collect();
	assert_eq!(spans, ["Self: Slice::{ Value: Sized }", "M: Eq"]);
	let WherePredicate::Bound { subject, bound } =
		case.ast.list(predicates.list)[0]
	else {
		panic!("a bound predicate");
	};
	assert_eq!(text(case.ast.types.spans[usize::from(subject)]), "Self");
	assert_eq!(
		text(case.ast.bounds.spans[usize::from(bound)]),
		"Slice::{ Value: Sized }"
	);

	let only_clause = scope(1).unwrap();
	assert!(only_clause.params.is_none());
	assert_eq!(
		text(only_clause.predicates.unwrap().span),
		"where (Self: Eq)"
	);

	let only_params = scope(2).unwrap();
	assert!(only_params.predicates.is_none());

	assert!(scope(3).is_none());
}

/// A clause is parenthesized, and each predicate has its `:`; a malformed
/// one is reported first at the token, the item's recovery following.
#[test]
fn a_malformed_where_clause_is_reported_at_its_token() {
	for (source, expected) in [
		("func f<T>() where T: Eq {}", "T"),
		("func f<T>() where (T Eq) {}", "Eq"),
	] {
		let case = TestCase::new(source);
		let error = case
			.diagnostics()
			.errors()
			.next()
			.unwrap_or_else(|| panic!("{source}: expected an error"));
		assert_eq!(
			error.code.as_deref(),
			Some(DiagnosticCode::UnexpectedToken.code()),
			"{source}"
		);
		let label = &error.labels[0];
		assert_eq!(&source[label.range.clone()], expected, "{source}");
	}
}

#[test]
fn a_type_parameter_and_a_binding_span_what_is_written() {
	let source = "func f<T: Memory::{ Size == u32 }, const N: u8>() {}";
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let text = |span: TextSpan| span.extract_str(source);
	let generic_params = case.generic_params(0);
	let params = case.ast.list(generic_params);
	let spans = case.ast.spans(generic_params);
	assert_eq!(text(spans[0]), "T: Memory::{ Size == u32 }");
	assert_eq!(text(spans[1]), "const N: u8");
	let Some(BoundExpression::WithBindings { bindings, .. }) =
		bounds(&params[0]).map(|bound| case.ast.bound(bound))
	else {
		panic!("expected a bound with bindings")
	};
	assert_eq!(text(case.ast.spans(bindings)[0]), "Size == u32");
}

#[test]
fn a_constant_parameter_is_marked_and_typed() {
	let case = TestCase::new("func f<T: Add, const N: u32>() {}");
	case.diagnostics().assert_none();
	let [first, second] = case.ast.list(case.generic_params(0)) else {
		panic!("expected two parameters")
	};
	assert!(matches!(
		*first,
		GenericParam::Type {
			bounds: Some(_),
			..
		}
	));
	let GenericParam::Const { name, ty, .. } = second else {
		panic!("expected a constant parameter")
	};
	assert_eq!(case.name(name.inner), "N");
	assert!(matches!(case.ast.ty(*ty), TypeExpression::Ident(_)));

	// A constant's type is always written.
	let case = TestCase::new("func f<const N>() {}");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
}

#[test]
fn a_type_argument_is_a_constant_only_when_it_is_a_literal() {
	let case = TestCase::new(indoc! {"
        func f() {
            g::<A = u32, B = 5, C = -1, D = True, E = 'a', F = SIZE, G = T::N, H = _>();
        }
    "});
	case.diagnostics().assert_none();
	assert_eq!(
		call_type_args(&case, 0),
		[
			"type", "literal", "literal", "type", "literal", "type", "type",
			"type"
		]
	);
}

#[test]
fn a_const_marker_on_a_type_argument_is_rejected() {
	let case = TestCase::new("func f() { g::<const 5, const SIZE>(); }");
	case.diagnostics()
		.assert_error(DiagnosticCode::ReservedIdentifier);
}

#[test]
fn a_type_path_takes_constant_arguments() {
	let case = TestCase::new("func f<const N: u32>(b: Buffer<u8, N, 4>) {}");
	case.diagnostics().assert_none();
	let TypeExpression::Path(segments) =
		case.ast
			.ty(case.ast.list(case.function_header(0).params)[0].ty.unwrap())
	else {
		panic!("expected a path")
	};
	let segments = case.ast.list(segments);
	assert!(matches!(
		case.ast.list(case.ast.type_arg_values(&segments[0])),
		&[
			GenericArgument::Type(_),
			GenericArgument::Type(path),
			GenericArgument::Const(literal),
		] if matches!(case.ast.ty(path), TypeExpression::Ident(_))
			&& matches!(
				case.ast.constant(literal),
				ConstArgument::Literal(Literal::Int(4))
			)
	));
}

#[test]
fn an_array_length_is_a_literal_or_a_path() {
	let case = TestCase::new(indoc! {"
        func f(a: heap::*[u8; N], b: heap::*[u8; T::SIZE]) {
            local c = [0; SIZE];
        }
    "});
	case.diagnostics().assert_none();
	let params = case.ast.list(case.function_header(0).params);
	let length = |param: &FunctionParam| {
		let TypeExpression::Array { length, .. } =
			pointee(&case.ast, case.ast.ty(param.ty.unwrap()))
		else {
			panic!("expected an array type")
		};
		case.ast.constant(length)
	};
	// A single name is kept as one, without a path.
	assert!(matches!(
		length(&params[0]),
		ConstArgument::Named(ConstPath::Ident(_))
	));
	assert!(matches!(
		length(&params[1]),
		ConstArgument::Named(ConstPath::Path(path)) if path.len() == 2
	));
	let Expression::ArrayRepeat { count, .. } =
		case.local_definition_value(&case.function_block(0), 0)
	else {
		panic!("expected an array repeat")
	};
	assert!(matches!(
		case.ast.constant(count),
		ConstArgument::Named(ConstPath::Ident(_))
	));

	// Only a constant can be a length, so a `const` marker is rejected; and a
	// computation is not one.
	let case = TestCase::new("func f(a: heap::*[u8; const N]) {}");
	case.diagnostics()
		.assert_error(DiagnosticCode::ReservedIdentifier);
	let case = TestCase::new("func f(a: heap::*[u8; N + 1]) {}");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
}

#[test]
fn a_constant_path_may_start_from_a_bracketed_type() {
	let case = TestCase::new(indoc! {"
        func f(
            a: heap::*[u8; <T as Array>::SIZE],
            b: heap::*[u8; <heap::*[u8; 4]>::SIZE],
            c: Buffer<<<T as Tr>::Item as Array>::SIZE>,
        ) {
            local d = [0; <T as Array>::SIZE];
        }
    "});
	case.diagnostics().assert_none();
	let params = case.ast.list(case.function_header(0).params);
	let length = |at: usize| {
		let TypeExpression::Array { length, .. } =
			pointee(&case.ast, case.ast.ty(params[at].ty.unwrap()))
		else {
			panic!("expected an array type")
		};
		case.ast.constant(length)
	};
	assert!(matches!(
		length(0),
		ConstArgument::Named(ConstPath::QualifiedPath { segments, .. })
			if segments.len() == 1
	));
	assert!(matches!(
		length(1),
		ConstArgument::Named(ConstPath::Grouped { .. })
	));
	let TypeExpression::Path(segments) = case.ast.ty(params[2].ty.unwrap())
	else {
		panic!("expected a path")
	};
	assert!(matches!(
		case.ast.list(case.ast.type_arg_values(&case.ast.list(segments)[0])),
		&[GenericArgument::Type(ty)]
			if matches!(
				case.ast.ty(ty),
				TypeExpression::QualifiedPath { .. }
			)
	));
	let Expression::ArrayRepeat { count, .. } =
		case.local_definition_value(&case.function_block(0), 0)
	else {
		panic!("expected an array repeat")
	};
	assert!(matches!(
		case.ast.constant(count),
		ConstArgument::Named(ConstPath::QualifiedPath { .. })
	));
}

#[test]
fn an_array_length_can_be_left_to_its_context() {
	let case = TestCase::new("func f() { local a: heap::*[u8; _] = [0; _]; }");
	case.diagnostics().assert_none();
	let Entry::Statement(Statement::LocalDefinition { ty: Some(ty), .. }) =
		case.function_block(0)[0]
	else {
		panic!("expected a local with a type")
	};
	let TypeExpression::Array { length, .. } =
		pointee(&case.ast, case.ast.ty(ty))
	else {
		panic!("expected an array type")
	};
	assert!(matches!(case.ast.constant(length), ConstArgument::Infer));
	let Expression::ArrayRepeat { count, .. } =
		case.local_definition_value(&case.function_block(0), 0)
	else {
		panic!("expected an array repeat")
	};
	assert!(matches!(case.ast.constant(count), ConstArgument::Infer));

	let case = TestCase::new("func f() { local b = [0; const _]; }");
	case.diagnostics()
		.assert_error(DiagnosticCode::ReservedIdentifier);
}

#[test]
fn test_generic_struct() {
	let case = TestCase::new(indoc! {"
        struct Pair<T, U>(
            first: T,
            second: U,
        );
    "});
	case.diagnostics().assert_none();
	let generic_params = case.generic_params(0);
	let Item::Struct { name, fields, .. } = case.item(0) else {
		panic!("expected struct item")
	};
	assert_eq!(case.strings.resolve(name.inner), Some("Pair"));
	assert_eq!(generic_params.len(), 2);
	assert_eq!(
		case.strings
			.resolve(case.ast.list(generic_params)[0].name().inner),
		Some("T")
	);
	assert!(bounds(&case.ast.list(generic_params)[0]).is_none());
	assert_eq!(
		case.strings
			.resolve(case.ast.list(generic_params)[1].name().inner),
		Some("U")
	);
	assert!(bounds(&case.ast.list(generic_params)[1]).is_none());
	assert_eq!(fields.len(), 2);
}

#[test]
fn test_generic_struct_with_bounds() {
	let case = TestCase::new(indoc! {"
        struct Wrapper<T: Add + Clone>(
            value: T,
        );
    "});
	case.diagnostics().assert_none();
	assert!(matches!(case.item(0), Item::Struct { .. }));
	let generic_params = case.generic_params(0);
	assert_eq!(generic_params.len(), 1);
	assert!(matches!(
		bounds(&case.ast.list(generic_params)[0]).map(|b| case.ast.bound(b)),
		Some(BoundExpression::BoundList(list)) if list.len() == 2
	));
}

#[test]
fn an_associated_type_keeps_its_generics() {
	// Generic like any type alias as written; checking reports what it does
	// not support yet.
	let case = TestCase::new("trait T { type Item<U>: Eq; }");
	case.diagnostics().assert_none();
	let Item::Trait { items, .. } = case.item(0) else {
		panic!("expected a trait")
	};
	let member = case.ast.ids(*items).next().unwrap();
	assert!(matches!(case.ast.item(member), Item::TypeAlias { .. }));
	let params = case.ast.generic_params(member);
	assert_eq!(case.name(case.ast.list(params)[0].name().inner), "U");
}

#[test]
fn imported_items_cannot_be_generic() {
	// The host provides one function per import, so there is nothing to
	// instantiate: `<...>` is reported where it is written, and the entry
	// is still read.
	let source = "import \"env\" as env { func log<T>(x: T); }";
	let case = TestCase::new(source);
	case.diagnostics().assert_error_with(
		DiagnosticCode::UnexpectedToken,
		|diagnostic| {
			assert_eq!(diagnostic.message, "imported items cannot be generic");
			let at = source.find("<T>").unwrap();
			assert_eq!(diagnostic.labels[0].range, at..at + 3);
		},
	);
	let Item::Import { entries, .. } = case.item(0) else {
		panic!("expected an import")
	};
	assert_eq!(entries.len(), 1);
}

#[test]
fn test_import_alias_and_entry_kinds() {
	let case = TestCase::new(indoc! {"
        import \"env\" as host {
            func log(message: string);
            global mut counter: i32;
            memory MEM: u32;
        }
    "});

	case.diagnostics().assert_none();
	let Item::Import {
		internal_name,
		entries: items,
		..
	} = case.item(0)
	else {
		panic!("expected import block")
	};
	assert_eq!(case.strings.resolve(internal_name.inner), Some("host"));
	assert!(matches!(
		case.ast.list(*items)[0],
		ImportEntry::Declaration {
			declaration: ImportDeclaration::Function { .. },
			..
		}
	));
	assert!(matches!(
		case.ast.list(*items)[1],
		ImportEntry::Declaration {
			declaration: ImportDeclaration::Global {
				mut_at: Some(_),
				..
			},
			..
		}
	));
	assert!(matches!(
		case.ast.list(*items)[2],
		ImportEntry::Declaration {
			declaration: ImportDeclaration::Memory { .. },
			..
		}
	));
}

#[test]
fn import_blocks_accept_private_use_trees() {
	let case = TestCase::new(indoc! {r#"
		import "host" as host {
			use super::Packet;
			use super::{Width, Packet as Message};
			use super::*;
			memory io: Width;
			func send(bytes: io::*[Message]);
		}
	"#});
	case.diagnostics().assert_none();
	let Item::Import { entries: items, .. } = case.item(0) else {
		panic!("expected import block")
	};
	assert_eq!(items.len(), 5);
	assert!(matches!(
		case.ast.list(*items)[0],
		ImportEntry::Use { pub_at: None, .. }
	));
	assert!(matches!(
		case.ast.list(*items)[1],
		ImportEntry::Use { pub_at: None, .. }
	));
	assert!(matches!(
		case.ast.list(*items)[2],
		ImportEntry::Use { pub_at: None, .. }
	));
	assert!(matches!(
		case.ast.list(*items)[3],
		ImportEntry::Declaration {
			declaration: ImportDeclaration::Memory { .. },
			..
		}
	));
}

#[test]
fn import_blocks_preserve_reexport_visibility() {
	let case = TestCase::new(
		r#"import "host" as host { pub use super::{Packet, Width}; func send(); }"#,
	);
	case.diagnostics().assert_none();
	let Item::Import { entries: items, .. } = case.item(0) else {
		panic!("expected import block")
	};
	let ImportEntry::Use {
		pub_at: Some(at), ..
	} = case.ast.list(*items)[0]
	else {
		panic!("expected a public use item");
	};
	assert_eq!(
		Keyword::Pub
			.span_at(at)
			.extract_str(&case.files.get(case.file_id).unwrap().source),
		"pub"
	);
	assert!(matches!(
		case.ast.list(*items)[1],
		ImportEntry::Declaration {
			declaration: ImportDeclaration::Function { .. },
			..
		}
	));
}

#[test]
fn import_entries_may_name_the_host_field_they_import() {
	let source = r#"import "env" as env {
		"Log": func log(value: u32);
		"g": global mut counter: i32;
		"mem": memory heap: u32;
		func plain();
	}"#;
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let Item::Import { entries: items, .. } = case.item(0) else {
		panic!("expected import block")
	};
	let fields: Vec<_> = case
		.ast
		.spanned(*items)
		.map(|entry| {
			let ImportEntry::Declaration { external_name, .. } = entry.inner
			else {
				panic!("expected a declaration")
			};
			(
				external_name.map(|span| span.extract_str(source)),
				entry.span.extract_str(source).split(':').next(),
			)
		})
		.collect();
	assert_eq!(
		fields,
		[
			(Some(r#""Log""#), Some(r#""Log""#)),
			(Some(r#""g""#), Some(r#""g""#)),
			(Some(r#""mem""#), Some(r#""mem""#)),
			(None, Some("func plain()")),
		],
		"an entry with a field name starts at it"
	);
}

#[test]
fn a_use_in_an_import_block_takes_no_host_field_name() {
	let case = TestCase::new(r#"import "host" as host { "x": use super::y; }"#);
	case.diagnostics().assert_error(DiagnosticCode::InvalidItem);
}

#[test]
fn test_turbofish_call() {
	let case = TestCase::new(indoc! {"
        func main() {
            identity::<i32>(42)
        }
    "});
	case.diagnostics().assert_none();

	let statements = case.function_block(0);
	let Expression::Call {
		callee, arguments, ..
	} = case.statement_expression(&statements, 0)
	else {
		panic!("expected a call")
	};
	assert_eq!(case.positional(arguments).len(), 1);
	let Expression::Path(segments) = case.ast.expr(callee) else {
		panic!("expected a path callee")
	};
	let segments = case.ast.list(segments);
	// the turbofish binds to the final segment, not to the call
	assert_eq!(segments.len(), 1);
	assert_eq!(case.name(segments[0].ident.inner), "identity");
	assert_eq!(case.ast.type_arg_values(&segments[0]).len(), 1);
}

#[test]
fn test_turbofish_method_call() {
	let case = TestCase::new(indoc! {"
        func main(obj: Foo) {
            obj.transform::<i32>()
        }
    "});
	case.diagnostics().assert_none();

	let statements = case.function_block(0);
	// a called member's turbofish is its method's
	let Expression::Call {
		callee, arguments, ..
	} = case.statement_expression(&statements, 0)
	else {
		panic!("expected a method call")
	};
	let Expression::ObjectAccess { member, .. } = case.ast.expr(callee) else {
		panic!("expected a member as the callee")
	};
	let method = case.ast.segment(member);
	assert_eq!(case.name(method.ident.inner), "transform");
	assert_eq!(case.ast.type_arg_values(&method).len(), 1);
	assert!(case.positional(arguments).is_empty());
}

#[test]
fn test_generic_application_type_args() {
	let case = TestCase::new(indoc! {"
        struct Pair<T, U>(
            first: T,
            second: U,
        );
        func make(x: Pair<i32, f64>) {}
    "});
	case.diagnostics().assert_none();
	let Item::Function { header, .. } = case.item(1) else {
		panic!("expected function")
	};
	let param_ty = case.ast.ty(case.ast.list(header.params)[0].ty.unwrap());
	let TypeExpression::Path(segments) = param_ty else {
		panic!("expected a path")
	};
	let segments = case.ast.list(segments);
	assert_eq!(segments.len(), 1);
	let type_args = case.ast.list(case.ast.type_arg_values(&segments[0]));
	assert_eq!(type_args.len(), 2);
	for &argument in type_args {
		assert!(matches!(
			argument,
			GenericArgument::Type(ty)
				if matches!(case.ast.ty(ty), TypeExpression::Ident(_))
		));
	}
}

#[test]
fn test_path_continues_after_a_segment_with_type_args() {
	let case = TestCase::new(indoc! {"
        func make(x: Vec<i32>::Item) {}
    "});
	case.diagnostics().assert_none();
	let header = case.function_header(0);
	let param_ty = case.ast.ty(case.ast.list(header.params)[0].ty.unwrap());
	let TypeExpression::Path(segments) = param_ty else {
		panic!("expected a path")
	};
	let segments = case.ast.list(segments);
	assert_eq!(segments.len(), 2);
	assert_eq!(case.name(segments[0].ident.inner), "Vec");
	assert_eq!(case.ast.type_arg_values(&segments[0]).len(), 1);
	assert_eq!(case.name(segments[1].ident.inner), "Item");
	assert!(segments[1].type_args.is_none());
}

#[test]
fn test_double_right_arrow_split() {
	// Regression: `>>` in nested generics was eagerly lexed as `DoubleRightArrow`
	// instead of two separate `>` tokens. Test across type expressions,
	// bare generics in a bound, and named arguments in an expression.
	let case = TestCase::new(indoc! {"
        func type_expr(x: Outer<Inner<u32>>) {}
        func bound_generic<T: Wrapper<Inner<u32>>>(t: T) {}
        func method_turbofish(obj: Foo) { obj.transform::<T = Vec<u32>>() }
    "});
	case.diagnostics().assert_none();
}

#[test]
fn test_where_binding_parses_as_bound_with_bindings() {
	let case = TestCase::new(indoc! {"
        func f<T: Memory::{ Size == u32 }>(t: T) {}
    "});
	case.diagnostics().assert_none();
	assert!(matches!(case.item(0), Item::Function { .. }));
	let bounds = bounds(&case.ast.list(case.generic_params(0))[0])
		.expect("expected bounds");
	let BoundExpression::WithBindings { path, bindings, .. } =
		case.ast.bound(bounds)
	else {
		panic!("expected WithBindings")
	};
	assert_eq!(path.len(), 1);
	assert_eq!(bindings.len(), 1);
}

#[test]
fn a_constant_binding_is_marked_const() {
	let case = TestCase::new(indoc! {"
        func f<A: Array::{ const LEN: u8 }, B: Array::{ const LEN == 4 }>() {}
    "});
	case.diagnostics().assert_none();
	assert!(matches!(case.item(0), Item::Function { .. }));
	let kinds: Vec<_> = case
		.ast
		.list(case.generic_params(0))
		.iter()
		.map(|param| {
			let bounds = bounds(param).expect("expected bounds");
			let BoundExpression::WithBindings { bindings, .. } =
				case.ast.bound(bounds)
			else {
				panic!("expected WithBindings")
			};
			case.ast.list(bindings)[0].kind
		})
		.collect();
	assert!(matches!(kinds[0], GenericBindingKind::ConstType(_)));
	assert!(matches!(
		kinds[1],
		GenericBindingKind::ConstCompare(ConstCompareOp::Eq, value)
			if matches!(case.ast.constant(value), ConstArgument::Literal(_))
	));
}

#[test]
fn self_cannot_be_declared_as_a_parameter() {
	// A keyword as any name: reported, and recovered as the error name so
	// what follows it parses.
	let case = TestCase::new(indoc! {"
        trait Tr { func f<Self: Other, T>(); }
    "});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
	let Item::Trait { items, .. } = case.item(0) else {
		panic!("expected trait")
	};
	let function = case.ast.ids(*items).next().unwrap();
	let generic_params = case.ast.list(case.ast.generic_params(function));
	assert_eq!(generic_params.len(), 2);
	assert_eq!(generic_params[0].name().inner, Keyword::Error.symbol());
	assert_eq!(
		case.strings.resolve(generic_params[1].name().inner),
		Some("T")
	);
}

#[test]
fn test_impl_trait_multi_segment_trait_name() {
	// `impl gfx::Drawable for Point` — trait_name must be two path segments.
	let case = TestCase::new(indoc! {"
        impl Point: gfx::Drawable {
            func draw(self: Self) {}
        }
    "});
	case.diagnostics().assert_none();
	let Item::TraitImpl { trait_name, .. } = case.item(0) else {
		panic!("expected ImplTrait")
	};
	assert_eq!(
		trait_name.segments.len(),
		2,
		"expected two path segments: gfx, Drawable"
	);
}

#[test]
fn test_typeset_attributes_parsed() {
	let case = TestCase::new(indoc! {"
        #[example]
        typeset Foo { u32, u64 }
    "});
	case.diagnostics().assert_none();
	assert!(matches!(case.item(0), Item::TypeSet { .. }));
	assert_eq!(
		case.item_attributes(0).len(),
		1,
		"expected one attribute on the typeset"
	);
}

#[test]
fn test_typeset_without_bounds_has_none() {
	let case = TestCase::new("typeset Foo { u32, u64 }");
	case.diagnostics().assert_none();
	let Item::TypeSet {
		bounds, members, ..
	} = case.item(0)
	else {
		panic!("expected TypeSet")
	};
	assert!(bounds.is_none());
	assert_eq!(members.len(), 2);
}

#[test]
fn test_typeset_bound_clause_parses() {
	let case = TestCase::new("typeset Integer: Add + Sub { i32, i64 }");
	case.diagnostics().assert_none();
	let Item::TypeSet {
		bounds, members, ..
	} = case.item(0)
	else {
		panic!("expected TypeSet")
	};
	assert_eq!(members.len(), 2);
	let Some(bounds) = bounds else {
		panic!("expected a bound clause")
	};
	assert!(matches!(
		case.ast.bound(*bounds),
		BoundExpression::BoundList(b) if b.len() == 2
	));
}

#[test]
fn a_bound_list_may_lead_with_a_plus() {
	// The leading `+` is layout: the list is the same as without it, and a
	// lone bound after one is still a single bound.
	let case = TestCase::new(indoc! {"
        typeset PointerSize:
            + Add
            + Sub
            + PartialEq { u32, u64 }
        trait T: + StackValue { type Size: + Add + Sub; }
        func f<M: + Memory::{ Size: + Add + Sub }>() {}
    "});
	case.diagnostics().assert_none();
	let Item::TypeSet {
		bounds: Some(bounds),
		..
	} = case.item(0)
	else {
		panic!("expected a typeset with bounds")
	};
	assert!(matches!(
		case.ast.bound(*bounds),
		BoundExpression::BoundList(b) if b.len() == 3
	));
	// The list's span starts at its first bound, not at the `+`.
	let source = &case.files.get(case.file_id).unwrap().source;
	assert_eq!(
		case.ast.bound_span(*bounds).extract_str(source),
		"Add\n    + Sub\n    + PartialEq"
	);
	let Item::Trait {
		supertraits: Some(supertraits),
		..
	} = case.item(1)
	else {
		panic!("expected a trait with a supertrait")
	};
	assert!(matches!(
		case.ast.bound(*supertraits),
		BoundExpression::Path(_)
	));
}

#[test]
fn a_missing_bound_keeps_its_owner_and_spans_the_gap() {
	for source in [
		"trait X:  {}\nfunc after() {}",
		"func f<T:  >() {}\nfunc after() {}",
		"typeset X:  { u8 }\nfunc after() {}",
		"trait X { type Item:  ; }\nfunc after() {}",
		"trait X { type Item:  = u8; }\nfunc after() {}",
		"func f<T: Tr::{ Item:  }>() {}\nfunc after() {}",
	] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		let bound = match case.item(0) {
			Item::Trait {
				supertraits: Some(bound),
				..
			}
			| Item::TypeSet {
				bounds: Some(bound),
				..
			} => *bound,
			Item::Trait { items, .. } => {
				let Item::TypeAlias {
					bounds: Some(bound),
					..
				} = case.ast.list(*items)[0]
				else {
					panic!("expected an associated type")
				};
				bound
			}
			Item::Function { .. } => {
				let bound =
					bounds(&case.ast.list(case.generic_params(0))[0]).unwrap();
				if let BoundExpression::WithBindings { bindings, .. } =
					case.ast.bound(bound)
				{
					let GenericBindingKind::TypeBound(bound) =
						case.ast.list(bindings)[0].kind
					else {
						panic!("expected an associated bound")
					};
					bound
				} else {
					bound
				}
			}
			_ => panic!("expected the owner to survive in {source:?}"),
		};
		assert!(
			matches!(case.ast.bound(bound), BoundExpression::Error),
			"{source:?}"
		);
		let span = case.ast.bound_span(bound);
		assert_eq!(span.extract_str(source), "  ");
		assert_eq!(source.as_bytes()[usize::from(span.start) - 1], b':');
		assert_eq!(case.name(case.function_header(1).name.inner), "after");
	}
}

/// A binding states an equality with `==`, as a predicate does; a `=` in
/// its place is reported at the token and read as `==`, so the entry
/// keeps its value.
#[test]
fn a_binding_written_with_a_single_eq_asks_for_double_eq() {
	for (source, printed) in [
		("func f<M: Memory::{ Size = u32 }>() {}", "Size == u32"),
		(
			"func f<M: Memory::{ Size: UnsignedInt = u32 }>() {}",
			"Size: UnsignedInt == u32",
		),
		("func f<T: Array::{ const LEN = 4 }>() {}", "const LEN == 4"),
		(
			"func f<T: Array::{ const LEN: u32 = 4 }>() {}",
			"const LEN: u32 == 4",
		),
	] {
		let case = TestCase::new(source);
		let diagnostics = case.diagnostics();
		diagnostics.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		assert_eq!(
			diagnostics.all()[0].message,
			"expected `==`, found `=`",
			"{source:?}"
		);
		assert!(case.tree().contains(printed), "{}", case.tree());
	}
}

#[test]
fn a_binding_with_nothing_after_its_name_or_its_eq_keeps_the_bound() {
	for (source, gap, printed) in [
		("func f<M: Memory::{ Si }>() {}", " ", "Si == <error>"),
		(
			"func f<M: Memory::{ Size == }>() {}",
			" ",
			"Size == <error>",
		),
		(
			"func f<M: Memory::{ Size, Item == u8 }>() {}",
			"",
			"Size == <error>, Item == u8",
		),
		(
			"func f<T: Array::{ const LEN }>() {}",
			" ",
			"const LEN: <error>",
		),
		(
			"func f<T: Array::{ const }>() {}",
			"",
			"const <error>: <error>",
		),
	] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		let bound = bounds(&case.ast.list(case.generic_params(0))[0]).unwrap();
		let BoundExpression::WithBindings {
			bindings,
			open_brace,
			..
		} = case.ast.bound(bound)
		else {
			panic!("expected a bound with bindings in {source:?}")
		};
		assert_eq!(source.as_bytes()[usize::from(open_brace)], b'{');
		let first = case.ast.list(bindings)[0];
		let (GenericBindingKind::TypeEquals(ty)
		| GenericBindingKind::ConstType(ty)) = first.kind
		else {
			panic!("expected a type entry in {source:?}")
		};
		assert_eq!(case.ast.type_span(ty).extract_str(source), gap);
		assert!(case.tree().contains(printed), "{}", case.tree());
	}
}

#[test]
fn a_lone_plus_is_not_a_bound() {
	let case = TestCase::new("typeset S: + { u32 }");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
}

#[test]
fn test_typeset_bound_clause_with_where_bindings_parses() {
	let case =
		TestCase::new("typeset Integer: Add::{ Output == Self } { i32, i64 }");
	case.diagnostics().assert_none();
	let Item::TypeSet {
		bounds, members, ..
	} = case.item(0)
	else {
		panic!("expected TypeSet")
	};
	assert_eq!(members.len(), 2);
	assert!(matches!(
		bounds.map(|b| case.ast.bound(b)),
		Some(BoundExpression::WithBindings { .. })
	));
}

// ── binary operators ─────────────────────────────────────────────────────────

#[test]
fn test_every_binary_operator_parses_to_its_own_operator() {
	// One row per `BinaryOp` variant. The rendered operator comes from
	// `BinaryOp::as_str`, so this is really a round-trip through
	// lex -> `TryFrom<Token> for BinaryOp` -> `as_str`: a mis-wired arm (say
	// `%=` reaching `MulAssign`) renders the wrong symbol and fails here.
	let operators = [
		// arithmetic
		"+", "-", "*", "/", "%", // comparison
		"==", "!=", "<", "<=", ">", ">=", // logical
		"&&", "||", // bitwise
		"&", "|", "^", "<<", ">>", // assignment
		"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
	];
	assert_eq!(
		operators.len(),
		29,
		"every `BinaryOp` variant should have a row here"
	);

	for operator in operators {
		assert_eq!(
			shape_of(&format!("a {operator} b")),
			format!("({operator} a b)"),
			"parsing `a {operator} b`"
		);
	}
}

#[test]
fn test_binary_operator_precedence_ladder() {
	// Each row pairs two adjacent rungs of `BindingPower`, loosest first, so
	// together they pin the whole ordering: assignment < || < && < | < ^ < &
	// < comparison < shift < additive < multiplicative. The looser operator
	// must end up at the root, with the tighter one nested on the right.
	for (source, expected) in [
		("a = b || c", "(= a (|| b c))"),
		("a || b && c", "(|| a (&& b c))"),
		("a && b | c", "(&& a (| b c))"),
		("a | b ^ c", "(| a (^ b c))"),
		("a ^ b & c", "(^ a (& b c))"),
		// `&` looser than `==` — the C precedence trap, deliberate here
		("a & b == c", "(& a (== b c))"),
		("a == b << c", "(== a (<< b c))"),
		("a << b + c", "(<< a (+ b c))"),
		("a + b * c", "(+ a (* b c))"),
	] {
		assert_eq!(shape_of(source), expected, "parsing `{source}`");
	}
}

#[test]
fn test_binary_operators_associate_to_the_left() {
	// `parse_binary_expression` recurses with the *same* binding power, which
	// makes every operator left-associative.
	for (source, expected) in [
		("a - b - c", "(- (- a b) c)"),
		("a / b / c", "(/ (/ a b) c)"),
		("a << b << c", "(<< (<< a b) c)"),
	] {
		assert_eq!(shape_of(source), expected, "parsing `{source}`");
	}
}

#[test]
fn test_unary_binds_tighter_than_any_binary_operator() {
	for (source, expected) in [
		("-a * b", "(* (u- a) b)"),
		("^a & b", "(& (u^ a) b)"),
		("!a && b", "(&& (u! a) b)"),
		// and a unary operand is not swallowed by the binary operator
		("a * -b", "(* a (u- b))"),
	] {
		assert_eq!(shape_of(source), expected, "parsing `{source}`");
	}
}

// ── indexing and array literals ─────────────────────────────────────

#[test]
fn test_index_and_array_literal_expressions() {
	let case = TestCase::new(indoc! {"
        func f(a: *[i32]) {
            local list   = [1, 2, 3];
            local repeat = [0; 8];
            local single = a[0];
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);

	let Expression::ArrayList { elements } =
		case.local_definition_value(&statements, 0)
	else {
		panic!("expected an array literal")
	};
	assert_eq!(elements.len(), 3);

	// `[value; count]` keeps the two apart rather than expanding the value
	let Expression::ArrayRepeat { value, count } =
		case.local_definition_value(&statements, 1)
	else {
		panic!("expected an array repeat")
	};
	assert_eq!(case.shape(value), "0");
	assert!(matches!(
		case.ast.constant(count),
		ConstArgument::Literal(Literal::Int(8))
	));

	// A subscript is an index expression.
	assert!(matches!(
		case.local_definition_value(&statements, 2),
		Expression::Index { .. }
	));
}

// ── qualified and grouped paths ──────────────────────────────────────────────
#[test]
fn test_qualified_path_records_its_trait_and_grouped_does_not() {
	// The two forms differ only in whether a trait disambiguates the item, so
	// that is the thing worth pinning.
	let case = TestCase::new(indoc! {"
        func f() -> i32 {
            <Point as Show>::render()
        }

        func g() -> i32 {
            <Point>::origin()
        }
    "});
	case.diagnostics().assert_none();

	let Expression::Call { callee, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a call")
	};
	let Expression::QualifiedPath { root, segments } = case.ast.expr(callee)
	else {
		panic!("expected a qualified path")
	};
	let root = case.ast.qualified_root(root);
	let segments = case.ast.list(segments);
	assert_eq!(
		case.name(case.ast.list(root.trait_path)[0].ident.inner),
		"Show"
	);
	assert_eq!(case.name(segments[0].ident.inner), "render");

	let Expression::Call { callee, .. } =
		case.statement_expression(&case.function_block(1), 0)
	else {
		panic!("expected a call")
	};
	let Expression::Grouped { segments, .. } = case.ast.expr(callee) else {
		panic!("expected a grouped path — `<T>::x` names no trait")
	};
	let segments = case.ast.list(segments);
	assert_eq!(case.name(segments[0].ident.inner), "origin");
}

#[test]
fn test_qualified_and_grouped_paths_in_type_position() {
	let case = TestCase::new(indoc! {"
        func f(a: <Point as Show>::Out, b: <Point>::Out) {}
    "});
	case.diagnostics().assert_none();

	let params = case.ast.list(case.function_header(0).params);
	let ty = |index: usize| case.ast.ty(params[index].ty.unwrap());
	let TypeExpression::QualifiedPath { root, segments } = ty(0) else {
		panic!("expected a qualified path type")
	};
	let root = case.ast.qualified_root(root);
	assert_eq!(
		case.name(case.ast.list(root.trait_path)[0].ident.inner),
		"Show"
	);
	assert_eq!(case.name(case.ast.list(segments)[0].ident.inner), "Out");

	assert!(
		matches!(ty(1), TypeExpression::Grouped { .. }),
		"`<Point>::Out` names no trait, so it is a grouped path"
	);
}

#[test]
fn test_a_qualified_type_may_open_another_without_a_space() {
	// `<<` is one token to the lexer, but here it is two openings; the parser
	// splits it, as it splits `>>` where generic lists close together.
	let case = TestCase::new(indoc! {"
        func f(a: <<Point as Show>::Out as Draw>::Frame, b: < <Point as Show>::Out as Draw>::Frame) {}
    "});
	case.diagnostics().assert_none();

	let params = case.ast.list(case.function_header(0).params);
	for param in &params[..2] {
		let TypeExpression::QualifiedPath { root, segments } =
			case.ast.ty(param.ty.unwrap())
		else {
			panic!("expected a qualified path type")
		};
		let root = case.ast.qualified_root(root);
		let first = |segments: List<PathSegment>| {
			case.name(case.ast.list(segments)[0].ident.inner)
		};
		assert_eq!(first(root.trait_path), "Draw");
		assert_eq!(first(segments), "Frame");
		let TypeExpression::QualifiedPath { root: inner, .. } =
			case.ast.ty(root.self_type)
		else {
			panic!("the self type is itself a qualified path")
		};
		assert_eq!(first(case.ast.qualified_root(inner).trait_path), "Show");
	}
}

// ── keyword expressions ──────────────────────────────────────────────────────

#[test]
fn test_keyword_expressions() {
	// `true` and `false` are not keywords: `True` and `False` are core's
	// constants, named like any other.
	let case = TestCase::new(indoc! {"
        func f() -> Bool {
            local t = True;
            local u = false;
            return t;
        }
    "});
	case.diagnostics().assert_none();
	let statements = case.function_block(0);

	assert!(matches!(
		case.local_definition_value(&statements, 0),
		Expression::Ident(_)
	));
	assert!(matches!(
		case.local_definition_value(&statements, 1),
		Expression::Ident(_)
	));

	// `return` carries an optional value
	let Expression::Return { value } =
		case.statement_expression(&statements, 2)
	else {
		panic!("expected a return")
	};
	assert!(value.is_some(), "`return t` should record its value");
}

#[test]
fn test_bare_return_has_no_value() {
	let case = TestCase::new("func f() { return; }");
	case.diagnostics().assert_none();
	let Expression::Return { value } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a return")
	};
	assert!(value.is_none());
}

#[test]
fn test_turbofish_on_a_member_is_kept_on_its_segment() {
	let case = TestCase::new(indoc! {"
        func f(obj: Foo) {
            local a = obj.m::<i32>;
        }
    "});
	case.diagnostics().assert_none();
	let Expression::ObjectAccess { member, .. } =
		case.local_definition_value(&case.function_block(0), 0)
	else {
		panic!("expected an object access")
	};
	assert_eq!(case.ast.type_arg_values(&case.ast.segment(member)).len(), 1);
}

#[test]
fn test_turbofish_on_any_other_expression_is_an_error() {
	for source in ["(g)::<i32>", "g(1)::<i32>", "a.*::<i32>"] {
		let case =
			TestCase::new(&format!("func f() {{ local a = {source}; }}"));
		case.diagnostics()
			.assert_error(DiagnosticCode::TypeArgumentsNotAllowed);
	}
}

// ── remaining type expressions ───────────────────────────────────────────────

#[test]
fn test_literal_kind_type() {
	let case = TestCase::new("const X: int = 4;");
	case.diagnostics().assert_none();
	let Item::Const { ty: Some(ty), .. } = case.item(0) else {
		panic!("expected a typed constant");
	};
	let TypeExpression::Ident(name) = case.ast.ty(*ty) else {
		panic!("expected a literal kind");
	};
	assert_eq!(case.name(name), "int");
	assert_eq!(case.ast.type_span(*ty), TextSpan::from(9..12));
}

#[test]
fn a_missing_function_result_keeps_the_body_and_spans_the_gap() {
	for source in [
		"func f() ->  {}\nfunc after() {}",
		"func f() ->  { 1 }\nfunc after() {}",
		"func f() ->  { local x = 1; x }\nfunc after() {}",
		"impl S { pub func f(self: Self) ->  { self } }\nfunc after() {}",
		"trait Tr { func f(self: Self) ->  { self } }\nfunc after() {}",
		"trait Tr { func f(self: Self) ->  ; }\nfunc after() {}",
	] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnexpectedToken]);
		let (header, body) = match case.item(0) {
			Item::Function { header, body } => (header, *body),
			Item::InherentImpl { items, .. } | Item::Trait { items, .. } => {
				let Item::Function { header, body } = &case.ast.list(*items)[0]
				else {
					panic!("expected a method")
				};
				(header, *body)
			}
			_ => panic!("expected a function in {source:?}"),
		};
		let result = header.result.expect("the result annotation survives");
		assert!(matches!(case.ast.ty(result), TypeExpression::Error));
		let result = case.ast.type_span(result);
		assert_eq!(result.extract_str(source), "  ");
		assert_eq!(
			&source[usize::from(result.start) - 2..usize::from(result.start)],
			"->"
		);
		if let Some(body) = body {
			assert_eq!(case.ast.block_span(body).start, result.end);
		}
		assert_eq!(case.name(case.function_header(1).name.inner), "after");
	}
}

#[test]
fn braces_do_not_start_a_type() {
	let case = TestCase::new("const X: {int} = 4;");
	case.diagnostics()
		.assert_error(DiagnosticCode::UnexpectedToken);
}

#[test]
fn test_never_type() {
	let case = TestCase::new("func f(a: !) -> ! {}");
	case.diagnostics().assert_none();
	let header = case.function_header(0);
	let param = case.ast.list(header.params)[0].ty.unwrap();
	assert!(matches!(case.ast.ty(param), TypeExpression::Never));
	let result = header.result.expect("a result type");
	assert!(matches!(case.ast.ty(result), TypeExpression::Never));
}

#[test]
fn test_infer_and_memory_tagged_types() {
	let case = TestCase::new(indoc! {"
        func f(p: heap::*u8, s: heap::*[i32]) {
            local a: _ = 1;
        }
    "});
	case.diagnostics().assert_none();

	// a memory-tagged type names the memory its pointer belongs to, a
	// pointer to a slice included
	let params = case.ast.list(case.function_header(0).params);
	for index in [0, 1] {
		let ty = case.ast.ty(params[index].ty.unwrap());
		let TypeExpression::Pointer { memory, .. } = ty else {
			panic!("expected a pointer type");
		};
		let memory = memory.expect("tagged with an explicit memory");
		assert_eq!(case.name(case.ast.list(memory)[0].ident.inner), "heap");
	}
	let TypeExpression::Pointer { inner, .. } =
		case.ast.ty(params[1].ty.unwrap())
	else {
		unreachable!()
	};
	assert!(matches!(case.ast.ty(inner), TypeExpression::Slice { .. }));

	let Entry::Statement(Statement::LocalDefinition { ty, .. }) =
		case.function_block(0)[0]
	else {
		panic!("expected a local definition")
	};
	assert!(matches!(
		case.ast.ty(ty.expect("annotated `_`")),
		TypeExpression::Infer
	));
}

// ── remaining items ──────────────────────────────────────────────────────────

#[test]
fn test_type_alias_item() {
	let case = TestCase::new(indoc! {"
        type Id = i32;
        type Pair<T> = (T, T);
    "});
	case.diagnostics().assert_none();

	let Item::TypeAlias { name, .. } = case.item(0) else {
		panic!("item 0 is {}, not a type alias", item_kind(case.item(0)))
	};
	assert_eq!(case.name(name.inner), "Id");

	let Item::TypeAlias { name, .. } = case.item(1) else {
		panic!("item 1 is {}, not a type alias", item_kind(case.item(1)))
	};
	assert_eq!(case.name(name.inner), "Pair");
	assert_eq!(case.generic_params(1).len(), 1);
}

#[test]
fn test_imported_function_is_a_declaration_without_a_body() {
	let case = TestCase::new(indoc! {"
        import \"env\" as env {
            func log(x: i32)
        }
    "});
	case.diagnostics().assert_none();

	let Item::Import { entries, .. } = case.item(0) else {
		panic!("item 0 is {}, not an import", item_kind(case.item(0)))
	};
	assert_eq!(entries.len(), 1);
	let ImportEntry::Declaration {
		declaration: ImportDeclaration::Function { header, .. },
		..
	} = &case.ast.list(*entries)[0]
	else {
		panic!("expected an imported function")
	};
	assert_eq!(case.name(header.name.inner), "log");
}

#[test]
fn test_bodyless_function_is_a_declaration() {
	// A `func` with no block keeps no body rather than an empty one, which
	// is what lets `#[intrinsic]` functions carry a header and nothing
	// else.
	let case = TestCase::new(indoc! {"
        #[intrinsic]
        func raw_load(address: u32) -> i32;

        func real() -> i32 { 1 }
    "});
	case.diagnostics().assert_none();

	let Item::Function { header, body: None } = case.item(0) else {
		panic!(
			"item 0 is {}, not a function declaration",
			item_kind(case.item(0))
		)
	};
	assert_eq!(case.name(header.name.inner), "raw_load");
	assert_eq!(
		case.name(case.item_attributes(0)[0].name.inner),
		"intrinsic"
	);

	// the one with a body still parses as a plain function
	assert!(matches!(case.item(1), Item::Function { body: Some(_), .. }));
}

#[test]
fn test_declared_types_parse_their_bounds() {
	let case = TestCase::new(indoc! {"
        type A: Ord = u32;
        type B<T: Ord>: Ord + Eq = T;
        package type P: Memory::{ Size == u32 };
        type Plain = u32;
        impl S: Tr { type Item: Ord = u32; }
    "});
	case.diagnostics().assert_none();
	let bounds = |at| match case.item(at) {
		Item::TypeAlias { bounds, .. } | Item::PackageType { bounds, .. } => {
			*bounds
		}
		_ => panic!("expected a declared type"),
	};
	assert!(bounds(0).is_some());
	assert!(bounds(1).is_some());
	assert!(bounds(2).is_some());
	assert!(bounds(3).is_none());
	let Item::TraitImpl { items, .. } = case.item(4) else {
		panic!("expected an impl");
	};
	assert!(matches!(
		case.ast.list(*items)[0],
		Item::TypeAlias {
			bounds: Some(_),
			..
		}
	));
}

#[test]
fn test_crate_contract_items_parse_and_keep_visibility() {
	let case = TestCase::new(indoc! {"
        pub package type Word;
        package const LIMIT: Word;
        use package(\"math\") as math;
    "});
	case.diagnostics().assert_none();
	assert!(matches!(
		case.item(0),
		Item::PackageType { name, .. } if case.name(name.inner) == "Word"
	));
	assert!(case.item_pub_at(0).is_some());
	assert!(matches!(
		case.item(1),
		Item::PackageConst { name, .. } if case.name(name.inner) == "LIMIT"
	));
	assert!(case.item_pub_at(1).is_none());
	assert!(matches!(
		case.item(2),
		Item::Use { tree } if matches!(case.ast.use_tree(*tree), UseTree::Package { .. })
	));
}

#[test]
fn test_package_func_is_not_an_item() {
	let case = TestCase::new("package func f();");
	assert!(
		case.diagnostics.iter().any(|diagnostic| {
			diagnostic.code.as_deref()
				== Some(DiagnosticCode::InvalidItem.code())
		}),
		"{:?}",
		case.diagnostics
	);
}

#[test]
fn test_crate_contract_items_parse_defaults() {
	let case = TestCase::new(indoc! {"
		package const N: i32 = 1;
		pub package type T: StackValue = i32;
	"});
	case.diagnostics().assert_none();
	assert!(matches!(
		case.item(0),
		Item::PackageConst {
			default: Some(_),
			..
		}
	));
	assert!(matches!(
		case.item(1),
		Item::PackageType {
			bounds: Some(_),
			default: Some(_),
			..
		}
	));
}

#[test]
fn test_impl_associated_const() {
	let case = TestCase::new(indoc! {"
        impl i32 {
            const ZERO: i32 = 0;
        }
    "});
	case.diagnostics().assert_none();

	let Item::InherentImpl { items, .. } = case.item(0) else {
		panic!("item 0 is {}, not an impl", item_kind(case.item(0)))
	};
	let Item::Const { name, ty, .. } = &case.ast.list(*items)[0] else {
		panic!("expected an associated const")
	};
	assert_eq!(case.name(name.inner), "ZERO");
	assert!(ty.is_some(), "`const ZERO: i32` is annotated");
}

#[test]
fn test_attribute_with_arguments() {
	// `#[word]` is covered elsewhere; this is the other shape, arguments
	// named as a call's, `#[name{ arg = value, .. }]`.
	let case = TestCase::new(indoc! {"
        #[memory_limits{ min_pages = 1, max_pages = 4 }]
        memory m: u32;
    "});
	case.diagnostics().assert_none();

	assert!(
		matches!(case.item(0), Item::Memory { .. }),
		"item 0 is {}, not a memory",
		item_kind(case.item(0))
	);
	let attributes = case.item_attributes(0);
	assert_eq!(case.name(attributes[0].name.inner), "memory_limits");
	let AttributeValue::Named(args) = &attributes[0].value else {
		panic!("expected named attribute arguments")
	};
	let arguments: Vec<(&str, u64)> = case
		.ast
		.list(args.labels)
		.iter()
		.zip(case.ast.list(args.values))
		.map(|(label, &value)| {
			let Expression::Int { value } = case.ast.expr(value) else {
				panic!("expected an integer value")
			};
			(case.name(label.inner), value)
		})
		.collect();
	assert_eq!(arguments, [("min_pages", 1), ("max_pages", 4)]);
}

#[test]
fn attribute_arguments_use_braces_without_a_parenthesized_form() {
	for source in [
		"#[memory_limits({ min_pages = 1 })] memory m: u32;",
		"#[memory_limits(min_pages = 1)] memory m: u32;",
		"#[memory_limits()] memory m: u32;",
	] {
		TestCase::new(source)
			.diagnostics()
			.assert_error(DiagnosticCode::UnclosedDelimiter);
	}
}

#[test]
fn attributes_share_named_argument_syntax_and_keep_their_spans() {
	let source = "#[inline]\n#[empty{}]\n#[other { value = Point{ x = (1: u8) }, shorthand, }]\nfunc f() {}";
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	assert!(matches!(case.item(0), Item::Function { .. }));
	let written = case.item_attributes(0);
	assert!(matches!(written[0].value, AttributeValue::Word));
	assert!(
		matches!(written[1].value, AttributeValue::Named(args) if args.is_empty())
	);
	let AttributeValue::Named(args) = written[2].value else {
		panic!("expected named arguments");
	};
	let [value_label, shorthand_label] = case.ast.list(args.labels) else {
		panic!("expected two arguments");
	};
	let [value_expr, _] = case.ast.list(args.values) else {
		panic!("expected two arguments");
	};
	assert_eq!(case.name(value_label.inner), "value");
	assert!(!case.ast.is_shorthand(args, 0));
	assert_eq!(
		case.shape(*value_expr),
		"(call Point (named (x (tuple (: 1 u8)))))"
	);
	assert_eq!(case.name(shorthand_label.inner), "shorthand");
	assert!(case.ast.is_shorthand(args, 1));
	let function = case.ast.ids(case.ast.root).next().unwrap();
	let spans: Vec<_> = case
		.ast
		.spans(case.ast.item_prefix(function).attributes)
		.iter()
		.map(|span| span.extract_str(source))
		.collect();
	assert_eq!(
		spans,
		[
			"#[inline]",
			"#[empty{}]",
			"#[other { value = Point{ x = (1: u8) }, shorthand, }]",
		]
	);
}

// ── remaining parser diagnostics ─────────────────────────────────────────────

#[test]
fn test_local_without_initializer_reports() {
	let case = TestCase::new("func f() { local x: i32; }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingLocalInitializer]);
}

#[test]
fn test_path_in_pattern_position_is_a_constant() {
	// A qualified path cannot bind, so it is a constant — and a `local`
	// cannot test one, which the type checker reports.
	let case = TestCase::new("func f() { local Foo::Bar = 1; }");
	case.diagnostics().assert_none();
}

#[test]
fn test_case_is_not_a_keyword() {
	// `case` marked a mode; the mode is gone, and the word is ordinary
	// again.
	let case = TestCase::new("func f() { local case = 1; }");
	case.diagnostics().assert_none();
}

#[test]
fn test_unknown_token_reports() {
	// `@` lexes to nothing, and is reported for itself. Skipping it leaves
	// `1 2`, which is still two statements with no separator between them —
	// so this is the one case where an unknown token legitimately keeps a
	// follow-on diagnostic.
	//
	// Listed parse-error-first only because unknown tokens are appended once
	// lexing is done; nothing reads diagnostics positionally, so the order
	// here records what happens rather than anything that must hold.
	let case = TestCase::new("func f() -> i32 { 1 @ 2 }");
	case.diagnostics().assert_codes(&[
		DiagnosticCode::MissingSemicolon,
		DiagnosticCode::UnknownToken,
	]);
}

#[test]
fn test_a_run_of_unknown_characters_reports_once() {
	// Adjacent unknown characters coalesce into one run, so `@@@` is one
	// diagnostic rather than three...
	let case = TestCase::new("func f() { @@@ }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnknownToken]);

	// ...while separate runs stay separate.
	let case = TestCase::new("func f() { @ } func g() { $ }");
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnknownToken,
		DiagnosticCode::UnknownToken,
	]);
}

#[test]
fn test_unknown_characters_are_skipped_rather_than_derailing_the_parse() {
	// Because the run is skipped like a comment, what surrounds it still
	// parses: none of these produce a second, misleading diagnostic pointing
	// at whatever token happened to follow the unknown one.
	for source in [
		"@",
		"func f() {} @",
		"func f() -> i32 { 1 + @ 2 }",
		"func f() -> i32 { g(@) }",
	] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::UnknownToken]);
	}
}

#[test]
fn test_nul_is_an_unknown_character_not_end_of_input() {
	// Everything after the NUL still parses, so `g` is seen.
	let case = TestCase::new("func f() { \0 } func g(");
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnclosedDelimiter,
		DiagnosticCode::UnknownToken,
	]);

	for source in ["// a\0b\nfunc f() {}", "func f() { local s = \"a\0b\"; }"] {
		let case = TestCase::new(source);
		case.diagnostics().assert_codes(&[]);
	}
}

#[test]
fn string_contexts_preserve_raw_spans_without_interning_contents() {
	let source = indoc! {"
        #[other{ value = \"line\\nslash\\\\n\" }]
        func f() {
            local text = \"line\\nslash\\\\n\";
        }

        import \"line\\nslash\\\\n\" as host {
            func imported();
        }

        export {
            f as \"line\\nslash\\\\n\",
        }
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	assert!(case.strings.get("line\nslash\\n").is_none());
	assert!(case.strings.get(r#""line\nslash\\n""#).is_none());
	assert!(matches!(case.item(0), Item::Function { .. }));
	let AttributeValue::Named(args) = &case.item_attributes(0)[0].value else {
		panic!("expected attribute args");
	};
	let value = case.ast.list(args.values)[0];
	assert!(!case.ast.is_shorthand(*args, 0));
	assert!(matches!(case.ast.expr(value), Expression::String));
	let arg = &case.ast.expr_span(value);
	let Item::Import { external_name, .. } = case.item(1) else {
		panic!("expected import");
	};
	let Item::ExportBlock { entries, .. } = case.item(2) else {
		panic!("expected export");
	};
	for span in [
		arg,
		external_name,
		case.ast.list(*entries)[0].alias.as_ref().unwrap(),
	] {
		assert_eq!(span.extract_str(source), r#""line\nslash\\n""#);
	}
	assert!(matches!(
		case.local_definition_value(&case.function_block(0), 0),
		Expression::String
	));
}

#[test]
fn invalid_escapes_preserve_string_nodes_and_surrounding_syntax() {
	let source = indoc! {"
        #[other{ value = \"\\o\" }]
        func f() {
            local bad = \"\\o\";
            local good = \"ok\";
        }

        import \"\\o\" as host {
            func imported();
        }

        export {
            f as \"\\o\",
            f as \"valid\",
        }

        func after() {}
    "};
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	assert_eq!(case.ast.root.len(), 4);
	assert!(case.strings.get("ok").is_none());
	assert!(case.strings.get(r#""\o""#).is_none());
	let statements = case.function_block(0);
	for index in [0, 1] {
		assert!(matches!(
			case.local_definition_value(&statements, index),
			Expression::String
		));
	}
	let Item::ExportBlock { entries, .. } = case.item(2) else {
		panic!("expected export");
	};
	assert_eq!(entries.len(), 2);
}

// `Is<<A as B>::C>`: the lexer takes the two `<` as one shift token, which
// the parser splits wherever an opening `<` stands.
#[test]
fn a_type_argument_list_may_open_with_a_qualified_type() {
	let case = TestCase::new("func f(x: Is<<A as B>::C, D>) {}");
	case.diagnostics().assert_none();

	let param = &case.ast.list(case.function_header(0).params)[0];
	let TypeExpression::Path(segments) = case.ast.ty(param.ty.unwrap()) else {
		panic!(
			"expected a path type, got {:?}",
			case.ast.ty(param.ty.unwrap())
		)
	};
	let [segment] = case.ast.list(segments) else {
		panic!("expected one segment, got {}", segments.len())
	};
	assert_eq!(case.name(segment.ident.inner), "Is");
	let &[GenericArgument::Type(first), GenericArgument::Type(_)] =
		case.ast.list(case.ast.type_arg_values(segment))
	else {
		panic!("expected two type arguments, got {:?}", segment.type_args)
	};
	assert!(
		matches!(case.ast.ty(first), TypeExpression::QualifiedPath { .. }),
		"the first argument should be `<A as B>::C`, got {:?}",
		case.ast.ty(first)
	);
}

#[test]
fn every_generic_argument_site_may_open_with_a_qualified_type() {
	for source in [
		"func f(x: m::Is<<A as B>::C>) {}",
		"func f(x: <A as B<<C as D>::E>>::F) {}",
		"func f() { <<A as B>::C as D>::g(); }",
		"func f() { local p: Is<<A as B>::C> = 0; }",
		"func f() { g::<T = <A as B>::C>(); }",
		"func f() { x.m::<T = <A as B>::C>(); }",
		"func f() { match (x) { P::<T = <A as B>::C>(..) => {} } }",
	] {
		TestCase::new(source).diagnostics().assert_none();
	}
}

/// Where a left operand stands, `<<` stays a shift.
#[test]
fn a_shift_after_an_operand_is_not_an_argument_list() {
	for expression in
		["x << 2", "a::b << 2", "g::<u32>() << 2", "x << <A as B>::C"]
	{
		let shape = shape_of(expression);
		assert!(shape.starts_with("(<<"), "{expression}: {shape}");
	}
}

/// A block-like expression ends at its closing `}`: what follows a statement
/// that is one is the next statement, never an operator applied to it.
#[test]
fn a_block_like_statement_ends_at_its_brace() {
	for (source, second) in [
		("if (c) { a() } (x, y)", "(tuple x y)"),
		("if (c) { a() } else { b() } (x, y)", "(tuple x y)"),
		("match (n) { _ => a() } -1", "(u- 1)"),
		("loop { break } [1]", "(array 1)"),
		("block { a() } (x)", "(tuple x)"),
	] {
		let case = TestCase::new(&format!("func f() {{ {source} }}"));
		case.diagnostics().assert_none();
		let statements = case.function_block(0);
		assert_eq!(statements.len(), 2, "{source}");
		assert!(
			case.statement_expression(&statements, 0).is_block_like(),
			"{source}"
		);
		assert_eq!(
			case.shape(case.entry_expr(&statements, 1)),
			second,
			"{source}"
		);
	}
}

/// Parentheses make a block-like expression an operand: `(e)` is the
/// one-element tuple, which is no longer block-like.
#[test]
fn a_parenthesized_block_like_expression_is_an_operand() {
	assert_eq!(
		shape_of("(if (c) { f } else { g })(x)"),
		"(call (tuple (if (tuple c) (block f) (block g))) x)"
	);
	assert_eq!(
		shape_of("x + (match (n) { _ => 1 })"),
		"(+ x (tuple (match (tuple n) (=> _ 1))))"
	);
	assert_eq!(shape_of("-(block { 1 })"), "(u- (tuple (block 1)))");
}

/// A block-like expression fills any whole expression position, an
/// assignment's value included.
#[test]
fn a_block_like_expression_fills_a_whole_position() {
	for source in [
		"x = if (c) { 1 } else { 2 }",
		"x += match (n) { _ => 1 }",
		"local v = if (c) { f } else { g }",
		"return if (c) { 1 } else { 2 }",
		"g(if (c) { 1 } else { 2 }, loop { break 3 })",
		"match (n) { _ => if (c) { 1 } else { 2 } }",
	] {
		TestCase::new(&format!("func f() {{ {source} }}"))
			.diagnostics()
			.assert_none();
	}
	assert_eq!(
		shape_of("x = if (c) { 1 } else { 2 }"),
		"(= x (if (tuple c) (block 1) (block 2)))"
	);
	TestCase::new("func f() { x = if (c) { 1 } else { 2 } + 3 }")
		.diagnostics()
		.assert_codes(&[DiagnosticCode::BlockLikeOperand]);
}

/// No operator takes a block-like expression without parentheses, on
/// either side.
#[test]
fn a_block_like_expression_is_not_an_operand() {
	for source in [
		"local v = x + if (c) { 1 } else { 2 };",
		"local v = -if (c) { 1 } else { 2 };",
		"local v = !match (n) { _ => c };",
		"local v = match (n) { _ => s }.len();",
		"local v = if (c) { 1 } else { 2 } * 3;",
		"local v = block { 1 } == 1;",
		"match (n) { _ => s }.len()",
		"if (c) { 1 } else { 2 } + 3",
	] {
		let case = TestCase::new(&format!("func f() {{ {source} }}"));
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::BlockLikeOperand]);
	}
	TestCase::new("func f() { local v = x + if (c) { 1 } else { 2 }; }")
		.diagnostics()
		.assert_error_saying("`if` cannot be an operand");
	TestCase::new("func f() { local v = match (n) { _ => s }.len(); }")
		.diagnostics()
		.assert_error_saying("wrap it in parentheses: `(match ..)`");
}

#[test]
fn dots_in_an_enum_body_are_reported_and_skipped() {
	// An enum is closed: `..` no longer opens it. It is reported, with the
	// struct form as the hint, and the variants around it are still read.
	for (source, variants) in [
		("enum E(value: u8) { A, B, .. }", 2),
		("enum E(value: u8) { A, .., B }", 2),
		("enum E(value: u8) { .. }", 0),
	] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::RestInEnumBody]);
		case.diagnostics().assert_error_saying("write a struct");
		let Item::Enum { variants: list, .. } = case.item(0) else {
			panic!("expected enum item")
		};
		assert_eq!(list.len(), variants, "{source}");
	}
}

// ── Unfinished member accesses and paths ────────────────────────────────
//
// `x.` and `a::` with no name after them are what a user is in the middle
// of typing. The parser reports the missing name once and keeps the access
// or the path with the error symbol in its place (`PathSegment::missing`),
// so the object or the path's prefix is still checked, and the token after
// it is left to close or start whatever it does.

#[test]
fn a_member_access_with_no_member_keeps_its_object() {
	let case = TestCase::new("func f() { p. }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let block = case.function_block(0);
	assert_eq!(block.len(), 1);
	assert_eq!(case.shape(case.entry_expr(&block, 0)), "(. p <error>)");
	let Expression::ObjectAccess { member, .. } =
		case.statement_expression(&block, 0)
	else {
		unreachable!()
	};
	let member = case.ast.segment(member);
	assert!(member.is_missing());
	assert_eq!(
		member.ident.span,
		TextSpan::from(13..13),
		"the missing name is the empty span right after the `.`"
	);
}

/// Keywords lex as identifiers, so `x.` on a line of its own would read the
/// next statement's `local` as its member and lose that statement.
#[test]
fn a_keyword_after_a_dot_starts_the_next_statement() {
	let case = TestCase::new(indoc! {"
		func f() {
		    p.
		    local b = 1;
		}
		func g() {}
	"});
	// The unfinished statement has no `;` either, which is reported too.
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::MissingSemicolon,
	]);
	case.diagnostics()
		.assert_error_saying("expected a member name after `.`, found `local`");
	let block = case.function_block(0);
	assert_eq!(block.len(), 2);
	assert_eq!(case.shape(case.entry_expr(&block, 0)), "(. p <error>)");
	assert_eq!(case.shape(case.local_value(&block, 1)), "1");
	assert_eq!(case.ast.root.len(), 2, "the next item still parses");
}

/// Only type arguments follow `::` after an expression. `x.` on a line of
/// its own, before a statement that starts with a path, reads the path's
/// first name as the member; the access is kept rather than the statement
/// lost, and what follows the `::` is read on as a statement of its own.
#[test]
fn a_path_after_a_member_keeps_the_access() {
	let case = TestCase::new(indoc! {"
		func f() {
		    p.
		    host::clear(1);
		}
		func g() {}
	"});
	case.diagnostics().assert_codes(&[
		DiagnosticCode::InvalidNamespace,
		DiagnosticCode::MissingSemicolon,
	]);
	let block = case.function_block(0);
	assert_eq!(block.len(), 2);
	assert_eq!(case.shape(case.entry_expr(&block, 0)), "(. p host)");
	assert_eq!(case.shape(case.entry_expr(&block, 1)), "(call clear 1)");
	assert_eq!(case.ast.root.len(), 2, "the next item still parses");
}

#[test]
fn a_use_path_with_no_name_keeps_its_prefix() {
	let case = TestCase::new(indoc! {"
		use a::b::;
		use c::{d::, e};
		func f() {}
	"});
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::UnexpectedToken,
	]);
	case.diagnostics().assert_error_saying(
		"expected a name, `*` or `{` after `::`, found `;`",
	);
	assert_eq!(
		case.tree(),
		"(use a::b::<error>)\n\n(use (group c d::<error> e))\n\n(func f (params) (block))\n"
	);
}

#[test]
fn a_use_with_no_path_keeps_the_item() {
	let case = TestCase::new("use  ;\nfunc f() {}");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	case.diagnostics()
		.assert_error_saying("expected a path after `use`, found `;`");
	assert_eq!(case.tree(), "(use <error>)\n\n(func f (params) (block))\n");
	let Item::Use { tree, .. } =
		case.ast.item(case.ast.ids(case.ast.root).next().unwrap())
	else {
		panic!("expected a `use`")
	};
	let UseTree::Name { segment, alias } = case.ast.use_tree(tree) else {
		panic!("expected a leaf")
	};
	assert_eq!(segment.inner, Keyword::Error.symbol());
	assert!(alias.is_none());
	assert_eq!(
		segment.span,
		TextSpan::from(3..5),
		"the missing path spans the gap up to the `;`"
	);
}

/// A keyword other than a path's own starts the next item, so `use` at the
/// end of a line does not take the next item's `func` as its path.
#[test]
fn a_keyword_after_use_starts_the_next_item() {
	let case = TestCase::new(indoc! {"
		use
		func f() {}
		mod m {
		    pub use
		}
	"});
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::UnexpectedToken,
	]);
	case.diagnostics()
		.assert_error_saying("expected a path after `use`, found `func`");
	assert_eq!(
		case.tree(),
		"(use <error>)\n\n(func f (params) (block))\n\n(mod m (use pub <error>))\n"
	);
}

#[test]
fn an_import_block_use_with_no_path_keeps_the_entry() {
	let case = TestCase::new("import \"env\" as env { use ; }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	assert_eq!(case.tree(), "(import \"env\" env (use <error>))\n");
}

#[test]
fn a_use_path_continues_through_super() {
	let case = TestCase::new("use super::super::a;");
	case.diagnostics().assert_none();
	assert_eq!(case.tree(), "(use super::super::a)\n");
}

#[test]
fn self_path_root_is_rejected_and_recovered_as_mod() {
	for (source, expected_tree) in [
		("use self::a::b;", Some("(use mod::a::b)\n")),
		("use self::{a, b};", Some("(use (group mod a b))\n")),
		("use self::*;", Some("(use mod::*)\n")),
		("func f(x: self::P) {}", None),
		("func f(p: P) { local self::P(x) = p; }", None),
		("func f() { self::a::b(); }", None),
		("impl self::S: self::Tr {}", None),
	] {
		let case = TestCase::new(source);
		let expected_count = source.matches("self::").count();
		assert_eq!(case.diagnostics.len(), expected_count, "{source}");
		for diag in &case.diagnostics {
			assert_eq!(
				diag.code.as_deref(),
				Some(DiagnosticCode::ReservedIdentifier.code()),
				"{source}: {diag:?}"
			);
			assert!(
				diag.notes.iter().any(|note| note.contains("use `mod`")),
				"{source}: {diag:?}"
			);
		}
		if let Some(expected_tree) = expected_tree {
			assert_eq!(case.tree(), expected_tree, "{source}");
		}
	}

	// Bare `self` without `::` in type / use positions is a plain reserved
	// keyword (not recovered to `mod`); in expressions `self` and `self::<T>`
	// parse without the path-root error.
	for source in ["func f(x: self) {}", "use self;", "use a::{self, b};"] {
		let case = TestCase::new(source);
		case.diagnostics()
			.assert_codes(&[DiagnosticCode::ReservedIdentifier]);
		assert!(case.diagnostics[0].notes.is_empty(), "{source}");
	}
	for source in [
		"func f(self: Self) { self; }",
		"func f(self: Self) { self::<u32>; }",
	] {
		let case = TestCase::new(source);
		case.diagnostics().assert_none();
	}
}

#[test]
fn a_dot_before_a_call_is_a_method_call_with_no_method() {
	let case = TestCase::new("func f() { p.(1) }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let Expression::Call { callee, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a method call")
	};
	let Expression::ObjectAccess { member, .. } = case.ast.expr(callee) else {
		panic!("expected a member as the callee")
	};
	assert!(case.ast.segment(member).is_missing());
}

#[test]
fn a_path_with_no_last_segment_keeps_its_prefix() {
	let case = TestCase::new(indoc! {"
		func f() {
		    a::b::
		    local c = 1;
		}
	"});
	case.diagnostics().assert_codes(&[
		DiagnosticCode::InvalidNamespace,
		DiagnosticCode::MissingSemicolon,
	]);
	let block = case.function_block(0);
	assert_eq!(block.len(), 2);
	assert_eq!(case.shape(case.entry_expr(&block, 0)), "a::b::<error>");
}

#[test]
fn mod_package_and_super_name_any_path_segment() {
	// They are names like any other in a path, first segment or later, in
	// every kind of path; what they resolve to is checking's question.
	assert_eq!(shape_of("super::super::x"), "super::super::x");
	assert_eq!(shape_of("a::mod::package::x"), "a::mod::package::x");
	for source in [
		"func f(x: a::super::package::T) {}",
		"func f(p: P) { local a::mod::P(x) = p; }",
		"func f<T: a::super::Tr>() {}",
		"impl a::mod::S: package::super::Tr {}",
		"use a::package::mod::b;",
		"use a::{super::b, mod::c};",
		"func f() -> <T as a::mod::Tr>::super {}",
	] {
		let case = TestCase::new(source);
		case.diagnostics().assert_none();
	}
}

#[test]
fn self_type_roots_any_path() {
	// `Self` is a path's first segment in every kind of path; where it names
	// nothing, checking says so.
	for source in [
		"func f(x: Self::T) {}",
		"func f<T: Self::Tr>() {}",
		"impl Self: Self::Tr {}",
		"use Self::a;",
		"func f(p: P) { local Self::P(x) = p; }",
		"func f() { Self::new(); }",
	] {
		let case = TestCase::new(source);
		case.diagnostics().assert_none();
	}
}

#[test]
fn a_type_path_with_no_last_segment_keeps_its_prefix() {
	let case = TestCase::new("func f(a: core::) {}\nfunc g() {}");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let param = &case.ast.list(case.function_header(0).params)[0];
	assert_eq!(case.printer().ty(param.ty.unwrap()), "core::<error>");
	assert_eq!(case.ast.root.len(), 2);
}

#[test]
fn a_qualified_path_with_no_segment_keeps_its_root() {
	let case = TestCase::new(indoc! {"
		func f() {
		    <T as Tr>::
		    local c = 1;
		}
	"});
	case.diagnostics().assert_codes(&[
		DiagnosticCode::InvalidNamespace,
		DiagnosticCode::MissingSemicolon,
	]);
	let block = case.function_block(0);
	assert_eq!(block.len(), 2);
	assert_eq!(case.shape(case.entry_expr(&block, 0)), "<T as Tr>::<error>");
	// In a type, and in an array's length.
	let case = TestCase::new(
		"func f(a: <T as Tr>::, b: heap::*[u8; <T as Array>::]) {}\nfunc g() {}",
	);
	case.diagnostics().assert_codes(&[
		DiagnosticCode::InvalidNamespace,
		DiagnosticCode::InvalidNamespace,
	]);
	let params = case.ast.list(case.function_header(0).params);
	assert_eq!(
		case.printer().ty(params[0].ty.unwrap()),
		"<T as Tr>::<error>"
	);
	assert_eq!(
		case.printer().ty(params[1].ty.unwrap()),
		"heap::*[u8; <T as Array>::<error>]"
	);
	assert_eq!(case.ast.root.len(), 2);
}

#[test]
fn an_array_with_no_length_keeps_the_array() {
	let case = TestCase::new(
		"func f(a: heap::*[u8; ]) {\n    local b = [0; ];\n}\nfunc g() {}",
	);
	case.diagnostics().assert_codes(&[
		DiagnosticCode::UnexpectedToken,
		DiagnosticCode::UnexpectedToken,
	]);
	let param = &case.ast.list(case.function_header(0).params)[0];
	assert_eq!(case.printer().ty(param.ty.unwrap()), "heap::*[u8; <error>]");
	assert_eq!(
		case.shape(case.local_value(&case.function_block(0), 0)),
		"(repeat 0 <error>)"
	);
	assert_eq!(case.ast.root.len(), 2);
}

#[test]
fn a_pattern_path_with_no_last_segment_keeps_its_prefix() {
	let case = TestCase::new(indoc! {"
		func f() {
		    match (o) {
		        Ordering:: => (),
		        _ => (),
		    }
		}
	"});
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::InvalidNamespace]);
	let Expression::Match { arms, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a match")
	};
	assert_eq!(arms.len(), 2);
	assert_eq!(
		case.pattern(case.ast.list(arms)[0].pattern),
		"(const Ordering::<error>)"
	);
}

/// The type and the value of a `local` being written: each part not written
/// yet is reported and kept as an error node spanning the gap where it
/// belongs, up to the token after it, which is left alone.
fn local_parts(case: &TestCase) -> (Option<TextSpan>, TextSpan, bool, bool) {
	let [statement] = *case.function_block(0) else {
		panic!("expected the local alone");
	};
	let Entry::Statement(Statement::LocalDefinition { ty, value, .. }) =
		statement
	else {
		panic!("expected a local");
	};
	(
		ty.map(|ty| case.ast.type_span(ty)),
		case.ast.expr_span(value),
		ty.is_some_and(|ty| matches!(case.ast.ty(ty), TypeExpression::Error)),
		matches!(case.ast.expr(value), Expression::Error),
	)
}

#[test]
fn a_local_with_a_type_and_no_value_keeps_its_type() {
	let case = TestCase::new("func f() { local x: Fo }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingLocalInitializer]);
	let (ty, value, ty_missing, value_missing) = local_parts(&case);
	assert_eq!(ty, Some(TextSpan::from(20..22)));
	assert!(!ty_missing && value_missing);
	assert_eq!(value, TextSpan::from(22..23), "up to the `}}`");
}

#[test]
fn a_local_with_no_type_after_its_colon_keeps_the_rest() {
	let case = TestCase::new("func f() { local x:  = 1; }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let (ty, _, ty_missing, value_missing) = local_parts(&case);
	assert_eq!(ty, Some(TextSpan::from(19..21)), "the gap before the `=`");
	assert!(ty_missing && !value_missing);
}

#[test]
fn a_local_with_no_value_after_its_eq_ends_its_statement() {
	let case = TestCase::new("func f() { local y =  ; g(); }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingLocalInitializer]);
	let block = case.function_block(0);
	assert_eq!(block.len(), 2, "the next statement still parses");
	let Entry::Statement(Statement::LocalDefinition { value, .. }) = block[0]
	else {
		panic!("expected a local");
	};
	assert!(matches!(case.ast.expr(value), Expression::Error));
	assert_eq!(
		case.ast.expr_span(value),
		TextSpan::from(20..22),
		"the gap before the `;`"
	);
}

#[test]
fn a_keyword_block_keeps_the_span_of_its_braces() {
	let source = "func f() { block :done { 1 } }";
	let case = TestCase::new(source);
	case.diagnostics().assert_none();
	let expr = case.entry_expr(&case.function_block(0), 0);
	let Expression::Block { block, .. } = case.ast.expr(expr) else {
		panic!("expected a block")
	};
	assert_eq!(
		case.ast.expr_span(expr).extract_str(source),
		"block :done { 1 }"
	);
	assert_eq!(case.ast.block_span(block).extract_str(source), "{ 1 }");
}

#[test]
fn a_parameter_or_a_field_with_no_type_keeps_its_name() {
	// The error node spans the gap up to the `)`, and the binding is kept.
	let source = "func f(x: u32, y: ) {}";
	let case = TestCase::new(source);
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let params = case.ast.list(case.function_header(0).params);
	assert_eq!(params.len(), 2);
	let param = &params[1];
	assert!(matches!(
		case.ast.ty(param.ty.unwrap()),
		TypeExpression::Error
	));
	assert_eq!(
		case.ast.type_span(param.ty.unwrap()),
		TextSpan::from(17..18)
	);

	let case = TestCase::new("struct P(a: u32, b: );");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let Item::Struct { fields, .. } = case.item(0) else {
		panic!("expected a struct")
	};
	assert_eq!(fields.len(), 2);
	assert!(matches!(
		case.ast.ty(case.ast.list(*fields)[1].ty.unwrap()),
		TypeExpression::Error
	));
}

#[test]
fn a_label_with_no_name_keeps_its_jump() {
	let case = TestCase::new("func f() { loop { break :\n } }");
	case.diagnostics()
		.assert_codes(&[DiagnosticCode::UnexpectedToken]);
	let Expression::Loop { block, .. } =
		case.statement_expression(&case.function_block(0), 0)
	else {
		panic!("expected a loop");
	};
	let Expression::Break { label, value } =
		case.statement_expression(&case.entries(block), 0)
	else {
		panic!("expected the break to be kept");
	};
	let label = label.expect("the label is kept");
	assert_eq!(label.inner, Keyword::Error.symbol());
	assert_eq!(label.span, TextSpan::from(25..25), "right after the `:`");
	assert!(value.is_none(), "the `}}` closes the loop");
}

#[test]
fn unfinished_calls_keep_the_cursor_and_the_following_statement() {
	for call in ["f(", "f(1,", "f{", "f{ a =", "f{ a = 1,"] {
		let source = format!("func g() {{ {call}   ");
		let case = TestCase::new(&source);
		let entries = case.function_block(0);
		assert_eq!(entries.len(), 1, "{call}");
		let expr = match entries[0] {
			Entry::Tail(expr)
			| Entry::Statement(Statement::Expression(expr)) => expr,
			_ => panic!("no call in {call}"),
		};
		assert!(
			matches!(case.ast.expr(expr), Expression::Call { .. }),
			"{call}"
		);
		assert_eq!(
			usize::from(case.ast.expr_span(expr).end),
			source.len(),
			"{call}"
		);

		let case = TestCase::new(&format!(
			"func g() {{ {call}\n local after: u32 = 2; }}\nfunc next() {{}}"
		));
		assert_eq!(case.local_patterns(0), ["after"], "{call}");
		assert_eq!(
			case.name(case.function_header(1).name.inner),
			"next",
			"{call}"
		);
	}
}

#[test]
fn unfinished_groups_preserve_the_next_statement() {
	for value in ["[1,", "(1,", "[(1,", "([1,)", "[(1,]"] {
		let case = TestCase::new(&format!(
			"func f() {{ local x = {value}\nlocal next: u32 = 2; }}\nfunc after() {{}}"
		));
		assert_eq!(case.local_patterns(0), ["x", "next"], "{value}");
		assert_eq!(
			case.name(case.function_header(1).name.inner),
			"after",
			"{value}"
		);
	}
}

#[test]
fn test_use_package_roots() {
	let case = TestCase::new(indoc! {"
		use package(\"math\") as math;
		pub use package(\"math\")::add;
		use package(\"math\")::trig::sin as sine;
		use package(\"math\")::{add, sub as minus};
		use package(\"math\")::*;
		use package::local_item;
		pub use package as me;
	"});
	case.diagnostics().assert_none();

	let source = &case.files.get(case.file_id).unwrap().source;
	let tree_at = |i| match *case.item(i) {
		Item::Use { tree } => case.ast.use_tree(tree),
		_ => panic!("expected use item at {i}"),
	};

	let UseTree::Package {
		package,
		type_args: None,
		rest: UsePackageRest::Alias(alias),
	} = tree_at(0)
	else {
		panic!("expected package alias use");
	};
	assert_eq!(package.extract_str(source), "\"math\"");
	assert_eq!(case.name(alias.inner), "math");

	assert!(matches!(
		tree_at(1),
		UseTree::Package {
			rest: UsePackageRest::Path(_),
			..
		}
	));
	assert!(case.item_pub_at(1).is_some());

	assert!(matches!(
		tree_at(2),
		UseTree::Package {
			rest: UsePackageRest::Path(_),
			..
		}
	));
	assert!(matches!(
		tree_at(3),
		UseTree::Package {
			rest: UsePackageRest::Group { .. },
			..
		}
	));
	assert!(matches!(
		tree_at(4),
		UseTree::Package {
			rest: UsePackageRest::Glob,
			..
		}
	));
	assert!(matches!(tree_at(5), UseTree::Path { .. }));
	assert!(matches!(tree_at(6), UseTree::Name { alias: Some(_), .. }));

	let missing = TestCase::new("use package(\"math\");\nfunc after() {}");
	missing
		.diagnostics()
		.assert_codes(&[DiagnosticCode::MissingPackageAlias]);
	assert_eq!(missing.name(missing.function_header(1).name.inner), "after");
}

#[test]
fn test_static_expression_parsing_and_precedence() {
	let case = TestCase::new(indoc! {r#"
		func f() {
			local a = static::<heap> Point(1, 2);
			local b = static::<heap> a == static::<heap> b;
			local c = static::<heap> static::<rodata> "hi";
			local d = static::<<T as HasMem>::Mem> 1;
		}
	"#});
	case.diagnostics().assert_none();

	let body = case.function_block(0);
	let init_of = |i: usize| {
		let Entry::Statement(Statement::LocalDefinition { value, .. }) =
			body[i]
		else {
			panic!("expected local definition");
		};
		value
	};

	assert!(matches!(
		case.ast.expr(init_of(0)),
		Expression::Static { .. }
	));
	// `static::<heap> a == static::<heap> b` parses as `(static ...) == (static ...)`.
	let Expression::Binary {
		operator: BinaryOp::Eq,
		left,
		right,
		..
	} = case.ast.expr(init_of(1))
	else {
		panic!("expected equality binary expression");
	};
	assert!(matches!(case.ast.expr(left), Expression::Static { .. }));
	assert!(matches!(case.ast.expr(right), Expression::Static { .. }));

	let Expression::Static { value: inner, .. } = case.ast.expr(init_of(2))
	else {
		panic!("expected outer static expression");
	};
	assert!(matches!(case.ast.expr(inner), Expression::Static { .. }));

	let Expression::Static { container, .. } = case.ast.expr(init_of(3)) else {
		panic!("expected static expression with qualified container");
	};
	assert!(matches!(
		case.ast.ty(container),
		TypeExpression::QualifiedPath { .. }
	));

	let incomplete = TestCase::new("func f() { local a = static::<heap>; }");
	incomplete
		.diagnostics()
		.assert_codes(&[DiagnosticCode::IncompleteExpression]);
}
