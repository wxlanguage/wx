use indoc::indoc;
use wx_compiler::ast;
use wx_compiler::vfs;

use super::*;

#[allow(unused)]
pub(super) struct TestCase {
	pub(super) interner: ast::StringInterner,
	files: vfs::Files,
	file_id: vfs::FileId,
	pub(super) ast: ast::AST,
	pub(super) comments: ast::CommentMap,
	diagnostics: Vec<codespan_reporting::diagnostic::Diagnostic<vfs::FileId>>,
}

impl TestCase {
	pub(super) fn new(source: &str) -> Self {
		let mut interner = wx_compiler::symbols::Keyword::create_interner();
		let mut files = vfs::Files::new();
		let file_id = files
			.add(
				"main.wx".to_string(),
				source.to_string(),
				vfs::FileOrigin::Local,
			)
			.unwrap();
		let parsed = ast::Parser::parse(source, &mut interner);

		TestCase {
			interner,
			files,
			file_id,
			ast: parsed.ast,
			comments: parsed.comments,
			diagnostics: parsed
				.diagnostics
				.into_iter()
				.map(|diagnostic| diagnostic.diagnostic(file_id, source))
				.collect(),
		}
	}
}

#[test]
fn absent_documents_do_not_allocate_nodes() {
	let mut arena = Arena::new();
	let node = arena.texts[Text::Space as usize];
	let node_count = arena.nodes.len();
	let child_count = arena.children.len();

	assert_eq!(arena.concat_optional(&[]), None);
	assert_eq!(arena.concat_optional(&[node]), Some(node));
	assert_eq!(arena.append(node, None), node);
	assert_eq!(arena.prepend(None, node), node);
	assert_eq!(arena.nodes.len(), node_count);
	assert_eq!(arena.children.len(), child_count);
}

#[test]
fn optional_node_ids_keep_the_compact_index_representation() {
	assert_eq!(std::mem::size_of::<NodeId>(), std::mem::size_of::<u32>());
	assert_eq!(
		std::mem::size_of::<Option<NodeId>>(),
		std::mem::size_of::<NodeId>()
	);
	assert_eq!(NodeId::from_index(0).index(), 0);
	assert_eq!(NodeId::from_index(42).index(), 42);
}

#[test]
fn empty_files_have_no_document_content() {
	assert_eq!(checked_format("", 80, 4), "");
	assert_eq!(checked_format(" \n\t", 80, 4), "");
}

#[test]
fn expression_buffers_preserve_short_and_spilled_lists() {
	for count in [1, 2, 3, 4, 5, 8, 9, 16] {
		let names: Vec<_> = (0..count).map(|i| format!("v{i}")).collect();
		let arguments = names.join(", ");
		let path = names.join("::");
		let chain = format!("root{}", ".step()".repeat(count));
		let binary = names.join(" + ");
		for expression in [
			format!("call({arguments})"),
			format!("make::<{arguments}>()"),
			path,
			chain,
			binary,
		] {
			let source = format!("func f() {{ {expression} }}");
			assert_eq!(
				checked_format(&source, 4096, 4),
				format!("func f() {{\n    {expression}\n}}\n"),
			);
			// Also exercise broken layouts on both sides of inline capacity.
			checked_format(&source, 24, 4);
		}
	}
}

#[test]
fn test_format_simple_function() {
	let case = TestCase::new(indoc! {"
        func add(a: i32, b: i32) -> i32 {
            a + b
        }

        export { add, add as \"plus\", minus }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 40,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func add(a: i32, b: i32) -> i32 {
                a + b
            }

            export {
                add,
                add as \"plus\",
                minus,
            }
        "}
	);
}

#[test]
fn test_format_declared_type_bounds() {
	let source = indoc! {"
        type A: Ord = u32;

        type B<T: Ord>: Ord + Eq = T;

        pub package type P: Memory::{ Size == u32 };

        impl S: Tr {
            type Item: Ord = u32;
        }
    "};
	let case = TestCase::new(source);
	assert!(case.diagnostics.is_empty());
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(output, source);
}

#[test]
fn test_format_crate_contract_items() {
	let source = indoc! {"
        pub package type Word;
        package const LIMIT: Word;
        #[intrinsic]
        pub func choose<T>(value: T) -> T;
        use package(\"math\") as math;
    "};
	let case = TestCase::new(source);
	assert!(case.diagnostics.is_empty());
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(output, source);
}

/// `use` trees round-trip through the formatter unchanged, groups included.
/// They stay on one line even at a narrow `max_line_width`: a `use` names
/// things living elsewhere, so its length tracks the path being imported
/// rather than anything in this file.
#[test]
fn test_format_use_trees() {
	let source = indoc! {"
        use math::*;
        use math::add;
        use math::add as plus;
        use math::{add, sub};
        use math::{trig::{sin, cos}, ops::*};
    "};
	let case = TestCase::new(source);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 40,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(output, source);
}

#[test]
fn test_format_uses_and_reexports_in_import_blocks() {
	let source = indoc! {r#"
		import "host" as host {
			// Types used by the interface, not host imports.
			use super::{Packet as Message, Width};
			use super::*;
			pub use super::PublicPacket as ExposedPacket;
			pub use super::types::*;

			memory io: Width;
			func send(bytes: io::*[Message]);
		}

		pub import "env" as env {
			func ping(x: i32) -> i32;
		}
	"#};
	let expected = source.replace('\t', "    ");
	for input in [source, expected.as_str()] {
		let case = TestCase::new(input);
		assert!(case.diagnostics.is_empty());
		let output = format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		);
		assert_eq!(output, expected);
	}
}

#[test]
fn test_format_import_block() {
	let case = TestCase::new(indoc! {"
        import \"math\" as math {
            func sqrt(a: f64) -> f64;
            func pow(base: f64, exponent: f64) -> f64;
            func log(x: string);
        }

        func main() {
            local x = sqrt(2.0);
            local y = pow(x, 2.0);
        }

        export { main }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            import \"math\" as math {
                func sqrt(a: f64) -> f64;
                func pow(base: f64, exponent: f64) -> f64;
                func log(x: string);
            }

            func main() {
                local x = sqrt(2.0);
                local y = pow(x, 2.0);
            }

            export {
                main,
            }
        "}
	);
}

#[test]
fn test_format_keeps_an_import_field_name_only_when_it_is_not_the_entrys_own() {
	let source = indoc! {r#"
        import "env" as env {
            "Log":   func log(value: u32);
            "a\\x":global base: i32;
            "flush": func flush();
            "heap": memory heap: u32;
        }
    "#};
	let case = TestCase::new(source);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {r#"
            import "env" as env {
                "Log": func log(value: u32);
                "a\\x": global base: i32;
                func flush();
                memory heap: u32;
            }
        "#}
	);
}

#[test]
fn test_format_single_import_function_stays_inline() {
	let case = TestCase::new(indoc! {"
        import \"console\" as console {
            func log(message: string);
         }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            import \"console\" as console {
                func log(message: string);
            }
        "}
	);
}

#[test]
fn test_format_module_items() {
	let case = TestCase::new(indoc! {"
        pub mod wasm {
            pub func answer() -> i32{
                42
            }

            func helper(  ) {}
        }

        mod math;
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            pub mod wasm {
                pub func answer() -> i32 {
                    42
                }

                func helper() {}
            }

            mod math;
        "}
	);
}

#[test]
fn test_format_impl_items() {
	let case = TestCase::new(indoc! {"
        impl i32 {
            #[inline]
            pub func double(self: Self) -> i32 {
                self * 2
            }

            const ZERO: i32 = 0;
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            impl i32 {
                #[inline]
                pub func double(self: Self) -> i32 {
                    self * 2
                }

                const ZERO: i32 = 0;
            }
        "}
	);
}

#[test]
fn test_format_trait_items() {
	let case = TestCase::new(indoc! {"
        pub trait Widget: Drawable + Sized {
            type Output: Show + Clone;

            const SIZE: u32;
            func render(self: Self);

            #[inline]
            func grow(self: Self, delta: u32) -> u32 {
                delta
            }
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            pub trait Widget: Drawable + Sized {
                type Output: Show + Clone;

                const SIZE: u32;
                func render(self: Self);

                #[inline]
                func grow(self: Self, delta: u32) -> u32 {
                    delta
                }
            }
        "}
	);
}

#[test]
fn a_pub_checking_rejects_is_kept() {
	// Whether a `pub` is allowed is checking's question; the formatter keeps
	// every one that was written.
	let source = indoc! {r#"
        trait Widget {
            pub func render(self: Self);
        }
        pub impl Button: Widget {}
        pub impl Button: Eq;
        import "host" as host {
            pub func send();
        }
        pub export run as "go";
    "#};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {r#"
            trait Widget {
                pub func render(self: Self);
            }

            pub impl Button: Widget;
            pub impl Button: Eq;

            import "host" as host {
                pub func send();
            }

            pub export run as "go";
        "#}
	);
}

#[test]
fn an_impl_with_no_members_is_written_without_a_block() {
	// `impl T: Eq;` and `impl T: Eq {}` mean the same, and the first is
	// how an impl with no members is written. Without a block, the impl ends
	// in `;` and keeps the author's grouping, as a `struct` does.
	let source = indoc! {"
        struct Errno(code: u16);
        impl Errno: Eq
        struct Pair<T>(a: T, b: T);
        impl<T: Eq>  Pair<T>: Eq;
        impl Char: Eq {}
        impl Bool: Eq {
        }
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            struct Errno(code: u16);
            impl Errno: Eq;
            struct Pair<T>(a: T, b: T);
            impl<T: Eq> Pair<T>: Eq;
            impl Char: Eq;
            impl Bool: Eq;
        "}
	);
}

#[test]
fn an_empty_impl_holding_a_comment_keeps_its_block() {
	// Only a block can hold the comment, so it stays, and the impl stands
	// apart as one ending in `}` does.
	let source = indoc! {"
        struct Errno(code: u16);
        impl Errno {
            // Constants come with the errno table.
        }
        impl Errno: Eq {} // structural
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            struct Errno(code: u16);

            impl Errno {
                // Constants come with the errno table.
            }

            impl Errno: Eq; // structural
        "}
	);
}

#[test]
fn a_declaration_ending_in_a_brace_stands_apart_and_others_keep_their_grouping()
{
	// An impl's constants keep the author's grouping (at most one blank line);
	// a function, which ends at its `}`, stands apart from both neighbours.
	let source = indoc! {"
        impl Errno {
            pub const SUCCESS: Self = Self(0);
            pub const BADF: Self = Self(8);


            pub const PIPE: Self = Self(64);
            pub func code(self: Self) -> u16 { 0 }
            pub const LAST: Self = Self(76);
        }
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            impl Errno {
                pub const SUCCESS: Self = Self(0);
                pub const BADF: Self = Self(8);

                pub const PIPE: Self = Self(64);

                pub func code(self: Self) -> u16 {
                    0
                }

                pub const LAST: Self = Self(76);
            }
        "}
	);

	// A trait's bodiless declarations group like constants; a default body
	// stands apart.
	let source = indoc! {"
        trait Order {
            func lt(self: Self, other: Self) -> Bool;
            func le(self: Self, other: Self) -> Bool;
            func ge(self: Self, other: Self) -> Bool { other.le(self) }
        }
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            trait Order {
                func lt(self: Self, other: Self) -> Bool;
                func le(self: Self, other: Self) -> Bool;

                func ge(self: Self, other: Self) -> Bool {
                    other.le(self)
                }
            }
        "}
	);
}

#[test]
fn test_format_where_clause_assoc_type_bound() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	// `Assoc: Bound` alongside the existing `Assoc = Type` equality form.
	assert_eq!(
		fmt("func grow<Mem: Memory::{ Size: Unsigned }>(mem: Mem) -> Mem {}"),
		"func grow<Mem: Memory::{ Size: Unsigned }>(mem: Mem) -> Mem {}\n",
	);

	assert_eq!(
		fmt(
			"func f<Mem: Memory::{ Size == u32, Size: Unsigned }>(mem: Mem) -> Mem {}"
		),
		"func f<Mem: Memory::{ Size == u32, Size: Unsigned }>(mem: Mem) -> Mem {}\n",
	);

	// A constant's entries keep their `const`, in parameters and in `where`.
	assert_eq!(
		fmt(
			"func f<B: A::{ const N == 4 }>() where (Self: A::{ const N: u8 }) {}"
		),
		"func f<B: A::{ const N == 4 }>() where (Self: A::{ const N: u8 }) {}\n",
	);
}

#[test]
fn test_format_qualified_path() {
	// `<Type as Trait>::item` in both type position (a function's return
	// type) and expression position (a call), with and without the `as
	// Trait` part.
	let case = TestCase::new(indoc! {"
        func grow<Mem: Memory>(mem: Mem, delta: Mem::Size) -> <Mem::Size as Unsigned>::Signed {
            <Thing as Greeter>::greet(mem)
        }

        func plain(x: <T>::Item) -> <T>::Item {
            <T>::method(x)
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	// The header is 90 columns flat, so its parameters break.
	assert_eq!(
		output,
		indoc! {"
            func grow<Mem: Memory>(
                mem: Mem,
                delta: Mem::Size,
            ) -> <Mem::Size as Unsigned>::Signed {
                <Thing as Greeter>::greet(mem)
            }

            func plain(x: <T>::Item) -> <T>::Item {
                <T>::method(x)
            }
        "}
	);
}

#[test]
fn test_format_const_items() {
	let case = TestCase::new(indoc! {"
        const MAX: i32 = 100;

        const ANSWER = 42;
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            const MAX: i32 = 100;

            const ANSWER = 42;
        "}
	);
}

#[test]
fn test_format_enum_items() {
	let case = TestCase::new(indoc! {"
        enum Status(value: i32) {
            Foo,
            Bar = 1,
            Baz,
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            enum Status(value: i32) {
                Foo,
                Bar = 1,
                Baz,
            }
        "}
	);
}

#[test]
fn an_enum_repr_is_formatted_as_a_struct_field() {
	// Every form a struct field takes: named, `pub`, and `mut`, which the
	// checker reports and the formatter keeps as written.
	let source = indoc! {"
        enum A(value: i8) { X = 0 }
        pub enum D(pub value: i8) { X = 0 }
        enum E(pub mut value: i8) { X = 0 }
        enum F(dx: i8, dy: i8) { X = (0, 0) }
    "};
	let case = TestCase::new(source);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            enum A(value: i8) {
                X = 0,
            }

            pub enum D(pub value: i8) {
                X = 0,
            }

            enum E(pub mut value: i8) {
                X = 0,
            }

            enum F(dx: i8, dy: i8) {
                X = (0, 0),
            }
        "}
	);
}

#[test]
fn a_constant_parameter_and_arguments_format_without_const_on_arguments() {
	let case = TestCase::new(
		"func f<T: Add, const N: u32>(b: Buffer<u8, N>) { g::<N = 5, S = SIZE, T = _>(); }\n",
	);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f<T: Add, const N: u32>(b: Buffer<u8, N>) {
                g::<N = 5, S = SIZE, T = _>();
            }
        "}
	);
}

#[test]
fn an_array_length_is_formatted_as_written() {
	let case = TestCase::new(
		"func f(a: heap::*[u8; N]) { local b = [0; T::SIZE]; \
		 local c: heap::*[u8; _] = [0; _]; }\n",
	);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f(a: heap::*[u8; N]) {
                local b = [0; T::SIZE];
                local c: heap::*[u8; _] = [0; _];
            }
        "}
	);
}

#[test]
fn a_bracketed_constant_path_is_formatted_as_written() {
	let source = indoc! {"
        func f(a: heap::*[u8; <T as Array>::SIZE], b: Buffer<<A>::SIZE>) {
            local c = [0; <heap::*[u8; 4]>::SIZE];
        }
    "};
	let case = TestCase::new(source);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(output, source);
}

#[test]
fn a_literal_kind_is_formatted_as_a_path() {
	let source = indoc! {"
        const X: int = 4;

        const F: float = -1.25;

        const U: char = 'u';
    "};
	let case = TestCase::new(source);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(output, source);
}

#[test]
fn test_format_struct_items() {
	let case = TestCase::new(indoc! {"
        pub struct Point(pub x: i32, y: i32);

        struct Unit(value: f64);
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            pub struct Point(pub x: i32, y: i32);

            struct Unit(value: f64);
        "}
	);
}

/// Parameters and fields print as written.
#[test]
fn test_format_parameter_and_field_slots() {
	let case = TestCase::new(indoc! {"
        func f(a: i32, b: u8, mut d: i32) {}
        struct S(b: u8, pub mut e: i32);
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f(a: i32, b: u8, mut d: i32) {}

            struct S(b: u8, pub mut e: i32);
        "}
	);
}

#[test]
fn test_format_typeset_items() {
	let case = TestCase::new(indoc! {"
        #[example]
        pub typeset PointerSize { u32, u64 }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            #[example]
            pub typeset PointerSize { u32, u64 }
        "}
	);
}

#[test]
fn test_format_typeset_with_bound_clause() {
	let case = TestCase::new(indoc! {"
        typeset  Integer :  Add+Sub  { i32 , i64 }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            typeset Integer: Add + Sub { i32, i64 }
        "}
	);
}

/// Regression test for a formatter bug where `Item::Trait`/`Item::Enum`/
/// `Item::Const`/`Item::Global`'s dispatch arms in `build_item` destructured
/// `attributes` away via `..` and never passed it to their respective
/// `build_*_definition` functions — silently dropping any `#[...]` on those
/// four item kinds (unlike `func`/`struct`/`typeset`/`type`, which were never
/// affected). Caught by round-tripping `core/main.wx`'s `#[example]`-style
/// operator traits through `wx format`.
#[test]
fn test_format_preserves_attributes_on_trait_enum_const_and_global() {
	let case = TestCase::new(indoc! {r#"
        #[example]
        pub trait Add {
            func add(self: Self, rhs: Self) -> Self;
        }

        #[example]
        enum Color { Red, Green, Blue }

        #[example]
        pub const LIMIT: i32 = 10;

        #[example]
        global mut counter: i32 = 0;
    "#});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {r#"
            #[example]
            pub trait Add {
                func add(self: Self, rhs: Self) -> Self;
            }

            #[example]
            enum Color {
                Red,
                Green,
                Blue,
            }

            #[example]
            pub const LIMIT: i32 = 10;

            #[example]
            global mut counter: i32 = 0;
        "#}
	);
}

#[test]
fn test_format_generic_struct_stays_inline() {
	let case = TestCase::new(indoc! {"
        struct Pair<A, B>(first: A, second: B);

        struct Wrapper<T>(value: T);
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            struct Pair<A, B>(first: A, second: B);

            struct Wrapper<T>(value: T);
        "}
	);
}

#[test]
fn test_format_generic_function() {
	let case = TestCase::new(indoc! {"
        func identity<T>(value: T) -> T {
            value
        }

        func zip<A, B: Clone + Debug>(a: A, b: B) -> A {
            a
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func identity<T>(value: T) -> T {
                value
            }

            func zip<A, B: Clone + Debug>(a: A, b: B) -> A {
                a
            }
        "}
	);
}

#[test]
fn test_format_struct_init() {
	let case = TestCase::new(indoc! {"
        func main() {
            local a = Point{ x = 1, y = 2 };
            local b = Point{ x = 1, y = 2, z = 3, w = 4, extra_long_field = 99 }
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 40,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func main() {
                local a = Point{ x = 1, y = 2 };
                local b = Point{
                    x = 1,
                    y = 2,
                    z = 3,
                    w = 4,
                    extra_long_field = 99,
                };
            }
        "}
	);
}

#[test]
fn test_format_struct_init_block_value() {
	let case = TestCase::new(indoc! {"
        func main() -> i32 {
            local p = Point{ x = block :g { break :g 5 }, y = 10 }
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func main() -> i32 {
                local p = Point{
                    x = block :g { break :g 5 },
                    y = 10,
                };
            }
        "}
	);
}

#[test]
fn test_format_local_patterns() {
	let case = TestCase::new(indoc! {"
        func f(p: Point, pair: (i32, i32)) {
            local x = 1;
            local mut y = 2;
            local _ = 3;
            local (a,b) = pair;
            local (mut c,_) = pair;
            local &  r = &x;
            local &mut  w = &mut y;
            local (&a,&mut b) = pair;
            local Point{mut x,y as renamed} = p;
            local Point{mut x as a,y=0} = p;
            local geom::Point{x,..} = p;
            local Point{..} = p;
            local (a,b): (i32,i32) = pair;
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f(p: Point, pair: (i32, i32)) {
                local x = 1;
                local mut y = 2;
                local _ = 3;
                local (a, b) = pair;
                local (mut c, _) = pair;
                local &r = &x;
                local &mut w = &mut y;
                local (&a, &mut b) = pair;
                local Point{ mut x, y as renamed } = p;
                local Point{ mut x as a, y = 0 } = p;
                local geom::Point{ x, .. } = p;
                local Point{ .. } = p;
                local (a, b): (i32, i32) = pair;
            }
        "}
	);
}

#[test]
fn test_format_pattern_constants() {
	// A constant named by one segment is written `const name`; a qualified
	// path is a constant on its own, so its optional marker is omitted.
	let case = TestCase::new(indoc! {"
        func f(x: i32) {
            match (x) {
                const MAX => {},
                const Ordering::Less => {},
                const Point::LIMIT => {},
                const limits::Point::LIMIT => {},
                _ => {},
            }
        }
    "});
	assert!(case.diagnostics.is_empty(), "{:#?}", case.diagnostics);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f(x: i32) {
                match (x) {
                    const MAX => {},
                    Ordering::Less => {},
                    Point::LIMIT => {},
                    limits::Point::LIMIT => {},
                    _ => {},
                }
            }
        "}
	);
	assert_eq!(checked_format(&output, 80, 4), output);
}

#[test]
fn test_format_impl_trait_items() {
	let case = TestCase::new(indoc! {"
        impl Range: Iterator {
            type Item = i32;

            func next(self: Self) -> Self::Item {
                0
            }
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            impl Range: Iterator {
                type Item = i32;

                func next(self: Self) -> Self::Item {
                    0
                }
            }
        "}
	);
}

#[test]
fn jumps_end_in_a_semicolon_once_their_block_breaks() {
	let source = indoc! {"
        func f(n: u32) -> Bool {
            loop (at = n) {
                if (at == 0) { break True }
                if (at == 1) {
                    g();
                    break False
                }
                continue at - 1
            }
        }
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            func f(n: u32) -> Bool {
                loop (at = n) {
                    if (at == 0) { break True };
                    if (at == 1) {
                        g();
                        break False;
                    }
                    continue at - 1;
                }
            }
        "}
	);
	// A value block that fits keeps its jump unterminated.
	assert_formatted_body(
		"local x = if (c) { return 1 } else { 2 };",
		"local x = if (c) { return 1 } else { 2 };",
	);
}

#[test]
fn test_format_block_like_statement_semicolon() {
	// Flat non-final block-like expressions acquire a separator.
	let case = TestCase::new(indoc! {"
        func f() -> i32 {
            if (true) {}
            42
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f() -> i32 {
                if (true) {};
                42
            }
        "}
	);

	// The same flat form results when the source already has a separator.
	let case = TestCase::new(indoc! {"
        func f() -> i32 {
            if (true) {};
            42
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f() -> i32 {
                if (true) {};
                42
            }
        "}
	);
}

#[test]
fn test_format_call_args_wrap() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	// Short call: stays on one line.
	assert_eq!(
		fmt("func f() { foo(1, 2, 3); }"),
		indoc! {"
            func f() {
                foo(1, 2, 3);
            }
        "},
	);

	// Long call: each argument on its own line.
	assert_eq!(
		fmt(
			"func f() { host::draw_rect(food_x * CELL_SIZE, food_y * CELL_SIZE, CELL_SIZE, CELL_SIZE, 0xFFFFFF00); }"
		),
		indoc! {"
            func f() {
                host::draw_rect(
                    food_x * CELL_SIZE,
                    food_y * CELL_SIZE,
                    CELL_SIZE,
                    CELL_SIZE,
                    0xFFFFFF00,
                );
            }
        "},
	);

	// An isolated method call keeps its callee attached and wraps arguments.
	assert_eq!(
		fmt(
			"func f() { obj.render(food_x * CELL_SIZE, food_y * CELL_SIZE, CELL_SIZE, CELL_SIZE, 0xFFFFFF00); }"
		),
		indoc! {"
            func f() {
                obj.render(
                    food_x * CELL_SIZE,
                    food_y * CELL_SIZE,
                    CELL_SIZE,
                    CELL_SIZE,
                    0xFFFFFF00,
                );
            }
        "},
	);
}

#[test]
fn short_method_chains_stay_inline_and_long_chains_break_before_each_method() {
	assert_formatted_body(
		"local value = source.read().finish();",
		"local value = source.read().finish();",
	);
	assert_eq!(
		checked_format(
			"func f() { local value = source.decode::<M = Packet>().validate().finish(); }",
			48,
			4,
		),
		indoc! {"
			func f() {
			    local value = source.decode::<M = Packet>()
			        .validate()
			        .finish();
			}
		"},
	);
}

#[test]
fn methods_in_a_broken_chain_can_also_break_their_arguments() {
	assert_eq!(
		checked_format(
			"func f() { local result = source.payload.transform(first_long_argument, second_long_argument).finish(); }",
			48,
			4,
		),
		indoc! {"
			func f() {
			    local result = source.payload
			        .transform(
			            first_long_argument,
			            second_long_argument,
			        )
			        .finish();
			}
		"},
	);
}

#[test]
fn a_method_chains_receiver_can_break_its_own_arguments() {
	assert_eq!(
		checked_format(
			"func f() { local result = make_source(first_long_argument, second_long_argument).finish(); }",
			48,
			4,
		),
		indoc! {"
			func f() {
			    local result = make_source(
			        first_long_argument,
			        second_long_argument,
			    )
			        .finish();
			}
		"},
	);
}

#[test]
fn assignment_calls_break_their_arguments_before_leaving_the_assignment_line() {
	assert_eq!(
		checked_format(
			indoc! {"
				func f() {
				    local value = transform(first_very_long_argument, second_very_long_argument);
				    _ = transform(first_very_long_argument, second_very_long_argument) + more_adjustments;
				    local bytes = width * height + first_adjustment + second_adjustment;
				}
			"},
			48,
			4,
		),
		indoc! {"
			func f() {
			    local value = transform(
			        first_very_long_argument,
			        second_very_long_argument,
			    );
			    _ = transform(
			        first_very_long_argument,
			        second_very_long_argument,
			    )
			        + more_adjustments;
			    local bytes = width * height
			        + first_adjustment
			        + second_adjustment;
			}
		"},
	);
}

#[test]
fn allocator_assignments_keep_their_call_and_receiver_chain_attached() {
	assert_eq!(
		checked_format(
			indoc! {"
				func alloc<T: StackValue>() -> heap::*T {
				    local ptr = RawPtr::<Mem = heap, T>::from_addr(bump.get()).align_up(align_of::<T, heap>());
				    if (new_end > cur_end) {
				        _ = heap.grow((new_end - cur_end + heap::PAGE_SIZE - 1) / heap::PAGE_SIZE);
				    }
				    ptr.as_ptr()
				}
			"},
			80,
			4,
		),
		indoc! {"
			func alloc<T: StackValue>() -> heap::*T {
			    local ptr = RawPtr::<Mem = heap, T>::from_addr(bump.get())
			        .align_up(align_of::<T, heap>());
			    if (new_end > cur_end) {
			        _ = heap.grow(
			            (new_end - cur_end + heap::PAGE_SIZE - 1) / heap::PAGE_SIZE,
			        );
			    }
			    ptr.as_ptr()
			}
		"},
	);
}

#[test]
fn assignment_values_break_inside_the_rhs_before_leaving_the_assignment_line() {
	assert_eq!(
		checked_format(
			indoc! {"
				func f() {
				    _ = heap.grow(needed) + first_adjustment + second_adjustment;
				    total += first_adjustment + second_adjustment + third_adjustment;
				    local result = first_adjustment + second_adjustment + third_adjustment;
				}
			"},
			48,
			4,
		),
		indoc! {"
			func f() {
			    _ = heap.grow(needed)
			        + first_adjustment
			        + second_adjustment;
			    total += first_adjustment
			        + second_adjustment
			        + third_adjustment;
			    local result = first_adjustment
			        + second_adjustment
			        + third_adjustment;
			}
		"},
	);
}

#[test]
fn assignment_values_can_still_break_after_equals_when_the_first_operand_does_not_fit()
 {
	assert_eq!(
		checked_format(
			"func f() { very_long_destination = initial_value + additional_value; }",
			32,
			4,
		),
		indoc! {"
			func f() {
			    very_long_destination =
			        initial_value
			        + additional_value;
			}
		"},
	);
}

#[test]
fn assignment_values_move_below_equals_only_when_they_fit_there_whole() {
	assert_eq!(
		checked_format(
			indoc! {"
				func f() {
				    local (address, _) = transmute::<Into = (P::Size, P::Metadata)>(pointer);
				    local result = transform(first_long_argument, second_long_argument, third);
				    total = first_value + second_value + third_value + fourth_value;
				    local ptr = RawPtr::<Mem = heap>::from_addr(bump.get()).align_up(align_of::<T>());
				}
			"},
			64,
			4,
		),
		indoc! {"
			func f() {
			    local (address, _) =
			        transmute::<Into = (P::Size, P::Metadata)>(pointer);
			    local result = transform(
			        first_long_argument,
			        second_long_argument,
			        third,
			    );
			    total =
			        first_value + second_value + third_value + fourth_value;
			    local ptr = RawPtr::<Mem = heap>::from_addr(bump.get())
			        .align_up(align_of::<T>());
			}
		"},
	);
}

#[test]
fn a_value_below_equals_counts_its_terminator_against_the_width() {
	let source = "func f() { local value = compute(first_argument, second); }";
	assert_eq!(
		checked_format(source, 40, 4),
		indoc! {"
			func f() {
			    local value =
			        compute(first_argument, second);
			}
		"},
	);
	assert_eq!(
		checked_format(source, 39, 4),
		indoc! {"
			func f() {
			    local value = compute(
			        first_argument,
			        second,
			    );
			}
		"},
	);
}

#[test]
fn a_commented_value_does_not_move_below_equals() {
	let source = indoc! {"
		func f() {
		    local value = transform(first, // why
		        second);
		}
	"};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
			func f() {
			    local value = transform(
			        first, // why
			        second,
			    );
			}
		"},
	);
}

#[test]
fn singleton_conditions_hug_their_expression_without_list_indentation_or_comma()
{
	assert_eq!(
		checked_format(
			"func f() { if ((table[i] == 0 || table[i] == protocol) && be16(table, i + 1) == port) { accept(); } }",
			60,
			4,
		),
		indoc! {"
			func f() {
			    if ((table[i] == 0 || table[i] == protocol)
			        && be16(table, i + 1) == port) {
			        accept();
			    }
			}
		"},
	);
}

#[test]
fn singleton_match_subjects_use_the_same_hanging_expression_layout() {
	assert_eq!(
		checked_format(
			"func f() { match (first_long_subject_value + second_long_subject_value) { _ => done() } }",
			40,
			4,
		),
		indoc! {"
			func f() {
			    match (first_long_subject_value
			        + second_long_subject_value) {
			        _ => done(),
			    }
			}
		"},
	);
}

#[test]
fn multiple_subjects_and_subject_comments_keep_list_layout() {
	assert_eq!(
		checked_format(
			"func f() { match (first_long_subject_value, second_long_subject_value) { _ => done() } }",
			40,
			4,
		),
		indoc! {"
			func f() {
			    match (
			        first_long_subject_value,
			        second_long_subject_value,
			    ) {
			        _ => done(),
			    }
			}
		"},
	);
	assert_eq!(
		checked_format(
			"func f() { if (// condition\nready) { accept(); } }",
			40,
			4,
		),
		indoc! {"
			func f() {
			    if (
			        // condition
			        ready,
			    ) {
			        accept();
			    }
			}
		"},
	);
}

#[test]
fn test_format_local_definition_wraps() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	// Short assignment stays on one line.
	assert_eq!(
		fmt("func f() { local x = 42; }"),
		indoc! {"
            func f() {
                local x = 42;
            }
        "},
	);

	// A long binary value that fits whole on the next line moves there.
	assert_eq!(
		fmt(
			"memory heap: Memory32; func set_pixel(x: u32, y: u32) { local base: heap::*u8 = fb_ptr() + (y * FB_WIDTH + x) * BYTES_PER_PIXEL + HEADER_SIZE; }"
		),
		indoc! {"
            memory heap: Memory32;

            func set_pixel(x: u32, y: u32) {
                local base: heap::*u8 =
                    fb_ptr() + (y * FB_WIDTH + x) * BYTES_PER_PIXEL + HEADER_SIZE;
            }
        "},
	);

	// Block-like value (call by name): = stays on the same line, the braces break inside.
	assert_eq!(
		fmt(
			"func f() { local p = Point{ x = very_long_name_one, y = very_long_name_two, z = very_long_name_three }; }"
		),
		indoc! {"
            func f() {
                local p = Point{
                    x = very_long_name_one,
                    y = very_long_name_two,
                    z = very_long_name_three,
                };
            }
        "},
	);

	// A single-argument call whose argument is a (possibly nested) struct
	// literal hugs: no break after `=`, no extra indent from the call's own
	// parens — only the struct literal's own fields get one indent level.
	// Regression test for a bug where each level (the `local =` wrapper, the
	// call's argument-list wrapper, and every nested struct literal's own
	// wrapper) stacked its own indent on top of the others, since
	// the old `measure_flat` reported hard-line groups as short/"fits"
	// and `Indent` bumps the indent level regardless of whether the group
	// it's in is actually rendered Flat or Break.
	assert_eq!(
		fmt(
			"func f() { local p = alloc(Outer{ tag = 10001, inner = Inner{ id = 20002, timeout = 30003 } }); }"
		),
		indoc! {"
            func f() {
                local p = alloc(Outer{
                    tag = 10001,
                    inner = Inner{ id = 20002, timeout = 30003 },
                });
            }
        "},
	);
}

#[test]
fn test_format_inline_blocks() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	// Single-statement if guard: fits → inline.
	assert_eq!(
		fmt(
			"memory heap: Memory32; func check(data: heap::*[u8]) -> bool { if (data.len() < 4) { return false }; true }"
		),
		indoc! {"
            memory heap: Memory32;

            func check(data: heap::*[u8]) -> bool {
                if (data.len() < 4) { return false };
                true
            }
        "},
	);

	// if-else as a value expression: both branches fit → inline.
	assert_eq!(
		fmt(
			"func pick(cond: bool) -> i32 { local x: i32 = if (cond) { 5 } else { 6 }; x }"
		),
		indoc! {"
            func pick(cond: bool) -> i32 {
                local x: i32 = if (cond) { 5 } else { 6 };
                x
            }
        "},
	);

	// Block that is too long to fit inline → multi-line.
	// indent=4, cond takes 43 chars → remaining=33; block flat=50 > 33 → Break.
	assert_eq!(
		fmt(
			"func f() -> i32 { if (some_very_long_condition_variable) { return some_very_long_return_value_here } 0 }"
		),
		indoc! {"
            func f() -> i32 {
                if (some_very_long_condition_variable) {
                    return some_very_long_return_value_here;
                }
                0
            }
        "},
	);

	// Multi-statement block always breaks even when short.
	assert_eq!(
		fmt("func f() -> i32 { local x = 1; x }"),
		indoc! {"
            func f() -> i32 {
                local x = 1;
                x
            }
        "},
	);
}

#[test]
fn test_format_keeps_pub_on_memory_and_global() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	assert_eq!(
		fmt("pub memory heap: Memory32;"),
		"pub memory heap: Memory32;\n"
	);
	assert_eq!(
		fmt("#[memory_limits{ min_pages = 4 }] pub memory heap: Memory32;"),
		"#[memory_limits{ min_pages = 4 }]\npub memory heap: Memory32;\n",
	);
	assert_eq!(
		fmt("pub global mut g: u32 = 0;"),
		"pub global mut g: u32 = 0;\n"
	);
}

#[test]
fn test_format_memory_config() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	// No config block
	assert_eq!(fmt("memory heap: Memory32;"), "memory heap: Memory32;\n",);

	// min_pages only
	assert_eq!(
		fmt("#[memory_limits{ min_pages = 4 }] memory heap: Memory32;"),
		"#[memory_limits{ min_pages = 4 }]\nmemory heap: Memory32;\n",
	);

	// max_pages only
	assert_eq!(
		fmt("#[memory_limits{ max_pages = 10 }] memory heap: Memory32;"),
		"#[memory_limits{ max_pages = 10 }]\nmemory heap: Memory32;\n",
	);

	// both fields
	assert_eq!(
		fmt(
			"#[memory_limits{ min_pages = 1, max_pages = 10 }] memory heap: Memory32;"
		),
		"#[memory_limits{ min_pages = 1, max_pages = 10 }]\nmemory heap: Memory32;\n",
	);
}

#[test]
fn test_format_binary_chain_breaks_at_line_limit() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};

	// Short chain: fits on one line, stays flat.
	assert_eq!(
		fmt("func f(a: i32, b: i32, c: i32) -> i32 { a | b | c }"),
		indoc! {"
            func f(a: i32, b: i32, c: i32) -> i32 {
                a | b | c
            }
        "},
	);

	// Long chain: exceeds 80 columns, each operand on its own line.
	assert_eq!(
		fmt(
			"memory heap: Memory32; func read(data: heap::*[u8], off: u32) -> i32 { (data[off]: i32) | ((data[off + 1]: i32) << 8) | ((data[off + 2]: i32) << 16) | ((data[off + 3]: i32) << 24) }"
		),
		indoc! {"
            memory heap: Memory32;

            func read(data: heap::*[u8], off: u32) -> i32 {
                (data[off]: i32)
                    | ((data[off + 1]: i32) << 8)
                    | ((data[off + 2]: i32) << 16)
                    | ((data[off + 3]: i32) << 24)
            }
        "},
	);
}

#[test]
fn test_format_comments_preserved() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	// File-header comment before first item.
	assert_eq!(
		fmt(indoc! {"
            // Framebuffer helpers
            const FB_WIDTH: u32 = 320;
            const FB_HEIGHT: u32 = 200;
        "}),
		indoc! {"
            // Framebuffer helpers
            const FB_WIDTH: u32 = 320;
            const FB_HEIGHT: u32 = 200;
        "},
	);

	// Comment between compact items.
	assert_eq!(
		fmt(indoc! {"
            const A: u32 = 1;
            // separator
            const B: u32 = 2;
        "}),
		indoc! {"
            const A: u32 = 1;
            // separator
            const B: u32 = 2;
        "},
	);

	// Comment with blank line before it between compact items.
	assert_eq!(
		fmt(indoc! {"
            const A: u32 = 1;

            // group B
            const B: u32 = 2;
        "}),
		indoc! {"
            const A: u32 = 1;

            // group B
            const B: u32 = 2;
        "},
	);

	// Comment between statements inside a function body.
	assert_eq!(
		fmt(indoc! {"
            func f() {
                local x: i32 = 1;
                // compute y
                local y: i32 = 2;
            }
        "}),
		indoc! {"
            func f() {
                local x: i32 = 1;
                // compute y
                local y: i32 = 2;
            }
        "},
	);

	// Comment as the first thing in a block, before any statement.
	assert_eq!(
		fmt(indoc! {"
            func f() -> i32 {
                // load value
                42
            }
        "}),
		indoc! {"
            func f() -> i32 {
                // load value
                42
            }
        "},
	);

	// Comment as the last thing in a block, after the final expression.
	assert_eq!(
		fmt(indoc! {"
            func f() -> i32 {
                42
                // load value
            }
        "}),
		indoc! {"
            func f() -> i32 {
                42
                // load value
            }
        "},
	);

	// Comment as the only content of an otherwise empty block.
	assert_eq!(
		fmt(indoc! {"
            func f() {
                // nothing here yet
            }
        "}),
		indoc! {"
            func f() {
                // nothing here yet
            }
        "},
	);

	// Truly empty block still collapses to `{}`.
	assert_eq!(fmt("func f() {}\n"), "func f() {}\n");

	// Doc comment preserved like a regular comment.
	assert_eq!(
		fmt(indoc! {"
            /// Returns the sum.
            func add(a: i32, b: i32) -> i32 {
                a + b
            }
        "}),
		indoc! {"
            /// Returns the sum.
            func add(a: i32, b: i32) -> i32 {
                a + b
            }
        "},
	);

	// Comment as the only content of an otherwise empty export block.
	assert_eq!(
		fmt(indoc! {"
            export {
                // heap
            }
        "}),
		indoc! {"
            export {
                // heap
            }
        "},
	);

	// Comment as the only content of an otherwise empty import block.
	assert_eq!(
		fmt(indoc! {"
            import \"env\" as env {
                // nothing yet
            }
        "}),
		indoc! {"
            import \"env\" as env {
                // nothing yet
            }
        "},
	);

	// Leading/gap/trailing comments around export entries.
	assert_eq!(
		fmt(indoc! {"
            func heap() -> i32 {
                1
            }
            func other() -> i32 {
                2
            }
            export {
                // leading comment
                heap,
                // middle comment
                other
                // trailing comment
            }
        "}),
		indoc! {"
            func heap() -> i32 {
                1
            }

            func other() -> i32 {
                2
            }

            export {
                // leading comment
                heap,
                // middle comment
                other,
                // trailing comment
            }
        "},
	);

	// Truly empty export/import blocks collapse to one line, matching
	// every other empty brace body (struct/module/trait/enum/impl).
	assert_eq!(fmt("export {}\n"), "export {}\n");
	assert_eq!(
		fmt("import \"env\" as env {}\n"),
		"import \"env\" as env {}\n"
	);

	// Comment as the only content of an otherwise empty body, for every
	// other brace-bodied item kind.
	assert_eq!(
		fmt(indoc! {"
            struct Foo(
                // fields tbd
            );
        "}),
		indoc! {"
            struct Foo(
                // fields tbd
            );
        "},
	);
	assert_eq!(
		fmt(indoc! {"
            mod m {
                // nothing yet
            }
        "}),
		indoc! {"
            mod m {
                // nothing yet
            }
        "},
	);
	assert_eq!(
		fmt(indoc! {"
            trait T {
                // methods tbd
            }
        "}),
		indoc! {"
            trait T {
                // methods tbd
            }
        "},
	);
	assert_eq!(
		fmt(indoc! {"
            enum E {
                // variants tbd
            }
        "}),
		indoc! {"
            enum E {
                // variants tbd
            }
        "},
	);
	assert_eq!(
		fmt(indoc! {"
            struct Foo();
            impl Foo {
                // methods tbd
            }
        "}),
		indoc! {"
            struct Foo();

            impl Foo {
                // methods tbd
            }
        "},
	);
	assert_eq!(
		fmt(indoc! {"
            trait T {}
            struct Foo();
            impl Foo: T {
                // methods tbd
            }
        "}),
		indoc! {"
            trait T {}

            struct Foo();

            impl Foo: T {
                // methods tbd
            }
        "},
	);

	// Leading comment before the first (non-empty) item in an impl body —
	// regression test: `build_impl_item_list`'s gap-comment handling used
	// to only look between consecutive items (`index > 0`), so a comment
	// before the very first item had no gap to be found in and was
	// silently dropped.
	assert_eq!(
		fmt(indoc! {"
            struct Foo();
            impl Foo {
                // first method
                func bar(self: Self) -> Self {
                    self
                }
            }
        "}),
		indoc! {"
            struct Foo();

            impl Foo {
                // first method
                func bar(self: Self) -> Self {
                    self
                }
            }
        "},
	);

	// Same regression, for the first item in a trait body.
	assert_eq!(
		fmt(indoc! {"
            trait T {
                // first method
                func bar(self: Self) -> Self;
            }
        "}),
		indoc! {"
            trait T {
                // first method
                func bar(self: Self) -> Self;
            }
        "},
	);
}

#[test]
fn test_format_long_type_params_wrap() {
	let case = TestCase::new(indoc! {"
        pub func memory_copy<Size: PointerSize, SrcMem: Memory::{
            Size == Size
        }, DstMem: Memory::{ Size == Size }>(dst: DstMem::*u8, src: SrcMem::*u8, len: Size) {}
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            pub func memory_copy<
                Size: PointerSize,
                SrcMem: Memory::{ Size == Size },
                DstMem: Memory::{ Size == Size },
            >(dst: DstMem::*u8, src: SrcMem::*u8, len: Size) {}
        "},
	);
}

#[test]
fn test_format_address_of() {
	let case = TestCase::new(indoc! {r#"
        func f(ptr: *i32) {
            local a = ptr.*.&;
        }
    "#});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {r#"
            func f(ptr: *i32) {
                local a = ptr.*.&;
            }
        "#}
	);
}

#[test]
fn test_format_impl_trait_multi_segment() {
	// Multi-segment trait name in `impl a::b::Trait for Type` must be
	// rendered with `::` separators (exercises build_path_segments for
	// the ImplTrait trait_name field).
	let case = TestCase::new(indoc! {"
        impl Point: module::Drawable {
            func draw(self: Self) {}
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            impl Point: module::Drawable {
                func draw(self: Self) {}
            }
        "}
	);
}

#[test]
fn test_format_impl_trait_generic_type_params() {
	// Regression test: build_impl_trait_definition previously dropped the
	// impl's own generic_params (e.g. `impl<T> Type<T>: Trait` lost `<T>`),
	// silently changing the code's meaning.
	let case = TestCase::new(indoc! {"
        impl<T> Wrapper<T>: Trait {
            func get(self: Self) -> T {
                self.value
            }
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            impl<T> Wrapper<T>: Trait {
                func get(self: Self) -> T {
                    self.value
                }
            }
        "}
	);
}

#[test]
fn test_format_deep_indent_past_max_width_does_not_panic() {
	// Regression test: once accumulated indentation alone exceeds
	// max_line_width, Renderer::render_node's Group arm computed
	// `max_line_width - position`, underflowing (panicking in debug builds).
	// It must saturate to 0 (always break) instead.
	let case = TestCase::new(indoc! {"
        func f() {
          if (true) {
            if (true) {
              if (true) {
                if (true) {
                  local x = 1 + 2;
                }
              }
            }
          }
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 10,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert!(!output.is_empty());
}

/// A comment keeps the line the author put it on. Whether it trails the code
/// before it or owns its line is decided purely by whether a newline separates
/// them in the source — never by how wide the result is, the same rule rustfmt
/// and Prettier use. Moving a comment across a line boundary would silently
/// change which item it appears to document.
#[test]
fn test_format_trailing_comments_keep_their_line() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	// Every construct with a list of entries: items, struct fields, enum
	// variants, impl members, match arms, export entries, block statements.
	// Each keeps a comment trailing the entry, a comment owning its own line,
	// and a comment after the last entry.
	let source = indoc! {"
        // File header.

        const A: u32 = 1; // trailing on item
        const B: u32 = 2;

        struct S(
            // leading on first field
            x: u32, // trailing on field
            y: u32,
            // own-line before closing brace
        );

        enum E(value: u32) {
            A = 0, // trailing on variant
            B = 1,
        }

        impl S {
            // leading on first member
            func a(self: Self) -> u32 {
                self.x
            } // trailing on member

            func b(self: Self) -> u32 {
                self.y
            }
        }

        func g(v: u32) -> u32 {
            local a = 1; // trailing on statement

            // own-line, documents b
            local b = 2;
            match (v) {
                0 => { a }, // trailing on arm
                // own-line before arm
                _ => { b },
            }
            // own-line before closing brace
        }

        export {
            // leading on first entry
            g, // trailing on entry
        }

        const LAST: u32 = 4; // trailing after the last item
        // own-line at end of file
    "};

	// Nothing is dropped, nothing changes line — the source is already in
	// normal form, so formatting is the identity.
	assert_eq!(fmt(source), source);
	// ...and stays that way on a second pass.
	assert_eq!(fmt(&fmt(source)), source);
}

/// A doc comment documents whatever follows it, so it never gets pulled up
/// onto the previous line even when nothing but spaces separates the two.
#[test]
fn test_format_doc_comment_never_trails() {
	let case = TestCase::new(
		"const A: u32 = 1; /// Documents B.\nconst B: u32 = 2;\n",
	);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig::default(),
	);
	assert_eq!(
		output,
		indoc! {"
            const A: u32 = 1;
            /// Documents B.
            const B: u32 = 2;
        "},
	);
}

/// An item's attributes sit *outside* its span, so the region a gap measures
/// for blank lines runs from the end of the previous entry all the way past
/// the `#[...]` lines to the item's own `span.start`. Only the whitespace in
/// that region counts as a blank line — the newline ending an attribute's line
/// must not, or a blank line appears between a doc comment and its item.
///
/// Blank lines the author actually wrote are still preserved, wherever they
/// fall relative to the attribute, matching rustfmt (verified against it: it
/// keeps all of these and only collapses runs of two or more to one).
#[test]
fn test_format_blank_lines_around_attributes() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	// No blank anywhere the author didn't write one — the regression: the
	// attribute's own newline used to read as a blank line after the doc.
	let glued = indoc! {"
        /// Doc line one.
        /// Doc line two.
        #[inline]
        pub func f() -> u32 {
            1
        }
    "};
	assert_eq!(fmt(glued), glued);

	// A blank the author did write, on either side of the attribute, survives.
	let spaced = indoc! {"
        /// Doc, then a blank, then the attribute.

        #[inline]
        pub func f() -> u32 {
            1
        }
    "};
	assert_eq!(fmt(spaced), spaced);

	// And a blank between two plain items is still kept — the region there
	// opens with the previous item's `;`, which is not whitespace either.
	let items = indoc! {"
        const A: u32 = 1;

        #[inline]
        pub func f() -> u32 {
            1
        }
    "};
	assert_eq!(fmt(items), items);
}

/// No line ends in whitespace — in particular a blank line between two
/// indented statements is bare, not the previous line's indent.
#[test]
fn test_format_no_trailing_whitespace() {
	let case = TestCase::new(indoc! {"
        func f() -> i32 {
            local a = 1;

            a
        }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig::default(),
	);
	assert!(
		!output.lines().any(|line| line.ends_with(' ')),
		"line ends in whitespace:\n{output:?}",
	);
}

/// Nothing trails the token that *opens* a list. A comment written after `{`
/// documents the body, not the opener, so it wraps onto its own line — for
/// every construct alike, which is what rustfmt does (verified against it:
/// `mod`, `struct`, `enum`, `impl`, a block and `match` all wrap).
///
/// This is the one place the same-line rule does not apply, because the code
/// on that line is the opener rather than an entry of the list.
#[test]
fn test_format_comment_after_a_list_opener_wraps() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	let source = indoc! {"
        mod inner { // opens a `mod`
            pub const A: u32 = 1;
        }

        struct S( // opens a `struct`
            x: u32,
        );

        enum E(value: u32) { // opens an `enum`
            A = 0,
        }

        impl S { // opens an `impl`
            func a(self: Self) -> u32 {
                self.x
            }
        }

        import \"env\" as env { // opens an `import`
            func h() -> u32;
        }

        func g(v: u32) -> u32 { // opens a block
            match (v) { // opens a `match`
                _ => { v },
            }
        }

        trait T { // opens a `trait`
            func t(self: Self) -> u32;
        }

        export { // opens an `export`
            g,
        }
    "};

	let expected = indoc! {"
        mod inner {
            // opens a `mod`
            pub const A: u32 = 1;
        }

        struct S(
            // opens a `struct`
            x: u32,
        );

        enum E(value: u32) {
            // opens an `enum`
            A = 0,
        }

        impl S {
            // opens an `impl`
            func a(self: Self) -> u32 {
                self.x
            }
        }

        import \"env\" as env {
            // opens an `import`
            func h() -> u32;
        }

        func g(v: u32) -> u32 {
            // opens a block
            match (v) {
                // opens a `match`
                _ => { v },
            }
        }

        trait T {
            // opens a `trait`
            func t(self: Self) -> u32;
        }

        export {
            // opens an `export`
            g,
        }
    "};

	assert_eq!(fmt(source), expected);
	// Wrapping happens once: the result is already in normal form.
	assert_eq!(fmt(expected), expected);
}

/// The comment that motivated the same-line rule in the first place: one
/// sitting after an ordinary, non-block entry. Wrapping opener comments must
/// not pull these down with them.
#[test]
fn test_format_trailing_comment_after_a_non_block_item_is_kept() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	let source = indoc! {"
        const X: i32 = 5; // documents X, not Y
        const Y: i32 = 6;

        struct S(
            x: u32, // documents x
            y: u32,
        );

        func g() -> i32 {
            local a = 1; // documents a
            a
        }
    "};

	assert_eq!(fmt(source), source);
	assert_eq!(fmt(&fmt(source)), source);
}

/// `trait` bodies were the one list with no comment handling of their own at
/// all: a comment trailing a member was reattached to the next one, and a
/// comment after the last member was dropped on the floor.
#[test]
fn test_format_trait_body_comments_are_kept_in_place() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	let source = indoc! {"
        trait T {
            // opens the trait
            func a(self: Self) -> u32; // trails a member

            // own-line before b
            func b(self: Self) -> u32;
            // after the last member
        }
    "};

	assert_eq!(fmt(source), source);
	assert_eq!(fmt(&fmt(source)), source);
}

/// A file holding nothing but comments keeps them. Formatting never deletes a
/// comment, and "there are no items" is not an exception to that.
#[test]
fn test_format_comment_only_file_is_preserved() {
	let source = "// A header-only file.\n// Second line.\n";
	let case = TestCase::new(source);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig::default(),
	);
	assert_eq!(output, source);
}

/// The author's vertical whitespace is theirs wherever it falls — including
/// between two comments that lead the first entry of a list, not just between
/// comments further down it. rustfmt preserves these too.
#[test]
fn test_format_blank_line_between_leading_comments() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	let source = indoc! {"
        struct S(
            // one

            // two
            x: u32,
        );

        impl S {
            // one

            // two
            func a(self: Self) -> u32 {
                self.x
            }
        }

        func g() -> u32 {
            // one

            // two
            1
        }
    "};

	assert_eq!(fmt(source), source);
	assert_eq!(fmt(&fmt(source)), source);
}

/// A body with no entries is still a list, and its comments go through the
/// same gap as any other — an opener on one side, the closing brace on the
/// other. So an empty body spaces its comments exactly like a body with one
/// entry in it, rather than collapsing the blank as it used to.
#[test]
fn test_format_empty_body_comments_match_a_non_empty_one() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	// The only difference between the two is the field. It must not be what
	// decides whether the blank line between the comments survives.
	let source = indoc! {"
        struct Empty(
            // one

            // two
        );

        struct HasAField(
            // one

            // two
            x: u32,
        );

        impl Empty {
            // one

            // two
        }

        func f() {
            // one

            // two
        }
    "};

	assert_eq!(fmt(source), source);
	assert_eq!(fmt(&fmt(source)), source);
}

/// A blank line right after an opener is dropped — there is nothing above it
/// for it to separate the body from. Matches rustfmt, which removes it while
/// keeping blank lines everywhere else.
#[test]
fn test_format_no_blank_line_after_a_list_opener() {
	let fmt = |src: &str| -> String {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig::default(),
		)
	};

	let source = indoc! {"
        struct S(

            // separated from the brace
            x: u32,
        );

        impl S {

            func a(self: Self) -> u32 {
                self.x
            }
        }

        func g() -> u32 {

            1
        }
    "};

	let expected = indoc! {"
        struct S(
            // separated from the brace
            x: u32,
        );

        impl S {
            func a(self: Self) -> u32 {
                self.x
            }
        }

        func g() -> u32 {
            1
        }
    "};

	assert_eq!(fmt(source), expected);
	assert_eq!(fmt(expected), expected);
}

#[test]
fn export_aliases_preserve_their_quoted_source_spelling() {
	let fmt = |src: &str| {
		let case = TestCase::new(src);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};
	let source = r#"export { f as "line\n", f as "slash\\n", f as "quote\"" }
"#;
	let formatted = fmt(source);
	assert!(formatted.contains(r#""line\n""#));
	assert!(formatted.contains(r#""slash\\n""#));
	assert!(formatted.contains(r#""quote\"""#));
	assert_eq!(fmt(&formatted), formatted);
}

#[test]
fn raw_ast_strings_preserve_original_spelling_when_formatted() {
	let fmt = |source: &str| {
		let case = TestCase::new(source);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			source,
			RendererConfig {
				max_line_width: 80,
				indent_width: 4,
				line_ending: LineEnding::Lf,
			},
		)
	};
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
	let formatted = fmt(source);
	assert_eq!(formatted.matches(r#""line\nslash\\n""#).count(), 4);
	assert_eq!(fmt(&formatted), formatted);
}

// Formatting must keep what the author wrote readable as the same program:
// the output reparses cleanly, formats to itself, and every block keeps the
// role of its statements (see `preserve_roles`). The tests below go through
// `checked_format` so each case gets all three checks.

/// A `where (...)` ends its item's header, written as a list; it breaks
/// like one, a predicate per line.
#[test]
fn where_clauses_end_item_headers() {
	for (source, expected) in [
		(
			"func f<T>(x:T)->T where(T:Eq+Hash,){x}",
			"func f<T>(x: T) -> T where (T: Eq + Hash) {\n    x\n}\n",
		),
		("func g() where (Self: Eq);", "func g() where (Self: Eq);\n"),
		(
			"struct Pair<T>(a: T, b: T) where (T: Eq);",
			"struct Pair<T>(a: T, b: T) where (T: Eq);\n",
		),
		(
			"trait Show: Format where (Self: StackValue) {}",
			"trait Show: Format where (Self: StackValue) {}\n",
		),
		// An empty block is dropped, as for any impl.
		(
			"impl<T> Pair<T>: Show where (T: Show) {}",
			"impl<T> Pair<T>: Show where (T: Show);\n",
		),
		(
			"impl<T> Pair<T> where (T: Eq);",
			"impl<T> Pair<T> where (T: Eq);\n",
		),
		(
			"type Same<T> = Pair<T> where (T: Eq);",
			"type Same<T> = Pair<T> where (T: Eq);\n",
		),
		(
			"package type Item where (Item: Eq);",
			"package type Item where (Item: Eq);\n",
		),
		// A constant's clause keeps its `const` and its constant as written.
		(
			"func f<T>() where(const <Wrap<T>>::K:u8,const W::<T = T>::K :u8){}",
			"func f<T>() where (const <Wrap<T>>::K: u8, const W::<T = T>::K: u8) {}\n",
		),
		(
			"import \"env\" as env { func log(x: i32) where (Self: Eq); }",
			"import \"env\" as env {\n    func log(x: i32) where (Self: Eq);\n}\n",
		),
		(
			"func as_ref<M: Memory>(self: M::*Self) -> M::*Self::Value where (Self: Slice::{ Value: Sized }, M: Eq) {}",
			"func as_ref<M: Memory>(self: M::*Self) -> M::*Self::Value where (\n    Self: Slice::{ Value: Sized },\n    M: Eq,\n) {}\n",
		),
	] {
		assert_eq!(checked_format(source, 80, 4), expected, "{source}");
	}
}

/// A comment inside a clause stays with its predicate, and is not taken
/// for one of a struct's fields or an impl's or trait's members.
#[test]
fn comments_in_a_where_clause_are_kept() {
	for source in [
		"func f<T>() where (\n    // ordered\n    T: Ord,\n) {}\n",
		"struct Pair<T>(a: T, b: T) where (\n    // equal\n    T: Eq,\n);\n",
		"trait Show where (\n    // stack\n    Self: StackValue,\n) {\n    func show(self: Self);\n}\n",
		"trait Show where (\n    // stack\n    Self: StackValue,\n) {}\n",
		"impl<T> Pair<T>: Show where (\n    // shown\n    T: Show,\n) {\n    func show(self: Self) {}\n}\n",
		"impl<T> Pair<T>: Show where (\n    // shown\n    T: Show,\n) {\n    // inside\n}\n",
	] {
		assert_eq!(checked_format(source, 80, 4), source);
	}
}

fn checked_format(source: &str, width: u32, indent: u8) -> String {
	let case = TestCase::new(source);
	assert!(
		case.diagnostics.is_empty(),
		"{:#?}\n{source}",
		case.diagnostics
	);
	let config = RendererConfig {
		max_line_width: width,
		indent_width: indent,
		line_ending: LineEnding::Lf,
	};
	let output =
		format(&case.ast, &case.comments, &case.interner, source, config);
	let reparsed = TestCase::new(&output);
	assert!(
		reparsed.diagnostics.is_empty(),
		"{:#?}\n{output}",
		reparsed.diagnostics
	);
	assert_eq!(
		format(
			&reparsed.ast,
			&reparsed.comments,
			&reparsed.interner,
			&output,
			config
		),
		output,
		"idempotence: {source}"
	);
	let items = case.ast.list(case.ast.root);
	let reparsed_items = reparsed.ast.list(reparsed.ast.root);
	for (before, after) in items.iter().zip(reparsed_items) {
		if let (
			ast::Item::Function { body: Some(a), .. },
			ast::Item::Function { body: Some(b), .. },
		) = (*before, *after)
		{
			Roles {
				a: &case.ast,
				b: &reparsed.ast,
			}
			.block(a, b);
		}
	}
	output
}

/// Compares the roles of two trees' nested blocks, the source's (`a`) and
/// its formatted output's (`b`): each block keeps its statements and its
/// tail. Singleton tuples may disappear, and redundant `else { if .. }`
/// wrappers may become `else if ..`; operators and tuple boundaries stay.
struct Roles<'t> {
	a: &'t ast::AST,
	b: &'t ast::AST,
}

impl Roles<'_> {
	/// A jump in tail position gains `;` when its block breaks, so it may
	/// come back as the block's last statement.
	fn block(&self, a: ast::BlockId, b: ast::BlockId) {
		let (a, b) = (self.a.block(a), self.b.block(b));
		let sa = self.a.list(a.statements);
		let mut sb = self.b.list(b.statements);
		let mut ta = a.tail;
		if let (Some(x), None) = (ta, b.tail)
			&& self.a.expr(x).is_jump()
			&& let Some((&last, rest)) = sb.split_last()
			&& let ast::Statement::Expression(y) = self.b.statement(last)
		{
			self.expr(x, y);
			(ta, sb) = (None, rest);
		}
		assert_eq!(sa.len(), sb.len(), "statement count changed");
		assert_eq!(ta.is_some(), b.tail.is_some(), "tail changed");
		for (&x, &y) in sa.iter().zip(sb) {
			match (self.a.statement(x), self.b.statement(y)) {
				(
					ast::Statement::Expression(x),
					ast::Statement::Expression(y),
				)
				| (
					ast::Statement::LocalDefinition { value: x, .. },
					ast::Statement::LocalDefinition { value: y, .. },
				) => self.expr(x, y),
				_ => panic!("statement kind changed"),
			}
		}
		if let (Some(x), Some(y)) = (ta, b.tail) {
			self.expr(x, y);
		}
	}

	/// The same kind of branch on both sides: formatting never turns a
	/// written `block` into an arm's own braces, or back.
	fn branch(&self, a: ast::Branch, b: ast::Branch) {
		match (a, b) {
			(ast::Branch::Block(a), ast::Branch::Block(b)) => self.block(a, b),
			(ast::Branch::Expression(a), ast::Branch::Expression(b)) => {
				self.expr(a, b)
			}
			_ => panic!("a branch changed between braces and an expression"),
		}
	}

	fn expr(&self, a: ast::ExprId, b: ast::ExprId) {
		use ast::Expression as E;
		fn ungroup(ast: &ast::AST, mut expression: ast::ExprId) -> ast::ExprId {
			while let E::Tuple { elements } = ast.expr(expression) {
				let &[inner] = ast.list(elements) else { break };
				expression = inner;
			}
			expression
		}
		let (a, b) = (ungroup(self.a, a), ungroup(self.b, b));
		let (ea, eb) = (self.a.expr(a), self.b.expr(b));
		assert_eq!(std::mem::discriminant(&ea), std::mem::discriminant(&eb));
		match (ea, eb) {
			(
				E::Binary {
					left: al,
					operator: ao,
					right: ar,
					..
				},
				E::Binary {
					left: bl,
					operator: bo,
					right: br,
					..
				},
			) => {
				assert_eq!(ao, bo, "operator changed");
				self.expr(al, bl);
				self.expr(ar, br);
			}
			(
				E::Unary {
					operator: ao,
					operand: a,
				},
				E::Unary {
					operator: bo,
					operand: b,
				},
			) => {
				assert_eq!(ao, bo);
				self.expr(a, b);
			}
			(E::Tuple { elements: a }, E::Tuple { elements: b }) => {
				let (a, b) = (self.a.list(a), self.b.list(b));
				assert_eq!(a.len(), b.len(), "tuple boundaries changed");
				for (&a, &b) in a.iter().zip(b) {
					self.expr(a, b);
				}
			}
			(
				E::Ascription { value: a, .. },
				E::Ascription { value: b, .. },
			) => {
				self.expr(a, b);
			}
			(E::Block { block: a, .. }, E::Block { block: b, .. }) => {
				self.block(a, b)
			}
			(
				E::Loop {
					header: ha,
					block: a,
					..
				},
				E::Loop {
					header: hb,
					block: b,
					..
				},
			) => {
				match (ha, hb) {
					(Some(ha), Some(hb)) => {
						let a_initials =
							self.a.list(self.a.loop_header(ha).initials);
						let b_initials =
							self.b.list(self.b.loop_header(hb).initials);
						assert_eq!(a_initials.len(), b_initials.len());
						for (&a, &b) in a_initials.iter().zip(b_initials) {
							self.expr(a, b);
						}
					}
					(None, None) => {}
					_ => panic!("loop parameters changed"),
				}
				self.block(a, b)
			}
			(
				E::IfElse {
					condition: ac,
					then_block: at,
					else_block: ae,
				},
				E::IfElse {
					condition: bc,
					then_block: bt,
					else_block: be,
				},
			) => {
				assert_eq!(
					std::mem::discriminant(&self.a.expr(a)),
					std::mem::discriminant(&self.b.expr(b)),
					"call changed between positional and named arguments",
				);
				assert_eq!(
					matches!(self.a.expr(ac), E::ObjectAccess { .. }),
					matches!(self.b.expr(bc), E::ObjectAccess { .. }),
					"field-value call changed to or from a method call",
				);
				self.expr(ac, bc);
				self.block(at, bt);
				assert_eq!(ae.is_some(), be.is_some());
				let (Some(a), Some(b)) = (ae, be) else {
					return;
				};
				if let (ast::Branch::Block(block), ast::Branch::Expression(b)) =
					(a, b)
					&& matches!(self.b.expr(b), E::IfElse { .. })
				{
					let block = self.a.block(block);
					assert!(
						block.statements.is_empty(),
						"removed else block with statements"
					);
					let nested = block
						.tail
						.expect("removed else block without a tail expression");
					self.expr(nested, b);
				} else {
					self.branch(a, b);
				}
			}
			(
				E::Match {
					scrutinee: a,
					arms: aa,
					..
				},
				E::Match {
					scrutinee: b,
					arms: ba,
					..
				},
			) => {
				self.expr(a, b);
				let (aa, ba) = (self.a.list(aa), self.b.list(ba));
				assert_eq!(aa.len(), ba.len());
				for (a, b) in aa.iter().zip(ba) {
					self.branch(a.body, b.body);
				}
			}
			(
				E::Call {
					callee: ac,
					arguments: a,
				},
				E::Call {
					callee: bc,
					arguments: b,
				},
			) => {
				self.expr(ac, bc);
				self.expr(a, b);
			}
			(E::Continue { value: a, .. }, E::Continue { value: b, .. }) => {
				if let (Some(a), Some(b)) = (a, b) {
					self.expr(a, b);
				}
			}
			(
				E::NamedList { arguments: a, .. },
				E::NamedList { arguments: b, .. },
			) => {
				let (a_values, b_values) =
					(self.a.list(a.values), self.b.list(b.values));
				assert_eq!(a_values.len(), b_values.len());
				for (at, (&va, &vb)) in
					a_values.iter().zip(b_values).enumerate()
				{
					assert_eq!(
						self.a.is_shorthand(a, at),
						self.b.is_shorthand(b, at)
					);
					self.expr(va, vb);
				}
			}
			(
				E::ObjectAccess { object: a, .. },
				E::ObjectAccess { object: b, .. },
			) => self.expr(a, b),
			(E::Deref { pointer: a }, E::Deref { pointer: b }) => {
				self.expr(a, b)
			}
			(
				E::AddressOf { value: a, mode: ma },
				E::AddressOf { value: b, mode: mb },
			)
			| (
				E::Borrow {
					operand: a,
					mode: ma,
				},
				E::Borrow {
					operand: b,
					mode: mb,
				},
			) => {
				assert_eq!(ma, mb);
				self.expr(a, b);
			}
			(
				E::Index {
					object: a,
					index: ai,
				},
				E::Index {
					object: b,
					index: bi,
				},
			) => {
				self.expr(a, b);
				self.expr(ai, bi);
			}
			(
				E::Return { value: a } | E::Break { value: a, .. },
				E::Return { value: b } | E::Break { value: b, .. },
			) => {
				if let (Some(a), Some(b)) = (a, b) {
					self.expr(a, b);
				}
			}
			_ => {}
		}
	}
}

#[test]
fn executable_block_eligibility() {
	for (body, expected) in [
		("", "func f() {}\n"),
		("foo()", "func f() { foo() }\n"),
		("a + b", "func f() { a + b }\n"),
		("foo();", "func f() {\n    foo();\n}\n"),
		("local a = 1", "func f() {\n    local a = 1;\n}\n"),
		("local a = 1;", "func f() {\n    local a = 1;\n}\n"),
		("foo(); bar()", "func f() {\n    foo();\n    bar()\n}\n"),
		("_ = foo()", "func f() { _ = foo() }\n"),
		("return 1", "func f() { return 1 }\n"),
		("return 1;", "func f() {\n    return 1;\n}\n"),
		("break 1", "func f() { break 1 }\n"),
		("continue", "func f() { continue }\n"),
	] {
		assert_eq!(
			checked_format(
				&format!("func f() {{ block {{ {body} }} }}"),
				80,
				4
			),
			format!(
				"func f() {{\n    block {}\n}}\n",
				expected
					.strip_prefix("func f() ")
					.unwrap()
					.trim_end()
					.replace("\n", "\n    ")
			)
		);
	}
	for body in [
		"// leading\nfoo()",
		"foo() // trailing\n",
		"foo()\n// trailing\n",
		"// empty\n",
	] {
		let output = checked_format(&format!("func f() {{ {body} }}"), 80, 4);
		assert!(output.starts_with("func f() {\n"), "{output}");
		assert!(output.contains("//"));
	}
}

#[test]
fn function_bodies_always_break() {
	// A body always breaks, but never expands a short signature.
	{
		let flat = "func f(x: i32) -> i32 { x }";
		for width in [flat.len() - 1, flat.len(), flat.len() + 1] {
			let output = checked_format(flat, width as u32, 4);
			assert!(output.ends_with("{\n    x\n}\n"), "{output}");
			assert!(output.starts_with("func f(x: i32) -> i32 {"));
		}
		for body in ["foo()", "foo();", "a + b", "return 1;", "_ = foo()"] {
			assert_eq!(
				checked_format(&format!("func f() {{ {body} }}"), 120, 4),
				format!("func f() {{\n    {body}\n}}\n"),
			);
		}
		assert_eq!(checked_format("func f() {}", 120, 4), "func f() {}\n");

		let output = checked_format(
			"func many(first: i32, second: i32, third: i32) -> i32 { first }",
			36,
			4,
		);
		assert!(output.starts_with("func many(\n"), "{output}");
		assert!(output.ends_with(") -> i32 {\n    first\n}\n"), "{output}");
		for body in ["if (x) { a() } else { b() }", "a(); b()"] {
			let output =
				checked_format(&format!("func f(x: bool) {{ {body} }}"), 80, 4);
			assert!(output.starts_with("func f(x: bool) {\n"), "{output}");
		}
		assert_eq!(
			checked_format("#[inline] func f() { 1 }", 80, 4),
			"#[inline]\nfunc f() {\n    1\n}\n"
		);
		let output = checked_format(
			"func f() { very_long_function_name(argument) }",
			35,
			2,
		);
		assert_eq!(
			output,
			"func f() {\n  very_long_function_name(argument)\n}\n"
		);
	}

	// Methods follow the same rule; generic signatures wrap before the body.
	{
		for source in [
			"impl Point { func f(self: Self) -> i32 { 1 } }",
			"trait T { func f(self: Self) -> i32 { 1 } }",
			"impl Point: T { func f(self: Self) -> i32 { 1 } }",
		] {
			let output = checked_format(source, 80, 4);
			assert!(
				output
					.contains("func f(self: Self) -> i32 {\n        1\n    }"),
				"{output}"
			);
			let output = checked_format(source, 24, 4);
			assert!(output.contains("-> i32 {\n"), "{output}");
			assert!(!output.contains("{ 1 }"), "{output}");
		}
		let output = checked_format(
			"func f<First: VeryLongBound, Second: AnotherVeryLongBound>(x: First) -> First { x }",
			40,
			4,
		);
		assert!(output.starts_with("func f<\n"), "{output}");
		assert!(output.ends_with("{\n    x\n}\n"), "{output}");
	}
}

/// The `;` a multi-line block-like statement drops was never what ended it:
/// its closing `}` is, so a tuple on the next line stays a statement of its
/// own rather than becoming a call of the `if`.
#[test]
fn a_dropped_block_like_separator_keeps_the_next_statement() {
	let output = checked_format(
		"func f() -> (u32, u32) { if (c) { a(); return (1, 2); }; (3, 4) }",
		80,
		4,
	);
	assert_eq!(
		output,
		"func f() -> (u32, u32) {\n    if (c) {\n        a();\n        return (1, 2);\n    }\n    (3, 4)\n}\n"
	);
}

#[test]
fn block_like_statement_separators() {
	// Every block-like form, with and without its optional `;`.
	{
		for expression in [
			"block { foo() }",
			"if (true) { foo() } else { bar() }",
			"if (true) { foo() } else if (false) { bar() } else { baz() }",
			"loop { break 1 }",
			"block :label { break :label 1 }",
			"if (true) {}",
			"block {}",
			"loop {}",
			"block :label {}",
			"match (n) {}",
		] {
			for separator in ["", ";"] {
				let source =
					format!("func f() {{ {expression}{separator} next() }}");
				let output = checked_format(&source, 120, 4);
				assert!(
					output.contains(&format!("    {expression};\n    next()")),
					"{output}"
				);
				let final_source =
					format!("func f() {{ {expression}{separator} }}");
				assert_eq!(
					checked_format(&final_source, 120, 4),
					format!("func f() {{\n    {expression}{separator}\n}}\n")
				);
			}
		}
		for expression in [
			"block { foo(); }",
			"if (true) { foo(); } else { bar() }",
			"loop { break 1; }",
			"block :label { break :label 1; }",
			"match (n) { _ => { 1 } }",
		] {
			for separator in ["", ";"] {
				let output = checked_format(
					&format!("func f() {{ {expression}{separator} next() }}"),
					80,
					4,
				);
				assert!(output.contains("\n    }\n    next()"), "{output}");
				let output = checked_format(
					&format!("func f() {{ {expression}{separator} }}"),
					80,
					4,
				);
				assert!(
					output.ends_with(&format!("    }}{separator}\n}}\n")),
					"{output}"
				);
			}
		}
	}

	// The flat `;` counts toward the width the line must fit.
	{
		for expression in [
			"if (true) { foo() } else { bar() }",
			"loop { break value }",
			"block :label { break :label 1 }",
		] {
			let boundary = 4 + expression.len() + 1;
			for width in [boundary - 1, boundary, boundary + 1] {
				for separator in ["", ";"] {
					let output = checked_format(
						&format!(
							"func f() {{ {expression}{separator} next() }}"
						),
						width as u32,
						4,
					);
					if width >= boundary {
						assert!(
							output.contains(&format!("    {expression};\n")),
							"{output}"
						);
					} else {
						assert!(
							output.contains("\n    }\n    next()"),
							"{output}"
						);
					}
				}
			}
		}
	}

	// Empty bodies follow the mode of the group that owns them.
	{
		for expression in [
			"if (test(a)) {}",
			"if (!test(a)) {}",
			"match (test(a)) {}",
			"loop {}",
			"block {}",
			"block :label {}",
		] {
			for separator in ["", ";"] {
				let source =
					format!("func f() {{ {expression}{separator} next() }}");
				let boundary = (4 + expression.len() + 1) as u32;
				for width in [boundary - 1, boundary, boundary + 1] {
					let output = checked_format(&source, width, 4);
					// Below the flat width, the owning group chooses Break even
					// though the nested condition and empty braces stay on one line.
					let semi = if width >= boundary { ";" } else { "" };
					assert_eq!(
						output,
						format!(
							"func f() {{\n    {expression}{semi}\n    next()\n}}\n"
						)
					);
				}
				let output = checked_format(&source, 8, 4);
				assert!(!output.contains("{};"), "{output}");
			}
		}
	}
}

#[test]
fn branch_coordination_and_comments() {
	for body in [
		"foo();",
		"prepare(); foo()",
		"// branch\nfoo()",
		"foo() // branch\n",
	] {
		for (a, b) in [(body, "bar()"), ("bar()", body)] {
			let output = checked_format(
				&format!(
					"func f() {{ if (true) {{ {a} }} else {{ {b} }}; next() }}"
				),
				80,
				4,
			);
			assert!(output.contains("if (true) {\n"), "{output}");
			assert!(output.contains("} else {\n"), "{output}");
			assert!(output.contains("\n    }\n    next()"), "{output}");
		}
	}
	let output = checked_format(
		"func f() { if (true) { foo() } // boundary\nnext() }",
		80,
		4,
	);
	assert!(
		output.contains("if (true) { foo() }; // boundary\n"),
		"{output}"
	);
	let output = checked_format(
		"func f() { if (true) { foo(); }; // boundary\nnext() }",
		80,
		4,
	);
	assert!(output.contains("    } // boundary\n"), "{output}");
}

#[test]
fn chained_if_branches_share_one_layout() {
	for branch in ["prepare(); a()", "// branch\na()", "a() // branch\n"] {
		for position in 0..3 {
			let mut branches = ["a()", "b()", "c()"];
			branches[position] = branch;
			let [a, b, c] = branches;
			let output = checked_format(
				&format!(
					"func f() {{ return if (x) {{ {a} }} else if (y) {{ {b} }} else {{ {c} }} }}"
				),
				120,
				4,
			);
			assert!(output.contains("return if (x) {\n"), "{output}");
			assert!(output.contains("} else if (y) {\n"), "{output}");
			assert!(output.contains("} else {\n"), "{output}");
		}
	}

	let expression =
		"if (x) { a() } else if (y) { b() } else if (z) { c() } else { d() }";
	let boundary = (4 + expression.len() + 1) as u32;
	for width in [boundary - 1, boundary, boundary + 1] {
		let output = checked_format(
			&format!("func f() {{ {expression}; next() }}"),
			width,
			4,
		);
		if width >= boundary {
			assert!(
				output.contains(&format!("    {expression};\n")),
				"{output}"
			);
		} else {
			assert!(output.contains("if (x) {\n"), "{output}");
			assert!(output.contains("} else if (y) {\n"), "{output}");
			assert!(output.contains("} else if (z) {\n"), "{output}");
			assert!(output.contains("} else {\n"), "{output}");
			assert!(output.contains("\n    }\n    next()"), "{output}");
		}
	}
}

#[test]
fn chained_if_keeps_nested_expressions_independent() {
	assert_eq!(
		checked_format(
			"func f() { return if (x) { // branch\n-k_cosf(if (sign) { a + b } else { a - b }) } else if (y) { b() } else { c() } }",
			80,
			4,
		),
		indoc! {"
            func f() {
                return if (x) {
                    // branch
                    -k_cosf(if (sign) { a + b } else { a - b })
                } else if (y) {
                    b()
                } else {
                    c()
                };
            }
        "},
	);
}

#[test]
fn redundant_else_if_wrappers_become_chains() {
	for (source, expected) in [
		(
			"func f() { if (x) { a() } else { if (y) { b() } else { if (z) { c() } else { d() } } } }",
			"func f() {\n    if (x) { a() } else if (y) { b() } else if (z) { c() } else { d() }\n}\n",
		),
		(
			"func f() { return if (x) { a() } else { if (y) { // branch\nb() } else { c() } } }",
			indoc! {"
                func f() {
                    return if (x) {
                        a()
                    } else if (y) {
                        // branch
                        b()
                    } else {
                        c()
                    };
                }
            "},
		),
	] {
		assert_eq!(checked_format(source, 120, 4), expected);
	}
}

#[test]
fn meaningful_else_if_wrappers_are_preserved() {
	for body in [
		"if (y) { b() } else { c() };",
		"prepare(); if (y) { b() } else { c() }",
		"// before\nif (y) { b() } else { c() }",
		"if (y) { b() } else { c() } // after\n",
	] {
		let output = checked_format(
			&format!("func f() {{ if (x) {{ a() }} else {{ {body} }} }}"),
			120,
			4,
		);
		assert!(output.contains("} else {\n"), "{output}");
		assert!(!output.contains("} else if y"), "{output}");
		assert_eq!(output.matches("//").count(), body.matches("//").count());
	}
}

#[test]
fn mandatory_lines_prevent_flat_layout() {
	// A nested block that must break stops its parents going flat.
	{
		let output = checked_format(
			"func f() { return if (true) { a(); } else { b() } }",
			120,
			4,
		);
		assert!(output.starts_with("func f() {\n"), "{output}");
		assert!(output.contains("} else {\n"), "{output}");
		// A function body breaks, so its tail `return` ends in `;`.
		assert_eq!(
			checked_format(
				"func f() { return if (true) { a() } else { b() } }",
				120,
				4
			),
			"func f() {\n    return if (true) { a() } else { b() };\n}\n"
		);
		let output = checked_format(
			"func f() { wrap(Point{ x = block { a(); } }) }",
			120,
			4,
		);
		assert!(output.starts_with("func f() {\n"), "{output}");
	}

	// So does a newline inside a source token.
	{
		let output = checked_format(
			r#"func f() { "one
two" }"#,
			120,
			4,
		);
		assert!(output.starts_with("func f() {\n"), "{output}");
		assert!(output.contains("one\ntwo"), "{output}");
	}
}

/// A call by name that fits stays on one line, whatever its callee: a path,
/// a qualified path, a method with or without a turbofish, a receiver named
/// `self`, shorthand and an empty list. Spacing and line breaks in the source
/// don't matter.
#[test]
fn a_call_by_name_that_fits_stays_on_one_line() {
	assert_eq!(
		checked_format(
			indoc! {"
                func f() {
                    g{b=1,a};
                    geom::make{ x = 1 , y };
                    <T as Make>::make{self= x};
                    Self::m{ self };
                    x.m{ y , z=2 };
                    x.m::<u32>{ a };
                    h{};
                    g{
                        a = 1,
                        b = 2,
                    };
                }
            "},
			80,
			4,
		),
		indoc! {"
            func f() {
                g{ b = 1, a };
                geom::make{ x = 1, y };
                <T as Make>::make{ self = x };
                Self::m{ self };
                x.m{ y, z = 2 };
                x.m::<u32>{ a };
                h{};
                g{ a = 1, b = 2 };
            }
        "},
	);
}

/// A call by name that doesn't fit puts each argument on a line of its own,
/// with a trailing comma and its opening brace attached to the callee. Wherever it
/// stands, the call itself stays where it starts: a local's value doesn't
/// move below the `=`. An argument that fits stays flat.
#[test]
fn a_call_by_name_that_does_not_fit_breaks_one_argument_per_line() {
	assert_eq!(
		checked_format(
			indoc! {"
                func f() -> u32 {
                    connect{ host = primary_host, port = 8080, retries = 3 };
                    local c = connect{ host = primary_host, port = 8080 };
                    socket.send{ payload = buffer, flags = 0, timeout = 30 };
                    open{ path = read_path{ dir = a, name = b }, mode = 0 };
                    return connect{ host = primary_host, port = 8080 };
                }
            "},
			50,
			4,
		),
		indoc! {"
            func f() -> u32 {
                connect{
                    host = primary_host,
                    port = 8080,
                    retries = 3,
                };
                local c = connect{
                    host = primary_host,
                    port = 8080,
                };
                socket.send{
                    payload = buffer,
                    flags = 0,
                    timeout = 30,
                };
                open{
                    path = read_path{ dir = a, name = b },
                    mode = 0,
                };
                return connect{
                    host = primary_host,
                    port = 8080,
                };
            }
        "},
	);
}

/// A call by name that is the only argument of a call hugs it: the outer
/// parentheses wrap its braces with no line of their own.
#[test]
fn a_call_by_name_hugs_the_call_it_is_the_only_argument_of() {
	assert_eq!(
		checked_format(
			indoc! {"
                func f() {
                    wrap(make{ alpha = 1000000, beta = 2000000, gamma = 3 });
                    wrap(x.m{ alpha = 1000000, beta = 2000000, gamma = 3 });
                }
            "},
			50,
			4,
		),
		indoc! {"
            func f() {
                wrap(make{
                    alpha = 1000000,
                    beta = 2000000,
                    gamma = 3,
                });
                wrap(x.m{
                    alpha = 1000000,
                    beta = 2000000,
                    gamma = 3,
                });
            }
        "},
	);
}

/// An argument whose value is a block (`block`, `if`, `match`) can't share a
/// line, so the call breaks however short it is, function or method alike.
#[test]
fn a_block_value_breaks_a_call_by_name() {
	assert_eq!(
		checked_format(
			indoc! {"
                func f() {
                    g{ a = block { y(); }, b = 2 };
                    x.m{ a = if (c) { 1 } else { 2 } };
                    g{ a = match (v) { _ => { 1 } } };
                }
            "},
			80,
			4,
		),
		indoc! {"
            func f() {
                g{
                    a = block {
                        y();
                    },
                    b = 2,
                };
                x.m{
                    a = if (c) { 1 } else { 2 },
                };
                g{
                    a = match (v) {
                        _ => { 1 },
                    },
                };
            }
        "},
	);
}

/// A call by name keeps the comments written among its arguments, which keep
/// it broken: a commented-out argument, one trailing an argument, and one
/// before the closing brace.
#[test]
fn comments_in_a_call_by_name_are_kept() {
	let source = indoc! {"
        func f() {
            g{
                a = 1,
                // b = 2,
                c = 3, // three
                // d = 4,
            };
            g{ a = 1, // one
                c = 3 };
        }
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            func f() {
                g{
                    a = 1,
                    // b = 2,
                    c = 3, // three
                    // d = 4,
                };
                g{
                    a = 1, // one
                    c = 3,
                };
            }
        "},
	);
}

#[test]
fn attributes_format_direct_named_lists_without_parentheses() {
	for (source, expected) in [
		(
			"#[memory_limits {min_pages=1,max_pages=2,}] memory heap:u32;",
			"#[memory_limits{ min_pages = 1, max_pages = 2 }]\nmemory heap: u32;\n",
		),
		("#[custom {}] func f(){}", "#[custom{}]\nfunc f() {}\n"),
		(
			"#[custom{value=Point {x=(1:u8)}, shorthand,}] func f(){}",
			"#[custom{ value = Point{ x = (1: u8) }, shorthand }]\nfunc f() {}\n",
		),
	] {
		assert_eq!(checked_format(source, 80, 4), expected);
	}
}

/// A comment among an item's attributes stays where it is written: inside an
/// attribute's arguments, trailing an attribute, between two attributes, or
/// between the last one and the item, in a file, an impl and a trait alike.
#[test]
fn comments_among_attributes_are_kept() {
	let source = indoc! {"
        // before
        #[memory_limits{
            // first
            min_pages = 1,
            // max_pages = 4,
        }]
        memory heap: u32;

        #[inline] // trailing
        // between
        #[inline]
        // last
        func f() {}

        impl S {
            #[inline]
            // member
            func g() {}
        }

        trait T {
            #[inline]
            // member
            func h();
        }
    "};
	assert_eq!(checked_format(source, 80, 4), source);
}

/// An attribute stays on the line above its item: a blank line the author
/// left after it is dropped.
#[test]
fn no_blank_line_under_an_attribute() {
	assert_eq!(
		checked_format("#[inline]\n\n// c\n\nfunc f() {}\n", 80, 4),
		"#[inline]\n// c\n\nfunc f() {}\n",
	);
}

/// Forms that exist only in the current syntax, each written the way the
/// formatter should leave it: a single `export`, `use` globs and groups,
/// package instances, structs with unnamed fields, patterns that mirror construction, calls by
/// name, memory-tagged and qualified paths, and an associated type default.
#[test]
fn test_format_current_syntax_forms() {
	let source = indoc! {"
        memory heap: Memory32;

        use package(\"math\") as math;
        pub use package(\"math\") as math2;

        export main;

        use a::b::*;
        use a::{b, c::{d, e as f}, g::*};

        struct Pair(a: i32, pub b: u8);

        struct Unit();

        trait Tr {
            type A: Bound = u32;

            func f(self: Self);
        }

        func main() {
            local Pair(a, ..) = p;
            local Named{ x, y = (q, _), .. } = n;
            local v = obj.method::<u32>{ a = 1, b };
            local w = <Vec<u32> as Tr>::A::f::<u8>(x);
            local z = <u32>::MAX;
            local f: func(a: i32, i32) -> heap::*u8 = g;
        }
    "};
	let case = TestCase::new(source);
	assert!(case.diagnostics.is_empty(), "{:#?}", case.diagnostics);
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		source,
		RendererConfig::default(),
	);
	assert_eq!(
		output,
		indoc! {"
            memory heap: Memory32;

            use package(\"math\") as math;
            pub use package(\"math\") as math2;

            export main;

            use a::b::*;
            use a::{b, c::{d, e as f}, g::*};

            struct Pair(a: i32, pub b: u8);

            struct Unit();

            trait Tr {
                type A: Bound = u32;

                func f(self: Self);
            }

            func main() {
                local Pair(a, ..) = p;
                local Named{ x, y = (q, _), .. } = n;
                local v = obj.method::<u32>{ a = 1, b };
                local w = <Vec<u32> as Tr>::A::f::<u8>(x);
                local z = <u32>::MAX;
                local f: func(a: i32, i32) -> heap::*u8 = g;
            }
        "}
	);
}

// Disabled with the old `TIR::build` it drives: this checks that formatting
// changes neither the diagnostics nor the body types of a program. Port it onto
// the new `TypeContext` once function bodies are checked again.
// #[test]
// fn diagnostics_and_tir_types_survive_formatting() {
// 	use std::collections::HashMap;
// 	use wx_compiler::tir::TIR;
// 	fn build(source: &str) -> (vfs::CompilationUnit, TIR) {
// 		let mut builder = vfs::CompilationUnitBuilder::new();
// 		builder.load_core();
// 		let root = builder
// 			.load_package(
// 				vfs::AbsolutePath::new("/main.wx"),
// 				&vfs::VirtualFileSource::new(HashMap::from([(
// 					vfs::AbsolutePath::new("/main.wx"),
// 					source.to_owned(),
// 				)])),
// 			)
// 			.unwrap();
// 		let mut graph = builder.build(root);
// 		let tir = TIR::build(&mut graph);
// 		(graph, tir)
// 	}
// 	for (source, invalid) in [
// 		(
// 			"func calculate() -> i32 { 1 } func f() { calculate(); } export { f }",
// 			true,
// 		),
// 		(
// 			"func effect() {} func f(flag: bool) -> i32 { if flag { effect() } else { effect() }; if flag { effect(); }; local x: i32 = 1; x } export { f }",
// 			false,
// 		),
// 		(
// 			"func f() -> i32 { local x: i32 = loop { break 1 }; x } export { f }",
// 			false,
// 		),
// 		("func f() { local x: i32 = 1 } export { f }", false),
// 	] {
// 		let (_graph, before) = build(source);
// 		if !invalid {
// 			assert!(
// 				!before.diagnostics.iter().any(|d| d
// 					.code
// 					.as_deref()
// 					.is_some_and(|code| code.starts_with('E'))),
// 				"{:#?}",
// 				before.diagnostics
// 			);
// 		}
// 		assert_eq!(
// 			before.diagnostics.iter().any(|d| d.code.as_deref()
// 				== Some(DiagnosticCode::UnusedValue.code())),
// 			invalid,
// 			"{:#?}",
// 			before.diagnostics
// 		);
// 		for width in [30, 120] {
// 			let output = checked_format(source, width, 4);
// 			let (_, after) = build(&output);
// 			let diagnostics = |tir: &TIR| {
// 				tir.diagnostics
// 					.iter()
// 					.map(|d| (d.severity, d.code.clone(), d.message.clone()))
// 					.collect::<Vec<_>>()
// 			};
// 			assert_eq!(diagnostics(&before), diagnostics(&after));
// 			assert_eq!(
// 				before
// 					.items
// 					.bodies
// 					.iter()
// 					.map(|b| b.block.ty)
// 					.collect::<Vec<_>>(),
// 				after
// 					.items
// 					.bodies
// 					.iter()
// 					.map(|b| b.block.ty)
// 					.collect::<Vec<_>>()
// 			);
// 		}
// 	}
// }

/// A tuple of one is its element, so a type or a pattern is printed as the
/// element; an expression keeps parentheses only when they still group it.
#[test]
fn test_format_one_element_tuple_as_its_element() {
	let case = TestCase::new(indoc! {"
        func f(x: (u8,), w: (u16)) -> u8 { local (y,) = (x,); local (z) = y; z }
        func g(a: u8, b: u8, c: u8) -> u8 { (a + b,) * c }
        func h(v: u8) { match (v) { (1 | 2,) => {}, _ => {} } }
    "});
	let output = format(
		&case.ast,
		&case.comments,
		&case.interner,
		&case.files.get(case.file_id).unwrap().source,
		RendererConfig {
			max_line_width: 80,
			indent_width: 4,
			line_ending: LineEnding::Lf,
		},
	);
	assert_eq!(
		output,
		indoc! {"
            func f(x: u8, w: u16) -> u8 {
                local y = x;
                local z = y;
                z
            }

            func g(a: u8, b: u8, c: u8) -> u8 {
                (a + b) * c
            }

            func h(v: u8) {
                match (v) {
                    (1 | 2) => {},
                    _ => {},
                }
            }
        "}
	);
}

/// A match arm's body may be a bare expression or a braced block.
#[test]
fn test_format_match_arm_bodies() {
	assert_eq!(
		checked_format(
			indoc! {"
                func f(x: i32) -> i32 {
                    match (x) {
                        0 => 10,
                        1 => { local y: i32 = 20; y },
                        _ => if (x > 0) { 1 } else { 2 },
                    }
                }
            "},
			80,
			4,
		),
		indoc! {"
            func f(x: i32) -> i32 {
                match (x) {
                    0 => 10,
                    1 => {
                        local y: i32 = 20;
                        y
                    },
                    _ => if (x > 0) { 1 } else { 2 },
                }
            }
        "}
	);
}

/// A `block` written as an arm's body keeps its keyword and its label: a
/// `break` in it leaves it, and an arm's own braces are no target.
#[test]
fn test_format_keeps_a_written_block_in_an_arm() {
	let source = indoc! {"
        func f(x: i32) -> i32 {
            match (x) {
                0 => block :b { break :b 1 },
                _ => block { break 2 },
            }
        }
    "};
	assert_eq!(checked_format(source, 80, 4), source);
}

#[test]
fn ascriptions_and_labels_are_printed_as_written() {
	for (source, expected) in [
		("(5 :i32)", "(5: i32)"),
		("f(a:u8,b)", "f(a: u8, b)"),
		("(a + b: u64, -1: i8)", "(a + b: u64, -1: i8)"),
		(
			"loop :outer { break :outer }",
			"loop :outer { break :outer }",
		),
		("block :found { 1 }", "block :found { 1 }"),
	] {
		assert_eq!(
			checked_format(&format!("func f() {{ {source} }}"), 80, 4),
			format!("func f() {{\n    {expected}\n}}\n")
		);
	}
}

/// Check a body fragment without repeating the surrounding function.
/// `checked_format` also checks reparsing, structure, and idempotence.
fn assert_formatted_body(source: &str, expected: &str) {
	assert_eq!(
		checked_format(&format!("func test() {{ {source} }}"), 80, 4),
		format!("func test() {{\n    {expected}\n}}\n"),
		"{source}",
	);
}

#[test]
fn singleton_value_wrappers_are_removed() {
	for (source, expected) in [
		("((x))", "x"),
		("(x,)", "x"),
		("continue (x + 1)", "continue x + 1;"),
		("return (f(x))", "return f(x);"),
		("break (x)", "break x;"),
		("local y = (a + b);", "local y = a + b;"),
		("(())", "()"),
	] {
		assert_formatted_body(source, expected);
	}
}

#[test]
fn a_sole_tuple_supplies_the_positional_call_list() {
	for (source, expected) in [
		("f((x))", "f(x)"),
		("transmute((data, len))", "transmute(data, len)"),
		("f(())", "f()"),
		// Only the whole argument list is flattened, not tuples within it.
		("f(x, (a, b))", "f(x, (a, b))"),
		("f((a, (b, c)))", "f(a, (b, c))"),
	] {
		assert_formatted_body(source, expected);
	}
}

#[test]
fn removing_parentheses_keeps_ascriptions_on_the_same_value() {
	for (source, expected) in [
		// A call already provides delimiters for an element's ascription.
		("f((x: u32))", "f(x: u32)"),
		("f((a: u32, b))", "f(a: u32, b)"),
		// Ascribing the whole tuple must not become ascribing one element.
		("f(((a, b): Pair))", "f((a, b): Pair)"),
		// Outside a list, the ascription still needs its own parentheses.
		("((x: u32))", "(x: u32)"),
	] {
		assert_formatted_body(source, expected);
	}
}

/// Preserve written operator grouping, even when precedence or
/// associativity would make it optional. Only duplicate layers disappear.
#[test]
fn operator_grouping_is_preserved() {
	assert_formatted_body("((a + b)) * c", "(a + b) * c");
	for source in [
		"(a + b) + c",
		"a + (b * c)",
		"a - (b - c)",
		// Ungrouped comparisons and assignments would be invalid chains.
		"(a == b) == c",
		"x = (y = z)",
		"-(a + b)",
		// Removing this pair would change the value being returned.
		"(return x) + y",
	] {
		assert_formatted_body(source, source);
	}
}

#[test]
fn callee_and_receiver_parentheses_preserve_syntax_and_dispatch() {
	for (source, expected) in [
		// A field-value call must not become a method call.
		("((object.field))(x)", "(object.field)(x)"),
		// The dot must not be consumed as part of a floating-point literal.
		("(1).method()", "(1).method()"),
		// Block-like expressions require grouping when used as operands.
		(
			"(if (c) { f } else { g })(x)",
			"(if (c) { f } else { g })(x)",
		),
		("((a + b))[i]", "(a + b)[i]"),
		// Simple receivers do not need grouping.
		("(x).field", "x.field"),
		("(p).*", "p.*"),
		("(x).&", "x.&"),
	] {
		assert_formatted_body(source, expected);
	}
}

#[test]
fn tuple_values_and_named_arguments_keep_their_delimiters() {
	assert_formatted_body("((a, b), c)", "((a, b), c)");
	assert_formatted_body("continue (a, b)", "continue (a, b);");
	// Keep named arguments distinct from positional values, even when the
	// positional form will later be rejected by checking.
	for source in ["continue ({ i })", "continue { i }"] {
		assert_formatted_body(source, &format!("{source};"));
	}
	for source in ["f({})", "f{}"] {
		assert_formatted_body(source, source);
	}
}

#[test]
fn control_flow_subjects_keep_one_required_pair_of_parentheses() {
	assert_eq!(
		checked_format(
			"func test() { if ((c)) { x }; match ((x)) { _ => y } }",
			80,
			4,
		),
		indoc! {"
			func test() {
			    if (c) { x };
			    match (x) {
			        _ => y,
			    }
			}
		"},
	);
}

#[test]
fn redundant_parentheses_keep_wrapper_comments() {
	for (source, expected) in [
		// The inner pair owns comments, so it must stay.
		(
			"func test() { f((// before\nx // after\n)); }",
			indoc! {"
				func test() {
				    f(
				        (
				            // before
				            x, // after
				        ),
				    );
				}
			"},
		),
		// A comment between tuple elements also prevents call-list flattening.
		(
			"func test() { f((a, // between\nb)); }",
			indoc! {"
				func test() {
				    f(
				        (
				            a, // between
				            b,
				        ),
				    );
				}
			"},
		),
		// A comment on the outer call does not protect redundant inner pairs.
		(
			"func test() { f(// call\n((x))); }",
			indoc! {"
				func test() {
				    f(
				        // call
				        x,
				    );
				}
			"},
		),
	] {
		assert_eq!(checked_format(source, 80, 4), expected);
	}
}

#[test]
fn normalized_parentheses_use_the_same_layout_on_the_first_format() {
	for expression in [
		"(f(if (c) { 1 } else { 2 }))",
		"f((if (c) { 1 } else { 2 }))",
		"f(((Point{ x, y })))",
	] {
		for width in [20, 40, 80] {
			checked_format(
				&format!("func test() {{ local y = {expression}; }}"),
				width,
				4,
			);
		}
	}
}

#[test]
fn a_slot_without_a_type_is_printed_as_written() {
	assert_eq!(
		checked_format("func f(mut x,y:u32,z:_) {}", 80, 4),
		"func f(mut x, y: u32, z: _) {}\n",
	);
	assert_eq!(
		checked_format("struct S(pub a);", 80, 4),
		"struct S(pub a);\n"
	);
}

#[test]
fn grouped_subjects_and_brace_calls_preserve_expression_structure() {
	let source = indoc! {"
		func f(ready: Bool, x: i32, y: i32) -> i32 {
		    if (ready: Bool) { return Point{ x, y }.x };
		    loop (i: i32 = 0) {
		        match (Point{ x, y }) {
		            Point{ x, y } => continue { i = i + x + y },
		        }
		    }
		}
	"};
	let formatted = checked_format(source, 80, 4);
	assert!(formatted.contains("if (ready: Bool)"));
	assert!(formatted.contains("match (Point{ x, y })"));
	assert!(formatted.contains("Point{ x, y }.x"));
	assert!(formatted.contains("continue { i = i + x + y }"));
	assert_eq!(checked_format(&formatted, 80, 4), formatted);
}

#[test]
fn loop_parameters_and_a_continue_value_are_printed_after_their_labels() {
	let source = indoc! {"
        func f(n: u32) -> u32 {
            loop :rows (mut a: u32 = 0, b = n) {
                if (a == b) { continue :rows (a, b + 1) };
                loop (i = (0: u32)) {
                    if (i == n) { break };
                    continue (i + 1);
                }
                (b, a)
            }
        }
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		source.replace("continue (i + 1);", "continue i + 1;")
	);
	for (source, expected) in [
		(
			"loop(i:u32=0){ continue ( i+1 ) }",
			"loop (i: u32 = 0) { continue i + 1 }",
		),
		("loop (i: u32 = 0,) { }", "loop (i: u32 = 0) {}"),
		// No parameters are no list.
		("loop () { }", "loop {}"),
		("loop :l () { }", "loop :l {}"),
	] {
		assert_eq!(
			checked_format(&format!("func f() {{ {source} }}"), 80, 4),
			format!("func f() {{\n    {expected}\n}}\n")
		);
	}
}

#[test]
fn loop_parameters_too_long_for_a_line_are_printed_one_per_line() {
	let expected = indoc! {"
        func f() {
            loop (
                lines: u32 = 0,
                words: u32 = 0,
                bytes: u32 = 0,
                in_word: Bool = False,
            ) {}
        }
    "};
	assert_eq!(
		checked_format(
			"func f() { loop (lines: u32 = 0, words: u32 = 0, bytes: u32 = 0, \
			 in_word: Bool = False) {} }",
			80,
			4,
		),
		expected
	);
	assert_eq!(checked_format(expected, 80, 4), expected);
}

#[test]
fn a_named_list_is_printed_as_a_call_by_names_arguments() {
	for (source, expected) in [
		("({i=i+1,total})", "({ i = i + 1, total })"),
		("continue :l { i }", "continue :l { i };"),
	] {
		assert_eq!(
			checked_format(&format!("func f() {{ {source} }}"), 80, 4),
			format!("func f() {{\n    {expected}\n}}\n")
		);
	}
	// Too long: one name per line inside the named-list braces.
	let source = indoc! {"
        func f() {
            continue {
                next = next_index + 1,
                start = at_position + 1,
                at = at_position + 1,
            };
        }
    "};
	assert_eq!(checked_format(source, 40, 4), source);
}

#[test]
fn a_bound_list_breaks_with_each_bound_led_by_its_plus() {
	// A leading `+` is accepted and is layout only: a list that fits is
	// written on one line without it.
	assert_eq!(
		checked_format("typeset Small: + Add + Sub { u32, u64 }", 80, 4),
		"typeset Small: Add + Sub { u32, u64 }\n",
	);
	assert_eq!(
		checked_format("func f<T: + Add>(x: T) -> T { x }", 80, 4),
		"func f<T: Add>(x: T) -> T {\n    x\n}\n",
	);
	// Too long: one bound per line under the header, and the members, a
	// group of their own, stay on the last line when they fit.
	assert_eq!(
		checked_format(
			"pub typeset PointerSize: Add + Sub + Mul + PartialEq + PartialOrd + UnsignedInt + StackValue { u32, u64 }",
			80,
			4,
		),
		indoc! {"
			pub typeset PointerSize:
			    + Add
			    + Sub
			    + Mul
			    + PartialEq
			    + PartialOrd
			    + UnsignedInt
			    + StackValue { u32, u64 }
		"},
	);
	// Supertraits and an associated type's bounds break the same way.
	assert_eq!(
		checked_format(
			"trait Big: PartialEq + PartialOrd + StackValue { type Unit: Add + Mul + Sub + PartialOrd; }",
			32,
			4,
		),
		indoc! {"
			trait Big:
			    + PartialEq
			    + PartialOrd
			    + StackValue {
			    type Unit:
			        + Add
			        + Mul
			        + Sub
			        + PartialOrd;
			}
		"},
	);
}

#[test]
fn a_where_binding_block_breaks_one_binding_per_line() {
	assert_eq!(
		checked_format(
			"func g<M: Memory::{ Size: Add + Sub + PartialEq, Item == u32 }>() {}",
			40,
			4,
		),
		indoc! {"
			func g<
			    M: Memory::{
			        Size: Add + Sub + PartialEq,
			        Item == u32,
			    },
			>() {}
		"},
	);
}

#[test]
fn struct_fields_stay_on_one_line_unless_something_needs_more() {
	assert_eq!(
		checked_format("pub struct Char(\n    value: u32,\n);", 80, 4),
		"pub struct Char(value: u32);\n",
	);
	// Too long: one field per line, with a trailing comma.
	assert_eq!(
		checked_format(
			"struct Header(len: u32, cap: u32, data: heap::*u8);",
			32,
			4
		),
		indoc! {"
			struct Header(
			    len: u32,
			    cap: u32,
			    data: heap::*u8,
			);
		"},
	);
	// A comment or a blank line the author left keeps a line per field.
	let commented = indoc! {"
		struct P(
		    // horizontal
		    x: i32,
		    y: i32,
		);
	"};
	assert_eq!(checked_format(commented, 80, 4), commented);
	let spaced = indoc! {"
		struct P(
		    x: i32,

		    y: i32,
		);
	"};
	assert_eq!(checked_format(spaced, 80, 4), spaced);
}

#[test]
fn a_group_fits_only_with_what_follows_it_on_its_line() {
	// The bounds alone are 79 columns; with ` {` after them they are 81, so
	// they break.
	assert_eq!(
		checked_format(
			"pub typeset PointerSize: Add + Sub + Mul + PartialEq + UnsignedInt + StackValue { u32, u64 }",
			80,
			4,
		),
		indoc! {"
			pub typeset PointerSize:
			    + Add
			    + Sub
			    + Mul
			    + PartialEq
			    + UnsignedInt
			    + StackValue { u32, u64 }
		"},
	);
	// The parameters fit up to `)`; the result type after them does not.
	assert_eq!(
		checked_format(
			"func grow<Mem: Memory>(mem: Mem, delta: Mem::Size) -> Mem::Size::Signed;",
			60,
			4,
		),
		indoc! {"
			func grow<Mem: Memory>(
			    mem: Mem,
			    delta: Mem::Size,
			) -> Mem::Size::Signed;
		"},
	);
	// Exactly at the limit, `;` included, stays on one line.
	let exact = "struct Pair(first: u32, second: u32);\n";
	assert_eq!(checked_format(exact, exact.len() as u32 - 1, 4), exact);
	assert_eq!(
		checked_format(exact, exact.len() as u32 - 2, 4),
		"struct Pair(\n    first: u32,\n    second: u32,\n);\n",
	);
}

#[test]
fn test_format_crlf_line_ending() {
	let format_source = |source: &str, line_ending| {
		let case = TestCase::new(source);
		format(
			&case.ast,
			&case.comments,
			&case.interner,
			&case.files.get(case.file_id).unwrap().source,
			RendererConfig {
				line_ending,
				..RendererConfig::default()
			},
		)
	};
	let lf = indoc! {"
        /// doc
        func f() {
            // c
            local s: heap::*[u8] = \"a
        b\"; // trailing
        }
    "};
	let crlf = lf.replace('\n', "\r\n");
	assert_eq!(
		format_source(&crlf, LineEnding::Crlf),
		format_source(lf, LineEnding::Lf).replace('\n', "\r\n")
	);

	let config = RendererConfig::from_manifest(
		r#"{ "entry": "main.wx", "format": { "line_ending": "crlf" } }"#,
	)
	.unwrap();
	assert!(config.line_ending == LineEnding::Crlf);
}

#[test]
fn a_manifest_without_a_format_section_gives_the_defaults() {
	let config =
		RendererConfig::from_manifest(r#"{ "entry": "main.wx" }"#).unwrap();
	let default = RendererConfig::default();
	assert_eq!(config.max_line_width, default.max_line_width);
	assert_eq!(config.indent_width, default.indent_width);
	assert!(config.line_ending == default.line_ending);
}

#[test]
fn a_format_section_overrides_only_the_fields_it_sets() {
	let config = RendererConfig::from_manifest(
		r#"{ "entry": "main.wx", "format": { "max_line_width": 100 } }"#,
	)
	.unwrap();
	assert_eq!(config.max_line_width, 100);
	assert_eq!(config.indent_width, RendererConfig::default().indent_width);
}

#[test]
fn an_invalid_format_section_is_reported() {
	assert!(
		RendererConfig::from_manifest(
			r#"{ "entry": "main.wx", "format": { "indent_width": "wide" } }"#,
		)
		.is_err()
	);
}

#[test]
fn comments_in_parameter_lists_are_kept() {
	let source = indoc! {"
		func f<
		    T, // the element
		    U,
		>(
		    a: i32, // first
		    // about b
		    b: i32,
		) {
		    loop (
		        i: u32 = 0, // counter

		        j: u32 = 1,
		    ) {
		        break;
		    }
		}
	"};
	assert_eq!(checked_format(source, 80, 4), source);
}

#[test]
fn comments_in_type_lists_are_kept() {
	let source = indoc! {"
		type F = func(
		    i32, // first
		    i32,
		) -> i32;
		type T = (
		    i32, // first
		    i64,
		);
		trait Sized {
		    type Size;
		}
		func f<P: Sized::{
		    Size == u32, // a wasm32 address
		}>() {}
	"};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
			type F = func(
			    i32, // first
			    i32,
			) -> i32;
			type T = (
			    i32, // first
			    i64,
			);

			trait Sized {
			    type Size;
			}

			func f<
			    P: Sized::{
			        Size == u32, // a wasm32 address
			    },
			>() {}
		"},
	);
}

#[test]
fn an_array_list_breaks_one_element_per_line_when_it_does_not_fit() {
	assert_eq!(
		checked_format(
			"const C: heap::*[Command] = [Command(\"start\", \"greet and show this help\", Action::Start), Command(\"help\", \"show this help\", Action::Help)];",
			80,
			4,
		),
		indoc! {r#"
            const C: heap::*[Command] = [
                Command("start", "greet and show this help", Action::Start),
                Command("help", "show this help", Action::Help),
            ];
        "#},
	);
	assert_eq!(
		checked_format("func f() { local xs = [1, 2, 3,]; g([a, b]); }", 80, 4),
		indoc! {"
            func f() {
                local xs = [1, 2, 3];
                g([a, b]);
            }
        "},
	);
	assert_eq!(
		checked_format(
			"func f() { g([aaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbb, cccccccccccccccccccc, dddddddd]); }",
			80,
			4,
		),
		indoc! {"
            func f() {
                g([
                    aaaaaaaaaaaaaaaaaaaa,
                    bbbbbbbbbbbbbbbbbbbb,
                    cccccccccccccccccccc,
                    dddddddd,
                ]);
            }
        "},
	);
}

#[test]
fn an_array_list_keeps_its_comments() {
	assert_eq!(
		checked_format(
			"func f() { local xs = [\n// first\na,\nb, // two\n]; }",
			80,
			4,
		),
		indoc! {"
            func f() {
                local xs = [
                    // first
                    a,
                    b, // two
                ];
            }
        "},
	);
}

#[test]
fn a_broken_chain_keeps_its_first_method_on_a_plain_name_only() {
	assert_eq!(
		checked_format(
			"func f() { ui.button(label).padding(10).width(72).rounded(8).bg(DARK).text_size(16); Builder::new().padding(10).width(72).rounded(8).bg(DARK).text_size(16); }",
			48,
			4,
		),
		indoc! {"
			func f() {
			    ui.button(label)
			        .padding(10)
			        .width(72)
			        .rounded(8)
			        .bg(DARK)
			        .text_size(16);
			    Builder::new()
			        .padding(10)
			        .width(72)
			        .rounded(8)
			        .bg(DARK)
			        .text_size(16);
			}
		"},
	);
}

#[test]
fn a_number_table_fills_each_line() {
	assert_eq!(
		checked_format(
			"const T: heap::*[i32] = [1, -2, 3]; const U: heap::*[u32] = [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5];",
			48,
			4,
		),
		indoc! {"
			const T: heap::*[i32] = [1, -2, 3];
			const U: heap::*[u32] = [
			    0x428a2f98, 0x71374491, 0xb5c0fbcf,
			    0xe9b5dba5, 0x3956c25b, 0x59f111f1,
			    0x923f82a4, 0xab1c5ed5,
			];
		"},
	);
	// A comment or blank line ends its line; an empty `//` sets a row's
	// length. A row too wide for the line still wraps within itself.
	assert_eq!(
		checked_format(
			indoc! {"
				const T: heap::*[u32] = [
				    0, 0, 23, 0, // deny telnet
				    6, 0, 80, 1, //
				    // own line
				    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, //

				    1, 2,
				];
			"},
			48,
			4,
		),
		indoc! {"
			const T: heap::*[u32] = [
			    0, 0, 23, 0, // deny telnet
			    6, 0, 80, 1, //
			    // own line
			    0x428a2f98, 0x71374491, 0xb5c0fbcf,
			    0xe9b5dba5, //

			    1, 2,
			];
		"},
	);
}

#[test]
fn a_use_group_fills_each_line_and_keeps_its_comments() {
	assert_eq!(
		checked_format(
			indoc! {"
				use super::{Alpha, Beta as B, c::{D, E}};
				use super::{AlphaAlpha, BetaBeta, GammaGamma, DeltaDelta, Epsilon};
				use super::{
				    // sources
				    Reader, Writer, //
				    Codec, // the codec
				    Packet};
			"},
			48,
			4,
		),
		indoc! {"
			use super::{Alpha, Beta as B, c::{D, E}};
			use super::{
			    AlphaAlpha, BetaBeta, GammaGamma,
			    DeltaDelta, Epsilon,
			};
			use super::{
			    // sources
			    Reader, Writer, //
			    Codec, // the codec
			    Packet,
			};
		"},
	);
}

/// A nested group packs like any entry while it fits on the line; once it
/// breaks, it takes whole lines, and the names after it start a new one.
#[test]
fn a_nested_use_group_packs_until_it_breaks() {
	let source = indoc! {"
		use super::{Alpha, Beta as B, c::{D, E}};
		use super::{Reader, Writer, codec::{Encoder, Decoder, Options, Error, Frame, Header, Payload, Checksum, Trailer}, Packet, Session};
		use super::{Reader, Writer, Packet, Session, Stream, codec::{Encoder, Decoder, Options}, Socket};
		use super::{codec::{Encoder, Decoder}, Reader, Writer, Packet, Session, Stream, Socket, Buffer};
		use super::{Reader, Writer, Packet, Session, Stream, Socket, Buffer, codec::{Encoder, Decoder}};
		use super::{Reader, Writer, Packet, Session, codec::{Encoder, Decoder}, io::{Read, Write}, Socket};
		use super::{Reader, Writer, //
		    codec::{Encoder, Decoder}, // codecs
		    Packet, Session, Stream, Socket, Buffer, Channel, Context, Handler, Router};
	"};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
			use super::{Alpha, Beta as B, c::{D, E}};
			use super::{
			    Reader, Writer,
			    codec::{
			        Encoder, Decoder, Options, Error, Frame, Header, Payload, Checksum,
			        Trailer,
			    },
			    Packet, Session,
			};
			use super::{
			    Reader, Writer, Packet, Session, Stream, codec::{Encoder, Decoder, Options},
			    Socket,
			};
			use super::{
			    codec::{Encoder, Decoder}, Reader, Writer, Packet, Session, Stream, Socket,
			    Buffer,
			};
			use super::{
			    Reader, Writer, Packet, Session, Stream, Socket, Buffer,
			    codec::{Encoder, Decoder},
			};
			use super::{
			    Reader, Writer, Packet, Session, codec::{Encoder, Decoder},
			    io::{Read, Write}, Socket,
			};
			use super::{
			    Reader, Writer, //
			    codec::{Encoder, Decoder}, // codecs
			    Packet, Session, Stream, Socket, Buffer, Channel, Context, Handler, Router,
			};
		"},
	);
}

/// The last number's trailing comma counts toward its line, exactly at the
/// width.
#[test]
fn a_filled_line_counts_the_trailing_comma() {
	let format = |source| checked_format(source, 24, 4);
	assert_eq!(
		format("const T: heap::*[u16] = [100, 200, 300, 4000];"),
		indoc! {"
			const T: heap::*[u16] = [
			    100, 200, 300, 4000,
			];
		"},
	);
	assert_eq!(
		format("const T: heap::*[u32] = [100, 200, 300, 40000];"),
		indoc! {"
			const T: heap::*[u32] = [
			    100, 200, 300,
			    40000,
			];
		"},
	);
}

#[test]
fn formats_package_instance_with_named_generic_args() {
	assert_eq!(
		checked_format(
			indoc! {"
				use package(\"dep\") as dep;
				use package(\"alloc\")::<M = heap, CAP = 64> as alloc;
				pub use package(\"empty\")::<> as empty;
			"},
			80,
			4,
		),
		indoc! {"
			use package(\"dep\") as dep;
			use package(\"alloc\")::<M = heap, CAP = 64> as alloc;
			pub use package(\"empty\")::<> as empty;
		"},
	);

	assert_eq!(
		checked_format(
			"use package(\"alloc\")::<M = heap, CAP = 64, MAX = LIMIT> as alloc;",
			80,
			4,
		),
		"use package(\"alloc\")::<M = heap, CAP = 64, MAX = LIMIT> as alloc;\n",
	);

	assert_eq!(
		checked_format(
			"func f<M: Memory::{ Size: UnsignedInt == u32, const ALIGN: u32 == 8 }>() {}",
			80,
			4,
		),
		"func f<M: Memory::{ Size: UnsignedInt == u32, const ALIGN: u32 == 8 }>() {}\n",
	);

	assert_eq!(
		checked_format(
			indoc! {"
				use package(\"math\") as math;
				pub use package(\"math\")::add;
				use package(\"math\")::{add, sub as minus};
				use package(\"math\")::*;
				pub package type T: StackValue = u32;
				package const CAP: u32 = 64;
			"},
			80,
			4,
		),
		indoc! {"
			use package(\"math\") as math;
			pub use package(\"math\")::add;
			use package(\"math\")::{add, sub as minus};
			use package(\"math\")::*;
			pub package type T: StackValue = u32;
			package const CAP: u32 = 64;
		"},
	);
}

#[test]
fn formats_constant_comparison_clauses() {
	assert_eq!(
		checked_format(
			"func f<V: Vector::{const LANES>=4}, const L: u32>() where (const L>=0, const L<V::LANES, const L==2) {}",
			120,
			4,
		),
		"func f<V: Vector::{ const LANES >= 4 }, const L: u32>() where (const L >= 0, const L < V::LANES, const L == 2) {}\n",
	);
}

#[test]
fn formats_singleton_const_types() {
	assert_eq!(
		checked_format(
			"func f<const L: int>(lane: const L, fixed: const 1, neg: const -2) -> const L { lane }",
			120,
			4,
		),
		"func f<const L: int>(lane: const L, fixed: const 1, neg: const -2) -> const L {\n    lane\n}\n",
	);
}

#[test]
fn formats_static_expressions() {
	assert_eq!(
		checked_format(
			"func f() { local a = static::<heap> Point(1, 2); local b = static::<heap> (1 + 2); local c = static::<heap> (x); local d = static::<heap> a == static::<heap> b; }",
			120,
			4,
		),
		indoc! {"
			func f() {
			    local a = static::<heap> Point(1, 2);
			    local b = static::<heap> (1 + 2);
			    local c = static::<heap> x;
			    local d = static::<heap> a == static::<heap> b;
			}
		"},
	);
	assert_eq!(
		checked_format(
			"func f() { local a = static::<heap> [Point{ x = 1, y = 2 }, Point{ x = 3, y = 4 }]; }",
			45,
			4,
		),
		indoc! {"
			func f() {
			    local a = static::<heap> [
			        Point{ x = 1, y = 2 },
			        Point{ x = 3, y = 4 },
			    ];
			}
		"},
	);
}

#[test]
fn borrow_types_print_their_origin_without_spaces() {
	let source = indoc! {"
        func first(&self: heap::*[u8]) -> & { self } heap::*u8 { self }
        func a(&mut p: Pair) -> & mut { p . a }u32 { p }
        type E = Encoder<&mut{ buf }>;
    "};
	assert_eq!(
		checked_format(source, 80, 4),
		indoc! {"
            func first(&self: heap::*[u8]) -> &{self} heap::*u8 {
                self
            }

            func a(&mut p: Pair) -> &mut{p.a} u32 {
                p
            }

            type E = Encoder<&mut{buf}>;
        "}
	);
}
