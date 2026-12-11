# Handoff: value-side named lists as labels plus values

Status: done in 240936ac's successor commit ("feat!: named type arguments in
expressions, unified named lists"). Shorthand values are `Expression::Ident`
rather than paths. Kept for the reasoning, including why pattern fields were
left out.

## Goal

Store a value-side named list the way a named type argument list is already
stored: the names in the AST's shared `labels` arena and the values in their own
list, with label *i* naming value *i*. A shorthand `{ x }` becomes a real value:
a path expression `x` over the same span as its label.

This covers every value-side named list:

- call and construction arguments: `f{ x: 1 }`, `P{ x, y: 2 }`;
- `continue{ … }` arguments (loop state);
- attribute arguments: `#[memory_limits{ min_pages: 1 }]`.

Pattern fields (`Point{ x, y: p, .. }`) are **out of scope**. See "Why not
patterns" below.

## Where it stands

Type arguments already use this layout (`crates/wx-compiler/src/ast/mod.rs`):

```rust
pub struct TypeArgs {
    pub values: List<GenericArgument>,
    /// The parameter each value is for; `None` when written by position.
    pub labels: Option<List<Spanned<SymbolU32>>>,
    pub span: TextSpan,
}
```

- The parser (`parse_named_type_argument` in `ast/parser.rs`) turns the
  shorthand `T` into a `TypeExpression::Path` over the name's span.
- `AST::is_shorthand(args, at)` is the one place the rule is written: an entry
  is shorthand when its value's span equals its label's span. The formatter
  (`wx-fmt`) and the AST printer use it to print `T` instead of `T = T`.
- In the checker, a label is recorded as a `Site::Label` reference to the
  parameter it names. At a shorthand, the label and the value are two
  references at one span. LSP rename (`wx-lsp/src/rename.rs`, `shorthand_side`)
  and go-to-definition already handle that.

Value-side named lists still use their own entry type and arena:

```rust
pub struct NamedArgument {
    pub name: Spanned<SymbolU32>,
    /// `None` means shorthand: `{ name }` is equivalent to `{ name: name }`
    pub value: Option<ExprId>,
}
// AST: named_arguments: Box<[NamedArgument]>
```

## Costs, measured

- **`Expression` does not grow.** It is 24 bytes, asserted by
  `size_of::<Expression>() <= 24`. `NamedList { arguments: List }` holds 8
  bytes; two lists hold 16, plus the tag, which still fits.
- **Storage per entry is the same:** `NamedArgument` is 16 bytes, which splits
  into a 12-byte label plus a 4-byte `ExprId`.
- **A shorthand costs more:** about 70 bytes (a path expression, its span and a
  40-byte `PathSegment`) instead of nothing. A rough grep found about 130
  shorthand entries in all the `.wx` sources in the repo, which is negligible.
  The type-argument side made the same trade.
- **It removes a special case.** `build_named_argument`
  (`tir/typecheck/calls.rs`) already builds that path at check time when
  `value` is `None`. After the change it is just `self.build(value, hint)`.

## What to change

1. **AST** (`ast/mod.rs`)
   - Replace `NamedArgument`, its column (`named_arguments`), and the
     `BuildVec` entry with labels plus values. `Expression::NamedList`,
     `AttributeValue::Named` and `ArgumentList::Named` all hold the same pair,
     so a small shared `Copy` struct (labels list + values list) may read
     better than repeating two fields three times. Decide when you see the
     readers.
   - Make `is_shorthand` work for both kinds of list. It compares a label's span
     with its value's span; only the value's span lookup differs (type argument
     vs expression).
2. **Parser** (`parse_named_arguments`, `parse_named_argument`,
   `parse_named_list_expression`)
   - Push labels and values directly from the parsed entries.
   - A shorthand pushes `Expression::Path` with one `PathSegment::new(name)`
     over the name's span, as `parse_named_type_argument` does for types.
3. **Checker**
   - `tir/typecheck/calls.rs`: the functions taking `&[ast::NamedArgument]`,
     and `build_named_argument`.
   - `tir/typecheck/blocks.rs`: `continue` arguments.
   - `tir/typecheck.rs`: the `NamedListWithoutNames` (E2112) check, about line
     995.
   - `tir/decls.rs`, around the `memory_limits` attribute reader: it rejects
     shorthand by checking `argument.value` for `None`. That check becomes
     `is_shorthand`, with the same message.
   - `tir/resolutions.rs`: its tests pin how a shorthand records its label and
     value references (`named_arguments_record_labels_and_both_shorthand_references`
     and its neighbours). They should pass unchanged. If one fails, the
     recording changed, which is a bug, not a test to update.
4. **Formatter, printer, LSP**
   - `wx-fmt/src/lib.rs`: the named-list builder.
   - `ast/printer.rs`: the named-list printer.
   - `wx-lsp/src/completion.rs`: `named`, and the `NamedList` arms in the
     expression walk.
   - Each decides shorthand with `is_shorthand` instead of `value: None`.

Behaviour should not change at all. Formatting every package should produce the
same output, and checking every package should produce the same diagnostics.

## Why not patterns

- **`Pattern` would grow from 24 to 32 bytes.** `Pattern::NamedStruct` already
  holds `path + fields + open_brace` (20 bytes plus the tag, at the
  `size_of::<Pattern>() <= 24` assertion). Splitting `fields` adds 8 more.
- **`..` has no label.** A pattern's named list keeps `..` entries in place
  among its fields (`PatternFieldItem::Rest`), as written, because the checker
  reports a misplaced or repeated `..`. Labels and values at the same index
  cannot hold an entry with no label without a placeholder label, which would
  be a workaround.

If patterns should match later, the question to settle is how `..` is
represented, not the storage.

## How to validate

From the repository root:

```sh
cargo fmt --check
cargo clippy --workspace --exclude wx-compiler-wasm --no-deps -- -D warnings
cargo test --workspace --exclude wx-compiler-wasm --no-fail-fast
cargo build -p wx-cli
```

Then:

- Run `target/debug/wx check` on every package under `examples/`, on
  `crates/wx-compiler/core`, and on each bench package
  (`find crates/wx-compiler/benches -name wx.json`).
- Run `wx format` on copies of `examples/*` and `crates/wx-compiler/core`; the
  output must be byte-identical to the sources.
- Add a parser test that `{ x }` stores a path expression over the label's span
  and `is_shorthand` reports it, beside the existing named-list tests in
  `ast/tests.rs`.
- Regenerate snapshots only through the test suite and review them with
  `cargo insta`. Never edit `.snap` files by hand.

## Guidance from the maintainer

- Read `AGENTS.md` and `crates/wx-compiler/AGENTS.md` first.
- No speculative abstraction: no new module or helper unless it removes
  repetition that exists now.
- Fix the data model rather than adding flags or side tables. The point of
  this change is that a shorthand is a real value, not a `None`.
- Don't commit, and don't use `git stash` in the working tree. The maintainer
  reviews and commits.
- Report what you tested and anything that limited validation.
