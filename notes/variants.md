# Variant items: tagged unions beside enums

Status: research and design discussion, 2026-12-02. Nothing is implemented.
Only the points under "Settled" were decided. The proposed defaults under
"Open" are suggestions to come back to, not decisions. Facts about Wasm,
WIT and Rust were checked against the sources listed at the end. Facts about
the compiler were checked against the tree at `24919cc`.

Related: `notes/wit-components.md` (an earlier exploration of WIT and
components; its `Wit<T>` and `Canonical` ideas were never decided) and
`notes/open-enums.md` (enums are closed; open sets are structs with
constants).

## The split: `enum` and `variant`

- An **enum** is a closed set of named constants of one written repr
  (`enum Bool(pub value: u8)`). You choose the representation, and it is part
  of the contract.
- A **variant** is a closed set of cases, each case holding fields, like a
  struct. The compiler chooses the representation. This is WIT's `variant`.

What separates them is who chooses the bits. A representation you write is
what `enum` is for. A variant whose tag is declared, Zig's `union(MyEnum)`
style, would blur that line, so it is not part of this design.

## Settled

### Construction and case types

- `V::Case(x)` constructs the variant. It always has the variant type.
- Cases are not types in the data model. Every design that made a case its
  own struct type was rejected:
  - explicit injection, `V(V::Case(..))`;
  - a constructor typed by the expected type;
  - coercing the case struct to the variant at typed sites.

  The construction syntax could not tell "build the struct" apart from
  "build the variant" in a way that read well. Narrowing a value to one case
  (an `Option<T>` known to be `Some`) is left to a later refinement-types
  extension in the style of Rust's Flux or pattern types. A refinement is a
  predicate on the variant type and does not change its layout.

### Stack representation (`StackValue::Repr`)

- The tag comes first, as an `i32`.
- Cases share a slot only when its Wasm scalar type is identical. `u8`,
  `u32`, `Bool` and a 32-bit address are all `i32` in `Repr` already, so they
  share. `f32` never shares with `i32`, and `i32` is never widened into
  `i64`. Merging slots by reinterpretation or widening is an optimization,
  possibly a general pass over locals, and stays out of the type system.
  Whether such a pass is worth having is doubtful: engines already allocate
  registers by live range.
- **Slot order, "R1":** walk the cases in declaration order, and each case's
  flattened scalars in declaration order, the struct rule within a case. A
  case's k-th scalar of a type goes to the k-th slot of that type, and a slot
  that does not exist yet is appended. The first case keeps exactly its
  struct order; later cases may land in scattered slots. This is both optimal
  and expected. Grouping the slots by type ("R2") was rejected: it is
  independent of order, but a single-case variant would no longer be its
  struct plus a tag.
- A single-case variant drops its tag.
- A nested variant flattens like a struct field: its tag is one more scalar.

```wx
variant Event {
    Click(x: i32, y: i32),
    Scroll(delta: f64),
    Key(code: u32, shift: Bool),
    Resize(w: u32, h: u32, scale: f32),
}
// Repr: (i32 tag, i32, i32, f64, f32)
//   Click  -> tag 0, s1 = x,    s2 = y
//   Scroll -> tag 1, s3 = delta
//   Key    -> tag 2, s1 = code, s2 = shift
//   Resize -> tag 3, s1 = w,    s2 = h, s4 = scale
```

```wx
variant Mixed {
    A(a: i32, b: f32, c: i32),  // creates (i32, f32, i32): its own order
    B(x: f32, y: i32, z: i32),  // y -> s1, x -> s2, z -> s3
}
// Repr: (i32 tag, i32, f32, i32)
```

Why this form fits Wasm: `br_table` passes the same operands to every
target, so its targets must share one label type. A variant held as
`(tag, slots…)` is exactly that shape. Each arm receives the same slots and
reads only its own. GHC's unboxed sums use the same rule: slots shared by
machine type.

### Tags

- Tags are numbered by declaration index, as in WIT. Internally the compiler
  may encode them differently (niches), so the numbering is promised only at
  host boundaries. Rust has the same split: the **discriminant**, the number
  a variant means, is separate from the stored **tag**, and the two are equal
  only under an explicit `repr`.

### Memory

- The memory layout is a separate concern from the stack form. It is packed
  like the Canonical ABI: the tag first, all cases overlapping at one payload
  offset aligned to the largest case alignment, and the size rounded up to
  the variant's alignment.
- Loading a whole variant from memory onto the stack branches on the tag,
  since each case loads different slots from different offsets. That cost is
  accepted. Matching through a place reads the tag and then only that case's
  fields. A copy from memory to memory is a `memory.copy` of `SIZE` bytes.
  Rust's precedent differs: it derives the register form from the memory
  layout, so niches reach registers for free, and large enums stay behind a
  pointer.

### `transmute`

- No special rule for variants. `transmute` is the unsafe primitive for
  reinterpreting stack values. A forged tag reaches the `br_table` default,
  which is `unreachable`, a deterministic trap. The optimizer's path
  conditions may assume the tag is in range, so a forged value can behave
  oddly. It stays inside the sandbox.

### Host boundary

- wx defines the layout at its boundary with the host, the imported and
  exported functions, and the user must be able to express that interface.
  The Canonical ABI matters only once components are implemented.
- Default optimizations such as struct field sorting (`FieldOrder::Optimal`)
  stay the default. Removing them for the sake of the boundary would be
  wrong.
- Niches are not exposed to the host.
- On the stack the boundary is already stable: `Repr` follows the
  declaration, and memory optimizations never touch it. Only data behind a
  pointer depends on a memory layout.

### Scope

- Manual control over the tag (width, values, position) is left out for now,
  and kept in mind as a possible extension.

## Open, with proposed defaults

### Language surface

1. **Declaration syntax.** Proposed: `variant Name<T> { A, B(x: T) }`, with
   case fields written like struct fields and cases without fields written
   bare. Keep the parenthesis slot after the name free. `enum Bool(pub
   value: u8)` uses that slot for its repr, so a later tag declaration could
   go there without breaking anything.
2. **`pub` and `mut` on case fields.** Struct fields have both: `mut` lets a
   field be written in place (`tir/decls.rs` `mut_spans`, checked in
   `tir/typecheck/places.rs`), and privacy limits construction and
   destructuring. Without case types, a case field is reached only through a
   pattern, so `mut` has nothing to apply to. Proposed: no `mut`, and fields
   as visible as the variant itself, as in Rust.
3. **Construction forms.** Proposed: the same as struct constructors,
   positional `V::Case(a, b)` and named `V::Case{ x: a }`, with a case
   without fields used as a value (`V::None`). Generic arguments come from
   the expected type, because inference stops at each statement:
   `local x: Option<u32> = Option::None;`.
4. **Matching.** `match` is the only refutable form today; the AST has no
   `if let`. Usefulness gets one constructor per case. Proposed: `match`
   only in v1, and `if let` considered separately.
5. **Traits.**
   - `StackValue`: compiler-implemented via R1.
   - `Sized`: from the memory layout.
   - `Eq`/`PartialEq`: today the compiler implements them structurally only
     for enums (`tir/impls.rs`, `implements_structurally`). Proposed: no
     automatic `Eq` for variants in v1.
6. **Recursive variants.** A variant containing itself directly is infinite.
   Proposed: reject it with the existing finiteness check
   (`tir/finiteness.rs`).
7. **Core `Option` and `Result`.** `examples/myrmic/host.wx` emulates both
   with structs (`Option<T: StackValue>(present: Bool, value: T)`).
   Proposed: define them in core and migrate myrmic as the first real user.

### Representation

8. **Unused slots: zero or unspecified?** Zero gives each value exactly one
   bit pattern: deterministic `transmute` results and slot-wise equality.
   Unspecified saves pushing constants. Proposed: zero.
9. **A variant with no cases** (`variant Never {}`): held as `!`, the way a
   type containing `!` is, or rejected.
10. **The default memory layout, concretely.**
    - Field order within a case: declaration order, or sorted like a default
      struct?
    - Niches: allowed in memory in principle. Proposed: none in v1, so the
      layout is a plain rule. The default layout is not promised, so niches
      can be added later without breaking anything.
11. **Variants in import and export signatures.** Proposed: allowed, passed
    as their R1 `Repr`, as structs are today. Variant data behind pointers
    has no guaranteed layout until a fixed form exists.

### Compiler naming

12. **"Variant" already names an enum's constants** (`DeclKind::EnumVariant`,
    `ast::EnumVariantId`, and `NextDiscriminant`, documented as "only a
    variant's body"). Proposed: call a variant's members **cases** (WIT's
    term), and decide whether the enum internals become "constants" in the
    same change.

### Compiler stages a plan has to cover

The AST item and parser; decls (cases, with fields reusing `FieldArena`);
`Type::Variant { variant_index, type_args }`; layout (`tir/layout.rs`);
stack shapes (`tir/lower/shapes.rs`); usefulness and exhaustiveness;
lowering `match` to `br_table`; codegen; the formatter, LSP and `wx mcp`
outline.

## Deferred, and what keeps the door open

| Deferred | What keeps it open |
|---|---|
| Writing the tag (width, values) | The parenthesis slot after the name stays unused, and tag encoding is not promised beyond declaration-index numbering |
| A fixed memory layout for host data | The default layout is not promised, so a fixed form can be added beside it |
| Niches, in memory or on the stack | Not in v1, and the memory layout is not promised |
| Case types | Left to refinement types, which do not affect representation |
| References as payloads; GC variants | Needs reference types in MIR: `call_ref` is checked but not lowered yet (`tir/lower.rs`, "needs a function reference type MIR does not have yet") |
| Canonical ABI conversions | When components exist |

### Explored but not decided: a fixed memory layout

If host data in memory ever needs a stable variant layout, a fixed variant
could be a fixed struct of `(tag, payload)`, where the payload is all cases
overlapping, each laid out as a fixed struct (`#[fixed_order]`), and the tag
holds the declaration index at offset 0. The only thing the declaration does
not determine is the tag width (proposed rule: the smallest unsigned type
that fits the case count). Nothing about this, including the attribute's
name, was decided.

Two other ideas were raised and not decided:

- a `wx-lint` check for pointers in host signatures whose pointee has no
  fixed layout, like Rust's `improper_ctypes`;
- a compiler-implemented trait for types with a fixed layout.

Rust's precedent: a plain enum's layout is unspecified. `#[repr(u8)]`,
`#[repr(C)]` and `#[repr(C, u8)]` give a defined layout, and in all of them
the tag type is written. Since Rust 1.66, enums with data can have explicit
discriminants, but only together with a primitive `repr`. The number is then
read through a pointer cast, because `as` is not allowed on an enum with
fields. Only the "null pointer optimization" niches are guaranteed across
FFI. Rust needs `repr` more than wx would: on wasm32 its C ABI passes any
aggregate wider than one scalar through memory, whereas wx passes aggregates
as multi-value `Repr`.

## Research

### Why Rust has no enum variant types

- RFC 1450, "Types for enum variants" (nrc, 2016), was postponed. nrc later
  wrote that it "was postponed because we were unsure about the general story
  around type fallback (e.g, integer types, default generic types, etc)",
  plus "some very minor backwards incompatibility".
- RFC 2593, "Enum variant types" (varkor, 2018), was postponed in a
  lang-team backlog review for lack of bandwidth: "it's obvious that there's
  a need for it". The PR now points to the pattern-types experiment
  (rust-lang/rust#123646).
- Issues raised in the discussions:
  - inference picking the variant type ("the most specific type"), which
    needs fallback for `let mut x = None; x = Some(1)`;
  - backwards compatibility of expressions whose types would change;
  - variant types having the enum's full size, so that `&mut` coercions work
    in place;
  - no impls on variant types, which blocked real refactors such as
    `syn::Lit::Str`;
  - coercion without subtyping (`Vec<Sum::A>` is not a `Vec<Sum>`).
- wx's inference has no fallback and wx has no compatibility burden, so the
  first two would not apply. wx chose refinement types for the narrowing
  instead, like Rust's current direction.

### How other languages represent sum types

These were recalled from memory, not checked against sources.

- **OCaml:** one uniform word per value. Constructors without arguments are
  immediate integers; those with arguments are heap blocks with a header
  tag, numbered separately. wasm_of_ocaml targets WasmGC.
- **MLton:** whole-program monomorphization, with a representation chosen
  per datatype.
- **GHC:** heap closures with pointer tagging. Unboxed sums use a tag plus
  slots shared by slot type, the closest prior art to R1.
- **Swift:** stable, documented layout. Extra inhabitants (niches) for a
  single payload case, common spare bits for several, otherwise extra tag
  bytes after the payload.
- **Zig:** `union(enum)`, where the tag is an enum, optionally named.
- **C++ `std::variant`:** the cases overlapping, with the index usually
  after them.

### WIT and the Canonical ABI (checked in `CanonicalABI.md`)

- `option<T>` and `result<T, E>` (also `result<T>`, `result<_, E>` and bare
  `result`) are abstract variants with no location. `despecialize` turns
  them into `variant { none, some(T) }` and `variant { ok(T), error(E) }`.
  Values are copied between components.
- Flat form: the tag as an `i32`, then the cases' payloads merged slot by
  slot with `join` (`i32`+`f32` become `i32`; any other mismatch becomes
  `i64`).
- `MAX_FLAT_PARAMS = 16` and `MAX_FLAT_RESULTS = 1`, the latter because "the
  C ABI" cannot "express multi-value returns". So every `option` or `result`
  with a payload returned from a function goes through memory: a returned
  pointer when lifting, a caller-supplied return area when lowering, and
  `post-return` to free it.
- In memory: the tag (`u8`/`u16`/`u32` by case count) at 0, the payload at
  the largest case alignment. `load_variant` traps on an invalid tag.
- The ABI never allocates for an `option` or `result` itself. It allocates
  only for spilled tuples, lists and strings, through `realloc`.
- No GC option exists yet: "soon GC memory will be added".

### WasmGC, for a later extension (checked in the GC `MVP.md`, `MVP-JS.md` and the Wasm 3.0 spec)

- Field mutability is part of the type: `mut ::= const | var`. `struct.set`
  applies to `var` fields only, and no instruction overwrites a whole
  object. A wx `mut` field maps to `var`, and a field without `mut` to
  `const`. Replacing a whole value differs: in memory `p.* = v` may
  overwrite fields that are not `mut`, while in GC it could only be one
  `struct.set` per field.
- Subtyping: `const` fields are covariant and `var` fields invariant. A
  subtype may only add fields at the end. A type declared without `sub` is
  `sub final ()`.
- Equivalence is structural over recursion groups: identical types with
  equal supertypes in separate groups are the same type, even to casts. "A
  single big recursion group … behave[s] like a nominal system", so a
  monomorphized wx module could emit all its GC types as one group.
- Matching is a chain of `br_on_cast`, with no type switch, or a tag field
  plus `br_table` and one `ref.cast`.
- Packed fields `i8`/`i16` are read with `struct.get_s`/`get_u`. Array
  element mutability is part of the array type, and wx slices have no
  declaration for it.
- References cannot be stored in linear memory, only in tables and globals.
- JS sees GC objects as "opaque exotic object wrappers"; the intended
  pattern is exported accessor functions.
- A possible wx shape: one declaration with a stated representation per
  place (stack R1, packed memory, a GC subtype hierarchy), with allocation
  always explicit. Not discussed further.

## Sources

- rust-lang/rfcs#1450 and #2593, rust-lang/rust#123646.
- component-model `design/mvp/CanonicalABI.md`, `WIT.md` and
  `Explainer.md`, on `main`, read 2026-12-02.
- WebAssembly/gc `proposals/gc/MVP.md`, `MVP-JS.md` and `Overview.md`; the
  Wasm 3.0 spec text-format types section, read 2026-12-02.
- Rust Reference "Type layout", RFC 2195 and RFC 2363, recalled from
  memory, not re-read.
