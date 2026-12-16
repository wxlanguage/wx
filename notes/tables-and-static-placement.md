# Tables, function references, and `static` placement

Status: design discussion, 2026-12-15. Not yet implemented.

Refines parts of `notes/wx-tables-references-design.md` (declaration syntax,
`Table` trait shape, single `*` pointer/handle syntax, and explicit static
placement). Related: `notes/wx-function-types.md` (one-parameter rule and
`Function`/`Call`), `notes/borrow-bindings.md` (borrowing as a binding mode,
removing `M::&T`), `notes/places-access-and-ownership.md`,
`notes/static-data.md`, `notes/constant-data.md`.

---

## 1. Current compiler foundation

Already in the tree today:

- `memory` and `global` declarations are nominal ZSTs (`Type::Memory`,
  `Type::Global`) with compiler-synthesized impls (`Memory`, `Global`,
  `GlobalMut`), shared between local declarations and `import` blocks.
- `StackValue` and `Sized` are already split: `funcref` is in `StackScalar`
  (`core/main.wx`), and `Type::Funcref` / `Type::TypedFuncref` (`func(A) -> R`)
  return `Ok(None)` in `tir/layout.rs`, so references cannot live in linear
  memory.
- `Call` and `Function: Call + Sized` exist in `core/main.wx`, and calling a
  `TypedFuncref` already typechecks via the one-parameter rule; only lowering
  is stubbed out (`tir/lower.rs`).

---

## 2. Item declarations: `memory` and `table`

Keep dedicated keywords for each Wasm item kind, using WX's associated-type
constraint syntax `::{ ... }` with `==`:

```wx
memory heap::{ Size == u32 };
table handlers::{ Size == u32, Elem == funcref };

import "host" as host {
    memory io::{ Size == u32 };
    table callbacks::{ Size == u32, Elem == funcref };
}
```

### The `Table` trait

Instead of separate `FuncTable` / `ExternTable` traits, `Table` carries both
`Size` and `Elem` as associated types (mirroring `Memory::{ Size }` and
`Global::{ Value }`):

```wx
#[intrinsic]
pub trait Table: StackValue + Sized {
    type Size: PointerSize;
    type Elem: StackValue; // exact bound TBD (reference typeset/trait)
    const SELF: Self;

    func size(self: Self) -> Self::Size { table_size(self) }
    func grow(self: Self, delta: Self::Size, init: Self::Elem) -> Self::Size::Signed {
        table_grow(self, delta, init)
    }
}
```

- Generic table operations (`size`, `grow`, `get`, `set`, `fill`, `copy`) work
  uniformly over any `T: Table`.
- Function-table operations constrain `T: Table::{ Elem == funcref }` using
  existing bound syntax.
- Naturally extends to `externref` and Wasm 3.0 typed tables
  (`Elem == func(A) -> R`).

---

## 3. Removing shared references (`M::&T`) first

Under `notes/borrow-bindings.md`, borrowing becomes a binding mode (`&x` /
`&mut x`), leaving `M::*T` as the single pointer type. Removing `M::&T` ahead of
tables simplifies both memories and tables:

- **One location syntax for both containers**:
  - Memory pointer: `heap::*u32`, `heap::*[u8]`, `heap::*String`
  - Table handle: `handlers::*func(i32) -> i32`, `handlers::*funcref`
  - `*` uniformly means *an address/index into a container (`Memory` or `Table`)*.
- **No `&` vs `*` split to design for tables** and remove later; borrow
  bindings will eventually provide `&h: handlers::*func(...)` vs
  `&mut h: handlers::*func(...)`.
- **`.&` (`Expression::AddressOf`)** produces `M::*T`.
- **Removes duplication** across `core/main.wx` (`subslice`/`_mut`,
  `as_chunks`/`_mut`, `as_vectors`/`_mut`, `as_flattened`/`_mut`,
  `as_slice`/`_mut`), `core/ptr.wx` (`slice_from_parts`/`_mut`,
  `array_from_ref`/`_mut`, `RawPtr::from_ref`/`as_ref`), and removes
  `ast::Ownership` from AST, TIR types, subtyping, receiver matching, and place
  checks.
- **Accepted temporary tradeoff**: until `&` borrow bindings exist, raw element
  writes to static data slices (e.g. `RULES[0] = 1`) are not prevented by the
  typechecker. Non-`mut` struct fields and private fields (`String::bytes`)
  remain protected.

---

## 4. Function references vs. table handles

### Non-nullability

`funcref` and `func(A) -> R` are treated as **non-null** in the WX type system
by assumption (nullable references can be modeled with `Option<...>` later).
This also keeps `table.grow(delta, init)` sound: the `init` argument is a real
`Self::Elem`.

### Three callable layers

| Form | Type | `Sized`? | Wasm lowering |
| --- | --- | --- | --- |
| Function item | `add` (`F: Function`, ZST) | Yes (0 bytes) | Direct `call` |
| Function reference | `func(A) -> R` / `funcref` | No (`!Sized`, `StackValue`) | `ref.func` (explicit, e.g. `add.as_ref()`), `call_ref` (Wasm 3.0) |
| Table handle | `T::*func(A) -> R` / `T::*funcref` | Yes (`T::Size` integer) | `call_indirect` (Wasm 1.0 MVP), `h.*` / `h.* = r` → `table.get` / `table.set` (Wasm 2.0) |

- Codegen collects reachable `ref.func` targets and emits the required Wasm
  declarative element segment (`elem declare func ...`).
- Dynamic slot allocation is library code built on `Table::size`,
  `Table::grow`, `Table::get`, `Table::set`, and a `RawIndex` escape hatch
  mirroring `core/ptr.wx`.

---

## 5. Explicit static placement: `static::<Container> expr`

Functions are **never** implicitly coerced into table handles (which would
silently allocate a slot in an inferred table). Static placement uses a
dedicated expression with turbofish syntax:

```wx
const ADD = static::<handlers> add;           // -> handlers::*func(i32, i32) -> i32
const PT  = static::<heap> Point(1, 2);       // -> heap::*Point
local msg = static::<heap> "hello";           // -> heap::*String (no annotation needed)
local h   = static::<T> f;                    // works in generics over T: Table, F: Function
```

### Why `static::<C> expr`

- Does not look like a runtime function call (`handlers.place(add)`).
- Does not overload `::` as an allocation operator (`handlers::static add`).
- Matches WX's rule that expression-position type arguments use turbofish
  (`::<...>`), and treats containers (`heap`, `handlers`, `M`, `T`) as types.
- LL(1) and completely unambiguous: `static` is a keyword (never a value
  operand to `<`), and turbofish avoids any collision with passive
  `static <Type>::Item` / `static <T as Trait>::Item`.
- Precedence is unary/prefix, so `static::<heap> a == static::<heap> b` parses
  as `(static::<heap> a) == (static::<heap> b)`.

### Active placement (`static::<C> expr`)

The operand `expr` is checked in `ScopeKind::Static` (same constant context as
string/array literals) and evaluated at compile time per monomorphized instance:

- **`C: Memory`**:
  - `expr` is any `T: Sized` value or string literal.
  - Places bytes (with alignment and relocations) into `C`'s active data
    segment, deduplicated by `(memory, bytes, relocations)`.
  - Produces `C::*T` (or `C::*String`), lowering to `i32.const` / `i64.const`.
  - `C::DATA_END` lies past all active static data in `C`.
- **`C: Table`**:
  - `expr` is a function item `F: Function` (or constant `func(A) -> R` /
    `funcref`).
  - Places the function into `C`'s active element segment, deduplicated by
    `(table, func_instance)`.
  - Produces `C::*func(F::Args) -> F::Result` (or `C::*funcref`), lowering to
    `i32.const` / `i64.const`. Works on Wasm 1.0 MVP (`call_indirect` + active
    elem segment).
  - `C::ELEM_END` (name TBD) lies past all static slots in `C`.
- Composes inside `const`, `global`, and nested `static::<heap>` initializers:
  ```wx
  const ENTRY = static::<heap> Entry(static::<handlers> add, static::<heap> "add");
  ```
- String and array literals (`"hello"`, `[1, 2, 3]`) continue to coerce
  implicitly when the expected type names a memory, since they have no stack
  representation of their own.

### Passive placement (`static expr`, no `::<C>`)

Omitting `::<C>` naturally extends to Wasm's `bulk-memory` passive data and
element segments (`$dataidx` / `$elemidx`):

```wx
local seg = static [1, 2, 3, 4];   // anonymous ZST: DataSegment::{ Value == [u8; 4] }
seg.init_into(dst);                // memory.init $heap $dataidx (dst, 0, 4)
seg.drop();                        // data.drop $dataidx
```

- Because `$dataidx` and `$elemidx` are Wasm immediates, a passive segment is a
  ZST implementing `DataSegment::{ Value == T }` (or `ElemSegment`), lowered to
  `mir::ValueType::Unit` with the index baked into `memory.init` / `data.drop`
  or `table.init` / `elem.drop` at monomorphization.
- **Deduplication / `drop()` caveat**: in Wasm, `data.drop` and `elem.drop`
  permanently drop that module-level segment (subsequent `memory.init` /
  `table.init` traps). Independent droppable `static expr` sites therefore
  cannot be deduplicated into one `$dataidx`/`$elemidx`.

---

## 6. Open questions

- **Bound on `Table::Elem`**: reference typeset (e.g. `{ funcref, externref }`)
  vs. a `Reference` / `TableElem` trait.
- **Typed vs. untyped handles on a `funcref` table**: whether a `Table::{ Elem
  == funcref }` supports both `T::*func(A) -> R` (for `call_indirect`) and
  `T::*funcref` (for generic slot manipulation).
- **Static end constant name on `Table`**: `Table::ELEM_END` vs.
  `Table::DATA_END`.
- **Passive segment identity & `drop()`**: whether each `static expr` gets its
  own `$dataidx`/`$elemidx`, or whether droppable passive segments should also
  have named module items (`data` / `elem`).
- **Suggested order of work**:
  1. Remove `M::&T` (`ast::Ownership` cleanup across compiler, `core`, and
     `examples`).
  2. Update `memory` syntax (`memory heap::{ Size == u32 };`) and add `table`
     declarations, `Table` trait, and `T::*...` handles.
  3. Add `static::<C> expr` for active placement + MIR/codegen for tables,
     element segments, `call_indirect`, `table.*`, `ref.func`, and `call_ref`.
  4. Add passive `static expr` (`DataSegment` / `ElemSegment`, `memory.init` /
     `data.drop`, `table.init` / `elem.drop`).
