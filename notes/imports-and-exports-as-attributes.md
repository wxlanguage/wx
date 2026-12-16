# Imports and exports as attributes

Status as of 2026-12-09: **planned**, nothing implemented. Import blocks and
export items, each its own syntax today, would become attributes on ordinary
modules and items.

## Today

```wx
import "wasi_snapshot_preview1" as sys {
    use super::{M, Errno, Iovec};
    "Read": func fd_read(fd: u32, iovecs: M::&Iovec, count: u32, read: M::*u32) -> Errno;
}
pub use sys::*;

export { heap as "memory", main as "_start" }
```

An import block is already almost a module: a name (`as sys`), its own
scope, and `use super::…` inside. It still has its own item kind
(`Item::Import`), its own entries (`ImportEntry`, `ImportDeclaration`), and
its own rules: `pub` is allowed only on `use`, and a host field name can be
written before an entry (`"Read": func …`). Exports are their own item kinds
(`Item::Export`, `Item::ExportBlock`) that list names already declared
elsewhere.

## Proposed

```wx
#[import("wasi_snapshot_preview1")]
pub mod wasi {
    use super::{M, Errno, Iovec};

    #[import]
    pub func fd_read(fd: u32, iovecs: M::&Iovec, count: u32, read: M::*u32) -> Errno;

    #[import("Read")]
    pub func read(...) -> Errno;
}

#[memory_limits{ min_pages: 1 }]
#[export("memory")]
memory heap: u32;

#[export("_start")]
func main() { ... }

#[export]
use a::f;
```

- `#[import("module")]` on a `mod` names the Wasm module its imports come
  from. The module is otherwise ordinary: plain `pub`, `use`, file modules
  (`#[import("env")] mod env;`), and items that are not imports, such as
  typed wrappers next to the raw functions.
- `#[import]` on a bodiless `func`, a valueless `global` or a `memory`
  imports it under its own name; `#[import("Name")]` gives the host field
  name, replacing the `"Name":` prefix.
- `#[export]` on a function, global or memory exports it under its own
  name; `#[export("name")]` gives the external name. An item may carry
  several, one per exported name. `#[export] use a::f;` exports an item
  brought in with `use` (one name; no glob or group).

## Rules

- Only the root package's exports are taken into account, as today. wx has
  no concept of a library: a dependency may write `#[export]`, which is part
  of that package and takes effect whenever it is built as the root. It is
  neither warned about nor rejected.
- Every imported item carries `#[import]`. A bodiless function without it,
  in an import module or elsewhere, is a function missing its body (E2051).
- `#[import]` outside an `#[import("…")]` module is an error: the module's
  attribute is the one place the Wasm module name is written. A
  two-argument `#[import("env", "log")]` can come later if needed.
- Checking enforces what an import may write, where it reads that part, as
  for impl and trait members: no body or value, no generic parameters.
  Generic functions are not exported (an existing check).

## Why

- One kind of namespace (`mod`) and one marking mechanism. `#[import]` has
  the same shape as `#[intrinsic]`: a bodiless item provided from
  elsewhere, said where it is written.
- Removes `Item::Import`, `ImportEntry`, `ImportDeclaration`,
  `Item::Export`, `Item::ExportBlock`, `ExportEntry` and their parser,
  formatter, printer and LSP branches. The `import` and `export` keywords
  are freed.
- `ast::FunctionHeader` is then owned by `Item::Function` alone, so its
  fields can be inlined into the item.
- Rename gets simpler: an export or import without a name follows the
  item; `#[export("old")]` / `#[import("old")]` pins the external name.
- Errors such as "generic functions cannot be exported" point at the item
  rather than at a list entry elsewhere.

## Costs

- Each import needs `#[import]` and `pub`: about one line per entry (WASI
  Preview 1 has about 40 functions).
- Imports and exports are Wasm module sections; an attribute is less
  prominent than a keyword. `#[intrinsic]` is the precedent.
- No single place lists a module's interface. Tooling (`wx mcp` outline,
  LSP) could list exported and imported items instead.
- Attributes take only a bare word (`#[inline]`) or named arguments
  (`#[memory_limits{ … }]`) today; this needs a positional form,
  `#[import("…")]`.
- Migration: every import block and export item in core, examples, benches
  and tests; formatter export-block layout; LSP rename, which today
  preserves a host name by inserting `"old": `.
