# Named type application and packages as types

Status as of 2026-12-09: steps 0 to 5 are implemented. Each step below
can be done and committed on its own.

## The design

Three syntaxes after a type's name, each with one meaning:

| syntax | meaning | entries | where |
|---|---|---|---|
| `Box<u32>` | positional application of parameters | types, in order | types only |
| `Box::<T = u32>` | named application of parameters | `Name = Type` only | types and expressions |
| `Memory::{ Size == u32 }` | constraints on members | `Name == Type`, `Name: Bound`, `const N: T` | bounds |

`<…>` and `::<…>` give values to what the user chooses: a type's or a
function's parameters, its inputs. `::{…}` constrains what an impl decides:
a trait's associated items, its outputs. The two never share a group, so a
generic trait's parameters and its associated items stay apart:
`Add<u32>::{ Output == u32 }`, in that order (path, application, member
group).

A package dependency is reached through `package("name")` at the root of a
`use` tree, by its name in `wx.json`:

```wx
use package("myrmic")::<M = heap> as myrmic;
use package("sha256") as sha256;

use myrmic::{Tap, Outlet};
// or directly:
use package("myrmic")::<M = heap>::{Tap, Outlet};
```

### Compared with the value side

Values mark positional and named arguments by the argument list's
brackets; the call itself is the same:

| | positional | named |
|---|---|---|
| value call | `f(a, b)` | `f{ x: a, y: b }` |
| type application | `Box<u32>` | `Box::<T = u32>` |

Two differences are forced, not chosen:

- **The marker.** Values mark the named form with braces. Types cannot:
  `::{ }` already means member constraints. So types mark it with `::`
  before the angle brackets.
- **The separator.** Values write `x: a`; types write `T = u32`, because
  `:` in types always means "satisfies a bound" (`Size: SizeExt`).

One difference is deliberate: an expression takes only the named form,
`Vec::<T = u32>::new()`, while a value call takes both. An explicit type
argument in a body states what inference cannot decide; naming the
parameter says which one, and lets the others stay inferred without `_`
placeholders (`transmute::<_, i32>` becomes `transmute::<U = i32>`).

### Why `package("name")`

It computes a type from a name rather than applying a type's parameters,
so it is spelled differently from `<…>`, which always means application.
The parentheses enclose the string, so `package("myrmic")::<M = heap>`
reads cleanly. The precedent is Zig's `@import("std")`, which returns a
package's namespace type, and it matches the attribute form planned in
`imports-and-exports-as-attributes.md` (`#[import("env")]`).

`package` then has three uses, told apart by the next token: `package(`
(the type of a package), `package::` (a path from the current package's
root) and `package type`/`package const` (a package parameter).

A package parameter (`pub package type M: Memory::{ Size == u32 };`) is
declared like an associated type, but it is an input: whoever names the
package chooses it. So it is given by application, `::<M = heap>`, not
constrained with `::{ }`. A package has no positional parameters, so it
takes only the named form.

## Rules

- In a type, either form; in an expression, only `::<Name = Type>`.
- A list is positional or named, never both.
- A named list gives each parameter at most once, by a name the item
  declares. In an expression, a parameter left out is inferred.
- Generic parameter names are part of an item's interface: a call that
  names one breaks if it is renamed.
- Package identity is applicative: `package("m")::<M = heap>` written
  twice is one instance, as `notes/package-instance-identity.md` already
  defines (equal arguments, equal identity).

## Steps

### Step 0: `Trait::{ … }` for member constraints (done)

Bounds write `Memory::{ Size == u32 }` instead of `Memory where { … }`.
`where` is left for the item-level `where (…)` clause.

### Step 1: named application (done)

`::<Name = Type>` in types and expressions, bound to parameters by name,
with a shorthand: `::<T>` names `T` by the type `T`. The AST keeps a
list's values and labels in two lists at the same index
(`ast::TypeArgs`); a shorthand's value is an identifier over its label's
span. Value-side named lists (`f{ x: 1, y }`) use the same layout.
Reported: an unknown name, a name given twice, and in a type, a
parameter left out.

### Step 2: expressions write only named lists (done)

Positional `::<…>` is gone from expressions; `::<` there reads a named
list, like `::<` in a type. In an expression every parameter left out is
inferred, including those of a type segment
(`RawPtr::<T = u8>::from_addr`) and of a generic alias named without
arguments. Core, the examples, the benches and the test sources were
migrated once by a throwaway checker-driven rewrite (dropping `_`
entries), and arguments the call's values would give were then dropped,
so `transmute` calls name only `Into` unless `From` is needed.
`transmute`'s parameters are `From` and `Into`, to read at the call.

### Step 3: `use package("name")` (done)

`package("name")` as the root of a `use` tree (`use package("x") as x;`,
`use package("x")::Item;`, `use package("x")::{A, B};`,
`use package("x")::*;`). Replaces `package "x" as x;` for packages without
parameters; `use` stays in the declaration/import layer without resolving
type alias bodies, and mirrors `pub use package as core;`. The
`package "x" as y` item stays until step 4 for parameterized packages.

### Step 4: package parameters by application (done)

`use package("x")::<M = heap> as x;` (and `::<…>::{…}`) replaces
`package "x" as x { M = heap }`, and the `package "…" as …` item goes away.
Application happens at the `package("…")` root so other `use` path segments
do not take type arguments. Package arguments are explicit (never inferred,
to avoid silently duplicating stateful Wasm instances).

A package with parameters and no application (`use package("m") as m;`) is
an error until parameters can have defaults (see step 5).

### Step 5: package parameter defaults (done)

`package type T = U;` and `package const N: T = v;` parse, keep their
default, and replace `PackageMemberHasBody` (E1017). A default lets an
application leave that parameter out, and lets a package whose parameters
all have defaults be named without `::<…>` (sharing applicative identity
with an explicit application supplying the same values). Defaults may
reference sibling package parameters; cyclic defaults are reported as
`CyclicPackageInstance` (E2125).

## Related plans

- The item-level `where (…)` clause, after every item header (`func f<T>()
  where (T: Trait)`, `struct Pair<T>(a: T, b: T) where (T: Eq);`). It
  replaced core's `<Self: …>` workaround in methods; see
  `notes/where-clauses.md`.
- `notes/imports-and-exports-as-attributes.md`: import blocks and export
  items as `#[import]` / `#[export]` attributes. Deferred.
- Generic traits (`notes/generic-traits.md`): their parameters take `<…>`
  or `::<…>`, their associated items take `::{ … }`.
