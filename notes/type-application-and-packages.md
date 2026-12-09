# Named type application and packages as types

Status as of 2026-12-09: **planned**. Step 0 is implemented (uncommitted at
the time of writing); everything after it is open. Each step below can be
done and committed on its own.

## The design

Three syntaxes after a type's name, each with one meaning:

| syntax | meaning | entries | where |
|---|---|---|---|
| `Box<u32>` | positional application of parameters | types, in order | types only |
| `Box::<T = u32>` | named application of parameters | `Name = Type` only | types and expressions |
| `Memory::{ Size = u32 }` | constraints on members | `Name = Type`, `Name: Bound`, `const N: T` | bounds |

`<…>` and `::<…>` give values to what the user chooses: a type's or a
function's parameters, its inputs. `::{…}` constrains what an impl decides:
a trait's associated items, its outputs. The two never share a group, so a
generic trait's parameters and its associated items stay apart:
`Add<u32>::{ Output = u32 }`, in that order (path, application, member
group).

A package is a type: `package("name")` is the type of a dependency, by its
name in `wx.json`.

```wx
type myrmic = package("myrmic")::<M = heap>;
type sha256 = package("sha256");

use myrmic::{Tap, Outlet};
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

A package parameter (`pub package type M: Memory::{ Size = u32 };`) is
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

Bounds write `Memory::{ Size = u32 }` instead of `Memory where { … }`.
`where` is left for the item-level `where (…)` clause.

### Step 1: named application, beside the positional turbofish

Parse `::<Name = Type>` in types and expressions, and resolve each entry
by the parameter's name. Report:
- an unknown name;
- a name given twice;
- a list mixing named and positional entries;
- in an expression, a member group or a member's name written where a
  parameter is meant, saying which syntax that kind of name takes.

In a type, every parameter must be given, as with the positional form
today.

Positional `::<A, B>` keeps working in expressions, so nothing has to
move yet.

### Step 2: migrate expressions to the named form, then remove positional `::<…>`

About 311 turbofish uses in `.wx` sources (171 of them `transmute`, then
allocator calls such as `allocate_slice_uninit::<u8>`), plus test
strings. The parameter names come from the callee's signature, so the
rewrite needs checking: a code action or a one-off tool built on the
checker, not a regex. Then positional `::<…>` in an expression becomes a
syntax error that points to the named form.

Worth weighing first: single-parameter calls get longer
(`size_of::<T = u32>()`). Look at how `size_of`, `align_of` and `cast`
read across core before committing to it.

### Step 3: `package("name")` as a type

A type expression naming a dependency's package. `type x =
package("x");` replaces `package "x" as x;` for packages without
parameters, and paths through the alias (`x::Item`) reach the package's
members. The `package "x" as y` item stays until step 4 for parameterized
packages.

### Step 4: package parameters by application

`package("x")::<M = heap>` replaces `package "x" as x { M = heap }`, and
the `package "…" as …` item goes away. This depends on the package
instance work in `notes/package-instance-identity.md` and
`notes/package-instantiation.md`: applied identity and routes.

A package with parameters and no application (`package("m")` alone) is
an error until parameters can have defaults (see step 5).

### Step 5: package parameter defaults

`package type T = U;` and `package const N: T = v;` parse, keep their
body, and are reported as not supported yet (`Unsupported`, E2085),
replacing `PackageMemberHasBody` (E1017). Once supported, a default lets
the application leave that parameter out, and lets a package whose
parameters all have defaults be named without an application.

## Related plans

- The item-level `where (…)` clause, after every item header (`func f<T>()
  where (T: Trait)`, `struct Pair<T>(a: T, b: T) where (T: Eq);`). It
  replaces core's `<Self: …>` workaround in methods.
- `notes/imports-and-exports-as-attributes.md`: import blocks and export
  items as `#[import]` / `#[export]` attributes. Deferred.
- Generic traits (`notes/generic-traits.md`): their parameters take `<…>`
  or `::<…>`, their associated items take `::{ … }`.
