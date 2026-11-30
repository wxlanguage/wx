# Package instantiation

Status: designed 2026-11-29. Stages 1–3 implemented; the rest open.

Packages take type and constant parameters and are instantiated like generic
code: the body is checked once against the parameters' bounds, and each
distinct argument list is one instance. Function parameters (`package func`)
are removed; a function, memory or global is passed as a type parameter
bounded by its resource trait.

## State before this change

- `package type`, `package const` and `package func` members can be declared
  in any module. They are collected into `PackageContract`
  (`tir/decls.rs`), a map keyed by name, so they have no order.
- `package "dep" as dep;` takes no arguments. Every alias of a package binds
  the same namespace; `PackageInstanceDecl` records the sites, but nothing
  tells them apart.
- Only core's `package func`s are ever supplied: `core_intrinsics`
  (`tir/lower.rs`) maps each one to an `Intrinsic` by name. Package types
  and constants are never supplied.
- An unsupplied member slips through checking: a `package type` resolves to
  `TypeIndex::ERROR`, so `wx check` reports no errors, and `wx build` then
  fails with E2085 bug diagnostics ("type with no MIR representation",
  "constant with no evaluated value").
- Primitives (`pub type i8;`) are a separate mechanism: bodiless aliases in
  core, recognized by name (`identity_of`, `tir/types.rs`). Unaffected.
- `core` is bound by `Declarations::build` directly in every package's root
  symbol table, so a local `type core` or `mod core` reports E2000 "defined
  multiple times", with a bogus previous-definition span at the top of
  core's `main.wx`.

## Declaring parameters

```wx
pub package type M: Memory where { Size = u32 };
package type Key: Ord;
pub package const CAPACITY: u32;
package const CHECKED: Bool;
```

- Members keep the `package type` / `package const` syntax and can still be
  declared in any module. Together they form one package-wide namespace;
  declaring a key twice across modules stays an error.
- `package type` takes trait bounds and equalities, like a generic type
  parameter. Every declared type has the one shape `name: bounds = value`,
  leaving out what another place gives: a type parameter's and a package
  type's value comes from the argument, an associated type's from the impl,
  and a type alias writes both (`type X: Ord = u32;`). A type alias stays
  transparent; its bounds are a claim about its value, proven where it is
  declared (implemented 2026-11-29). An impl's associated type parses bounds
  and reports them (E2120): the trait declares them.
- `package type` takes no generic parameters. `package type F<T>;` would be
  a higher-kinded parameter, which generics do not have either
  (`func x<T<U>>` is not supported). Reject it.
- A `package const` is a constant parameter of the package frame
  (`notes/constant-parameters.md`): typed by an integer primitive, `Bool`
  or `Char`. One typed by a `package type` (`package const Y: Key`) waits
  for that note's open question on constants whose type is not fixed.
- No defaults: a member still cannot have a body (E1017).
- `pub` controls only whether dependents can name the parameter
  (`foo::CAPACITY`, which reads the instance's argument). Every parameter
  can be supplied regardless of visibility.
- `package func` is removed.

## Instance sites

```wx
package "alloc" as alloc {
    M = heap,
    const CAPACITY = 64,
}
```

- Arguments are named, never positional: parameters are scattered across
  modules and have no declared order. Internally they map to fixed slots
  (for example in declaration-index order); the written order is irrelevant.
- The form without a block, `package "dep" as dep;`, instantiates a package
  without parameters. With a block, the item ends at `}` without `;`.
- The block is a named group (below): a type argument is `Name = Type`, a
  constant one `const NAME = value`, as in a `where` block. A kind mismatch
  is reported directly.
- Errors at the site: a missing argument, an unknown name, a duplicate, the
  wrong kind, an unproven bound, a constant of the wrong type. A missing
  argument is what fixes the silent-ERROR bug above.
- Argument expressions resolve and evaluate in the instantiator's scope and
  environment. They may name the instantiator's own rigid parameters
  (`T = package::X`), so instances nest by substitution. Bounds are
  proven in the instantiator's environment.
- An untyped constant (`const Y = 8`) takes its type from the parameter's
  declaration.
- The root package cannot declare parameters: nothing supplies them.
  Constant arguments for the root from `wx.json` (build configuration) are a
  possible later extension.

### Named argument groups

Decided 2026-11-29, for package sites now and for named generic arguments
of ordinary items later.

```text
named-group := "{" entry ("," entry)* "}"
entry       := Name "=" type                     // a type parameter
             | "const" NAME "=" const-argument   // a constant parameter
```

- The entries are a `where` block's equalities (`AssocBinding`), without
  its `:` bound entries: braces of `Name = ...` bind names at the type
  level. Value-level named lists bind with `:`.
- `const` marks the name, as in `where`, so the value is read as a constant
  without a second marker. Positional arguments keep their own rule (a
  literal, or `const PATH`).
- Positional and named arguments never mix in one list, as with calls.
- **A named group directly follows what it applies to:** a named call
  `f{ x: a }`, `continue { .. }`, `where { .. }`, a package site's block.
  In type positions a brace after a type is already taken (`-> T { body }`,
  `impl T { .. }`), so there the group goes inside the generic brackets:
  `Vec<{ T = u32 }>`, `size_of::<{ T = Pair, Mem = heap }>()`.
- Named calls stay `f{ .. }`, not `f({ .. })`. A call is a callee followed
  by a list value, the tuple `( .. )` or the named list `{ .. }`; `<..>`
  is not a list value but the marker that type arguments follow, and the
  named group sits inside it only because types have no free delimiter.
  `f({ .. })` would make record construction (`Roll{ count: 1 }`, most
  named calls) and `#[memory_limits{ .. }]` heavier everywhere to remove an
  exception that only types need.
- Packages are named-only, like record constructors: their parameters have
  no declared order. Ordinary generic items can later accept a named group
  where today only a positional list is accepted; their parameter names
  then become part of their API.

### Cycles between argument lists

The package graph is a DAG, but two instances in one package can still
depend on each other through their arguments:

```wx
package "a" as a { T = b::X }
package "b" as b { U = a::Y }
```

Resolving either instance needs the other's key. `package "a" as a { T = a::Foo }`
is the same cycle on one site (an infinite type). Resolving
instance arguments needs cycle detection, reported at the sites.

## Identity: applicative instances

An instance is `(PackageId, args)`, `args` being the interned argument list
in slot order. Two sites with the same package and equal arguments name the
same instance, whatever their aliases or modules. A package without
parameters has empty `args`, so it has exactly one instance with no special
case.

Every item in a package carries its instance: `foo::Vec` is
`Vec[foo{M = heap, CAPACITY = 64}]`. This holds even for an item that names
no parameter. Whether an item uses a parameter must not decide identity:
"uses" is transitive through bodies and initializers, so editing a private
function body could change whether two instances share a memory or a global.

- Types are per instance. `a::Point` and `b::Point` are distinct when the
  arguments differ.
- Stateful resources (memories, globals, static data and each memory's
  `DATA_END`) are per instance: one copy per distinct argument list, shared
  by every site with equal arguments. Separate state for equal arguments is
  had by passing the resource in as a parameter.
- Functions are per instance in meaning. Codegen may later merge instances
  whose bodies come out identical; that is an optimization, not semantics.
- Host imports need no rule. Wasm lets one module/name pair import items of
  different signatures, so an instance's imports are just more imports;
  merging identical ones is optional.

Diamonds are where applicative identity matters: `app → b → foo{X = u32}`
and `app → foo{X = u32}` produce interchangeable types. Dependency dedup
must keep a single `PackageId` for the physical package.

## `package` names the current instance

Inside a package, `package` is the instance being defined: each parameter
filled with itself, `foo{X = X, Y = Y}`. It is not a parameter. It is like
`Self` inside `impl<T> Foo<T>`, which is `Foo<T>`: built from the
parameters, adding no freedom of its own. The body is checked against it as
a rigid instance, like `Self` in a trait.

- A package has no manifest key to itself, so it can only ever name its
  current instance. This rules out polymorphic recursion across instances,
  which monomorphization could not finish. State it as a rule.
- An instance site and `package` are distinct items producing the same kind
  of binding: a namespace plus an instance.
- `pub use package as me;` re-exports the current instance. Reached through
  an alias it substitutes that alias's instance like any item: given
  `package "foo" as foo { X = u32 }`, `foo::me::Vec` is `foo::Vec`.

## Checking model

Each package body is checked once, generically, like a generic function
body. Errors in a library surface in the library, not at its instantiation
sites.

- A parameterized package gets a root generic frame owned by the package
  (`GenericFrameOwner::Package`). Every frame chain of an item in the package
  is rooted in it, so every local item implicitly takes all the package's
  parameters. `FunctionInstance.args`, type interning and type equality need
  no new mechanism.
- Inside the package, parameters are rigid placeholders, and projections on
  them (`M::Size`) stay abstract until substitution.
- Coherence: impls keep a deterministic key from item identity. Impls on a
  parameter (`impl Display for T`) are already rejected, since a parameter
  is substituted later and has no identity. A local trait or type carries
  the instance, so `impl LocalTrait for i32` in two instances implements
  two distinct traits and does not overlap.

### Ownership prerequisite (2026-11-30)

A written trait impl must be in the package defining either its trait or
its target's outer constructor. Imports and re-exports do not change
ownership, and a local argument under a foreign constructor does not make
that constructor local. Inherent impls continue to require a local target.
This ownership check is independent of package instantiation; shallow
one-impl-per-trait-and-head uniqueness is unchanged.

For instantiation, full package arguments distinguish applied trait and
type identities, while shallow lookup selects the source impl declaration.
The selected impl's enclosing arguments must then match those identities.
At least one side is local by the ownership rule, anchoring the impl's
package substitution; no foreign-trait/foreign-type impl can depend on an
otherwise unidentifiable enclosing instance. Instance-aware references and
matching remain to be implemented.

## Name resolution carries the instance

The largest structural change. A path through an alias, `use dep::Foo`, a
glob and a re-export resolve to the item plus the instance it was reached
through.

- Bindings record the `PackageInstanceIdx` (or the current instance), not
  the arguments. Decls and imports stay item-level; arguments are resolved
  in signatures, which is where types are resolved anyway.
- A path through an alias substitutes the alias's instance into what it
  reaches; through a re-export, instances compose by substitution.
- Prelude lookups resolve into core's single instance.

## Item values: `SELF`

A generic body holding only the type `F: Function<...>` must be able to
produce its value: `Call::call`, `Global::get` and `GlobalMut::set` take
`self`.

```wx
pub trait Function: Call {
    const SELF: Self;
}
pub trait Global: StackValue {
    const SELF: Self;
    ...
}
pub trait Memory: StackValue {
    const SELF: Self;
    ...
}
```

Each item trait declares `SELF`, and the synthesized impl for each item
supplies it; `GlobalMut` inherits it from `Global`. No separate trait: the
resource traits are already implemented exactly by the items. `SELF`
cannot live on `Call`, which non-item callables such as a funcref can
implement. With it, a function parameter is
`package type F: Function<Args = (i32,), Result = i32>`, called as
`F::SELF.call(...)`, and a memory parameter is `package type M: Memory`.

## Core

Core is an ordinary package with no parameters and two roles: it is an
implicit dependency of every package (key `"core"`), and it provides the
language items (primitives, the resource and operator traits, intrinsics).

- Core must declare no parameters, checked, including in a
  `"type": "core"` replacement. This is what gives the prelude a well-defined
  instance: the prelude has no site to take arguments from. If target
  configuration (pointer width) ever arrives, the compiler would supply the
  arguments for core's one instance from the build profile.
- The compiler no longer "instantiates core"; drop that framing from
  `lower.rs` and `is_core_package_function`.
- Core re-exports itself: `pub use package as core;` in `core/main.wx`.
  Core's root namespace is the prelude, so `core` is found below local
  items in every package. A local `type core` or `mod core` shadows it.
  Remove the hard-coded `core` binding from `Declarations::build`, and with
  it the E2000 collision and its bogus span.
- Shadowing is consistent everywhere, `use` paths included: local wins, no
  ambiguity error (unlike Rust's E0659). The way back to core after
  shadowing is `package "core" as kernel;`, which already works and names
  the same instance. No `::core` syntax.
- A replacement core writes `pub use package as core;` itself, if it wants
  `core` in the prelude.
- `core::core::core::i32` is legal and harmless. Diagnostics, hover and the
  MCP server print canonical paths, not the re-export chain.

### Intrinsics

Core's intrinsics become bodiless functions marked with an attribute:

```wx
#[intrinsic]
pub func i32_add(a: i32, b: i32) -> i32;
```

- `#[intrinsic]` is allowed only in a core package, and only on a bodiless
  `func`. A bodiless `func` without it keeps meaning an import-block
  declaration (`Item::FunctionDeclaration`).
- The intrinsic is still selected by name (`Intrinsic::from_core_name`); an
  unknown name in core is an invariant failure, as now.
- Generic intrinsics (`transmute`, `size_of`, `align_of`) keep their generic
  parameters.
- They live in `core::intrinsics` (`core/intrinsics.wx`); core's root
  reaches them through a private `use intrinsics::*;`, which does not enter
  the prelude. Before, all of them were `pub` in core's root, the prelude.
- The root re-exports exactly those with no other surface: `trap`,
  `transmute`, `size_of`, `align_of`, `memory_copy`, `memory_fill` and the
  width conversions `i64_extend_i32`, `u64_extend_u32`, `i32_wrap_i64`.
  Every other one is reached through an operator or a trait method.
- `intrinsics` itself is a prelude name, as `core` is; a local one shadows
  it.

## Lowering

- Every function in a parameterized package gains the package arguments in
  `FunctionInstance.args` (they are its root frame's).
- Tables indexed by the bare source item become keyed by `(item, args)`:
  `global_ids`, `memory_ids`, static data per memory instance, and the
  synthesized `Memory`/`Global`/`Call`/`Function` impls.
- Constant evaluation (global initializers, consts reading a `package
  const`) runs under the instance's substitution (`eval::Instance`).
- Exports come only from the root, which has no parameters, so they need no
  instance.

## Tooling

- Formatter: the `{ ... }` argument block on instance sites.
- LSP and MCP: hover, completion and go-to-definition through instances;
  printing an instance type, relative to the viewer's alias (`alloc::Vec`)
  and otherwise spelled out (`alloc{M = heap, CAPACITY = 64}::Vec`).
- wx-lint: an unused package parameter.

## Staging

1. Intrinsics: add `#[intrinsic]`, convert core's `package func`s, move
   them into `core::intrinsics`, remove `package func` from the parser, AST
   and `PackageMemberItem`. Update core uses and examples.
2. Core binding: `pub use package as core;`, remove the decls binding, add
   a test that a local `core` shadows the prelude.
3. `const SELF: Self` on `Function`, `Global` and `Memory`, supplied by
   each synthesized item impl.
4. Parameter declarations: bounds on `package type`, reject generic
   parameters, the package root frame, rigid checking of bodies.
5. Instance sites: the argument block, argument checking, the diagnostics,
   cycle detection.
6. Resolution through instances: bindings carry the instance; substitution
   through aliases, `use`, globs and re-exports.
7. Lowering per instance: keyed resource tables, per-instance constant
   evaluation, execution tests for distinct and shared state.
8. Formatter, LSP, MCP and lint support.

Stages 1–3 are independent of instantiation and can land first.

Before stage 4, type aliases and associated types become one declaration
(`type-declarations.md`), so a package type's removal from the alias table
lands on the unified one.
