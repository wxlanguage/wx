# Package instance identity and the route representation

Status: **proposal** (2026-11-30). The smallest representation that carries
package applications from a written name to a semantic reference, without
cloning namespaces or interning applications. Complements
`package-instantiation.md` (semantics) and `generic-traits.md` (applied
trait arguments). Settles "Next Move" steps 1–3 and scopes step 4.

## The invariant: two layers, one rule

A name is resolved twice, at two layers that must never be confused:

- **Source identity** — `ItemLoc` (a row in a namespace), plus a *route* of
  hops that says how the name got there. This is all `decls.rs`, import
  resolution, and `Reference`/`Binding` ever store. It contains **no
  resolved arguments**.
- **Applied identity** — `(ItemLoc, TypeList)`, the captured package
  arguments in slot order as a flat, interned type list. This is what a
  `Type`, a `TraitClause`, and every coherence/proof key carry. Equal
  arguments ⇒ equal identity (applicative), for free, because `TypeList`
  equality is structural.

The one rule that makes the layering work: **only the semantic layer
computes applications; the source layer only records *which sites and
imports a name crossed*, enough to recompute the application later.**

- No per-application namespace (`entered_by` still returns the package's
  one namespace).
- No package-application interner (an applied identity is `(ItemLoc,
  TypeList)` in place; `TypeList` is already interned by the type arena).
- No checked argument lists in `decls.rs` or `imports.rs`.

## Source layer — the only change is the site record

### `PackageInstanceDecl` gains an unresolved argument block

```rust
pub struct PackageInstanceDecl {
    pub loc: ItemLoc,
    pub package_name: Spanned<SymbolU32>,
    pub package: Option<PackageId>,
    /// The `{ M = heap, const CAPACITY = 64 }` block, if written. A
    /// reference into the AST, never resolved or checked here.
    pub arg_block: Option<ast::NamedGroupId>,
}
```

The block is *resolved* once, in Phase 2, in the site's scope (it may name
the instantiator's rigid parameters), and the result is memoized in
`Semantics` beside the other signature tables — never in `decls`:

```rust
// in Semantics, parallel to functions/structs/...:
pub package_instance_args: Vec<Option<TypeList>>,  // indexed by PackageInstanceIdx
```

A site with no block (a parameterless package) memoizes `TypeList::EMPTY`.

### `Binding`, `BindingTarget`, `Reference`, `Route` stay source-only

`Route::{Direct, Import(UseItemIndex)}` and `BindingSource::{Definition,
Import(UseItemIndex)}` are unchanged. The existing first-`UseItemIndex`
provenance **is sufficient**, because:

- a named import's `UseItemDecl` retains its unresolved path
  (`prefix: UsePathIndex` + `name`), and `use_paths` retains the segments;
- a glob retains `GlobImport { use_item, namespace }`;
- a `PackageInstanceDecl` retains its site (and now its block).

Each of these can be walked again to find the next hop, exactly as
`indirect_lookup` already walks globs. A new provenance-descriptor arena is
**not** needed.

## Recovering the application: the site chain and its fold

A reference's route is a **site chain** — the package instances the name
crossed, outermost first. Two entry points produce it, both ending in one
fold:

1. **A qualified path** (`a::sub::Vec`) walks its own segments in
   `paths.rs`. `PathWalk` gains `instances: SmallVec<[PackageInstanceIdx;
   4]>`, accumulated whenever a segment resolves to
   `DeclKind::PackageInstance`. `resolve_path` returns the chain by value
   (it is not stored on `Reference`).
2. **An unqualified import** (`Vec` reached through `use a::*;` or `pub use
   inner::Box as Item;`) has `Route::Import(UseItemIndex)`. Recovery
   re-walks: read the `use` item's path, look each segment up in its target
   namespace (the same walk `imports.rs` already does), and record each
   `PackageInstance` hop. `SmallVec<[PackageInstanceIdx; 4]>` scratch.

Both feed one fold, `recover_application(chain) -> Option<TypeList>`:

```text
args = identity_args(F_own)                       // the item's own package frame
for site in chain.rev():                          // innermost site first
    site_args = package_instance_args[site]       // memoized TypeList, in
                                                  // the *enclosing* package's env
    args = substitute(site_args, F_enclosing -> args)
```

Each step substitutes the enclosing package's frame by the outer site's
arguments. The result is a `TypeList` in the reference's own environment:
it may still contain the enclosing item's `GenericParam`s, which the
existing `Substitution` machinery replaces when that item is instantiated.
No new substitution mechanism is introduced — `TypeInterner::substitute`
over a `Substitution { frame: F_enclosing, args }` already does this.

`chain` is empty (or every hop resolves to `identity_args(F_own)`) for a
name written *inside* its own package: the "current instance" is just the
package frame's identity arguments, which is why a package's own items need
no site record at all.

### The re-export example, end to end

```
// wrapper package, parameter frame F_w = { X }
package type X: StackValue;
mod inner {
    package "lib" as lib { T = X };        // site s, args reference F_w::X
    pub use lib::Box as Box;               // inner::Box => lib{T = X}::Box
}
pub use inner::Box as Item;                // W
```

A reference to `Item` resolves to source `Box` in `lib`, route
`Import(W)`. Recovery re-walks `W` → `inner::Box` → `lib` (site `s`),
yielding `chain = [s]`. The fold produces `lib{T = X}::Box`, where `X` is
`F_w`'s parameter. Applying wrapper with `X = u32` substitutes `F_w` and
yields `lib{T = u32}::Box` — wrapper's argument is substituted *into the
recovered application*, never applied blindly to `Box`. This is the case the
existing `Route` must preserve, and it does, because the `use` path is
retained un-resolved.

## Applied layer — frames and types

### `GenericFrameOwner::Package` and the package root frame

`GenericFrameOwner` gains `Package(PackageId)`. A parameterized package
`foo` gets a root frame `F_foo` (owned by `Package(foo)`, parented at
`ROOT`) holding its parameters in fixed slot order. Every frame chain of an
item in `foo` is parented at `F_foo` instead of `ROOT`, so the existing
parent-first `flat_slot`/`identity_args` machinery already prefixes captured
package arguments ahead of each item's own — **no change to
`Type::Struct`, `Type::Function`, or `Type::ConstRef`, which already carry
the full chain's flat arguments.**

The package-wide slot map (name → slot) is one table per package, recorded
in the prescan, independent of lexical visibility:

```rust
// in Declarations, replacing `package_members: Vec<FxHashMap<..>>`
pub package_params: Vec<Vec<PackageParam>>,   // indexed by PackageId
pub struct PackageParam { name: SymbolU32, kind: ParamKind, loc: ItemLoc }
```

Slot order is prescan order (deterministic). Written argument blocks map
their named entries to slots; a duplicate, missing, or unknown name is
diagnosed at the site (stage 5).

### `package type` / `package const` leave the alias and const tables

Today `package type` is scanned as a bodyless `TypeAlias` (`crate_member =
true`, `signatures.rs:3035`) and `package const` as a `Const` with
`GenericFrameIdx::ROOT` (`signatures.rs:3143`). With the frame in place,
each becomes a `GenericParamDecl` on `F_foo`:

- `package type M: Memory where { Size = u32 }` → `ParamKind::Type`, its
  bounds as clauses on `F_foo`'s assumption env (a type parameter's bounds,
  exactly).
- `package const CAPACITY: u32` → `ParamKind::Const { ty }`.

This is the landing point for `type-declarations.md`'s unified alias, and
stage 4 of the staging list. `package func` is already removed.

### `Type::Enum`, `Type::Memory`, `Type::Global` gain `type_args`

Enums, memories, and globals have no own type parameters, but each instance
still captures the package arguments, so their `Type` variants gain a
`type_args: TypeList` alongside the source id, matching
`Struct`/`Function`/`ConstRef`:

```rust
Enum { enum_index: EnumIdx, type_args: TypeList },
Memory { memory_index: MemoryIdx, type_args: TypeList },
Global { global_index: GlobalIdx, type_args: TypeList },
```

`TypeInterner` gains `intern_enum`/`intern_memory`/`intern_global` (parallel
to `intern_struct`), and `split_list`, `substitute`, `meet`, `learn`,
`match_pattern`, and `flags_of` learn the three list-bearing variants. The
pre-interned `BOOL` (`TypeIndex::BOOL`) becomes `Enum { bool, EMPTY }`;
`CHAR` is already `Struct { char, EMPTY }`.

`ImplTarget::from_type`/`of_declaration` are **unchanged**: they read the
outer constructor (the source id), deliberately ignoring `type_args`, so a
head key still selects by source declaration and full-argument matching
distinguishes instances afterward (the ownership prerequisite).

## Applied trait identity

A written trait has no type parameters of its own, so its applied identity
is `(TraitIdx, TypeList)` — the source trait plus the captured package
arguments of the instance it was reached through. Everywhere a bare
`TraitIdx` *identifies* a trait for coherence, proof, or normalization it
becomes this pair; shallow *selection* (the head key) stays a bare
`TraitIdx`:

- **`TraitClause`** (`clauses/mod.rs:129`) gains `args: TypeList`. The
  clause's `subject`/`trait_index` pair becomes a full applied trait.
  `Clause::states_same` (`:174`) compares `args` too.
- **`TraitScopes`** (`trait_scopes.rs`) runs carry `(TraitIdx, TypeList)`
  instead of `TraitIdx`. Member discovery still dedups by source name; the
  `args` come from the binding's route, so a member reached through
  `a::Trait` knows it is `a`'s application.
- **Impl dispatch** (`impls.rs`) selects the source impl by head (unchanged),
  then recovers the impl's enclosing package arguments from the impl's own
  package (legal, because ownership guarantees the impl is local to its
  trait or target) and requires them to match the applied trait's `args`.

Normalization (`clauses/normalization.rs`) keeps working on fully applied
identities: an impl in `foo{X = u32}` never reduces a clause on
`foo{X = u64}`. The boundary is that `Type::Alias` (a projection) still
stores only its base `[base]`; the trait's captured arguments live on the
clause, not re-encoded in the projection, so `TypeInterner::projection`'s
`args[0]` stays the base.

## `Self` is not flat slot zero — audit

The parent-first machinery already keeps this correct once a package frame
exists, but every place that *reads* `Self` by position must be checked:

| Site | Reads | Verdict |
| --- | --- | --- |
| `resolutions.rs:766` `written_supertraits` | `param_types(frame)[0]` | safe — `param_types` strips the parent prefix |
| `types.rs:913` `projection` | `list(args)[0]` as base | safe — projection stores `[base]`, not the trait's chain |
| `types.rs:561` `match_impl_target` | fills the impl frame's flat chain | correct and *needed*: the impl's package slots must match the subject's |
| `Type::Function` doc "applied to `Self` first" | comment | update: flat args are `[package…, Self]` |
| `signatures.rs:3164` trait `Self` frame | pushed at `param_index 0` | safe — `flat_slot`/`parent_count` place it after the package frame |

No code path hardcodes "Self is argument zero"; the mechanism is
parent-count-based throughout.

## What this does not introduce

- No per-application namespace, and no cloning of namespaces.
- No package-application interner — applied identities are `(ItemLoc,
  TypeList)`/`(TraitIdx, TypeList)` and reuse the type interner's lists.
- No new provenance arena — `Route::Import(UseItemIndex)` plus the retained
  `use` paths and `PackageInstanceDecl` sites suffice; recovery is a query.
- No bitsets or cached glob closures (the `NameExplorer` and the recovery
  fold are iterative scratch-buffer walks).

## Staging and tests

1. `GenericFrameOwner::Package`; `Type::Enum`/`Memory`/`Global` `type_args`
   and interner updates (with a `Self`-slot regression for a
   parameterized-package trait).
2. `PackageInstanceDecl.arg_block`, the site-chain accumulation in
   `paths.rs`, and `recover_application` (the fold), memoized in
   `Semantics`.
3. Applied `TraitClause`/`TraitScopes`/dispatch args and the normalization
   boundary, with an execution test that two applications of one package
   produce distinct memories/globals and equal applications share them.
4. The re-export example as a regression: `wrapper{X = u32}::Item` yields
   `lib{T = u32}::Box`, not wrapper's args applied to `Box`.
5. `package type`/`package const` as frame parameters (stage 4), once
   `type-declarations.md` has unified the alias table.
