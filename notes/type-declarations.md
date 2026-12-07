# Type declarations: aliases and projections as one item

Status: designed 2026-11-29. Steps 1–3 implemented; steps 1 and 2 together,
as one index needs one signature table. Lands before stage 4 of
`package-instantiation.md`, and gives `inherent-associated-types.md` its
storage. Step 4, lazy free and inherent aliases, is not scheduled
(2026-12-06, see "Steps"): free and inherent aliases are expanded where
written, so only a trait's declaration is interned as `Type::Alias`, and
"Every alias is interned" below describes a form not adopted.

## The problem

A declared type is one shape, `name: bounds = value`, each place writing the
part the others leave out (`package-instantiation.md`, "Declaring
parameters"):

| Declaration | Bounds | Value |
|---|---|---|
| `type X: Ord = u32;` (free alias) | a claim, proven where it is declared | written |
| `trait T { type A: Ord; }` | assumptions on the projection, obligations on impls | from each impl |
| `impl T for S { type A = u32; }` | rejected (E2120) | written |
| `impl S { type P = heap::&S; }` (planned) | none | written |
| `type i32;` in core (primitive) | none | intrinsic identity |

The compiler models it as two unrelated items:

- `TypeAliasDecl { loc }` with `TypeAliasSignature { generic_params,
  target, claimed }`, expanded where it is named (`signatures.rs`, the
  `DeclKind::TypeAlias` arm of type path resolution) and never interned.
- `AssocTypeDecl { loc, owner: MemberOwner }` with `AssocTypeSignature
  { declared_clauses, clauses, value }`; a trait's declaration is interned
  as `Type::TypeProjection { trait_index, assoc_type_index, base }`.

`AssocTypeDecl::owner` reuses `MemberOwner`, whose `Free` and
`InherentImpl` it documents as impossible. `inherent-associated-types.md`
planned an impl-owned type alias as a third arrangement, a `TypeAliasIdx`
with an impl owner beside `AssocTypeIdx` for the trait's.

Constants already have the uniform model. Free, trait and impl constants
are one `ConstDecl { loc, owner: MemberOwner }`, and a constant in a type is
`Type::ConstRef { constant, type_args }`, its arguments "an impl's, then its
own, or `[Self]` for a trait's declaration". The solver's `normalize_const`
replaces it by what it means: a free constant by its value, a trait's by
the one its `Self` selects, and an abstract `Self` leaves it as is. Types
should work the same way.

## The model

A type declaration (an alias) is an item applied to arguments, and its owner decides
how it is replaced by its meaning:

```text
AliasDecl { loc, owner: MemberOwner }

Type::Alias { alias: AliasIdx, args: TypeList }
```

The arguments follow `ConstRef`'s layout: the owner's, then the
declaration's own.

| Owner | `args` | Replaced by |
|---|---|---|
| `Free` | its own parameters | its value, the arguments substituted |
| `Trait` | `[Self]` | the value of the impl that `Self` selects; abstract for a rigid `Self` |
| `TraitImpl` | the impl's | its value; never named directly, it is what selection finds |
| `InherentImpl` | the impl's | its value, the impl's arguments substituted |

A projection's base is not a separate concept: it is `args[0]`, the trait's
`Self` (input 0 of the trait, as `generic-traits.md` describes a trait). A
free alias has no `Self`, only its own parameters. The trait is the
declaration's owner, so `trait_index` is not stored. When generic traits
or generic associated types arrive, their arguments extend `args` after
`Self`, in the order `generic-associated-types.md` already plans for a
member's flat arguments (`[Self, own…]`).

### Every alias is interned

Every alias use interns `Type::Alias`, and normalization replaces it by what
its owner says. One representation, one place where meaning is computed,
and types keep the name they were written with, for diagnostics and hover.

What separates the owners is what replacing needs:

- **A trait's declaration needs the environment.** Its `Self` may be an
  inference variable, or a rigid parameter no impl will ever answer, so it
  can stay abstract: normalized by the solver, as `TypeProjection` is now.
- **The others need only their own declaration and arguments.** A free
  alias's value is fixed by the alias; an inherent member's impl is a
  lookup, since names are unique per head (`inherent-associated-types.md`,
  "What wx already has"). They always reduce, never stay abstract, and need
  no assumption env.

Generic parameters do not block replacing a free or inherent alias:
substituting `args` into the value is structural, whether the arguments
are concrete, rigid parameters or inference variables (`Ptr<T>` with
`type Ptr<U> = heap::&U` is `heap::&T` in any env). Only selection does.

### Expanding where written, later

An alias whose replacement needs no substitution, a free one without
parameters (`type Bytes = heap::&[u8];`), could be expanded where it is
written and never interned. More generally any free or inherent alias
could be, since none needs the environment. Whether that is worth doing is
decided after the lazy form works, by what correct diagnostics need:

- Keeping the name: "expected `Bytes`, found `u32`" reads better than
  the expansion, but a mismatch involving an alias must not print as if
  the alias and its own expansion differed ("expected `Bytes`, found
  `heap::&[u8]`").
- Cost: every comparison of an alias goes through normalization. A free
  alias reduces without the env, so shallow normalization can replace it
  directly; measure before adding a shortcut.

## What lazy aliases must keep

- **Cycles at the declaration.** The signature query still resolves the
  value when the alias is declared, so `type A = heap::&A;` stays a cycle
  error there, never an infinite normalization.
- **Normalize before comparing structurally.** Places that match types
  without the solver must see through an alias: impl targets (only
  intrinsic aliases are targets today), constructors and patterns through
  an alias, member selection on a receiver, layout, finiteness and
  lowering. Audit each when free aliases start being interned.
- **Equal after expansion.** `type X<T> = u32` makes `X<A>` and `X<B>` the
  same type; equality and the solver's caches compare normalized forms.
- **Claimed bounds.** A use of `X` in `type X: Ord = u32;` may assume
  `X: Ord` without normalizing; the claim was proven at the declaration.

## Signatures

One shape, `name: bounds = value`, each owner writing its parts; the owner
says what the bounds mean, as it does for functions and constants.

```rust
pub struct AliasSignature {
    pub generic_params: GenericFrameIdx,   // its own, or its trait's or impl's
    pub bounds: Box<[SourceClauseId]>,     // as written
    pub(super) clauses: PublishedClauses,  // a trait declaration's; NONE otherwise
    pub value: Option<TypeIndex>,          // a trait declaration's default may be absent
}
```

| Owner | `bounds` | `clauses` | `value` |
|---|---|---|---|
| `Trait` | assumptions on the projection | published | default, if any |
| `Free` | a claim, proven at the declaration | `NONE` | always |
| `InherentImpl` | a claim, proven at the declaration in the impl's scope | `NONE` | always |
| `TraitImpl` | none (E2120) | `NONE` | always |

- A claim needs no published form: the value is a witness, so it is proven
  once, and every use sees the value itself. Conflicting claims are
  reported at the declaration (E2047), or fail against the value (E2083).
  Lazy aliases may publish them later, if bound lookups should not
  normalize.
- An enum of a declared and a defined variant was tried first and dropped:
  it repeated what the owner already says.
- A primitive keeps its identity from `decls.intrinsics`, keyed by its
  index as now.

A trait's declaration publishes its `clauses` before its default resolves,
so its row is first filled provisionally, without a value; any alias's row
is `None` until its query reaches it.

## What does not change

- **Package parameters** are not type declarations. A `package type` has
  no value anywhere in its package: it is a slot of the package frame
  (`PackageParamDecl`, stage 4), substituted by an instance's argument.
  Modeling it as an alias with no value is the arrangement stage 4
  removes.
- **Normalization rules** for projections: equalities in the assumption
  env first, then impl selection, then abstract (`reduce_projection`).
  Only how the projection is read changes: `args[0]` for `base`, the
  owner for `trait_index`.
- **Cycle detection** through `ensure_signature`, and the claimed bounds
  proven at the declaration.

## Steps

1. **Declarations** (done). `TypeAliasDecl` and `AssocTypeDecl` are one
   table of `AliasDecl { loc, owner }`, indexed by `AliasIdx`; synthesized
   impls pre-allocate rows in it. `DeclKind::TypeAlias` and
   `DeclKind::AssocType` stay as two roles of one index, as
   `DeclKind::Const` and `DeclKind::EnumVariant` share `ConstIdx`: import
   resolution and diagnostics read a row's kind before the declaration
   tables exist, and the roles differ there (a free alias is a pattern
   path's prefix, its noun is "type alias"). An inherent impl's alias is a
   row with `owner: InherentImpl` and the `AssocType` role.
2. **Signatures** (done). One `Semantics::aliases` table of
   `Option<AliasSignature>`, read through `Semantics::alias`, and one
   `SignatureQuery::Alias`.
3. **Types** (done). `Type::Alias { alias, args }` replaces
   `Type::TypeProjection`, `args[0]` the base. `TypeInterner::projection`
   reads a `Projection { declaration, base }` off it and
   `intern_projection` builds one; `Declarations::alias_trait` gives the
   trait from the declaration's owner, so no projection stores it. Trait
   declarations only, so behavior is unchanged.
4. **Lazy free and inherent aliases: not scheduled** (decided 2026-12-06).
   Interning `Type::Alias` for a free or inherent alias would only keep its
   name in diagnostics and hover ("expected `Bytes`"). It makes no program
   valid that expansion rejects: neither owner needs the assumption env to
   reduce. It costs the audit in "What lazy aliases must keep", a
   normalization on every comparison of an alias, and a rule for printing a
   private alias in another package's messages. Expansion happens at one
   place, resolution, so adopting it later replaces only that substitution.
5. **Tooling** for interned free or inherent aliases: with step 4.
6. **Inherent associated types** follow their own plan
   (`inherent-associated-types.md`), stored as `AliasDecl` with
   `owner: InherentImpl` and expanded where written, as free aliases are.

Each step keeps the tests passing.

## Open questions

- **Names.** This note uses `AliasDecl`, `AliasIdx` and `Type::Alias`, as
  Rust calls every kind an alias (`AliasTy`): each is replaced by what it
  means, while a struct or enum has identity of its own and never is.
  `TypeDecl` would read closer to `ConstDecl` but blurs with `TypeIndex`
  and suggests structs belong to it.
- **The extra indirection** (measured). Moving a projection's base into an
  interned `TypeList` first cost 2–3% time and 6–14% more allocations: a
  substituted list was a fresh `Vec`. With `SmallVec` for substituted and
  met lists, which helps structs and functions too, the benchmark is
  within ±2% of before and allocates up to 2% less.
