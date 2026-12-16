# One namespace for types and values

Status: proposed 2026-12-06, surveyed; steps 1–5 done. Came out of
`inherent-associated-types.md` stage 4: constructing and matching through an
alias (`FP(2)`, `local FP(x) = p`) needed a lookup that tries the value tier
and falls back to the type tier. That lookup was written and reverted in
favor of this note.

## The problem

Every scope binds a name under a `BindingKey { tier, symbol }`, in one of
two tiers (`decls.rs`, `DeclKind::type_role`):

| Bound in | Declarations |
| --- | --- |
| both tiers, as one item (`insert_type_and_value`) | struct, enum, function, memory, global |
| the type tier only | module, package instance, import block, trait, typeset, alias (free, associated, inherent), package type, type parameter |
| the value tier only | constant, enum variant, package constant, constant parameter; locals and value parameters, in a body's own scopes |

The first row already gave up what two tiers are usually for: a struct and
its constructor, or a function and its item type, are one name. The split
survives only between the last two rows, and every place it shows is the
checker guessing which tier a position meant:

- **Generic arguments.** `Buf<N>` parses as a type; `bare_const_param`
  (`signatures.rs`) probes whether a type of that name exists and reads it
  as a constant only if not. A named constant needs a marker:
  `Buf<const SIZE>`.
- **Constants in types.** `[u8; Self::SIZE]` looks the member up with a
  value key from a type position (`select_type_constant`, `members.rs`).
- **Heads.** `FP(2)` and `local FP(x) = p` with `type FP = P;` find nothing:
  the head is looked up as a value, and an alias is only a type. The
  reverted fix looked the last segment up as a value, then as a type when no
  value had the name, and needed a precedence rule for inherent members
  (inherent value, then inherent alias, then trait values).
- **Names that coexist across tiers.** `type X = P;` beside `const X: u32`
  is accepted, so whether `X(..)` constructs or calls depends on which
  declarations exist. A variant beside an inherent constant of the same
  name (`enum E(..) { A = 1 }`, `impl E { const A: u8 = 7; }`) is accepted
  too, and `E::A` silently picks the variant.

## The direction that settles it

Refinement and dependent types put values in types:
`func pad(n: u32, buf: [u8; n]) -> [u8; n]`, Flux-style indices
(`RVec<i32>[n]`), predicates over parameters. With two tiers, each such
reference is a cross-tier lookup, the guessing above everywhere. Dependent
languages have one context in which types and terms are looked up alike.

## How other languages do it

Separate namespaces:

- **Rust** (types, values, macros). The split allows `mod foo` beside
  `fn foo`, and a trait beside its derive macro. It costs exactly the head
  problem: a type alias is no tuple constructor, and `Self(..)` (RFC 2302)
  and `Alias::Variant` (RFC 2338) were added to patch it. Const generic
  arguments need `{N}` or a probe. Rust's syntax picks the namespace where
  it can (`S { .. }` reads types); WX's `X(..)` is both a call and a
  construction, so its syntax cannot.
- **Haskell** (types, data constructors). Punning (`data P = P Int`) is the
  idiom; type-level programming then disambiguates (`'P` under DataKinds),
  and the dependent Haskell work treats punning as an obstacle
  (`ListTuplePuns`).
- **C / C++** (tags, ordinary identifiers): `struct stat` beside `stat()`;
  generally seen as a wart.
- **TypeScript** (types, values): a `type Color` beside a `const Color` is an
  idiom; the two spaces are a common source of confusion.
- **Common Lisp** (Lisp-2: functions, values): a variable may be named
  `list`; calls of a value need `funcall`. Gabriel and Pitman, *Technical
  Issues of Separation in Function Cells and Value Cells* (1988).
- **Kotlin, Java, OCaml**: separate kinds; Kotlin's style allows a factory
  function named as its type (`fun Foo(): Foo`).

One namespace:

- **Go**: one block-scoped namespace for types, values and package names.
  `url := url.Parse(s)` shadows the package afterwards.
- **Zig**: types are compile-time values; shadowing any declaration is an
  error.
- **Odin, Jai, Scheme and Clojure (Lisp-1), Lean, Agda, Idris**: one
  namespace; Lean namespaces a constructor under its type (`Point.mk`)
  rather than punning it.

There is no consensus. Languages that keep types and values apart use the
split for punning and pay where one position accepts either; languages
whose types are, or become, values converge on one namespace. The language
claims above are from memory; check the cited RFCs and extensions before
quoting them.

## The model

Each scope binds a name to one declaration. A position looks the name up,
then checks the kind it found: "expected a type, found constant `N`". The
tier stops being part of the key and remains only as what a position
expects, as `Site::Type` and `Site::Value` already record it for the
language server.

### Scoping

1. **Lexical, nearest binding wins.** The kind is checked after the lookup
   and never skips a binding: a lookup that ignores a binding of the wrong
   kind is two namespaces again, and breaks once a body may declare types.
2. **A binding is in scope once its declaration is complete.** A local after
   its initializer; a parameter after its own type, so later parameters and
   the result type see it (a telescope); generic parameters before value
   parameters, as now.
3. **Order-independent at a module's level, sequential in a body.** Items of
   a module refer to each other in any order. Bodies declare no items yet
   (`type` in a body does not parse); when they do, an item in a body is a
   sequential binding like a local.

```wx
local url = url::parse(s);  // bare `url` is the local after this line
url::encode(url);           // ok: multi-segment `::` paths never look up locals,
                            // since `::` distinguishes path access from `.`

func f(u8: u8) {}           // the parameter's type resolves before it binds
func g(u8: u8) -> u8 {}     // if a telescope is adopted later, the result sees it
func pad(n: u32, buf: [u8; n]) -> [u8; n]  // the same rule, later

func h() {
    type P = Point;         // once bodies declare items
    local p = P(1);
    P::origin();
}
```

Checked 2026-12-06: `local x = x + 1` and `local url = url::parse(s)` resolve
their initializer first today. Decided 2026-12-07: multi-segment `::` paths
skip local variables, because `::` syntactically separates path access from
field/method access (`.`) and a local can never be a module or type. Bare
names in value position still resolve locals first (`local ptr = ...; ptr::slice_from_parts(ptr.as_ref(), len)`).

Rejected: Zig's rule that a local may shadow no declaration. WX has an
implicit core prelude, so every local named like a prelude item would be an
error.

### What resolves without guessing

- A head is a value lookup like any other: `FP(2)` finds the alias, the
  alias is a struct type, and a call head constructs a struct, as `Self(..)`
  does. A pattern head gives the struct's or enum's fields.
- `Buf<N>` is whatever `N` names; `const` before it is no longer needed.
- `Self::SIZE` in a type is a member lookup by name.
- Imports and glob ambiguity are per name.

Already done independently: a path through any type naming an enum reaches
its variants (`F::A` with `type F = E`, `S::G::A`, `Self::A`), in
`select_member` (`typecheck/members.rs`, `variant_of`).

### Path roots

A scope binds `super` and `package` as names, and bound `self` for itself
too. A method's receiver is also named `self`, so in one namespace the
parameter would shadow the module and `self::helper()` inside a method would
find the receiver. The module root is `mod` instead (done 2026-12-06): a
keyword, so no local or parameter can take it, and it names the module as
`package` names the package, by the keyword that declares it. `self` is only
the receiver, `Self` only its type.

`self::x` is not a path root any more. The parser rejects `self` before `::`
across `use`, types, bounds, patterns, const arguments, and expressions
(`ReservedIdentifier`, with a note pointing to `mod`) and recovers the segment
as `mod` so the rest of the path still resolves and checks without cascading
errors. Bare `self` remains a reserved keyword everywhere except method
receiver parameters, named receiver arguments, and value expressions. No WX
source in the repository wrote `self::`; only compiler and language server
tests did.

Rejected: keeping `self::` and making path roots syntax rather than
bindings. It works, since `::` never follows a value, but leaves `self` with
two meanings told apart by the next token. Bodies never declare modules, so
`mod` before `::` in a body is always a path.

## What it disallows

Pairs of a type-only and a value-only declaration with one name, in one
scope, impl or trait:

1. `type X` beside `const X` (the TypeScript companion pattern).
2. A module, trait or typeset beside a constant of its name.
3. An associated or inherent `type X` beside a `const X` in one trait or
   head; also a variant beside an inherent constant of its name.
4. A value named like a primitive (`const u8`) shadows the type in its
   scope; primitives are the lowercase types, with memories, which are
   already in both tiers.
5. A later macro namespace would need its own rule, or a sigil.

Naming conventions (types in PascalCase, constants in SCREAMING_CASE) make
1–3 rare; core and the examples have none of them (see "Survey").

## Survey (2026-12-06)

**Clashes: none.** A temporary pass listed every name a namespace, trait or
impl binds in both tiers to different declarations, and every enum variant
named like an inherent value member of its enum. It found each of five
planted clashes (alias and constant, module and constant, an associated type
and a constant in a trait, the same in an inherent impl, a variant and an
inherent constant). Over core and all 43 example packages, every one of
which reached the checker, it found nothing. Globs are not covered: they
bind at lookup, not in the tables.

**Sites: 203 lines outside tests, in 98 functions**: 133 `Tier::` literals,
88 `BindingKey` constructions, 37 `Site::Type`/`Site::Value`/`Site::new`
and 28 reads of a key's tier (a line may hold several). Sorted by what
becomes of them:

- **Keys become names** (mechanical, most of them). Declaration scanning
  (`scan_item` alone has 24), the synthesized impls, scope and package
  binding, named imports, impl and trait member tables and their duplicate
  checks. `insert_type_and_value` (in `decls.rs` and `imports.rs`) goes
  away: one insert per declaration. The `Tier::Value` / `Tier::Type`
  arguments that only say which tier a path walk ends in
  (`compose_path_package_args`, `collect_package_instances`,
  `ensure_package_instances`, `walk_path`) go with the parameter.
- **Tier choices become kind checks** (the real work, about a dozen
  functions):
  - `NameUse` (`decls.rs`) already says what each position accepts
    (`takes`, `admits`). `looked_up_in` and `listed_tiers` go; the kind
    checks stay.
  - The guessing sites: `bare_const_param`, `constant_length`,
    `select_type_constant`, `type_member_found`, and in
    `select_inherent_member` the filter that keeps a function for a type
    key and a constant for a value one.
  - Generic bindings: `collect_bound_occurrences` builds a value key for
    `Size: u32 = ..` and a type key for `Item = ..`, then reports the
    wrong kind. That becomes a lookup and a kind check.
  - Conformance: `check_members` searches the other tier to report a
    member of the wrong kind; one lookup gives it directly.
  - Not-found reports that name a tier (`report_not_found`,
    `explain_not_found`, an import's reason, `report_missing_trait_member`,
    `check_projection_member`) name the position instead, or report the
    kind found.
- **Positions stay.** `Site::Type` / `Site::Value` record where a name was
  used, for the language server and MCP tools, and remain. Both carry a
  rule for preferring a value record over a type record at one span
  (`priority` in `wx-lsp/src/query.rs` and `wx-mcp/src/tools/inspect.rs`);
  whether one span can still be recorded in both positions is to check
  when the keys change. Completion's tier lists (`listed_tiers`,
  `Entry`) become kind filters.

## Cost

- **Breaking** only in principle: no package in the repository has a
  clashing pair (see "Survey").
- **Size.** Mostly mechanical: 203 non-test lines, about a dozen functions
  of real logic (see "Survey"); tests that build keys change with them.
- **Shadowing is more visible.** A prelude or glob name of one kind may be
  shadowed by one of another; the error names both.

## Steps

1. Survey (done, see "Survey").
2. Namespaces and imports keyed by name; duplicate definitions across the
   former tiers reported (E2000). Done 2026-12-06: a scope binds each name
   once; a `use` leaf is one lookup; lookups still take the tier a position
   expects (`Namespaces::expecting`), and a binding of another kind stops
   the lookup (`NotFoundReason::OtherKind`). A struct's constructor
   privacy is checked at the construction (`constructor_accessible`).
   Impl and trait member tables keep tier keys until step 4.
3. Paths: the walk returns the declaration; positions check its kind. Done
   2026-12-06: removed `Namespaces::expecting` and `NotFoundReason::OtherKind`;
   unbound names report `"cannot find \`X\` in this scope"` (E2008); type,
   bound, and value positions check declaration kinds and report wrong kinds
   with a secondary label at the declaration.
4. Members: impl and trait bindings keyed by name. Done 2026-12-06: removed
   `Tier` and `BindingKey`; keyed trait, trait-impl, and inherent-impl member
   tables by `SymbolU32`; inherent members clashing with enum variants are
   reported as E2000; collapsed `Site::Type` / `Site::Value` into a single
   `Site::Name`.
5. Positions that guessed: heads through aliases, bare constant arguments,
   constants in types. Done 2026-12-07: removed the `const` marker from
   positional generic arguments `<...>` and array lengths `[T; N]` (keeping
   `const` where it disambiguates: `const` parameters, `where`/`package`
   bindings, and `const NAME` patterns); unified `<...>` resolution via
   `MemberMode::TypeOrConst`; enabled constructors and patterns through free
   aliases, package types, inherent aliases, and normalized trait associated
   types (plus `Self` enum-repr destructuring).
6. Parameters in types (the telescope) belongs to the refinement work and
   is not part of this change.

`inherent-associated-types.md` stages 4–7 are complete alongside step 5.
