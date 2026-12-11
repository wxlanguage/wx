# Inherent associated types

Status as of 2026-12-07: all stages (1–7) implemented alongside
`one-namespace.md` steps 2–5. `impl S { type X = i32; }` is declared, its
claims proven, `S::X` / `Self::X` / `W<T>::X` expand in types, constructors,
and patterns, rejections and cycle diagnostics are covered, LSP completion /
hover / go-to-definition work on inherent aliases, and `examples/alloc` uses
`pub type Mark = RawPtr<Mem, u8>;`.

Motivation: a name for a type that depends on an impl's parameters,
written once beside the methods that use it. `examples/arena` repeats
`Mem::&u8` in every signature where `type Ptr = Mem::&u8;` would do.

## Why Rust has not stabilized them

`inherent_associated_types` (tracking issue rust-lang/rust#8995, open since
2013) is labelled `S-tracking-impl-incomplete`. Checked against the issue on
2026-12-06:

- **Stated there: query cycles.** The major blocker named in 2023 was
  rust-lang/rust#108491: an inherent associated type in a struct's fields or
  a where clause (`struct Foo { bar: Self::Bar }`) failed with E0391. rustc
  selects the impl while lowering written types, and that used trait solving
  in the item's own param env, which needs the type being lowered.
  rust-lang/rust#140247 (2025) works around it; its author called the fix
  "not as principled", and an alternative approach is being tried.
- **Follows from Rust's rules, not listed as a blocker in the issue:**
  disjoint impls may share a name (`impl Foo<i32> { type X = u8; }` beside
  `impl Foo<u32> { type X = u16; }`), so choosing needs unification and
  where-clause evaluation during lowering, with no inference context.
- **From memory, not rechecked:** the new alias kind (`ty::Inherent`) meeting
  eager normalization, regions and higher-ranked types, implied bounds,
  bounds that free aliases do not enforce (`lazy_type_alias`), and
  precedence against a trait's associated type of the same name.

## What wx already has

- **One candidate per head and name.** `register_inherent` (`impls.rs`)
  reports a name defined in two inherent impls of the same head even when
  their targets are disjoint (`Wrap<u32>` and `Wrap<i32>`). Rust's
  selection problem does not arise: choosing is a lookup and a one-sided
  match.
- **Bounds are obligations, never filters.** `select_inherent_member`
  (`members.rs`) matches the target with `match_impl_target` and records
  the impl's bounds with `record_bounds_check`. Inherent constants in types
  (`Self::SIZE`) already take this path.
- **`Infer` matches nothing** (`match_pattern`), so `Wrap<_>::X` cannot
  pick an impl by accident.
- **A type-tier inherent member exists:** a function is bound in both tiers,
  and `resolve_type_member_path` tries `select_inherent_function` before
  the trait members.
- **No regions**, demand-driven signature queries with cycle detection,
  and monomorphization after checking.

Together these make resolution commute with substitution:
`resolve(subst(Wrap<T>::X)) == subst(resolve(Wrap<T>::X))`. Generic code
and its monomorphized instance agree on what `Wrap<T>::X` is, and a lookup
that fails in generic code is a final error, never deferred to lowering.

**Language commitment:** inherent member names stay unique per head. Lifting
that rule (disjoint impls sharing a name) brings back Rust's selection
problem. Type-level functions over instances belong in traits.

## Decisions

Settled 2026-12-06.

1. **An impl-owned alias, expanded where written.** The member is an
   `AliasDecl` with `owner: InherentImpl` (`type-declarations.md`), beside
   trait and free ones, so its storage and signature are shared. Resolving
   `Foo<A>::X` matches the impl target, substitutes the impl's arguments into
   the value and returns the result, as a free alias is resolved today. No
   `Type::Alias` is interned for it: lazy aliases (`type-declarations.md`,
   step 4) are not scheduled, since they would only keep the alias's name in
   diagnostics and hover, and expansion needs no assumption env here (names
   are unique per head). Switching later replaces only the substitution at
   resolution.
2. **One name per head** (1A). An inherent member name, type or value, is
   defined in at most one inherent impl of a head, whatever the targets, as
   `register_inherent` enforces for functions and constants. Resolution is a
   lookup and a one-sided match; a failed one is final, in generic code too.
   Rejected: disjoint targets sharing a name (Rust's rule), which needs
   unification at resolution and leaves `Wrap<T>::X` undecided until
   monomorphization; a type that depends on the instance is a trait's.
3. **Inherent first** (2A), as for values. In `impl Iterator for S { type
   Item = i32; }` beside `impl S { type Item = u8; }`, `S::Item` and
   `Self::Item` are `u8`; `<S as Iterator>::Item` names the trait's. A
   conformance error caused by this shadowing gets a note pointing at the
   qualified form. Only concrete receivers are affected: a parameter has no
   inherent impls. Rejected: an ambiguity error (types and values would
   disagree), a meaning of `Self::Item` that depends on the enclosing impl,
   and rejecting the declaration when a trait the head implements declares
   the name (impls elsewhere could break it later).
4. **Bounds are a claim** (3a B), as on a free alias: `type X: Ord = u32;`
   is proven at the declaration, in the impl's scope, so
   `impl<T> W<T> { type X: Ord = T; }` needs `T: Ord` on the impl. Uses see
   the value, never the claim. Trait impls keep rejecting bounds (E2120).
5. **No parameters on the member** (3b A): `type Ptr<M> = ...` does not
   parse, as in a trait impl. Not for the reason GATs are deferred (an
   expanded inherent alias with parameters is a generic alias nested in the
   impl's frame, as a method's parameters are), but because nothing needs
   it yet; allowing it later breaks nothing.

## Stages

1. **Declarations** (done; `decls.rs`, `ImplItem::AssocType` in an
   inherent impl): register the alias under `BindingKey::ty`, keeping its
   `pub`, as `AstNodeRef::InherentImplAssocType`.
   The duplicate checks in the impl's `bindings` and in `register_inherent`
   then cover clashes with a function of the same name. E2126 is no longer
   reported for the member itself. A trait impl's
   associated type still rejects `pub`; update the doc comment on
   `ast::ImplItem::AssocType`.
2. **Signature query** (done; `claimed_alias` in `signatures.rs`, shared
   with free aliases): the value resolved in the impl's frame, `Self` its
   target, and the claimed bounds proven against it there, as for a free
   alias. Preserve the query-stack unwind on every path after pushing a
   frame.
3. **Selection** (done; `select_inherent_type_member` and
   `expand_inherent_alias` in `members.rs`): generalize `select_inherent_function` into a type-tier
   inherent lookup returning a function type or the substituted alias;
   update the `unreachable!`s that assume a type-tier inherent member is a
   function. Check visibility (`member_accessible`) on the type path and
   record the resolution for hover and go-to-definition. The visibility
   check, in `select_inherent_member`, also covers inherent functions and
   constants in types, which were not checked before. Arguments on the
   member (`S::X<i32>`) are reported here too (E2082).
4. **Value paths and patterns** (done): `Self::X::new()`, `S::X::ZERO`,
   `S::X::Y`, variants (`FE::A`, `S::IE::A`, `Self::A`), and constructors
   and patterns through free and inherent aliases (`FP(2)`, `S::X(2)`,
   `Self::X(2)`, `local FP(x) = p`, `local S::X(x) = p`, enum repr
   destructuring) all work with full constructor and repr visibility checks.
5. **Rejections** (done): an associated type as an impl target (`impl S::X`,
   `impl Tr for S::X`) reports `E2045` (`InvalidImplTarget`); bare value
   position reports `E2081`; impl bounds naming their own alias report
   `E2069` (`CyclicTypeAlias`); edge cases in the table below are covered by
   tests.
6. **LSP** (done): completion after `Foo::`, `Self::`, `Wrap<u8>::`, and
   chained `S::P::` in type position offers inherent aliases (respecting
   `pub`); hover and go-to-definition work on inherent aliases in types,
   constructors, and patterns. The formatter round-trips the syntax.
7. **Examples** (done): `examples/alloc/main.wx` (`BumpAllocator<Mem>`) uses
   `pub type Mark = RawPtr<Mem, u8>;` (`examples/arena/main.wx` is currently
   a commented-out scratch file); affected examples check and build.

## Edge cases

| Case | Expected |
| --- | --- |
| `Wrap<T>::X` in generic code, `impl<U> Wrap<U> { type X = U; }` | `T`; an execution test runs the monomorphized instance |
| `Wrap<T>::X` with only `impl Wrap<i32>` defining it | error when checking, not deferred |
| `Wrap<_>::X` | error asking for the argument |
| `impl<T: Copy> Wrap<T>`, used with a `U` without `Copy` | the bounds obligation fails at the use |
| `type A = Self::B; type B = Self::A;`, or `type A = Self::A;` | one cycle diagnostic |
| The impl's bounds name its own alias | cycle diagnostic; splitting the header query into target and bounds could lift it later |
| `struct Node(next: Node::Ptr)` with `type Ptr = heap::&Node` | accepted: the impl header must not depend on the struct's field types |
| `type Inner = Node` as a field of `Node` | infinite size, from layout |
| A struct's bounds name its own alias | cycle diagnostic |
| A projection as the value: `impl<I: Iterator> P<I> { type Item = I::Item; }` | substituted, then normalized by the solver |
| A projection as the receiver: `T::Out::X` with `T: Tr<Out = Wrap<i32>>` | E2075, as for any member through a projection: "write `Wrap<i32>::X`" |
| `<i32 as Tr>::Out::X` | E2075: "write `Wrap<u8>::X`" |
| `func X()` and `type X` in one impl, or in two impls of one head | E2000 |
| A private alias in a public signature | accepted: expansion leaves only the underlying type |
| `impl S { type X: Ord = u32; }` | accepted; `type X: Ord = S` without `S: Ord` is an error at the declaration |
| `impl<T> W<T> { type X: Ord = T; }` without `T: Ord` on the impl | error at the declaration |
| `impl Wrap<i32> { type X = u8; }` and `impl Wrap<u32> { type X = u16; }` | E2000, as for functions |
| `type Ptr<M: Memory> = M::&u8` in an inherent impl | a parse error: an impl member's `type` takes no parameters |
| `pub type` in a trait impl | still an error |
| An inherent `Item` where a trait requires `Item` | does not satisfy the trait |
| `<S as Tr>::X` beside an inherent `X` | the trait's: the qualified path skips inherent lookup |

## Validation

Checking tests for types and diagnostics, a Wasmtime execution test for
the generic and monomorphized case through `backend::emit`, LSP tests for
hover and completion, and the touched example packages built explicitly.
