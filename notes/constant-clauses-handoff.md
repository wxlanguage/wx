# Handoff: constant clauses, after `where (const C: T)`

Status 2026-12-12, on `develop` (not pushed). The design lives in
`notes/constant-clauses.md`; this note records what landed, the decisions
taken along the way, and what is next.

## Landed

Three commits, each validated by the workspace tests (without
`wx-compiler-wasm`), clippy, fmt, and every `examples/*` and `lib/*`
package building byte-identical to the build before the work.

### `9aea321` Untyped impl constants, `Vector` and `#[intrinsic]` traits

- An impl may declare an untyped constant (`const N: const_int = T::SIZE * 2`).
  It is evaluated per instance, and each use checks the value against the
  type it is given (E2005 for a known value, E2101 for an abstract one).
- The compiler answers `Vector` and `Lane` (`LANES`, `Lane`, `Lanes`,
  `Vector`) for the SIMD types. `core/simd.wx` lost its 20 impls.
- `#[intrinsic]` on a trait means only the compiler implements it. Writing
  an impl of one is E2126. Core marks `Slice`, `Array`, `StackValue`, `Sized`,
  `Global`, `GlobalMut`, `Memory`, `Function`, `Pointer`, `Vector` and `Lane`.
- A path may continue past a trait-qualified member:
  `<i16 as Lane>::Vector::new(...)`.

### `8e351c8` Constants of a generic frame are opaque

An impl's or a package's constant, read with arguments that are still
parameters, is never evaluated (`resolve_constant`, `tir/eval.rs:2161`).
An untyped one used as a value in a generic body is E2101 at the use, no
longer E2042 at its definition. This is "option A" in
`constant-clauses.md`, "Constants in a generic frame":

- Genericity is decided by the frame a constant is declared in, never by
  what its body reads.
- A package without parameters is unaffected.
- A constant that does not depend on the parameters belongs outside the
  frame: a free constant, or a package without parameters that is
  re-exported.

### `207a52f` `where (const C: T)` and own-argument printing

- **Syntax.** `where (const C: T)`, the planned `:` clause. `C` is a constant's
  path: `<Wrap<T>>::K`, `Wrap::<T = T>::K`, `PAGE`, `<T as Count>::N`.
  - `Wrap<T>::K` does not parse there, deliberately. A bare `<` at the value
    level is reserved for the comparison clauses (`const L < Self::LANES`).
  - A literal or `_` is a syntax error (`parse_const_path`,
    `ast/parser.rs:1427`).
- **AST.**
  - `ConstArgument` is `Literal | Named(ConstPath) | Infer | Error`.
  - `ConstPath` is `Ident(SymbolU32) | Path | QualifiedPath | Grouped`. It
    carries no span: spans stay in the `consts` column.
  - `WherePredicate::Representable { constant: ConstId, ty }`. Its constant
    is always `Named`, which the parser guarantees.
- **One clause kind.** `RepresentableClause { constant, ty, source, origin }`
  (`tir/clauses/mod.rs:150`) is about the constant's reference
  (`Type::ConstRef`).
  - A trait bound's `Trait::{ const N: u8 }` entry lowers to the same clause
    (`trait_constant`, `:1144`). A trait constant's reference is
    `[trait package args…, Self]`.
  - `source` is a `RepresentableSource`, either a `Binding` or a `Predicate`.
    A predicate is a `Constant` entry in the `SourceClauseArena`, holding the
    clause's type and span.
- **Assumed** in the body (`assumed_representable`, `tir/literals.rs:927`).
  - A trait constant is found through its `Self`'s projection path, as before.
  - Any other constant is found by its exact reference in the scope's
    assumption envs.
  - Value uses and lengths both read it.
- **Proved** at each use (`satisfies_clauses`, `tir/solver.rs:3645`). A
  caller's own clause proves it when its type implies the required one
  (`u16` → `u32`). Concrete arguments prove it by their value (`800` is out
  of range for `u8`).
- **Diagnostics.**
  - E2101 for an impl or package constant suggests the clause, written as
    `<Target>::K` (`constant_clause_subject`, `tir/literals.rs:1337`).
  - E2127 is a clause about a constant parameter.
  - E2102 is a clause about a typed constant.
  - A trait's own `where` cannot state one yet (unsupported).
- **Printing.** Items are printed with their own arguments only
  (`without_package_args`, `tir/format.rs:561`). A package's arguments are
  context, never type arguments: `Wrap<u8>`, not `Wrap<M, u8>`; `PAGE`, not
  `PAGE<M>`; `<C as Count>::N`, not `<C as Count<M>>::N`.
- **Tests.**
  - Checking, in `tir/eval.rs`: `a_constant_clause_*` and
    `a_constant_without_a_clause_suggests_one`.
  - Execution, in `tir/lower.rs`: `a_constant_under_a_clause_is_read_per_instance`
    (impl) and `a_package_constant_under_a_clause_is_read_per_instance`
    (two package instances).
  - Parser, in `ast/tests.rs`, and formatter, in `wx-fmt`.

### Working tree (uncommitted): trait references name their instance

Fixes the two trait-member bugs that broke packages with parameters. A
trait is now a `TraitRef` (`tir/clauses/mod.rs:97`): its declaration plus
the package arguments of the instance it is read from (`[package args…]`,
empty when its package has none). The same `TraitIdx` in two instances is
two `TraitRef`s. In such a package every item takes the package's
parameters as hidden leading arguments, so inside `package type M`,
`Count` is `Count<M>` and `<C as Count>::N` is `N[M, C]`.

- **`TypeList` is interned.** `push_list` finds an equal list instead of
  storing a new copy (`tir/types.rs:1159`), so `TypeList::==` compares
  contents wherever a list identifies a fact. `suffix` is gone;
  `FrameTypeList::tuple_after` replaces `suffix` + `tuple`.
- **Every trait fact carries its `TraitRef`:** assumption envs' reflexive
  entry, `assumed_traits`, `declared_traits`, clause deduplication
  (`trait_ref()`), and member selection (`ApplicableMember::AbstractTraitMember`).
  `select_declared_member` treats two instances of one trait as two
  candidates.
- **`Semantics::packages: Vec<PackageSignature>`** (`tir/signatures.rs:176`)
  replaces `package_frames`, keeping a package's frame and its own arguments
  in one record. `own_trait_ref` is a plain `&self` lookup with no
  allocation; `qualified_trait_ref` composes a written path's instance.
  The own arguments are recorded only after constant parameters' declared
  types are resolved (`resolve_const_kind` re-interns them): recorded
  earlier, they would name the parameter's placeholder, while nested
  frames copy the final one.
- **A trait constant's reference is built from its `TraitRef`**
  (`member_args`, `[package args…, Self]`), by path resolution, the clause
  builder, and the assumption lookup. `<C as Count>::N` as a length no
  longer panics and matches clauses about `C::N`.
- **A supertrait's constant** is read with the package arguments the bound
  gives the supertrait's package, substituted from the bound
  (`trait_constant`, `tir/clauses/mod.rs:1188`), not with the supertrait
  package's own parameters.

Tests: `equal_lists_share_one_handle`; the length panic case
(`a_trait_constant_as_a_length_takes_the_package_arguments`); the qualified
member case (`a_trait_qualified_member_is_selected_in_a_package_with_parameters`);
both clause spellings (`a_trait_constant_clause_holds_in_a_package_with_parameters`,
which also records that a package-frame constant stays opaque and is stated
by a clause, not proved by value); and the cross-package supertrait constant
(`a_supertraits_constant_uses_the_package_arguments_of_the_bound`).

Validated with the workspace tests, clippy, fmt, and every `examples/*` and
`lib/*` package building.

## Known gaps and bugs

- **Hover** does not show `where` predicates on their own: bounds on
  parameters are folded into `<T: …>`, so a function's `const` clause is not
  visible in hover.
- **Inline printing of other instances.** A dependency's item is printed
  with its own arguments only, so two instances of one package print alike
  in a mismatch. The planned full path is
  `package("myrmic")::<M = heap>::Wrap<u8>` (`notes/package-instantiation.md`,
  "Tooling"), and hover should show it as a context line above the item.
- **E2127 is provisional.** A `:` clause about a constant parameter is an
  error today. Once untyped constant parameters land ("Next", 1),
  `where (const N: u64)` on `const N: const_int` is exactly the intended
  form, and E2127 should only reject typed parameters.

Unrelated to this work: `cargo clippy --all-targets` fails on two lints,
`opt/locations.rs:275` and `tir/lower.rs:11228`. CI's
`cargo clippy --workspace --no-deps` is clean.

## Next

In the order of `constant-clauses.md`, "Order of work", step 3 on:

1. **Untyped constant parameters** (`const N: const_int`), with the same
   representability check at each use and `where (const N: T)` as their
   `:` clause (see E2127 above). Item-level `where (…)` already parses
   type bounds and `:` clauses, and a `Trait::{ const N: T }` entry already
   lowers to the same clause; what remains of step 3 is these parameters
   and `:` clauses in a trait's own `where`.
2. **The comparison clauses** `const L >= 0`, `const L < Self::LANES` and
   `const N == 4`, the interval and difference-constraint solver, and the
   compiler-supplied facts (`LANES`, `SIZE`, `ALIGN`). The clause model
   fits: a comparison is another relation about the same constant
   reference, and every path now builds that reference the same way. The
   parser path is ready too: the clause starts at `const`, and the subject
   is `parse_const_path`.
3. **`extract_lane` and `replace_lane`** on `Vector` (`notes/simd.md`), the
   first users of the comparison clauses.
4. **Move `transmute`'s size rule and the array-length rule** into core's
   declarations, and remove their special cases from the checker.

Open questions are in `constant-clauses.md`, "Open". One of them: whether
an untyped constant can carry its range in its declaration
(`const PAGE: const_int where (const PAGE: u32);`), which would spare every
generic use its clause.

## Validating

```sh
cargo test --workspace --exclude wx-compiler-wasm
cargo clippy --workspace --exclude wx-compiler-wasm --no-deps -- -D warnings
cargo fmt --check
cargo build -p wx-cli --release   # then build each examples/*/ and lib/*/
```

For generated-code changes, compare the example builds against a build
of the commit before the change.
