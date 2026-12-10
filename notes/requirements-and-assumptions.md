# Separating Requirements from Interned Assumptions

Status, 2026-12-10: the split of roles is implemented; the split of types
and interning are not. Each list of bounds publishes one run
`[brought | required | written | inherited]` (`PublishedRuns` in
`tir/clauses/mod.rs`), and each reader takes the view it means:

- `requirements()`, `[required | written]`: the bounds as written, which
  a use proves. Nothing a trait brings in.
- `assumed()`, `[written | inherited]`: what an env holding the bounds
  assumes, elaborated.
- `final_parts()`, the whole run: normalizing rewrites a required bound
  (one on a subject that is not abstract, such as `Self` in a trait
  impl's function) into a fact, with what its trait brings in.

Which part a bound lands in follows from its subject
(`TypeInterner::is_abstract`), not from where it is written; the
"deferred" entries below are these required bounds. Two rules came with
the split, each with a test in `tir/typecheck.rs`:

- Normalizing proves a clause at its bound only if it is written
  (`Provenance::Own`). What a bound brings in from its trait, its parent
  or an associated type's declared bounds follows from that bound.
- A use proves only the requirements whose subject names a parameter
  (`Subjects::Parametric`). Any other is the same at every use, and
  normalizing proves it once where it is written.

`PartitionedClauses` stays as construction's scratch, written and
inherited apart until the run is laid out; the merging it used to need
is gone. Separate `Requirement` and `Fact` types, span-free facts and
interned envs, below, are still the plan. They pay off with interning,
so they come with it.

## Problem

A single `Clause` representation currently serves two distinct roles in TIR:

1. **Requirements (obligations)** — what a caller, impl, or binding must prove (`satisfies_clauses`, `check_own_bounds`, `prove_at_their_bounds`).
   - Only directly written bounds and `{ ... }` bindings need to be proved: once `X: PointerSize` or `X: Ord` holds, conformance on `PointerSize` / `Ord` (or the caller's assumption env) already guarantees every transitive supertrait and implied binding.
   - Must carry source provenance (`source`, `origin`) so diagnostics point to the written bound on *this* declaration.
   - Small per item (typically 0–3 entries).
2. **Assumptions (facts in scope)** — what a body, signature, or solver assumes (`ClauseTables`, `DeclarationSources`, `lend_declared_bounds`).
   - Needs the full elaborated transitive closure (written bounds plus all supertraits, equalities, and representability clauses).
   - Never reads `source` or `origin` during assumption lookup.
   - Frequently identical across many declarations: `Type::GenericParam` in `tir/types.rs` uses flat `{ index, name, kind }` without `GenericFrameIdx`, so every `<M: Memory>` method in `impl<T: Integer> Matrix<T>` has the exact same `TypeIndex`es for `T` and `M`.

Mixing both roles into one `Clause` / `PublishedClauses` structure has three costs:
- Every elaborated assumption carries `source` and `origin` spans (32 bytes per clause), preventing `AssumptionEnv` deduplication across declarations with identical bounds.
- Distinguishing written obligations from inherited assumptions requires either a per-clause flag or temporary multi-vector partitioning and merging during signature construction.
- Each `<M: Memory>` method duplicates `Memory` + `PointerSize`'s entire supertrait closure and gets a distinct `AssumptionEnvIdx`, missing solver cache hits (`solver.normalized` is keyed by `AssumptionEnvIdx`) across methods with identical bounds.

---

## Target Data Model

### 1. `Requirement` and `RequirementArena` (written only, span-bearing)

Holds **only** directly written bounds and `{ ... }` bindings — never inherited supertraits.

```rust
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Requirement {
    Trait(TraitRequirement),
    Equality(EqualityRequirement),
    Representable(RepresentableRequirement),
}
```

Each variant keeps the same fields as today's `TraitClause`, `EqualityClause`, and `RepresentableClause` (`subject`/`projection`, `trait_index`/`target`/`value`/`ty`, `source`, `origin`).

- Stored contiguously in `RequirementArena`, addressed by `RequirementRange { start: u32, len: u32 }`.
- Published in two stages during signature construction:
  ```rust
  pub(super) enum PublishedRequirements {
      Provisional(RequirementRange), // written trait bounds only
      Final(RequirementRange),       // written trait + equality + representable bounds
  }
  ```
- Owned by:
  - `FrameClauses.requirements: PublishedRequirements`
  - `AliasSignature.requirements: PublishedRequirements` (for `BoundRequirements::AssociatedType`)
  - `BoundRequirements::Claimed { frame, requirements: PublishedRequirements }`

### 2. `Fact` and `FactArena` (elaborated, span-free, hashable)

> Naming note: `tir/solver.rs` already defines `enum Assumption { Unproven, Pending, Holds }` for tri-state assumption query results. Naming the span-free clause `Fact` (or `AssumedClause`) avoids colliding with that type.

```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Fact {
    Trait {
        subject: TypeIndex,
        trait_index: TraitIdx,
        trait_args: TypeList,
    },
    Equality {
        projection: TypeIndex,
        value: TypeIndex,
    },
    Representable {
        subject: TypeIndex,
        target: ConstantTarget,
        ty: TypeIndex,
    },
}
```

- **Span-free**: drops `source` and `origin`, shrinking each entry from 32 bytes to ~20–24 bytes and making `Fact` directly `Hash + Eq + Ord`.
- Stored contiguously in `FactArena`, addressed by `FactRange { start: u32, len: u32 }`.
- Published as `PublishedFacts { Provisional(FactRange), Final(FactRange) }` on:
  - `AssumptionEnv.facts: PublishedFacts`
  - `AliasSignature.facts: PublishedFacts` (read by `DeclarationSources` and `lend_declared_bounds`)

### 3. Interned `AssumptionEnvArena`

```rust
#[derive(Clone, Copy)]
pub(super) struct AssumptionEnv {
    pub(super) parent: Option<AssumptionEnvIdx>,
    pub(super) facts: PublishedFacts,
    pub(super) reflexive: Option<(TypeIndex, TraitIdx)>,
}
```

For finalized/normalized envs, `AssumptionEnvArena` maintains a `hashbrown::HashTable<AssumptionEnvIdx>` keyed by canonical `(parent, reflexive, &[Fact])`, comparing slices directly in `FactArena` with zero key cloning:

1. Canonicalize (sort + dedup) the `Fact` slice.
2. Probe the table with `(parent, reflexive, facts)`:
   - **Hit**: return the existing `AssumptionEnvIdx` without appending to `FactArena` or `envs`.
   - **Miss**: append `facts` once to `FactArena`, push the new `AssumptionEnv`, insert its `AssumptionEnvIdx` into the table, and return it.

Because `solver.normalized` is keyed by `(AssumptionEnvIdx, TypeIndex, depth, facts)`, every function sharing an interned `AssumptionEnvIdx` automatically shares solver cache entries (e.g., `<M as Memory>::Size` and `<M::&[T] as Pointer>::Metadata` across all `<M: Memory>` methods).

---

## Pipeline Interactions

### Signature construction (`tir/signatures.rs`, `tir/clauses/mod.rs`)
- **Pass 1 (memberships)**:
  - Collect written `TraitRequirement`s into `RequirementArena` → publish `Provisional` requirements.
  - Elaborate written + transitive supertraits (`Fact::Trait`) directly into `FactArena` → publish `Provisional` env / alias facts.
  - No `PartitionedClauses`, no written/inherited merging.
- **Pass 2 (values)**:
  - Resolve equality RHSs and representability types (`fill_source_bounds`).
  - Collect written `EqualityRequirement` / `RepresentableRequirement` into `RequirementArena` → publish `Final` requirements.
  - Elaborate `Fact::Equality` / `Fact::Representable` (written + inherited from traits' `Fact`s) → publish `Final` env / alias facts.
  - **Conflict detection** (`T: Tr1::{ A == u32 } + Tr2::{ A == i32 }`): `ValueClauseBuilder` walks `Requirement`s transitively across supertraits (only during signature construction, typically depth 1–3) so `AssocBindingConflict` retains exact `BindingRef` spans, while emitting span-free `Fact::Equality` into the env.
- **Bounds on subjects that are not abstract (`resolve_generic_params`)**:
  - Every written bound goes into `requirements` (written only). Only the bounds whose subject `TypeInterner::is_abstract` are elaborated into `own_env` facts; a bound on any other subject (a trait impl's target) is assumed only once `normalize_env` rewrites it. No flag and no multi-vector merge: a filter over one list.

### Environment normalization (`tir/clauses/normalization.rs`)
`normalize_env(frame)` separates into two clean steps:
1. **Assumptions**: rewrite parent + own `Fact`s (plus `lend_declared_bounds` from `alias.facts`) into a single flat `Vec<Fact>`, then intern into `AssumptionEnvArena` → `Normalized(env)`.
2. **Concrete requirements**: rewrite `frame`'s small `RequirementRange` (written only). Any written requirement whose subject normalized to a concrete type goes to `prove_at_their_bounds` with its exact `source`/`origin` span.
   - Eliminates the need for `Provenance::Own` vs `Provenance::Inherited` to suppress re-proving inherited clauses.

### Proving (`tir/solver.rs`, `tir/satisfaction.rs`, `tir/conformance.rs`)
- `satisfies_clauses` takes `PublishedRequirements` (written only).
- `check_own_bounds` rewrites `requirements(function_frame)` (written only) and proves them in `contract` (an `AssumptionEnvIdx`).
- No `inherited` flag, no `written_range` split, no `reported` deduplication `Vec`.

### Assumption lookup (`ClauseTables`, `DeclarationSources`)
- Reads `Fact`s from `env.facts` and `alias.facts`.
- Completely span-free; query semantics are unchanged.

---

## Comparison

| Aspect | Partitioned `PublishedClauses` | `Requirement` + interned `Fact` |
|---|---|---|
| Per-clause size (assumptions) | 32 bytes (`source` + `origin` on every elaborated clause) | ~20–24 bytes (span-free) |
| Env deduplication across identical generic bounds | Impossible (spans differ per declaration) | Automatic via `HashTable<AssumptionEnvIdx>` |
| Solver cache sharing across identical generic bounds | None (distinct `AssumptionEnvIdx` per declaration) | Automatic (shared `AssumptionEnvIdx`) |
| Temporary `Vec`s during collection | 2–8 partitioned + 4 merge `Vec`s | 1 small `Requirement` list + 1 `Fact` list (no merge) |
| Inherited clause filtering in `satisfies_clauses` | Required (`written_range` / `inherited` flag) | None (`Requirement` has no inherited clauses) |

---

## Implementation Plan

1. **Introduce `Requirement` / `RequirementArena` and `Fact` / `FactArena`** in `tir/clauses/mod.rs`.
2. **Add `AssumptionEnv` interning** in `AssumptionEnvArena` using `hashbrown::HashTable<AssumptionEnvIdx>` over `(parent, reflexive, &[Fact])`.
3. **Update signature construction** (`tir/signatures.rs`, `tir/clauses/mod.rs`) to populate `requirements` (written only) and `facts` (elaborated, span-free), removing `PartitionedClauses`.
4. **Update `normalize_env` and `conformance.rs`** (`tir/clauses/normalization.rs`, `tir/conformance.rs`) to rewrite `Fact`s for interned envs and `Requirement`s for concrete/stricter-bound proving.
5. **Update `satisfies_clauses` and `ClauseTables`** (`tir/solver.rs`, `tir/satisfaction.rs`, `tir/clauses/mod.rs`) to consume `PublishedRequirements` and `PublishedFacts`.
6. **Validate** with the workspace test suite, clippy, fmt, and unit tests verifying `AssumptionEnv` deduplication (two functions with identical bounds share the same `AssumptionEnvIdx`).
