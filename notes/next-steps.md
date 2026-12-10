# Next steps

Status as of 2026-12-10, on `develop` at `27fca646`. A plan, not a record:
each item points at the note that holds its design. Remove items as they
land.

## Where clauses and predicates (`notes/where-clauses.md`)

Done: `where (…)` syntax (9a4d448a), checking and no `Self` parameter
(09b9ccb4), requirements as written plus concrete subjects (d531a0fb), any
type in scope as a subject (18f14020), `==` in bindings (27fca646).

The settled ordering: an item's parameters and `where` facts are read
first and do not depend on each other; then memberships are published,
then values, then the signature and body. A `where` subject selects only
through facts established before the item; through the item's own
parameters it names the trait (`<C as Container>::Item`). A bound's value
may select through a sibling's bounds.

1. **The report for shorthand in a `where` subject.** Today: "selecting
   `Item` depends on unfinished bounds" (E2075) with a placeholder
   `<C as Trait>::Item`. It should state the rule above and name the
   trait when exactly one of the parameter's bounds declares the member.
   Same code.
2. **A misspelled member while bounds are provisional** reports E2075
   instead of "not found" (E2056). It seems to come from the fallback
   lookup through equalities, which decision 1 of
   `notes/member-selection-and-equalities.md` rules out. Investigate
   before fixing.
3. **A failed projection bound prints unnormalized**
   (`<Blob as Container>::Item: Show` rather than `Bytes: Show`); the
   nested-binding form reports the same way.
4. **Interning** (`notes/requirements-and-assumptions.md`): span-free
   `Fact` types and shared assumption environments, measured on their
   own. Parameter names are part of type identity, so less is shared
   than the note suggests.
5. **Equality predicates**: `where (From::Repr == Into::Repr)`, the same
   clause as `Into: StackValue::{ Repr == From::Repr }`. Resolved as a
   value; the left side must be a projection and is the side rewritten.
   Planned together with 6, so the operator family is built once.
6. **Constant predicates** (`notes/constant-clauses.md`): `const L >= 0`,
   `const L < Self::LANES`, `const N == 4`, in `where (…)` and in
   `Trait::{ … }`. First fix E2085 (an untyped constant in an impl),
   which also brings back `Vector::LANES`. Then `const_int` parameters,
   the compiler-supplied facts (`LANES`, `SIZE`, `ALIGN`) and the
   interval / difference-constraint solver.

## SIMD (`notes/simd.md`)

7. `extract_lane::<L = …>` and `replace_lane::<L = …>`, once 6 lands.
8. Shuffles need clauses on array elements (`notes/constant-clauses.md`,
   "what the model doesn't cover").
9. Open design questions: masks and lane-wise comparisons (`lanes_lt` vs
   `simd_lt`), literal splat, relaxed SIMD, `v128` at the JS boundary.

## Optimizer

10. **Bounds checks in loops** (`notes/opt-loop-invariant-placement.md`
    follow-ups): the dot product still checks `i >= len` every iteration
    though the loop exits at `i == len`; needs facts about `i` carried
    across iterations.
11. **Short-circuit option B** (`notes/opt-short-circuit-conditions.md`):
    conditions as jumps in the graph builder, for `&&`/`||` whose right
    side has effects. Count what C and D left (39 boolean `if`s) first.
12. **`br_if` with a value**: measure how many valued `if … br … end`
    remain before deciding.
13. `as_chunks` in core has the same never-failing bounds check that
    `as_vectors` had (fixed in 9a911a01).
