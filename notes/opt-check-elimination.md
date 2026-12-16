# Proving checks redundant in `opt`

Status: exploration, 2026-12-06. Nothing here is decided or implemented. It
records a problem measured at `6175789`, one candidate design, and the
alternatives it was weighed against, so a later decision starts from them.

## Problem

A slice access `bytes[at]` lowers to a check, `if (at >= len) { trap }`,
before the load. `opt::build` removes the check when a dominating condition
already decides it, but how much it removes depends on how a loop's exit is
written. The same byte sum, built with `wx build`:

| exit test | check on `bytes[at]` |
|---|---|
| `if (at == len) { break }` | kept, one `at >= len` per iteration |
| `if (at >= len) { break }` | removed: the false side is `at < len` |
| `if (at < len) { continue … }` | removed |

Only the first form needs a fact from an earlier iteration: `at != len` decides
`at >= len` only together with `at <= len`, and that holds only because `at`
starts at 0, grows by 1, and leaves the loop at `len`. Core writes the first
form throughout (`valid_up_to`, `char_count`, `is_ascii`, `bytes_match`,
`Builder::write_str`, `write_char`, `push_mapped`), and so will users.

The remaining checks in `examples/text` (5.6 KB, 86 `unreachable`s), by why
they stay:

- **A loop invariant**: the `==` exits above, and countdown loops
  (`trim_ascii_end`, `Chars::next_back`: `at - 1` until `at == 0`).
- **A step that is not 1**: `valid_up_to` continues with `at + width` after
  checking `width <= len - at`, so its accesses `bytes[at + 1]` to
  `bytes[at + 3]` are in bounds, but only by arithmetic over three values.
- **A value joined from several paths**: in `Chars::next`, `width` comes out
  of `decode`'s four returns, and on each of them `width - 1 < len` was
  already checked, so `subslice`'s `width > len` cannot hold. No single
  dominating condition says so.
- **A real check**: `Builder::write_str` checks `to < capacity` per byte. It
  can fail (the buffer may be too small); it could be one check before the
  loop instead, which is a different transformation (see "Out of scope").

### Why `build` cannot do it

`Facts` (`opt/build.rs`) is a scoped stack filled during `build`'s single
structured walk: a node against a constant, or a comparison implying another
over the same two nodes. Two limits are structural, not missing rules:

- When the body of a loop is built, its header's phis are placeholders: the
  back edges, which say what the phis become, are built after the body. A
  fact about every iteration cannot be known during the walk that builds the
  iteration.
- The facts relate at most two nodes, without arithmetic, so `at + width <=
  len` is not expressible.

The doc on `Facts` already sets a "dedicated BCE pass" with difference
constraints and induction-variable ranges apart from `build`, to keep
wrap-around reasoning in one place. This note explores what that pass could
be.

## A candidate: linear constraints over the graph

A pass between `build` and placement (`function.rs`'s pipeline) that asks, of
each comparison node used as a condition, whether the facts at that point
decide it, and folds it when they do. An `if` whose condition folds drops its
dead arm; a check folding to false drops its trap.

### Data

- **Facts** are linear inequalities over integers, `Σ aᵢ·xᵢ <= c`, whose
  variables are graph nodes. Unsigned and signed comparisons go into separate
  systems: a node's unsigned value and its signed value are different
  integers.
- **Wasm arithmetic enters a system only where it does not wrap.** A node
  `at + 1` is the integer `at + 1` when the facts at that point prove
  `at + 1 <= u32::MAX`, here from `at < len <= u32::MAX`; otherwise it is a
  fresh variable bounded by its type. `len - at` is `len - at` only under
  `at <= len`. Every wrap-around argument lives in this one translation.
- **Every variable** of a system carries its type's bounds (`0 <= x <=
  2³² - 1` for an unsigned `i32`), and a load of a narrow type carries its
  narrower range (`i32.load8_u` is at most 255).

### Where facts come from

1. **Dominating conditions.** The graph is structured, so dominance is
   nesting: an `if`'s `then` arm has its condition, its `else` arm the
   negation, and everything after a check's trap arm has the check's negation.
   The walk keeps a scoped stack, as `build` does, but of constraints.
2. **Joins, per row.** A phi's fact holds if it holds of each row's value
   under the facts where that row's branch was taken. A row whose facts
   contradict the current ones is skipped: after `width != 0`, the
   `sequence` row giving `0` is not one this path can have come from. This
   needs the facts at each `Branch`, which the walk has when it passes it.
3. **Loop invariants, proven by induction.** For a loop's header:
   - Take candidate inequalities over its phis from the comparisons in the
     loop: exits (`at == len` suggests `at <= len`) and checks (`at >= len`
     suggests `at < len`).
   - Keep those that hold on the entry row, under the facts before the loop.
   - Assume the rest at the header, walk the body, and at each back edge check
     each candidate with the phis replaced by that row's values. Drop those
     that fail and walk again, until none fail.

   This is the Houdini algorithm (Flanagan and Leino, 2001): a fixed point
   over a finite set of guesses, so it ends, and no widening is needed. What
   survives is an invariant, so the body's walk under it is sound. Candidate
   generation is the only heuristic part; a missing candidate costs a check,
   never correctness.

### Queries

Is `x < y` implied here? Add its negation, `x >= y`, and look for a
contradiction by Fourier–Motzkin elimination. That is exponential in the
worst case, so a query would be bounded (variables, rows) and answer "not
proven" past the bound. LLVM's `ConstraintElimination` takes the same
approach. The systems here are small: the facts on a path through one
function after inlining, a handful of variables per comparison.

### What it decides, worked through

- **`char_count`:** candidate `at <= len`. Entry `0 <= len` holds; the back
  edges continue with `at + 1` under `at != len` and the assumed
  `at <= len`, so `at < len`, so `at + 1 <= len` and no wrap. The check
  `at >= len` is then false.
- **`valid_up_to`:** candidate `at <= len`. The ASCII back edge is as above.
  The other continues with `at + width` under `!(width == 0 || width > len -
  at)`, so `width <= len - at` (no wrap, since `at <= len`), so `at + width
  <= len`. Its accesses: `width` joins `sequence`'s rows, and after `width !=
  0` every possible row has `width >= 2`, so `bytes[at + 1]` is in bounds; the
  `at + 2` and `at + 3` accesses are under `width >= 3` and `width == 4`.
  Every check in the loop folds.
- **`Chars::next_back`:** the scan starts at `len - 1` under `len != 0` (no
  wrap) and continues with `at - 1` under `at != 0`. Candidate `at < len`
  holds on entry and is kept by the back edge. The `decode` after the loop
  reads at the exit row's `at` under the same facts.
- **`Chars::next`:** `width` joins `decode`'s four rows, each under the check
  before it (`len != 0`, then `1 < len`, `2 < len`, `3 < len`), so `width
  <= len` on every row, and `subslice`'s `width > len` folds.
- **`write_str`:** `from == len` gives `from <= len`, and the source check
  folds. The destination check `to < capacity` stays, as it should.

### How it could sit with `build`

Two ways, not compared in depth yet:

- **Rewrite the built graph.** The pass folds conditions in place and removes
  dead arms. It needs graph editing beyond `node_replacements`: removing a
  region's arm, and the joins' rows the arm gave.
- **Analyze, then build again.** The pass only computes facts, per loop
  header and per check, keyed by MIR position, and `build` runs a second
  time seeded with them, so its existing folding drops the arms. Graph
  editing stays out, at the cost of building twice for functions where the
  analysis found something.

Either way there would be two reasoning engines. If this pass works,
`build`'s `Facts` could become a client of it (its constant and two-node
facts are special cases of the constraints) rather than stay a second one.

## Alternatives

- **A rule for the `==` loop shape.** "A phi starting at a constant `<= n`,
  stepping by 1, leaving at `== n` is `< n` inside." It fixes the table above
  and nothing else in the list: not countdowns, not `at + width`, not
  joins. Each further shape would be another rule.
- **Intervals with widening** (abstract interpretation over constant ranges).
  It handles constant bounds well, but `len` is not a constant: `at <= len`
  relates two variables, which an interval domain cannot hold.
- **Difference constraints (DBM, octagons).** `x - y <= c` covers `at <=
  len` and `at + 1 <= len`, and decision is polynomial, but `at + width <=
  len` has three variables. `valid_up_to` and core's other multi-byte steps
  are outside it.
- **Induction-variable analysis à la LLVM's scalar evolution.** Recognize
  `{start, +, step}` recurrences and trip counts, and rewrite exits
  (`IndVarSimplify`). It is the most precise on counted loops, and the most
  machinery: recurrences, trip counts and their wrap flags as a separate
  algebra. The Houdini step gets the invariants these loops need from the
  same solver that answers queries.
- **Loops that never index.** A library-side measure, which complements any of
  the above. `Chars` shrinks its slice, so its first-byte load already has no
  check: `len != 0` decides `0 < len`. A shrinking byte iterator over slices
  would make most of core's loops check-free by construction. Index loops
  remain, in user code and wherever a position is the point, so it does not
  replace the analysis.
- **Index types that carry their bound** (an index valid for one slice). A
  language feature, with the most guarantees and the most design cost.

## Out of scope here

- **Hoisting a check that can fail** (`to < capacity` per byte becoming
  `self.len + len <= capacity` once): loop versioning, or a library change
  (`Builder::reserve` before the loop).
- **Loads whose result is unused** stay, since a load past memory's end traps.
  Removing them needs the slice's validity as a fact, a question of what
  a pointer type promises.
- **Peepholes seen in the same output:** `(x & 0xC0) & 0xFF` from narrow
  integer re-masking, and `if (result i32) 1 else 0` around a comparison.
  Small folds in `opt/fold.rs`, independent of this.

## Open questions

- Which candidates the invariant step generates: only from comparisons in the
  loop, or also equalities between phis (`to - from` constant in
  `write_str`)?
- Rewriting the graph or building twice, and what each costs in time on the
  benchmarks.
- Bounds on a query's size, and whether `i64` variables (wasm64 memories)
  need anything beyond their own type bounds.
- How to test it: execution tests in Wasmtime for behavior, plus assertions
  that the traps are gone, at the graph or on the emitted MIR.
- Whether `build`'s `Facts` should be retired into it, and when.
