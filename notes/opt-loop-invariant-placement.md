# Loop-invariant placement

Status: implemented 2026-12-10 (`Locations::loop_depth`, `shallowest` in
`opt/placement.rs`), and the division change ("Follow-up") on top of it.
Changes one rule of
[placement](opt-placement.md) ("Availability and read sites"):

> Do not move a value outside a loop when all its readers are inside that
> loop. Broader loop-invariant hoisting is a separate optimization.

This note is that optimization.

## Problem

Placement puts every pure computation at the latest point that still
reaches all its readers: the nearest common dominator of the read sites
("C. Latest placement from all readers"). When every reader is inside a
loop, so is the computation, and it runs on every iteration even when none
of its inputs changes there.

Until now a trap often hid this. A division stays an `Effect::Trapping`
where it was written, so `len / 4` written before a loop ran once. Making a
division by a safe constant pure (kept aside, see "Follow-up") moved
`examples/simd_dot`'s `len / 4` into the vector loop. The same already
happens to every pure computation: `n - 1` in `while i < n - 1`, an address
base `p + 16 * k` with an invariant `k`, a scaled length.

Wasm's optimizing tiers hoist loop invariants themselves, but its baseline
compilers (Liftoff, Winch) do not, and wx's output should be good as
written.

## Rule

For each ordinary computation, placement already knows two points:

- **earliest**: the deepest definition point of its inputs ("B.
  Dependency ordering and earliest availability"), where it could first be
  computed;
- **latest**: the nearest common dominator of its readers, where it is
  placed today.

earliest dominates latest (placement reports `Unavailable` otherwise), so
the dominator tree has a path from latest up to earliest. Place the
computation at the point on that path enclosed by the fewest loops, and
among those the latest one.

This is the scheduling step of Click's global code motion ("Global Code
Motion / Global Value Numbering", PLDI 1995): schedule early, schedule
late, then choose on the path between them by loop depth.

What follows from it without further rules:

- **Loop variables stay.** A loop-header phi is fixed at its loop body's
  entry. A computation that reads one, directly or through other
  computations, has its earliest point inside that loop, so the path never
  leaves it. Nothing has to mark which values vary.
- **Nests.** A computation that varies with an outer loop but not an inner
  one has its earliest point in the outer body; the shallowest point on the
  path is in the outer body before the inner loop.
- **Trees move together.** Computations are placed consumers first. Once a
  consumer is hoisted, its inputs' reader is the consumer's new location,
  so their latest point is outside the loop too and they nest in it as
  before. `(n - 1) * 4` leaves the loop as one nested expression with one
  local.
- **Readers inside and after a loop.** Today such a value is placed inside
  the loop before the exit decision (placement's "Why region ancestry is
  insufficient"). If its inputs exist before the loop, it now goes there.
- **Within one loop level nothing changes.** "The latest one" on a tie
  keeps a computation in the branch that reads it, as now. Only loops pull
  a computation up.

## What may move

Only what placement already places freely: pure computations
(`NodeKind::Binary`, `Unary`, `Compare`, `Convert`, the SIMD kinds).
Effects stay in order where they are written:

- loads: an invariant load leaves a loop only if nothing in the loop
  writes where it reads, which needs alias analysis;
- trapping operations, including bounds checks and divisions that can trap:
  hoisting a trap would make a loop that runs zero times trap;
- calls, global and memory operations.

Leaves (constants, parameters, static pointers) are emitted at each use
and do not move.

## Costs accepted

- **Work that is not needed.** A hoisted computation runs once even when
  the loop runs zero times or only a rarely taken branch reads it. It is
  pure and cannot trap, so the result is the same; the cost is at most one
  evaluation.
- **A local for a single reader.** A computation with one reader is nested
  in it without a local ("Single-use expression nesting"). Hoisted out of
  its reader's loop it becomes `Stored`: one local, read once per
  iteration. Every invariant computation is hoisted, with no cost
  threshold: a `local.get` is never more work than the operation it
  replaces, and tuned thresholds are what wx avoids.
- **Longer-lived locals.** A hoisted value's local lives across the whole
  loop. Wasm locals cost nothing by themselves; engines allocate registers.

## Prerequisite checks (2026-12-10)

Read against `opt/dominators.rs`, `opt/locations.rs` and `opt/placement.rs`:

1. **The before-loop point.** Control edges (`Dominators::build`): the gap
   before a `Region` effect of a loop has an edge to the body's position 0,
   and every `continue` (a `Branch` to the `LoopHeader` join) another, from
   inside the body. Those come from points the body entry dominates, so the
   body entry's immediate dominator is always the gap before the loop
   effect, wherever the loop is: first effect of an arm (the arm's gap 0),
   inside another loop's body, or after other statements. A wx loop always
   enters its body; its exit decision is inside it.
2. **`Stack` placements.** `Placement::build` chooses locations, then
   `schedule` groups stored computations by gap, then `stack_exit_values`
   decides which construct results stay on the stack by walking the stored
   computations scheduled at the gap after the construct. A hoisted
   computation is one of them, so the decision sees it like any other;
   nothing to change there.
3. **Breaks out of an outer loop.** Branches to an outer construct's exit
   are control edges like any other, so dominance accounts for them; this
   stays a test.
4. **Output without loops.** Every point has depth 0, the walk keeps the
   latest point, and placement is unchanged by construction. The size
   comparison over `examples/` checks it.

One claim of an earlier draft was wrong: a point on the path can be
shallower than earliest, because a loop body dominates the gap after the
loop (placement's "Why region ancestry is insufficient"). A computation
whose earliest point is inside a loop and whose readers are after it is
placed after it, as now. The walk's shortcut is therefore to stop at depth
0, not at earliest's depth.

Baseline (release build at `9a911a01`): all 46 examples build; 29 contain
loops, the most in `sha256` (56), `telegram_bot` (31), `wasi_sha256` (28),
`matrix` (24) and `text` (20). The existing placement tests over loops
(`a_loop_value_shared_with_the_return_is_computed_inside_the_loop`, the
swap and rotation tests) read loop variables and must pass unchanged.

## Implementation structure

Three pieces, each where its data already lives.

**`Locations`: loop depth per region.** A structural fact, so it belongs
with the other structural indexes. `Locations::build` already walks
regions from the root with each region's entry, parents before children;
the same walk fills `loop_depths: Vec<u32>`, a region's depth being its
entry region's plus one if it is a `RegionKind::Loop`. Arms take their
construct's entry, so they share the parent's depth; wrappers have no
points and need no depth. Query: `Locations::loop_depth(Location) -> u32`.

**`Placement::build`: choose on the dominator path.** In the
latest-placement pass, after `location` (latest) is found and checked
against `definition` (earliest):

```rust
/// The point on the dominator path from `latest` up to `earliest` that the
/// fewest loops enclose, the latest of those.
fn shallowest(latest, earliest, dominators, locations) -> Location {
    let mut best = latest;
    let mut depth = locations.loop_depth(latest);
    let mut point = latest;
    while depth > 0 && point != earliest {
        point = dominators.immediate_dominator(point).expect("earliest dominates latest");
        let here = locations.loop_depth(point);
        if here < depth { (best, depth) = (point, here); }
    }
    best
}
```

The walk stops at depth 0 or at earliest, and is as long as the
computation's dominator path at most. `Dominators` keeps its interface.

**Nested versus stored.** Today a computation with one reader is `Nested`
at that reader and anything else `Stored`. A nested computation is built
inside its consumer, so it can be nested only where the consumer runs: one
reader *and* the chosen point equal to latest. A hoisted single-reader
computation is `Stored` at its point. Its own inputs are placed afterwards
(consumers first) with the hoisted point as their reader, so they nest in
it there: a whole invariant tree leaves the loop with one local.

Nothing else changes: the final validation already checks every actual
placement against every read and every input; `schedule` and
`stack_exit_values` consume the chosen points; `emit.rs` emits a gap's
stored computations before its effect, so before the loop.

## Order of work

1. `Locations::loop_depth`, with a unit test over a nest of loops, an arm
   inside a loop and a loop inside an arm.
2. `shallowest` and the nested rule in `Placement::build`, with the
   placement tests in "Validation".
3. Execution tests and the size comparison against the baseline; point the
   rule in `opt-placement.md` here.
4. The division change ("Follow-up") as its own commit.

## Validation

- Placement unit tests: an invariant computation goes before its loop; one
  that reads a loop variable stays; a nest hoists to the right level; an
  expression tree moves with one local; a value read inside and after a
  loop is hoisted when its inputs allow; a function without loops plans as
  before.
- Execution tests: loops that run zero times and loops that break on their
  first iteration, with hoisted values read inside and after them.
- Output across `examples/`: compare sizes before and after and read the
  changed loops; programs without loops must encode byte for byte as
  before.

## Results (2026-12-10)

Against the baseline, 13 of the 46 examples change, all with loops; none
without loops does. Most grow by 4 to 20 bytes, the locals of hoisted
values; `sha256` shrinks by 15. What moved, read in the output:
`simd_dot`'s tail length and address leave the scalar loop; `ipv4`'s
leading-zero test reads `text[at]` at an octet's start, so its bounds
comparison and address are computed once per octet instead of in the
digit loop (the trap check itself stays where written); `search`'s
`start + 1` for `continue :outer` runs before the inner loop instead of
on its mismatch path, at most once per outer iteration either way.

Tests: `Locations` (`loop_depth_counts_the_enclosing_loops`), placement
(an invariant before its loop, a tree with one local, a nest, reads inside
and after loops with a `return`, a `continue :outer`), the path-removal
dominance oracle over two hoisting bodies, and an execution comparison
against the unoptimized reference for loops that exit on their first
iteration or read a hoisted value only in a rare arm.


The division change waits on this: a division or remainder whose divisor is
a constant that cannot trap (not 0, and for `div_s` not -1; `rem_s` by -1
folds to 0) becomes a pure `NodeKind::Binary`, so equal divisions are
shared and placement schedules them. It landed after this: `simd_dot`'s
`len / 4` is computed once, before the vector loop, and the two equal
divisions are one. 19 examples shrink (up to 36 bytes, `ipv4` and
`snake`), none grows. Only the operands' own values may make a
division pure, never facts of the path that reaches it
(`if d != 0 { x / d }`): a pure node is shared and placed freely, so it
could be moved before the check.
