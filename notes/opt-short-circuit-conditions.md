# Short-circuit conditions

Status: D and C implemented 2026-12-10 (`ef16b63d`, then the boolean
fold); B open, to decide on what C leaves. See [Results](#results).

## Problem

`a || b` and `a && b` are lowered as values (`lower_short_circuit` in
`tir/lower.rs`):

```
a || b   →   if a { 1 } else { b }
a && b   →   if a { b } else { 0 }
```

That is right where the result is a value (`local ok = a || b`). But most
are an `if`'s condition, and then the program branches twice: once to
compute 0 or 1, once on it.

```wat
a
if (result i32)
  i32.const 1        ;; the answer is known here
else
  b
end
if                   ;; and tested again
  X
end
```

Seen in the generated code:

- `subslice`'s `if (start > len || length > len - start) { trap() }`. With
  `b` folded to 0 the value is `a` itself, yet it stays
  `if (result i32) 1 else 0 end; if unreachable end`.
- `ipv4`'s `!byte.is_ascii_digit()`. `is_ascii_digit` (`core/ascii.wx`) is
  `self >= '0' && self <= '9'`, a function: after inlining, the `&&` reaches
  the condition through the call's wrapper block, then `eqz`, then a
  second `if`.

Across the 46 examples (release, at `093c7cf6`): 153 value-producing
`if`s with a 0/1 constant arm, the signature of a lowered `&&`/`||`.

### What it costs besides instructions

The builder records facts per branch (`Facts::assume_truthy`/
`assume_falsy`, `derive_truthy` in `opt/build.rs`): inside
`if (i < n) { … }` it knows `i < n` and folds checks against it. A
short-circuit condition hides its operands behind a phi: inside
`if (i >= 0 && i < n) { a[i] }` the then-arm knows only that the phi is
non-zero, not `i < n`, so `a[i]`'s bounds check stays. This matters more
than the bytes: it is the same fact the loop bounds-check work needs.

### A related gap: `br_if` is never emitted

`wasm::Instruction::BrIf` exists and is encoded, but nothing produces it:
every `if (c) { break }` becomes `if … br N end`, 241 times across the
examples. Each is two bytes and an extra block where `br_if N` would do.
Independent of the options below, and wanted by option B.

## Option A: lower conditions as control flow in TIR

A `lower_condition(expr, on_true, on_false)` beside `lower_expr`, used
where a condition is lowered (`if`, `trap` guards, loop exits): `&&`, `||`
and `!` pass targets down instead of producing a value, the textbook
translation to conditional jumps.

- For: local to lowering; facts per operand follow for free.
- Against: TIR lowering sees source expressions, not inlined bodies.
  `is_ascii_digit()` is a call there, so the `ipv4` case, and every
  condition behind a `Bool`-returning function, is missed. Conditions
  built by core helpers are the common case. Rejected as the main fix.

## Option B: lower short-circuit conditions as control flow in the builder

The builder (`opt/build.rs`, MIR to graph) runs after inlining, so it sees
`if (eqz (block { if a { b } else { 0 } }))` with the call gone. When an
`if`'s condition is, through wrapper blocks and `eqz`, an `if` with a
constant arm, build the condition as branches to a true and a false
target instead of a value:

```wat
block $true
  block $false
    a  br_if $true
    b  br_if $true
    br $false
  end
  Y  br $done
end
X
```

- For: general, effects in `b` included (`i < n && a[i] == x`: the load and
  its bounds check run only when guarded); facts flow per operand into the
  arms (X knows both `&&` operands were true). The `b` side already knows
  `a` was false today, being built in the inner `if`'s else arm.
- Against: the builder builds one region per construct today; this needs
  blocks and joins it opens itself, with columns for locals the condition
  writes. The output is only compact with `br_if`. The largest of the
  three.

## Option C: fold effect-free boolean `if`s in the builder

At an `if`'s join, when neither arm ran an effect (its region holds only
the branch to the exit), the joined value is a pure function of the
condition and the rows. For boolean results it is boolean algebra:

| arms (then, else) | value |
|---|---|
| `x`, `x` | `x` |
| `1`, `0` | `c` |
| `0`, `1` | `eqz c` |
| `1`, `e` | `c \| e` |
| `t`, `0` | `c & t` |
| `0`, `e` | `eqz c & e` |
| `t`, `1` | `eqz c \| t` |

where `c`, `t` and `e` are known 0 or 1 (`Function::is_bool`), and the
`if` region is not pushed. So `a || b` with a pure `b` is `a | b`, one
branch on it, or none if folded further.

- For: small and local; runs after inlining, so `is_ascii_digit` is
  covered; branchless; facts extend naturally: a truthy `and` gives both
  operands truthy, a falsy `or` both falsy (`derive_truthy` and a
  `derive_falsy` counterpart), so `if (i >= 0 && i < n) { a[i] }` keeps
  `i < n` in the arm.
- Against: `b` is computed even when `a` decides. It is pure and cannot
  trap (no effect ran in its arm), so only work changes; arms are
  comparisons in practice, and no cost threshold is set, as elsewhere.
  An effectful `b` (a load, a call, a trapping check) keeps today's form.

`is_bool` must also recognize `And`/`Or` of booleans, so folds compose
(`a && b && c`).

## Option D: `br_if`

In `codegen/linearize.rs`: an `IfElse` without `else` whose `then` is a
`Break` (no value) or `Continue` to an enclosing label becomes the
condition followed by `br_if` with that label's depth. Independent of the
others; removes the 241 `if … br … end`.

## Recommendation

C and D first, as two commits: together they cover the measured cases
(pure comparisons, inlined `Bool` helpers, conditional breaks) with small,
local changes, and C carries the facts the bounds-check work needs. B
stays the general fix for conditions with effects in later operands;
decide on it after C, by counting what remains (`if (result i32)` with a
constant arm in the output).

## Questions settled

As implemented; the original questions follow each answer.


1. **Booleans only.** A general `select` needs a node, MIR and codegen;
   it would slot in beside the boolean table (`fold_boolean_if`) later.
   A condition that is not itself 0/1 is read as `c != 0`. (Asked:
   booleans only, or a general `select` for any effect-free `if`?)
2. **Nothing is left behind, by construction.** Building arms first
   and closing them as regions later (below) means a folded `if` never
   creates a region, branch or join. An orphan region would break
   `Locations`, which walks from the root while `Dominators` iterates
   every region; undoing a built construct was tried and rejected as
   resting on creation order. (Asked: does a folded `if` leave anything
   behind?)
3. **`br_if` uses `br`'s depth** (`branch_frame`, shared by both). A
   branch with a value keeps its `if`: `br_if` takes its values from under
   the condition and leaves them on the stack when not taken, so the value
   would run first and on every path, then need a `drop`. (Asked: D's
   label depth, and branches with values.)
4. **A true `and` of booleans makes both true, a false `or` both false**
   (`derive_truthy` and `derive_falsy`); a true `or` or a false `and`
   gives nothing, as the fact store holds no disjunctions. `is_bool`
   recognizes `and`/`or` of booleans, so folds and facts compose. (Asked:
   which facts an `or` gives.)

## How C is built

An `if`'s arms are built before its exit join exists (`build_arm` in
`opt/build.rs`): an `Arm` is its effects, still on the builder's
sequence, and its row if it falls through. Only the branch that ends an
arm needs the exit, so the exit is opened once both arms are built, and
`Arm::close` makes each a region then. Between the two, an `if` whose
arms are both pure (no effect, falling through) may fold to values and
bind them instead. A switch builds and closes its arms the same way.

A pure arm's values are computed whichever way the condition goes. That
is safe because nothing in them can trap or act; each was built under its
arm's facts, and the formula reads it only where that arm would run.

## Validation

Planned before implementing; [Results](#results) has what was run.

- Folds: each table row, composition (`a && b && c`, `!(a || b)`), and an
  effectful `b` left as it is.
- Facts: `if (i >= 0 && i < n) { a[i] }` without a bounds check in the arm.
- Execution against the unoptimized reference
  (`codegen::Builder::build_linearized`) for every combination of operand
  values, including a `b` that would trap if evaluated wrongly.
- Counts across `examples/`: the 153 and the 241 above, and sizes against
  `093c7cf6`.

## Results

Across the 46 examples (release):

- D: all 241 `if … br … end` became `br_if`; 26 examples shrank (724
  bytes), none grew.
- C, on top of D: value-producing `if`s with a 0/1 arm went from 153 to
  39; 17 examples shrank (1032 bytes), none grew. The 39 left have an
  arm with effects: option B's case.
- Restructuring arms as build-then-close changed no output byte.

Tests, in `opt/build.rs`:

- `boolean_ifs_fold_to_formulas_of_their_conditions`: each table row,
  chains, negation and a mix leave no `if`, and give the unoptimized
  build's results for every operand combination in `-1..=2`.
- `a_boolean_if_whose_arm_can_trap_stays_an_if`: `b != 0 && a / b == 2`
  keeps its `if` and does not divide by zero.
- `a_true_and_proves_both_sides_in_its_arm`: `if (i > 2 && i < len)
  { bytes[i] }` and `if (i <= 2 || i >= len) { 0 } else { bytes[i] }`
  have no bounds check left, and read the right bytes.

Each of the fold, the `and` fact and the `or` fact was switched off in
turn; the test meant for it then fails.
