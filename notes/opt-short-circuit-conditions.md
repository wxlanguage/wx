# Short-circuit conditions

Status: investigated 2026-12-10, nothing implemented. Options and a
recommendation; the decision is open.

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
| `1`, `0` | `c` |
| `0`, `1` | `eqz c` |
| `1`, `e` | `c \| e` |
| `t`, `0` | `c & t` |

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

## Questions to settle

1. C's scope: booleans only, or a general `select` for any effect-free
   `if` with values (`if c { x } else { y }`)? `select` needs a node, MIR
   and codegen; booleans need nothing new.
2. Does an `if` whose arms ran no effects and whose columns all fold leave
   anything behind? The builder must not push its region; check
   `Effect::Region` consumers (`uses`, `placement`, `emit`) handle a
   region that is never pushed (its arms' regions exist in the arena).
3. D's label depth: `linearize.rs` tracks block nesting for `br`; confirm
   `br_if` uses the same depth and that a `Break` with a value is left as
   it is (its value would need `br_if`'s operand order).
4. Facts through `or`: a falsy `a | b` gives both falsy; a truthy one gives
   nothing usable (no `or` facts), consistent with the fact store's
   single-constant facts.

## Validation

- Folds: each table row, composition (`a && b && c`, `!(a || b)`), and an
  effectful `b` left as it is.
- Facts: `if (i >= 0 && i < n) { a[i] }` without a bounds check in the arm.
- Execution against the unoptimized reference
  (`codegen::Builder::build_linearized`) for every combination of operand
  values, including a `b` that would trap if evaluated wrongly.
- Counts across `examples/`: the 153 and the 241 above, and sizes against
  `093c7cf6`.
