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
   `Trait::{ … }`. Untyped impl constants landed (`Vector::LANES`).
   Next, constants in a generic frame (an impl's or a package's
   parameters) become opaque in generic bodies, with
   `where (const Wrap<T>::K: u32)` to state their range
   (`notes/constant-clauses.md`, "Constants in a generic frame"); today
   they are evaluated with abstract arguments and fail with E2042 at the
   definition. Then `const_int` parameters, the compiler-supplied facts
   (`LANES`, `SIZE`, `ALIGN`) and the interval / difference-constraint
   solver.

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

## Wasm target (`notes/wasm-target.md`)

14. **`target` in `wx.json`**: a release preset with per-extension
    `"native"`/`"absent"` overrides, resolved into the set of native
    extensions the backend reads. Settle the open points (dependent
    extensions first).
15. **Sign extension through legalization**: core writes `i8`/`i16`
    arithmetic with `i32_extend8`/`i32_extend16`; codegen expands them to
    the shift pairs unless `sign-ext` is native. Needs no target
    to start: with none, output should not change.

## Found while reworking the examples (2026-12-11)

Needs that came up in `sha256`, `binary` and `postcard`, each with what was
done meanwhile.

16. **Generic traits for memory sizes** (`notes/generic-traits.md`, "Use:
    memory sizes"): `Self: From<u32>` and `u64: From<Self>` on
    `PointerSize` replace `sha256`'s own `SizeExt`. The lossy directions
    stay out of core; `sha256`'s pbkdf2 truncates `out.len()` to `u32`.
17. **Exclusive field borrows** (`.&mut`, `notes/borrow-bindings.md`):
    passing a field of a `M::*S` exclusively, as `self.chunk.&mut`, is
    designed but not parsed. Meanwhile a `mut` field is written in place
    (`out.words[0] = …`), and only a function taking the field needs the
    borrow.
18. **Uninitialized typed allocation**: core's allocator has
    `allocate_value` (needs a value) and `allocate_slice_uninit` (slices
    only); nothing returns a `Mem::*T` for a sized `T` that cannot be a
    stack value. `wasi_sha256` writes
    `transmute(arena.allocate(Layout::of::<T = Digest>()))`, and
    `sha256::hasher_at` exists for the same reason.
19. **Bytes into values.** Reading integers at runtime offsets is still
    byte by byte (`binary`, `postcard`). Settled direction: a value's bytes
    are a view (`ptr::bytes_of`, landed: any byte is a valid `u8`); bytes
    into a value are each type's own conversion (`u32::from_le_bytes`),
    not a generic operation. Open: that conversion's input, a fixed-length
    subslice (`M::&[u8; 4]`, which needs a constant length from a slice)
    or a slice and an offset. Tried and dropped: a generic
    `view::<T>(at) -> M::&T` gated by a `Plain` marker trait, whose impls
    were unchecked claims about every type; `alignment.md` still holds.
20. **A constant parameter typed by a sibling's member**
    (`const N: M::Size`): the type now resolves (memberships are
    published first); the constant is still "not fixed by its
    declaration". Proposed meaning: shorthand for `const N: const_int`
    with `where (const N: M::Size)` (`notes/constant-clauses.md`,
    "Untyped parameters").
21. **Optimizer idioms seen in the examples** (see "Optimizer" above):
    - `(x >> n) | (x << (32 - n))` is not recognized as a rotate;
      `sha256` shrank 489 bytes when it switched to `u32::rotr`.
    - An `& 0xFF` whose operand already fits in 8 bits stays; needs value
      ranges.
    - A caller's own length check followed by the callee's identical one
      (a reader checks `remaining() < 4`, then indexes) is not merged.
22. **Monomorphization over memories repeats memory-independent work.**
    `sha256`'s `finish<Out>` was copied once per output memory together
    with the final compression until that part moved into a function
    without `Out`. Worth a lint or a note in the guidance before an
    optimization: the fix was a better split, not a compiler change.
