# Alignment is layout, not a reference invariant

Status: decided with Artem (2026-12-11). Nothing in the compiler changes:
codegen already emits each load's natural width as its alignment hint, and
the optimizer uses no alignment facts.

## Decision

A reference does not promise that its address is aligned. Alignment is a
property of layout: `Sized::ALIGN`, field placement and allocators put data
at its alignment, so ordinary data is aligned, but viewing bytes at any
offset as a wider type is allowed.

## Why

Wasm never makes misalignment undefined:

- Plain loads and stores, `v128` included: the memarg alignment is a hint.
  A misaligned access is correct, at worst slower on some engines.
- Atomics (threads proposal): alignment must equal the access width, or the
  access traps. A trap, so still memory-safe.

Rust promises alignment because LLVM and native hardware rely on it; a
broken promise there is undefined behavior. WX on Wasm has no such reason,
and inventing the invariant would cost:

- Zero-copy views of byte buffers: `M::&[u8]` at any offset as `M::&u32`,
  `M::&[u32]` or a header struct. This is the common case in the examples
  (binary formats, hashing, network packets), which today assemble integers
  byte by byte.
- The safety rule for viewing bytes as `T` stays two conditions: enough
  bytes, and every bit pattern of `T` valid. In memory any byte is a valid
  `u8` or `i8` (a signed load makes it canonical), any four bytes a valid
  `u32` or `f32`; `Bool`, `Char` and enums constrain their bits.
- Packed layouts need nothing extra.

What a promise would have bought, and where it goes instead:

- Atomics that cannot trap from misalignment. Atomics get their alignment
  guarantee in their own design (trap as Wasm does, or an atomic type whose
  values are only made at aligned addresses), so only code using them pays.
- Alignment facts for the optimizer (`addr & 3 == 0`). None is used today.
- An accurate memarg hint. The natural width stays the hint: correct for
  laid-out data, harmless for a view.

## Consequences

- `notes/constant-clauses.md` listed a cast rule allowing `M::&[u32]` as
  `M::&[u8]` "but not back"; that rule is superseded.
- A value's bytes can be viewed wherever the value lies (`ptr::bytes_of`).
  Bytes read as a value need no alignment either; that direction is each
  type's own conversion (`notes/next-steps.md`, item 19). Wasm memory is
  little-endian; big-endian formats swap (`u32::swap_bytes`).

## Custom alignment: `Aligned<T, N>` (idea)

Status: explored 2026-12-14, not implemented yet.

Instead of adding `#[align(N)]` and `#[packed]` struct attributes, custom
alignment can be a single compiler-known wrapper type in `core`:

```wx
#[intrinsic]
pub struct Aligned<T: Pointee, const N: const_int>(pub value: T) where (
    // N is a power of two (see "Constraining N" below)
);
```

Layout: `align = N`, `size = align_up(T::size, N)`.

### Why one type covers both raising and lowering alignment

Because WX references do not promise alignment (above), lowering alignment
(`Aligned<u32, 1>`) is sound and needs no Rust-style restriction against
taking `M::&T` to a packed field. One type handles every case:

- **Over-aligning a value or buffer:** `Aligned<[u8; 64], 16>` for SIMD,
  `Aligned<u32, 64>` for cache-line separation.
- **Per-field alignment:** `a: Aligned<u32, 64>, b: Aligned<u32, 64>` in one
  struct (which a struct-level attribute cannot express).
- **Whole-struct alignment without wrapping fields:** a zero-sized marker
  field `_align: Aligned<(), 16>` raises the enclosing struct's alignment to
  `16` with no extra data and no change to field access.
- **Packed structs without `#[packed]`:** combining `#[fixed_order]` with
  `Aligned<T, 1>` fields gives zero padding and `ALIGN == 1` (and allows
  mixed alignments in the same struct). A `#[packed]` attribute remains
  optional ergonomic sugar later if large wire structs need it.

### Wasm memarg hints

- Wasm binary format always encodes an `align` hint ($\log_2(\text{bytes})$);
  omitting `align=` in WAT defaults to natural width, while `align=1`
  (`align_log2 = 0`) means "any byte address".
- Wasm validation forbids `align` hints wider than the instruction's natural
  width (`i32.load` max is `4`), so raising alignment (`Aligned<u32, 16>`)
  only affects memory layout, not the load/store hint.
- Lowering a direct access through `Aligned<T, N>` with `N < T::ALIGN` can
  cap `align_log2` to `min(natural_align, N)`, while reading through a plain
  `M::&T` keeps natural width as a harmless hint.
- Future atomics (which trap in Wasm if misaligned) can require
  `const N >= T::ALIGN` or `const N == T::SIZE` in their own signatures.

### Constraining `N` to a power of two

Two options that keep the `const SUBJECT op RIGHT` shape of
`notes/constant-clauses.md` without an SMT solver:

1. **Set type via `:`** (`const N: Alignment`, per `notes/constant-clauses.md`
   "Sets"): membership check on concrete values, identity/compiler-fact on
   generics. No expression reasoning needed.
2. **Lowest-set-bit identity** (`const N > 0, const N == N & -N`): avoids an
   enum while keeping `N` alone on the left and all computation on the right.
   $O(1)$ to check via const-eval when concrete and syntactic/equality
   matching (plus a compiler fact on `T::ALIGN`) when generic; does not
   automatically derive power-of-two from other expressions like `1 << K`.

If a stricter over-alignment-only bound is ever wanted, `const N >= T::ALIGN`
composes in the same `where (…)` clause (making `Aligned<u64, 4>` a compile
error instead of silently widening).

### Dependencies

1. **Untyped `const_int` parameters + constant comparison clauses**
   (`notes/constant-clauses.md`, item 6 of `notes/next-steps.md`).
2. **`Aligned<T, const N>` in `core` + `tir/layout.rs`** (works for
   `T: Sized` immediately).
3. **GATs → `Pointee`** (`notes/pointee-and-sized.md`) to generalize `T`
   from `Sized` to unsized pointees (e.g. `Aligned<[u8], 16>`).
