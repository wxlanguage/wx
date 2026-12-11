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
