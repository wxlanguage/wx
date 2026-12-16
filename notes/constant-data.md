# Constant data

Status: designed 2026-11-29, not implemented.

One deduplicated store for every finished constant value: a constant's
memoized value, a constant argument in a type, and static data placed in a
memory. Equal content is one entry, so a reference to constant data is stable:
the same content is the same reference. Constant parameters build on it for
aggregate and pointer arguments (`notes/constant-parameters.md`).

## State before this change

- Evaluation computes on a stack of `ConstScalar`s, each a Wasm number and
  the `Primitive` it means. A finished value is `ConstValue`, its flat scalars.
- Each string or array literal creates an `Allocation { memory, align, bytes,
  relocations }`, pushed onto `Solver::allocations` without deduplication.
  An address in a value is `Val::MemoryOffset { alloc, offset }`, and an
  address written in data is a relocation `(offset, AddressTarget)`: another
  allocation, or `DataEnd(memory)`.
- Lowering deduplicates afterwards: `StaticData` interns allocations by
  content into MIR static entries (`tir/lower/statics.rs`).
- A constant in a type is `Type::Value { bits }`: one scalar's bits, read by
  the position it fills. Aggregates cannot be one.

## Two tiers

Evaluation never interns intermediate results.

**Working form, while computing.** The scalar stack stays. A pointer in the
working form points at an interned blob, `(memory, blob, offset)`, or, once
constants can mutate memory, at a scratch allocation local to this
evaluation. Data that never changes, a literal's bytes, is interned where it
is created, which is where `Solver::allocations.push` happens today.

**Freezing, when a value is finished** (a constant instance, or a function
instance's static data):

1. Walk the result's scalars, following pointers into scratch allocations,
   depth first.
2. Encode each reachable scratch allocation canonically, interning its
   children first, so its relocations name blobs; intern it.
3. Drop the scratch allocations nothing reaches.
4. Memoize the frozen value: a scalar, or an aggregate referring only to
   interned data.

Freezing costs one walk over each finished constant's reachable data, once.
Reading another constant borrows its frozen value; mutating it would copy it
into scratch first. While constants cannot mutate data, nothing needs
freezing: every allocation is interned when created.

rustc evaluates constants the same way: local allocations while computing,
then interning what the final value reaches (`intern_const_alloc_recursive`).

## The store

```rust
pub struct ConstData {
    bytes: Vec<u8>,                       // every blob's bytes, contiguous
    relocations: Vec<(u32, Target)>,      // every blob's relocations
    blobs: Vec<Blob>,                     // by ConstDataIdx
    index: HashTable<ConstDataIdx>,       // hashed by a blob's contents
}

struct Blob {
    bytes: (u32, u32),                    // start and length in `bytes`
    relocations: (u32, u32),              // sorted by offset
}

enum Target {
    Data { memory: MemoryIdx, blob: ConstDataIdx, offset: u32 },
    DataEnd(MemoryIdx),
}
```

- A blob is keyed by its bytes and its relocations, hashed from the slices
  already in the store, so each blob's contents are stored once and never
  copied into a key (`HashTable`, as `StaticData` already uses).
- Constants are immutable and cannot refer to themselves, so blobs form a
  DAG: children are interned before their parents, and a parent's key holds
  its children's indices. Equal content is one index at any depth.
- A blob has no memory; placing it in one is the pair (memory, blob).

## Canonical encoding

A value has exactly one encoding for its type, or interning cannot make
equal values one index:

- the type's flat scalars in `Repr` order: fields in declaration order,
  flattened, zero-sized ones dropped, array elements in order;
- each scalar at its own width (`u8` one byte, `u32` four), little-endian,
  packed, no padding;
- one form per value: `Bool` is 0 or 1, an enum a valid variant's repr, a
  `Char` a scalar value, a float's NaN canonical
  (`notes/constant-parameters.md`, "Floats");
- an address slot as wide as its memory's `Size`, its bytes zero, its target
  a relocation.

Packed and in declaration order rather than in memory layout: layout depends
on `#[fixed_order]` and on alignment, and a value's identity must not. Placing
a blob reorders it into its layout; little-endian is Wasm's, so a byte array
is copied into a data segment as it is.

Example, `const S: heap::&[u8] = "hello";` in a `u32` memory:

- blob A: bytes `hello`, no relocations;
- blob B: 8 bytes, a zeroed address then the length 5, with the relocation
  `(0, Data { memory: heap, blob: A, offset: 0 })`;
- the value: `Type::Aggregate { ty: heap::&[u8], data: B }`.

## Constants in types

```rust
Value { bits: u64 },                        // one scalar, inline
Aggregate { ty: TypeIndex, data: ConstDataIdx },
```

- One scalar is always `Value`, read by the position it fills: an array
  length, or a scalar constant argument. Lengths and scalar arguments, the common case,
  never touch the store.
- Zero or several scalars are `Aggregate`, a value of `ty`; a zero-sized one
  is `Aggregate { ty, EMPTY }`. `ty` makes it self-describing: `A(1, 0)` and
  `B(1, 0)` share a blob and stay two types, and display and hover can render
  the value without context.
- Only concrete values enter the store. An aggregate with an abstract part
  stays symbolic (a `ConstRef`, or a later constant expression) until
  substitution makes it concrete.
- One constructor, `intern_constant(ty, value)`, encodes and interns, and
  keeps the forms unique; nothing else makes either variant.

## Stable references

- Layout places each distinct (memory, blob) once, at the largest alignment
  any use asks for. Two addresses into constant data are therefore equal at
  runtime exactly when their targets (memory, blob, offset) are equal.
- A pointer into constant data can be a constant argument, identified by its
  target. By-content identity (rustc's, which promises no stable addresses)
  and by-address identity agree here, because equal content is placed once
  per memory.
- Rule: address equality in a constant is defined only between interned
  data. Freezing may merge a scratch allocation with an equal blob, so a
  comparison involving scratch data could disagree with the frozen result;
  such a comparison is not a constant expression and is reported. rustc
  restricts pointer equality in constant evaluation for the same reason. No
  current feature reaches this: constants neither mutate data nor compare
  addresses yet.

## What changes in the evaluator

| Today | With the store |
|---|---|
| `Solver::allocations: Vec<Allocation>`, not deduplicated | literals interned where created, as blobs |
| `Val::MemoryOffset { alloc, offset }` | `Val::Address { memory, blob, offset }` |
| `AddressTarget::Allocation` / `DataEnd` | `Target::Data` / `DataEnd` |
| `StaticData` deduplicates while lowering | places (memory, blob) pairs |
| the scalar stack | unchanged |
| freezing | needed once constants mutate data |

## Order

1. Lengths: `LengthFits` and the length checks on every array type (done,
   `notes/constant-parameters.md`, "Lengths").
2. The store: canonical encoding, blobs with relocations; move evaluator
   allocations and `StaticData` onto it.
3. `Type::Aggregate`, and aggregate and pointer constant parameters.
4. Compile-time float arithmetic with canonical NaNs.
