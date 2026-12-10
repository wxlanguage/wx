# SIMD: `v128` and lane types

Status: designed 2026-12-10; a prototype of the first step is implemented
(see "Prototype"). Covers Wasm's fixed-width SIMD (`simd128`, Wasm 2.0);
relaxed SIMD is listed under "Later".

## The idea

Wasm's `i32` has no sign; wx gives it one in the type system. `u32` and `i32`
are both `Repr = i32`, and the intrinsic picks the instruction (`u32_div` is
`i32.div_u`, `i32_div` is `i32.div_s`). Wasm's `v128` is the same kind of
value at 128 bits: untyped bits that each instruction reads as `f32x4`,
`i8x16`, and so on. SIMD in wx makes the same move one size up:

- `v128` is a primitive, and joins `StackScalar { i32, i64, f32, f64, v128, funcref }`.
- The lane types are built-in types with `Repr = v128`, as `u32` is one
  with `Repr = i32`:
  `i8x16 u8x16 i16x8 u16x8 i32x4 u32x4 i64x2 u64x2 f32x4 f64x2`.
  In the compiler they are `Type::Vector { lane: Primitive }`, beside
  `Type::V128`, not `Primitive` variants: `Primitive` is what scalar
  operators and the constant evaluator work on, which a vector is not.

What follows from existing rules, with nothing new:

- `transmute` between any two vector types is free and checked, since their
  `Repr` is equal.
- Globals, constants, parameters, results, locals, struct fields and
  multi-value returns accept vectors, since `StackScalar` does.
- A program without a vector type emits no SIMD encoding. Any type whose
  `Repr` contains `v128` is the opt-in, one fact the planned `wx.json`
  extension allowlist can check.

## Nominal lane types, not `Simd<T>`

The coherence rule decides it: `impl Simd<f32>: Mul` and `impl Simd<i32>: Mul`
share a type constructor and conflict. Nominal types are also the faithful
model, because each shape has its own instruction set, and a missing impl then
means a missing instruction:

| | `+ -` | `*` | `/` | min/max | saturating add | `abs` |
|---|---|---|---|---|---|---|
| `i8x16`/`u8x16` | ✓ | ✗ | ✗ | ✓ | ✓ | i8 |
| `i16x8`/`u16x8` | ✓ | ✓ | ✗ | ✓ | ✓ | i16 |
| `i32x4`/`u32x4` | ✓ | ✓ | ✗ | ✓ | ✗ | i32 |
| `i64x2`/`u64x2` | ✓ | ✓ | ✗ | ✗ | ✗ | i64 |
| `f32x4`/`f64x2` | ✓ | ✓ | ✓ | ✓ (+pmin/pmax) | – | ✓ |

`a * b` on `u8x16` is an ordinary "trait not implemented" error; nothing is
emulated behind it.

Generic code goes through two traits, the pattern of `SignedInt`/`UnsignedInt`:

```wx
pub trait Vector: StackValue::{ Repr == v128 } + Sized {
    type Lane: Lane::{ Vector == Self };
    type Lanes;                               // (f32, f32, f32, f32) for f32x4
    const LANES: const_int;

    #[inline]
    func new(lanes: Self::Lanes) -> Self { vector_new(lanes) }
    #[inline]
    func extract_lanes(self: Self) -> Self::Lanes { vector_extract_lanes(self) }
    #[inline]
    func splat(lane: Self::Lane) -> Self { vector_splat(lane) }
}

pub trait Lane: StackValue + Sized {
    type Vector: Vector::{ Lane == Self };
}

impl f32: Lane { type Vector = f32x4; }
impl f32x4: Vector {
    type Lane = f32;
    type Lanes = (f32, f32, f32, f32);
    const LANES: const_int = 4;
}
```

`T::Vector` plays the part of `Simd<T>`: a kernel can be generic over the
element type (`func sum<T: Lane, M: Memory>(xs: M::&[T]) -> T`, with
`T::Vector: Add`) without breaking coherence.

Because a call's arguments are one tuple, `new(lanes: Self::Lanes)` is called
as `f32x4::new(1.0, 2.0, 3.0, 4.0)`. Checked on 2026-12-10: a provided trait
method with a parameter of associated tuple type is called with separate
arguments. So `new`, `lanes` and `splat` are written once, for all ten types.

## Intrinsics

One per instruction, named after it, with signedness taken from the operand
type, as in `intrinsics.wx`:

```wx
pub func f32x4_add(a: f32x4, b: f32x4) -> f32x4;      // f32x4.add
pub func i32x4_min(a: i32x4, b: i32x4) -> i32x4;      // i32x4.min_s
pub func u32x4_min(a: u32x4, b: u32x4) -> u32x4;      // i32x4.min_u
pub func i16x8_extend_low_i8x16(v: i8x16) -> i16x8;   // i16x8.extend_low_i8x16_s
```

The untyped `v128.*` instructions are one intrinsic each over every vector
type, through the `Repr` bound as `transmute` does:

```wx
pub func v128_and<V: StackValue::{ Repr == v128 }>(a: V, b: V) -> V;
pub func v128_any_true<V: StackValue::{ Repr == v128 }>(v: V) -> Bool;
```

`i8x16.extract_lane_s` sign-extends into an `i32` and `_u` zero-extends, which
is how wx already holds `i8` and `u8`: extracting from `i8x16` gives an `i8`,
from `u8x16` a `u8`.

### Construction and extraction

Wasm has no instruction that builds a vector from separate values. The ways to
make a `v128`:

| How | Instruction | Stack |
|---|---|---|
| constant | `v128.const` + 16 immediate bytes | `→ v128` |
| broadcast | `i8x16/i16x8/i32x4.splat` | `i32 → v128` |
| | `i64x2/f32x4/f64x2.splat` | `i64/f32/f64 → v128` |
| set a lane | `f32x4.replace_lane L` (1-byte immediate) | `v128, f32 → v128` |
| from memory | `v128.load`, `load32_splat`, `load32_zero`, `load8x8_s`, `load32_lane L`, … | `addr → v128` |
| default | a local starts as all zeros | |

`v128.const` is `0xFD 0x0C` and 16 little-endian bytes; the text format's
shape (`v128.const i32x4 1 2 3 4`) does not reach the binary. Lane `i` is
bytes `[i*w, (i+1)*w)`, the order of memory: `f32x4::new(a, b, c, d)` has the
bytes of the array `[a, b, c, d]`. `v128.const` is a constant instruction and
can initialize a global.

So construction is three generic intrinsics, not one per type:

```wx
pub func vector_new<V: Vector>(lanes: V::Lanes) -> V;
pub func vector_extract_lanes<V: Vector>(vector: V) -> V::Lanes;
pub func vector_splat<V: Vector>(lane: V::Lane) -> V;
```

`vector_splat` is the `splat` instruction (`i32x4.splat` and `u32x4.splat` are
one instruction). `vector_new` and `vector_extract_lanes` are the only intrinsics that
are not one instruction. `new` is an operation with a meaning, lane `i` is
argument `i`; which instructions build it is the compiler's choice. Lowering
always sees a concrete `V`, and the lane shape comes from the node's type, as
`Int` takes its width from `scalar(ty)`.

MIR keeps construction one node until codegen, since the best encoding depends
on which lanes are constant, often known only after optimization:

- The optimizer folds a construction with all-constant lanes into a `V128`
  constant, and cancels `new(a, b, c, d).extract_lanes()` to `(a, b, c, d)`.
- Codegen encodes what is left: all lanes constant is `v128.const`; one
  runtime value in every lane is `splat`; otherwise a constant or `splat`
  base, then `replace_lane` for each lane that differs.
- `extract_lanes()` is one `extract_lane` per lane that is read.

The constant evaluator holds a vector as one `Val::V128(u128)`, whatever its
shape (already a comment in `tir/eval.rs`'s `Val`): the type reads the bits,
as `Val::I32` serves `u8`, `i8`, `u32` and `i32`. Float lanes are their bits,
as `Val::F32(u32)` is, so NaN payloads stay exact; `to_le_bytes()` gives the
bytes Wasm encodes. If an inline `u128` raises the size and alignment of
MIR's `ExprKind`, the constant is `V128 { constant: V128Index }` into the
body's constants instead; measure before choosing.

## Memory

A vector type is `Sized` with `SIZE = 16` and its lane's alignment, `ALIGN = 4`
for `f32x4`, not 16. `v128` itself is `Sized` with `SIZE = ALIGN = 16`, the
scalar rule (alignment equals size): it has no lane array to match, and
unsized would mean "cannot be in memory", which is `funcref`'s case, not its.
A `u128` would not wrap `v128`: Wasm has no carry across lanes, so its
arithmetic would go through lane extraction. It would be `Repr = (i64, i64)`,
the shape of the wide-arithmetic proposal's instructions. Wasm never traps on a misaligned access and its alignment
immediate is a hint; wx has no native ABI that requires 16, as Rust does. So
`[f32; 4]` and `f32x4` have one layout.

Memory access needs no intrinsics: a `Sized` value with `Repr = v128` is
loaded and stored by the existing path, so `p.*` and `vs[i]`, read and
written, on `M::&[f32x4]` are `v128.load` and `v128.store`. The memory index
comes from `M`, so multi-memory and memory64 work from the start.

From scalars to vectors, core gives, like `as_chunks`:

```wx
func as_vectors<M: Memory>(self: M::&Self)
    -> (M::&[Self::Value::Vector], M::&[Self::Value])   // vectors, scalar tail
    where (Self: Slice::{ Value: Lane })
```

Lane alignment is what makes this a plain `from_flat_parts` and `subslice`
with no precondition. Rust's `as_simd` also returns a misaligned prefix; this
one has only a tail.

Later, the other loads, typed by their pointee:

```wx
i16x8::load_extend(p: M::&[i8; 8]) -> i16x8           // v128.load8x8_s
f32x4::load_splat(p: M::&f32) -> f32x4                // v128.load32_splat
u32x4::load_zero(p: M::&u32) -> u32x4                 // v128.load32_zero
v.load_lane::<1>(p: M::&f32) -> f32x4                 // v128.load32_lane
```

## Operators and methods

- `+ - * / unary-` and the bitwise operators come from the existing traits,
  wherever the instruction exists.
- Shifts do not fit `Shl`'s `rhs: Self`: a Wasm vector shift takes an `i32`
  count. They are methods (`v.shl(3)`), rather than a `type Rhs` on every
  operator trait.
- Lane-wise comparisons return masks, so they are methods
  (`a.lanes_lt(b) -> m32x4`). `==` stays `PartialEq`'s whole-value `Bool`.
- Operations Wasm has no instruction for (horizontal sums) are ordinary
  inline functions in core, as `Memory::size_bytes` is.

### Masks

`m8x16 m16x8 m32x4 m64x2`, `Repr = v128`, every lane all ones or all zeros.
`f32x4` and `i32x4` comparisons both give `m32x4`, so one `select` serves
both:

```wx
local negative = x.lanes_lt(f32x4::splat(0.0));         // m32x4
local relu = negative.select(f32x4::splat(0.0), x);     // v128.bitselect
if (negative.any()) { ... }                              // v128.any_true
local bits = negative.bitmask();                         // i32x4.bitmask
```

`transmute` can break a mask's invariant, as it can `Bool`'s and `Char`'s.

## Example

```wx
use simd::f32x4;

func dot<M: Memory>(a: M::&[f32], b: M::&[f32]) -> f32 {
    if (a.len() != b.len()) { trap() };
    local (va, ta) = a.as_vectors();
    local (vb, tb) = b.as_vectors();
    local acc = loop (acc: f32x4 = f32x4::splat(0.0), i: M::Size = 0) {
        if (i == va.len()) { break acc };
        (acc + va[i] * vb[i], i + 1)
    };
    local (x, y, z, w) = acc.extract_lanes();
    loop (sum: f32 = x + y + z + w, i: M::Size = 0) {
        if (i == ta.len()) { break sum };
        (sum + ta[i] * tb[i], i + 1)
    }
}
```

## Placement

A `core/simd.wx` module, its types and `Vector`/`Lane` re-exported in the
prelude as the scalar types are: a program opts in by using a vector type,
which is also what the extension allowlist checks, not by importing one.
The intrinsics go in `intrinsics.wx`, `v128` into `StackScalar`.

## First step

Goal: a vectorized dot product that reads from any memory and runs in
Wasmtime. Everything left out is additive.

1. `v128` in `StackScalar`; the ten lane types, `Repr = v128`, `SIZE = 16`,
   lane alignment.
2. Memory access through `p.*` and indexing; `as_vectors` / `as_vectors_mut`.
3. `Vector` and `Lane`; `new`, `lanes` and `splat` through the three generic
   intrinsics.
4. Operators as impls over one-to-one intrinsics:
   - floats: `Add Sub Mul Div Neg`, `min max abs sqrt`;
   - integers: `Add Sub Neg`, `Mul` except on 8-bit lanes;
   - all: `BitAnd BitOr BitXor BitNot` through generic `v128_*` intrinsics.
5. Constant evaluation of `new` and `splat` only (packing bits, no lane
   arithmetic), so vector `const` items and globals work; any other vector
   operation in a constant is "not a constant".
6. MIR value type `v128`, the construction and extraction nodes, the `V128`
   constant; codegen of `0xFD`-prefixed opcodes and `v128.const`; optimizer
   passes carry `v128` without folding it.

Tests: checking tests for the impls left out on purpose (`u8x16 * u8x16`);
Wasmtime execution tests for loads and stores in a non-default memory,
arithmetic, `new` and `lanes`; no snapshot churn for programs without
vectors; an example package.

Settled 2026-12-10, since changing these later breaks programs:

1. Lane types are built-in types with `Repr = v128`, not structs over
   `v128` (a struct would take `v128`'s 16-byte alignment).
2. `ALIGN` is the lane's alignment; `v128`'s is 16.
3. No comparison returns an integer vector: comparisons come with the mask
   types. Masks block on nothing; they are left out of the first step only
   to keep it small.
4. Lanes are reached through `new` and `extract_lanes()`;
   `extract_lane::<L>` and `replace_lane::<L>` come with bounded constant
   parameters. Methods take their instruction's name where there is one
   (`splat`, `extract_lane`), signedness from the lane type; `new` has no
   instruction to be named after. `extract_lanes()` is one extraction per lane, each
   its own MIR node, so unused ones are dropped.

## Prototype

Implemented 2026-12-10, `examples/simd_dot` and
`src/tir/lower/tests/simd.rs`:

- Types: `Type::V128`, `Type::Vector { lane }`, pre-interned after
  `CONST_CHAR`; `v128` in `StackScalar`; prelude names.
- Layout: `MemoryValue` (`tir/layout.rs`) is what memory holds of one Wasm
  value, `Scalar(Primitive)`, `Vector { lane }` (lane-aligned) or `V128`
  (16-aligned), since a vector breaks the scalar rule that alignment equals
  size. Loads and stores are `LoadAccess::V128 { align_log2 }`.
- MIR: `ValueType::V128`; `SimdUnary`/`SimdBinary` whose ops each name one
  instruction (`Add(Shape::F32x4)`), `Splat`, `ExtractLane { read, lane }`,
  and one `VectorNew { shape, lanes }`. The optimizer holds them as pure
  nodes, so unused lanes of `extract_lanes()` are dropped and equal operations
  shared. Codegen builds `VectorNew` as one `v128.const` when every lane is
  constant, else a constant base or a splat of lane 0, and `replace_lane`
  for each other runtime lane.
- Lane folds (`opt/fold.rs`), exact for every input, as the instructions
  would compute it: a lane read of a vector built from lanes (`VectorNew`,
  `Splat`) is the lane, kept to its low bits and extended as the read says
  (a narrow scalar need not be canonical: `transmute` does not normalize),
  or reinterpreted between an integer and a float lane of one width;
  all-constant lanes are read as bytes in any shape; a runtime lane read in
  another width stays a vector read. A vector of lanes all read in place
  from one vector is that vector; one value in every lane is a `Splat`. Not
  done: lane-wise arithmetic on constants, and scalarizing a lane read of
  an operation, which costs more than it saves unless the operands fold.
- Core: `Vector` (`Lane`, `Lanes`, `new`/`lanes`/`splat`) and `Lane`,
  answered by core's impls; operators per the table; `abs`, `sqrt`, `min`,
  `max` methods; `as_vectors`/`as_vectors_mut` on `Slice`.
- Checked: all 45 other examples build byte-identically.

Not yet, against the decisions above:

- The compiler should answer `Vector`, as it does `StackValue`; core's
  impls state it for now, and lowering reads the shape from the type.
- `LANES` is left out: the checker does not support an untyped constant in
  an impl yet. `as_vectors` computes `16 / SIZE`.
- No `V128` constant in the optimizer or the constant evaluator: constant
  lanes are found by codegen, and a vector `const` or global initializer is
  not supported.
- Masks, comparisons, shifts, the other loads, conversions.

## Later

| Feature | Waits for |
|---|---|
| comparisons, masks, `select`, `any`/`all`, `bitmask` | the mask types |
| `extract_lane::<L>`, `replace_lane::<L>`, `load_lane`/`store_lane` | constant clauses, `const L: const_int` with `where (const L >= 0, const L < Self::LANES)` (`notes/constant-clauses.md`). A check of `L < 4` at instantiation would be per-expansion checking. |
| `shuffle`, `swizzle`, faster reductions | array constant parameters (`notes/constant-parameters.md`), for `a.shuffle::<[0, 4, 1, 5]>(b)` in lane units |
| shifts | the methods above |
| extending, splat, zero and lane loads | nothing; ordinary methods |
| conversions, `narrow`/`extend`, saturating ops, `dot`, `avgr`, `q15mulr` | nothing; more one-to-one intrinsics |
| lane arithmetic in constants | the constant evaluator learning lane semantics |
| `wx.json` extension allowlist | the allowlist itself |

## Open questions

- **Who answers `Vector`.** As written, core's impls state `Lane`, `Lanes`
  and `LANES`, and the compiler trusts them in `vector_new`/`vector_extract_lanes`,
  as it trusts core's intrinsic signatures. Since the lane types are compiler
  primitives, the compiler could answer `Vector` itself, as it does
  `StackValue` and `Sized`.
- **Literal splat.** `acc: f32x4 = 0.0` as a compile-time splat. It is
  predictable, since it only becomes `v128.const` and never splats a runtime
  value, but it is an implicit conversion.
- **Relaxed SIMD** (Wasm 3.0): about 20 instructions whose edge-case results
  come from a listed set, so each maps to one native instruction:
  `relaxed_madd` (fused or not), `relaxed_swizzle`, `relaxed_trunc`,
  `relaxed_min/max`, `relaxed_laneselect`, `relaxed_q15mulr`, and the int8
  dot products `relaxed_dot_i8x16_i7x16` (VNNI, `sdot`). Results can differ
  between engines; it is never undefined behaviour, and Wasm 3.0 has a
  deterministic profile that fixes one choice. They would be separately named
  methods on the same types behind their own extension. This changes the
  predictability side of the safety/control tradeoff, so it needs a decision
  first.
- **Host boundary.** The JS API throws a `TypeError` on `v128` in an exported
  or imported signature; Wasmtime accepts it. A `wx-lint` rule for browser
  targets rather than a language rule.
