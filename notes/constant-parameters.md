# Constant parameters

Status: designed 2026-11-29. Scalar parameters (integers, `Bool`, `Char`)
implemented; counts, aggregates and floats planned below.

`func f<const N: u32>(..)`, `struct Buf<const N: u32>(..)`: a generic
parameter that is a value. Packages reuse them for `package const`
(`notes/package-instantiation.md`).

## Rule

A constant parameter behaves exactly like a `const` item of its declared
type, except that its value comes from the argument. Everything else follows
from existing behaviour of named constants:

- In a body, `N` is a value of its declared type (`x * N`, `if (FLAG)`).
- As an array length it must match the memory's `Size`, like a typed named
  constant: `const N: u32` is a length in a `u32` memory, an E2002 mismatch
  in a `u64` one. This is the current rule for every typed constant; "Counts"
  below plans to replace it.
- An argument is checked at the instantiation site, as a literal is against
  the declared type.

## Arguments

- Positionally, a literal is a constant (`Buf<4>`, `f::<-1>`, `f::<'a'>`),
  and a named constant is marked (`Buf<const SIZE>`, `f::<const True>`).
- A constant parameter needs no mark (`Buf<N>`): the parser reads it as a
  type, but the checker knows the name is a constant. A named constant still
  needs `const`, because a path can name a type or a constant.
- `_` leaves either kind to inference; a constant parameter is inferred from
  an array length (`func len<const N: u32>(p: heap::&[u8; N])`).
- A literal is checked where the arguments meet the parameters
  (`check_argument_kinds`), while its sign is still written, and becomes its
  value's bits in the parameter's type: the scalar's bits, as a named
  constant normalizes to (`const_param_bits`). So `f::<-1>` and
  `f::<const NEG>` are one instance.

## Encoding

- A constant parameter has a `GenericParam` slot in its item's generic frame,
  next to the type parameters. Each frame's parameters are rows of one table,
  `GenericParamDecl { name, kind }`, where `ParamKind` is `Type` or
  `Const { ty }`. The kind is what the parameter is; a type parameter's
  bounds, and later a constant's refinements, are clauses in the frame's
  assumption env.
- Its arguments travel in the same `TypeList` as type arguments: a
  `Type::Value { bits }`, a `Type::ConstRef` to a named constant, or another
  constant parameter's `GenericParam`. This is how array lengths already carry
  constants, so substitution, normalization and monomorphization stay as
  they are.
- Kinds are enforced at every use: a constant parameter is never a type
  (`x: N` is an error), and a type parameter is never a constant.

## Allowed types

The integer primitives, `Bool` and `Char`. Planned: every type whose values
have one canonical encoding (see "Aggregates").

## Planned: counts

Found while implementing (2026-11-29): only the written form `M::&[T; N]`
checks its length. An unplaced length is never checked, and neither is one
reached through an alias, a nested array or a generic argument:

| Written | Today |
|---|---|
| `const A: [u8; FLAG] = [1]`, `FLAG: Bool = True` | accepted, `True` read as 1 |
| `[u8; C]`, `C: Char = 'a'` | length 97 |
| `[u8; NEG]`, `NEG: i32 = -1` | length 4294967295, the raw `i32` bits |
| `const X: const_int = -2; const A: [u8; X] = []` | accepted, no error |
| `type Words = [u8; TYPED]; wide::&Words`, `TYPED: u32` | accepted |
| `wide::&[[u8; FLAG]; 2]`, `Wrap<[u8; TYPED]>` with `Wrap<T>(p: wide::&T)` | accepted |
| `heap::&[u8; -2]` | E2002 "an array's length is an integer" (wrong wording) |

The model: an array length is a count. In a count position an integer
constant's type is erased and what is known about its value is kept as a
refinement: the exact value when it is known (a literal, an evaluated
constant), else its type's range (a `const N: u32` parameter, a `T::LEN`
under `where { const LEN: u8 }`). `Bool` and `Char` are never counts. Each
count position needs a range:

- an unplaced `[T; N]`: representable as `u64`, the largest `Size`;
- a placed `M::&[T; N]`: representable as `M::Size`, every `PointerSize`
  member when `M` is abstract.

The check is containment: a known value is in the range, an unknown one's
type range is inside it (`representable_implies`). So `const N: u32` is a
length in any memory, `const N: u64` only in a `u64` one, and `const N: i32`
nowhere, all decided in the generic body. Value positions keep exact typing:
`local x: u64 = TYPED` and a `u32` constant given to `const N: u64` stay
mismatches; only untyped constants coerce there.

Implementation:

- One obligation, `ConstantFits { frame, constant, expected, reference }`,
  replaces `ConstantRepresentable`, `ConstantType` and `ConstantPosition`,
  with one message ("expected `u64`, but `N` is a `u32`").
- It reads a named constant before normalization, from its own
  representation: an untyped one's `Exact(i128)`, a typed one's scalar
  decoded through its `Primitive`. A constant normalizes to its scalar's raw
  bits (`Type::Value` has no sign), which is how `[u8; NEG]` becomes
  4294967295 today.
- The checks run on resolved types, at every `Type::Array` and every pointer
  to an array, so aliases, nested arrays and substituted arguments are
  covered, not on the written syntax (`length_representable`).
- A literal constant argument stays an immediate check where it meets its
  parameter: only there are its sign and its parameter's type both known.

A typed parameter is an untyped count with a built-in refinement, so the open
question below reduces to how an untyped parameter states its refinement.

## Planned: aggregates

`const P: Point`: an argument of several scalars, and later pointers into
constant data. Representation and identity are in `notes/constant-data.md`:
one scalar stays inline as `Type::Value { bits }`; anything else is
`Type::Aggregate { ty, data }`, canonical bytes in a deduplicated constant
data store. An argument's identity is its canonical encoding, not its type's
`Eq`.

- Allowed: types whose values have one canonical encoding: integers, `Bool`,
  `Char`, enums of an allowed repr, tuples and structs of allowed types, later
  arrays, floats (below), and pointers into constant data (stable references,
  `notes/constant-data.md`).
- Excluded: funcrefs (identity fixed at link time), mutable memory.
- Arguments: named constants first (`add::<const ORIGIN>`). An inline
  expression needs syntax: braces are the named argument group (`<{ .. }>`,
  `notes/package-instantiation.md`), so perhaps `add::<const(Point(1, 2))>`.
- An aggregate built from an abstract part (`Point(N, 2)` in a generic) stays
  symbolic until substitution makes it concrete.

## Planned: floats

- Compile-time float arithmetic follows Wasm: IEEE binary32/64,
  round-to-nearest-even, bit-exact. Wasm leaves only a NaN result's payload
  and sign unspecified, so the evaluator always produces the canonical NaN,
  which is one valid execution (Wasm 3.0's deterministic profile requires the
  same). `neg`, `abs` and `copysign` are bit operations and keep the payload.
  `min`, `max`, `nearest` and the trapping truncations follow Wasm, not the
  host's library (Rust's `f32::min` returns the non-NaN operand).
- With canonical NaNs every float has one encoding, so floats can be constant
  arguments, identified by bits: all NaNs are one instance, `+0` and `-0` are
  two. C++20 identifies floating template arguments the same way.
- `==` stays IEEE at compile time and at runtime (NaN != NaN, `0 == -0`), so
  folding never changes a comparison; no float type is `Eq`. Argument
  identity is a compiler relation, not `Eq`.
- `const_float` stays an exact decimal (`DecimalFloat`); arithmetic happens
  once a use gives it `f32` or `f64`.

## Open: constants whose type is not fixed by the declaration

Deferred together, because both need one missing piece:

- **Untyped parameters**, `const N: const_int`: `N`'s value is unknown in
  the body, so using it as a `u64` (`x * N`) or as a length needs proof that
  it fits.
- **Parameter-typed parameters**, `const N: T` or `const N: M::Size`
  (`package const Y: Key`): the declared type is abstract until
  substitution.

Abstract untyped constants already exist: a trait's `T::LEN` in a generic
body. Its representability is stated by a clause on a trait bound,
`T: Array where { const LEN: u32 }`, which the solver proves where the body
is instantiated (`UntypedValue::Abstract`, `assumed_representable`). A bare
constant parameter has no trait and no subject, so there is no place to
write that clause. Without one, the only check left is after
monomorphization, an error while lowering an instance, which wx avoids.

Questions to settle:

- How a constant parameter states what it is representable as: a bound on
  the parameter (`const N: const_int where { N: u64 }`?), a generalization
  of the `where { const NAME: T }` clause, or something else.
- Whether a parameter-typed constant reuses the same clause, its argument
  checked once the type is substituted.
- How this meets the planned generic constants
  (`const N<S: PointerSize>: S`, `notes/slices-and-untyped-constants.md`).
