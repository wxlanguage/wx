# Constant clauses

Status: designed 2026-12-10. The `:` clause in `where (…)` is implemented
(2026-12-12, "Constants in a generic frame"); comparisons are not. Supersedes the `is`
syntax of `notes/pattern-types.md` (sets of values stay possible through
`:`, see "Sets") and settles the open section of
`notes/constant-parameters.md` ("constants whose type is not fixed by the
declaration").

## Problem

Wasm has immediates whose valid values depend on other facts: a lane index
below the vector's lane count, an atomic access whose alignment equals its
size. wx has no way to state such a fact in a signature. The options left
are to check after monomorphization (an error while lowering an instance,
which wx avoids: `no-per-expansion-checking`), to wrap the value (a wrong
lane read silently), or to hardcode the rule in the compiler, which is how
`transmute`'s size equality and the array-length rule work today.

The aim is the small, decidable end of refinement types (Flux, Liquid
Haskell): facts about compile-time constants, stated in signatures and
proved by the checker, without an SMT solver. The compiler also runs in the
browser (`wx-compiler-wasm`), which rules out Z3.

## The clause

A clause narrows one constant by one relation:

```wx
const NAME op RIGHT
```

| Clause | Narrows `NAME` to |
|---|---|
| `const N: u32` | the values of `u32` |
| `const N == 5` | `{5}` |
| `const N >= 0` | `0..` |
| `const N > 0` | `1..` |
| `const N <= 16` | `..=16` |
| `const N < Self::LANES` | below another constant |

- `:` takes a type; every other operator takes a constant.
- The narrowed constant is always on the left: a constant parameter or an
  associated constant (`const Self::LANES >= 2`). So `const 0 <= N` is not
  a clause, and a failed clause names one constant and one bound.
- The right side is a literal or a named constant (a constant parameter, an
  associated constant, a `const` item). `name ± literal` (`const I < N - 1`)
  keeps the solver as simple and can be admitted; general arithmetic is
  not.
- `const` starts the clause and marks where the value level begins, as in
  `Buf<const SIZE>` and `Sized::{ const SIZE: M::Size }`. It also settles
  parsing: a where clause starts with a type, and in a type `L<Self::LANES>`
  is an application, so without the mark `L < Self::LANES` would not be a
  comparison. Names inside the clause are not marked again.
- No `or`, no `!=`. Each clause bounds one constant from one side, so the
  clauses on a constant form an interval and the clauses together a system
  of difference constraints. `!=` would cut a hole in an interval, which is
  `or` by another name.

A predicate relates, so it takes the comparison operators, `==` among
them (decided 2026-12-10), and `:` for "narrow to this type". The same
`==` states a type equality in a `where` (`notes/where-clauses.md`):
`where (From::Repr == Into::Repr)`. A constant inside a binding is a clause
like any other and takes `==` too: `Vector::{ const LANES == 4 }` beside
`Vector::{ const LANES >= 4 }`. A type binding states an equality as
well and writes it the same way, `StackValue::{ Repr == v128 }`. `=` is
left to naming an argument (`Box::<T = u32>`, a package instance's
`{ M = heap }`), which states nothing.

## Where clauses are written

Two places, one grammar, clauses separated by commas, which mean "and" as
in Rust's `where`:

- Item-level `where (…)`, beside type bounds (planned in
  `notes/type-application-and-packages.md`, not parsed yet). The first
  token decides: `const` starts a constant clause, anything else a bound
  (`T: Eq`).

  ```wx
  func extract_lane<const L: const_int>(self: Self) -> Self::Lane where (
      const L >= 0,
      const L < Self::LANES,
  );
  ```

- Bound member constraints, `Trait::{ … }`, which already take `:` and `=`:

  ```wx
  func sum4<V: Vector::{ const LANES == 4 }>(v: V) -> V::Lane;
  func wide<V: Vector::{ const LANES >= 4 }>(v: V) -> V;
  ```

Sugar such as a chained `const 0 <= L < Self::LANES` (two clauses) waits
until real code shows the two lines are noise.

## Untyped parameters

With clauses, a constant parameter needs no primitive type: `const L:
const_int` with `const L >= 0, const L < Self::LANES` says exactly which
values are allowed, and a `u8` would only add a second range to intersect.

- This is the missing piece `notes/constant-parameters.md` names: a bare
  untyped parameter had no place to state what it is representable as. The
  `:` clause is that place: `where (const N: u64)` replaces the open
  `where { N: u64 }`.
- Arguments are identified by value; there is no encoding into a type's
  bits to agree on.
- Explicit arguments are named in expressions, as every `::<…>` there is:
  `v.extract_lane::<L = 2>()`.

## Checking

Every clause is checked once, where it is written or where its item is
used; no generic body is checked again per instance.

- **At a use with concrete constants**, the callee's clauses are evaluated
  with the arguments substituted: `L = 4`, `LANES = 4`, so `const L <
  Self::LANES` fails, and the diagnostic says so with both values.
- **At a use in a generic body**, the callee's clauses (substituted) must
  follow from the caller's own clauses and from facts the compiler
  supplies. `const L < V::LANES` follows from the caller's `const L <
  V::LANES` by identity, and from `const L < 2` with the fact `const
  V::LANES >= 2` by transitivity.
- **Proof** is interval and difference-constraint reasoning: bounds of each
  constant, plus edges `a < b + k` between constants, closed under
  transitivity (Bellman–Ford over the few constants of one item). No
  disjunction means no case splits.
- **Compiler facts** are clauses the compiler answers, as it answers
  `Sized::SIZE` and `StackValue::Repr`: for every vector `const LANES >= 2`
  and `const LANES <= 16`, for every sized type `const ALIGN >= 1` and
  `const SIZE >= 0`. They are what lets a generic body prove anything about
  an abstract `V::LANES`.
- **Using a constant as a value** of type `T` in a body (`x + N` with
  `x: u32`) needs `const N: T` to follow from its clauses, which is the
  interval check against `T`'s range. A constant with no clauses is usable
  only where its type is untyped.

## Constants in a generic frame

Decided and implemented 2026-12-12. A constant declared in a frame with
parameters is generic over them, whether its body names them or not: an
impl's (`impl<T> Wrap<T> { const K: const_int = … }` is `K<T>`) and a
package's (`const PAGE: const_int` in a package with `package type M` is
`PAGE<M>` inside it). Read with arguments that are still parameters, it
has no value in a generic body; a use that needs one (an untyped constant
as a value, any constant as a length or constant argument) needs a clause:

```wx
func g<T: Sized>() -> u32 where (const <Wrap<T>>::K: u32) { Wrap::<T = T>::K }
```

The clause's constant is written as a constant argument is
(`<Wrap<T>>::K`, `Wrap::<T = T>::K`, `PAGE`, `<T as Array>::LEN`), and
diagnostics suggest it in the `<Target>::K` form. It is a
`Clause::Representable` about the constant's reference (`Type::ConstRef`),
the same clause a bound's `Trait::{ const N: u8 }` entry states: assumed in
the body (a value use or a length), proved at each use, by a caller's own
clause or by the value its arguments give. Its subject is an untyped
constant: a literal or a constant parameter is E2127, a typed constant
E2102. A trait's `where` cannot state one yet (its constants' ranges belong
in their declarations, "Open"); a trait-bound entry still can.

- Whether an item is generic is what it declares, as for trait constants
  over an abstract `Self` (`C: Count::{ const N: u32 }`). A constant's body
  never decides whether a generic caller checks, so changing `7` to
  `T::SIZE` breaks no caller that did not state the clause.
- A package without parameters is unaffected: its constants have no
  arguments and are evaluated wherever they are used.
- A constant that does not depend on the frame's parameters belongs
  outside it: a free constant instead of an impl's, or a package without
  parameters that the generic package imports and re-exports.
- One that does (`const DEPENDS: const_int = <M::Size as Sized>::SIZE * 2`)
  takes the clause at each use, or later a range on its declaration
  (`const PAGE: const_int where (const PAGE: u32);`, assumed at every use;
  "Open").
- Typed constants used as values need no value at check time and are
  unaffected.

Before, the checker evaluated such an instance with its parameters
abstract: one that never read them was accepted, one that did failed with
E2042 at the constant's definition, not at the use, and lengths were
already opaque, so value uses and lengths disagreed.

Considered and not taken: genericity by the parameters the body refers to
(the body leaks into the interface, and `DEPENDS` still needs a clause), and
treating a package's parameters as fixed for its own constants (`DEPENDS`
depends on `M`).

## Sets

A set of separate values (power-of-two alignments, page sizes 1 and 65536)
is not one interval, so it is not written with comparisons. It goes through
`:` with a type that holds the values: `const A: Alignment32`, today an enum
with one variant per value (`notes/pattern-types.md`). A shorter way to
declare such a type is a later question; the clause model does not change
for it.

## Uses

Wasm immediates:

| Instruction | Clauses |
|---|---|
| `extract_lane`, `replace_lane`, `load_lane`, `store_lane` | `const L >= 0, const L < Self::LANES` |
| atomic access, alignment equal to size | `const ALIGN == <T as Sized>::SIZE` |
| memarg offset fits the memory's index type | `const OFFSET: M::Size` |
| custom page sizes (1 or 65536) | `const PAGE: PageSize`, a set |

Rules that move out of the compiler into core's declarations, the strongest
reason for the feature: the compiler supplies the facts (`SIZE`, `ALIGN`,
`LANES`) and core states the rules.

- `transmute`: `where (const <From as Sized>::SIZE == <Into as Sized>::SIZE)`.
- ~~Casts that keep alignment valid, `M::&[u32]` viewed as `M::&[u8]` but not
  back: `where (const <From as Sized>::ALIGN >= <Into as Sized>::ALIGN)`.~~
  Superseded: references do not promise alignment ([alignment.md](alignment.md)).
- The array-length rule of `notes/constant-parameters.md` ("Lengths"):
  `where (const N: M::Size)`.

Arrays with constant lengths:

- An index checked without running: `func get<const I: const_int>(self:
  M::&[T; N]) -> T where (const I >= 0, const I < N)`.
- A non-empty array: `first()` with `const N > 0` returns `T`, not an
  option.
- `chunks_exact::<K = …>` with `const K > 0`.

Generic code over vectors: `V: Vector::{ const LANES >= 4 }` for any
vector of at least four lanes, `const LANES == 4` for code written for
exactly four.

Package and library parameters: `package const CAPACITY: const_int where
(const CAPACITY > 0)` rejects a bad configuration at instantiation;
`Fixed<const FRAC>` with `const FRAC < 32`; `parse::<RADIX = …>` with
`const RADIX >= 2, const RADIX <= 36`; a constant table slot below the
table's minimum size, `const I < T::MIN_SIZE`, for a `call_indirect`
proved in bounds.

## Edges

| Case | Why it is outside | What would cover it |
|---|---|---|
| shuffle: 16 indices, each `< 32` | a clause on every element of an array constant | element types narrowed through `:` (`[ShuffleIndex; 16]`), so a type declared with clauses |
| `split_at::<K>` returning `[T; K]` and `[T; N - K]` | arithmetic in types | generic constant expressions (`notes/slices-and-untyped-constants.md`) |
| runtime index, `i < s.len()` | not a constant | facts from branches, below |
| power-of-two alignment | a set | `:` with a type, "Sets" |

The shuffle is the next blocked SIMD operation after lanes, so a type
declared with clauses (`type ShuffleIndex = const_int where (…)`, or
another form) is the first extension to design. It should reuse the clause
as it is.

## Later stages

1. **Constants** (this note): clauses over constant parameters and
   associated constants, proved by evaluation and by difference
   constraints.
2. **Checked conversion at runtime**: a fallible conversion into a narrowed
   type, with no unchecked escape hatch (`notes/pattern-types.md`, "Runtime
   narrowing").
3. **Facts from branches**: inside `if i < s.len() { … }`, `i` is known to
   be below the length, as in Flux. This needs facts about runtime values
   and measures such as `len()`, and is where the deferred narrowing of
   variant cases (`notes/variants.md`) belongs. Loop invariants would be
   written, not inferred, in keeping with wx's written bounds.

## Order of work

1. Untyped constants in impls (done 2026-12-12): `Vector::LANES` is back.
2. Constants in a generic frame are opaque (done 2026-12-12, "Constants
   in a generic frame"): E2101 at the use, without evaluating, and the
   `const <constant>: <type>` clause in `where (…)`, a
   `Clause::Representable` about the constant's reference, assumed in the
   body and proved at each call.
3. Item-level `where (…)` with type bounds and constant clauses; constant
   clauses in `Trait::{ … }`; untyped constant parameters with the
   representability check above.
4. Compiler facts (`LANES`, `SIZE`, `ALIGN`) and the solver.
5. `extract_lane` and `replace_lane` on `Vector`.
6. Move `transmute`'s size rule and the length rule into core's
   declarations, and remove their special cases from the checker.

## Open

- Whether `name ± literal` is admitted on the right side from the start.
- How a type declared with clauses is written (shuffles, "Edges").
- Whether constants can carry clauses in their declaration: a trait's
  (`const LANES: const_int where (const LANES >= 2)`), or only the compiler
  supplies such facts for built-in traits; and a free or impl constant's
  (`const PAGE: const_int where (const PAGE: u32);`), which would spare
  every use in a generic frame its clause.
