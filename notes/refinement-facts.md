# Value Refinements and Per-Body Fact Graphs

Design notes for extending WX's difference-constraint solver (`ConstGraph`) from compile-time `const` parameters to erased refinements over runtime values—preserving modular typechecking, zero runtime overhead, and a predictable mapping to Wasm.

## 1. Two Distinct Layers

Compile-time constants and runtime refinements solve different problems and should stay distinct:

| | Compile-time constants (`const L`) | Runtime refinements (this note) |
|---|---|---|
| **Purpose** | Wasm immediates (`extract_lane`), array lengths (`[T; N]`), layout (`Sized::SIZE`), specialization | Proving bounds and invariants about runtime values (`i < s.len()`, `r.start <= r.end`, `d != 0`) |
| **Runtime representation** | Erased (`StackValue::{ Repr == () }` for `const L`) | Normal Wasm value (`i32`, `(i32, i32)`, `(ptr, len)`) |
| **Monomorphization** | Yes (specializes per constant value) | **No** — erased before MIR/codegen |
| **Crossing from runtime** | Only via explicit `match` / `br_table` (Wasm requires static immediates) | Flow-sensitive narrowing via `if` / `match` checks the programmer writes |

Keeping these separate preserves transparency:
- A refined `u32` is always one Wasm `i32`; a refined `Range` is always `(i32, i32)`.
- The compiler never inserts hidden traps, hidden branches, or silent monomorphization.
- Checks written once by the programmer (`if (i < s.len())`) are remembered by the typechecker so downstream operations do not re-check or trap.

## 2. Architectural Model: `FactGraph` as the Value Sibling of `InferenceTable`

Today `ConstGraph` (`crates/wx-compiler/src/tir/clauses/compare.rs`) solves difference constraints `x - y <= c` (and equalities as `x - y <= 0` and `y - x <= 0`) over `NodeId(u32)` using Bellman–Ford on a flat `Vec<Edge>`.

During body checking, a per-body `FactGraph` sits directly beside `InferenceTable`:

| | `InferenceTable` (types) | `FactGraph` (value facts) |
|---|---|---|
| **Lifetime** | Local to checking one body | Local to checking one body |
| **Elements** | `InferVar(u32)` | `NodeId(u32)` (SSA binding versions, field projections, `const` params, literals) |
| **Information** | Type equality / unification | Difference inequalities `x - y <= c` |
| **Branch scoping** | — | Checkpoint/rollback: save `edges.len()`, push branch edges, `edges.truncate(saved)` on exit |
| **Across body boundaries** | Function signatures & struct fields | Function `where` clauses & struct `where` invariants |
| **After typecheck** | Resolved to concrete types | Completely erased before MIR/Wasm |

Checking remains **100% modular**: a function body is checked using only the signatures and struct invariants of what it calls, never by inspecting callee bodies.

## 3. Struct Invariants and Field Projections

Motivating example:

```wx
struct Range(
    pub start: i32,
    pub end: i32,
) where (start <= end);
```

Rather than requiring explicit Flux-style index parameters (`struct Range[s: int, e: int]`), pure field projections (`r.start`, `r.end`) can name nodes directly in `FactGraph`:

- **Construction (`local r = Range(a, b);`)**:
  1. Prove `Range`'s invariant (`a <= b`) in the current `FactGraph`.
  2. Bind `r.start == a` and `r.end == b` so facts already known about `a` and `b` (e.g. `a >= 0`, `b <= s.len()`) are preserved on `r`.
- **Use / parameter (`func f(r: Range)`)**:
  - Automatically seeds `FactGraph` with `r.start <= r.end` (plus each field's integer type range).
  - Function signatures can constrain fields further:
    ```wx
    func subslice<Mem: Memory>(s: Mem::&[u8], r: Range) -> Mem::&[u8]
        where (r.start >= 0, r.end <= s.len())
    ```
    Inside `subslice`, transitivity gives `0 <= r.start <= r.end <= s.len()` with zero runtime checks.
- **Call sites (`callee(args)`)**:
  - **Caller → Callee**: check callee `where` clauses against the caller's `FactGraph`.
  - **Callee → Caller**: seed the returned value's node with its struct invariants (and any future postconditions).

## 4. Mutation and Memory

### SSA-versioned bindings
Every assignment to a `local mut x` allocates a fresh `NodeId` for `x` (effectively SSA shadowing inside the checker). Old nodes remain valid for any values already derived from them; `x` simply points to its new `NodeId` going forward.

### Whole-value replacement for invariant structs
Suppose `r = Range(0, 5)` and code wants to move it to `Range(10, 20)`. Mutating one field at a time (`r.start = 10; r.end = 20;`) transiently breaks `start <= end`.

Clean, sound rule:
- **Fields participating in a struct's `where` invariant cannot be mutated in isolation** (neither on stack locals nor through `Mem::*Range` pointers).
- Updating the struct requires constructing a new `Range(10, 20)` and replacing the whole value (`r = Range(10, 20)` or `*p = Range(10, 20)`).
- This guarantees the invariant is never half-broken, works uniformly across stack and linear memory, and needs no aliasing analysis to protect invariants behind pointers.
- As with `Char` (surrogates) and `Bool` (`0`/`1`), `transmute` remains the unsafe boundary.

## 5. Flow-Sensitive Narrowing

- **`if (a < b) { ... } else { ... }`**:
  - Save `checkpoint = graph.edges.len()`.
  - `then` branch: add `a - b <= -1`, check branch, truncate to `checkpoint`.
  - `else` branch: add `b - a <= 0`, check branch, truncate to `checkpoint`.
- **Early exits (`if (i >= len) { break }` / `return` / `trap()`)**:
  - Because the `then` branch diverges, the negated condition (`i < len`) stays active in `FactGraph` for the remainder of the enclosing block or loop body.

## 6. Subtle Edge Cases and Future Questions

1. **Wrapping Wasm arithmetic vs exact `i128` in `FactGraph`**:
   - Wasm `i32.add` / `i32.sub` wrap modulo $2^{32}$. For `Range(i32::MIN, 1)`, `start <= end` holds, yet `end - start` overflows `i32`.
   - `FactGraph` works in exact `i128`: an arithmetic expression `a + b` or `a - b` may only relate its result node to `a` and `b` when `FactGraph` can also prove the operation does not overflow its target integer type (e.g. `r.start >= 0` makes `r.end - r.start` non-wrapping in `i32`). Otherwise the result is an unconstrained fresh node (always sound).
2. **`char` / `Char` surrogate hole**:
   - Valid `Char` values are `0..=0xD7FF ∪ 0xE000..=0x10FFFF`.
   - Over-approximating `char` / `Char` in `FactGraph` as `[0, 0x10FFFF]` is sound: anything proven for all integers in `[0, 0x10FFFF]` holds for every valid Unicode scalar value, and because `int` does not coerce to `Char`, `FactGraph` never needs to prove surrogate exclusion to construct a `Char`.
3. **Return postconditions**:
   - Without postconditions, `func clamp(a: i32, b: i32) -> Range` still conveys `r.start <= r.end` via `Range`'s invariant, but not `r.end <= b`. Postconditions (`-> r: Range where (r.end <= b)`) can be added later as a natural extension.
4. **Loop invariants**:
   - Guards inside a loop (`if (i >= len) { break }`) narrow the rest of the loop body automatically. Proving facts *preserved* across back-edges (`i` stays `>= 0` across `i = i + 1`) would require either explicit loop invariants or widening/fixed-point checks.
5. **Non-linear arithmetic**:
   - Difference constraints (`x - y <= c`) cover linear offsets (`i < len`, `i + 1 <= len`, `start <= end <= len`) cheaply and decidably. Products like `i * stride < len` exceed difference constraints and would stay out of scope unless a separate interval/SMT layer is ever desired.
