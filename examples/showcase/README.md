# WX showcase: small samples for the presentation

Nine tiny packages, each showing one idea from the thesis. Each is a normal WX
package (`wx.json` + `main.wx`) that fits on a slide. Most also have a
commented `TOGGLE` block at the end of `main.wx`: a few lines that **the compiler rejects**. Uncomment them in your editor (Cmd+/) to show the real error.
The rejected code is often the best slide.

```sh
cargo build -p wx-cli
bash examples/showcase/run.sh              # build all, show every compiler error
bash examples/showcase/run.sh 01_memories  # one package
node examples/showcase/test.mjs            # run all modules under Node 24
wasm2wat <(./target/debug/wx build examples/showcase/04_values -o -)  # see the Wasm
```

## The one-sentence idea

> Other languages give you *their* model on top of WebAssembly. WX gives you
> *WebAssembly's* model, as typed constructs in the source, at no runtime cost.

Every sample is one instance of the same mechanism: **a declaration creates an
item with its own zero-sized type, and a compiler-implemented trait says what the
item can do.** Memories, globals and functions use it, and so do values and
instructions.

## Suggested order (about 1 minute each)

| # | Package | Claim | Show this |
|---|---|---|---|
| 1 | [01_memories](01_memories/main.wx) | A pointer's type says **which memory** it points into | the `wrong memory` toggle: `expected io::&[u8], found vault::&[u8]` |
| 2 | [02_generic_memory](02_generic_memory/main.wx) | Because memories are types, **code can be generic over them** (even 32 vs 64-bit) | `sum<M: Memory>` used on a `u32` and a `u64` memory |
| 3 | [03_globals](03_globals/main.wx) | "Can it be written?" is a **trait bound** | the `write immutable` and `struct global` toggles |
| 4 | [04_values](04_values/main.wx) | Types **are** Wasm values: a struct is two results, a newtype is free | `wasm2wat` output: `to_meters` is a lone `local.get 0` |
| 5 | [05_calls](05_calls/main.wx) | One rule (a function takes one value) gives **composition without variadics** | `compose(divmod, add, (17, 5))` |
| 6 | [06_instructions](06_instructions/main.wx) | Instructions are **library functions**, not compiler magic | `x.popcnt()` becomes exactly `i32.popcnt` |
| 7 | [07_host_boundary](07_host_boundary/main.wx) | Imports and exports are **declared items**, never indices | the `foreign memory` toggle |
| 8 | [08_simd](08_simd/main.wx) | Extensions are **opt-in** and live in the library | build an `f32x4` from constants, then `+`, `*`, `splat` |
| 9 | [09_allocator](09_allocator/main.wx) | The core has **no allocator**: it's a library, per memory | the `wrong arena` toggle |

If time is short, use **1, 2, 3, 4 and 6**. They carry the whole argument.

## Talking points per sample

**1 · Memories.** WebAssembly allows several memories, and most languages can't
distinguish them. Here the host owns `io`, and the module has a private `vault`
that is never exported. Both hold `u8`, yet the types differ, and the error is
an ordinary type error. Be honest about the limit: it's a source-level guarantee.
The host still interprets offsets, and an explicit `transmute` is an escape
hatch.

**2 · Generic memory.** `Memory` is a trait the compiler implements for every
`memory` declaration, with `Size` (`u32` or `u64`) as an associated type. A single
`sum<M: Memory>` compiles to separate loads for each memory it is used with.
The toggle shows the tie-in: `copy<M>` needs both pointers in the same `M`.

**3 · Globals.** The compiler writes `impl Global for count` (and `GlobalMut`
if `mut`). `bump<G: GlobalMut>` works on defined, imported and exported globals
alike. the `struct global` toggle shows the principle "one WX global = one Wasm
global": a two-value struct is rejected through the normal unmet-bound error,
with no special rule for globals.

**4 · Values.** `StackValue::Repr` is the list of Wasm values a type is held
as. This sample declares no memory and its Wasm has no loads or stores.
`transmute` only compiles when both sides have the same `Repr`, and it emits
nothing. See the WAT in [the generated output](#generated-wasm).

**5 · Calls.** `Call` has only `Args` and `Result`. Since a parameter list is
just notation for one value's type, a function returning a pair can feed a
function with two parameters. Rust needs special `Fn` tuple handling for this,
and C++ needs variadic templates. Named arguments (`blit{ dst, src, len }`)
compile to the same call.

**6 · Instructions.** [intrinsics.wx](../../crates/wx-compiler/core/intrinsics.wx)
is a file of `#[intrinsic] pub func` declarations whose doc comments name the
proposal each needs. Methods wrap them, `+` is the `Add` trait, and a user's
`Vec2` gets `+` through the same trait. The toggle shows an instruction only
exists where it is valid (`f32` has no `popcnt`).

**7 · Host boundary.** Wasm numbers its imports, so adding one renumbers every
function. In WX the programmer never writes an index. `log(message: io::&[u8])`
says in its type which memory the host must read the text from.

**8 · SIMD.** `f32x4` is a type in `core::simd`, held as one `v128`, and `+` on it is one instruction (`f32x4.add`). A program that never writes a vector type does not use the extension.
**9 · Allocator.** [lib/alloc](../../lib/alloc/main.wx) is plain WX: a
`BumpAllocator<Mem: Memory>` implementing the `Allocator` trait. Minimal core,
opt-in capabilities: a program that never allocates pays for no allocator, and
one that does chooses the policy. Pointers from the `scratch` allocator are
`scratch::*` pointers, so they can't be mixed up with heap data.

## Generated Wasm

`04_values` compiles to this (everything except the exports):

```wat
(func $to_meters (param i32) (result i32)      ;; transmute: nothing
  local.get 0)
(func $calibrate (param i32 i32) (result i32 i32)   ;; struct = two results
  local.get 0
  local.get 0
  local.get 1
  i32.add)
```

`06_instructions`: `x.popcnt()` is `local.get 0; i32.popcnt`, `clear` is
`memory.fill`, and `Vec2 + Vec2` is `f32.add`.

## What is *not* shown (say so if asked)

Tables, tags, GC and stack switching are designed but not implemented.
Effect tracking and full memory safety (borrowing, provenance) are future work.
