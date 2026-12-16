# Where a missing extension is reported

Status: exploration, nothing settled (2026-12-11). This records the options
considered with Artem for one question left by [the Wasm target
design](wasm-target.md), and why none was adopted yet.

## The question

A program's `target` says which extensions its runtime has. When it lacks
one, some uses still compile (an exact replacement exists) and others must
be errors. Which uses are errors, where is each reported, and what do core
and libraries have to say for that to work?

Core uses intrinsics from extensions a `1.0` runtime lacks: `i32_extend8`
for `i8` arithmetic, `memory_copy` for slice copies, `trunc_sat` for the
`_sat` conversions, and the whole SIMD module. Using core must not by
itself demand `2.0`.

## What a solution should give

Stated by Artem during the discussion:

1. **Libraries write nothing.** No annotation per item, no target to keep
   up to date.
2. **Only actual use counts.** Core's SIMD code, or a library's unused
   function, costs nothing until something uses it.
3. **Errors at check time**, in the editor, and pointing at the missing
   `wx.json` key.
4. **Generic bodies are checked once** (`no-per-expansion-checking`); no
   error while lowering an instance.
5. **No shims for items.** A memory, table, global or tag means what its
   declaration says. Merging memories or lowering `memory64` to 32-bit
   addressing (as Binaryen's passes do) works only while the item is
   internal; an exported one cannot be shimmed, so the rule would hold only
   case by case.
6. **Shims explicit.** Operations that are replaced are a closed list
   written down in the language rules, not a heuristic.
7. **Simple** to state and to understand in the compiler.

5 and 6 held through the whole discussion. Every option below loses at
least one of 1 to 4.

## What the compiler emits today

From the `Extension:` lines in `core/intrinsics.wx` and the code:

| Extension | Needed by | In core today |
|---|---|---|
| `sign-ext` | `extend8/16/32_s` | 5 intrinsics; `extend8`/`extend16` methods |
| `nontrapping-float-to-int` | `trunc_sat` | 8 intrinsics; `to_i32_sat` and siblings (`main.wx:702`) |
| `bulk-memory-opt` | `memory.copy`, `memory.fill` | 2 intrinsics; slice copy (`main.wx:469`) |
| `simd` | a `v128` value or SIMD instruction | `core/simd.wx`, `as_vectors` on slices, `v128` in the `StackScalar` typeset (`main.wx:2346`) |
| `memory64` | a `u64`-sized memory | memory declarations |
| `multimemory` | a second memory in the module | memory declarations |
| `multivalue` | a function or block with several results | emitted by codegen without being asked for (`mir/signatures.rs` has multi-result types) |

`multivalue` is not in `wasm-target.md`'s migration section. With `1.0`
as the default, every multi-result signature would break unless the
compiler returns several values another way on `1.0`. That is an ABI
question independent of the options here.

## Prior art

**TypeScript** separates two kinds of missing feature.

- Syntax is lowered by the compiler under `target`, through a fixed,
  documented set of transforms (arrow functions, classes, `async`).
  Helpers they need are emitted per file or imported from `tslib`
  (`importHelpers`). An exact transform happens silently: `for…of` over an
  array becomes an index loop under ES5. A costly or inexact one sits
  behind its own flag: iterating a `Set` under ES5 is TS2802, "can only be
  iterated through when using the '--downlevelIteration' flag or with a
  '--target' of 'es2015' or higher". Syntax with no transform is an error
  (BigInt literals below ES2020).
- APIs are only typed, under `lib`, and never polyfilled. When `lib`
  claims an API the runtime lacks, the program type-checks and fails at
  run time; the user brings core-js. The split is a known footgun.
- TypeScript reports during checking, not emit.

**Babel** `preset-env` with core-js `useBuiltIns: "usage"` inserts
polyfills per use from a browser query: automatic, but what reaches the
output is hard to see.

**Rust** marks functions `#[target_feature(enable = "...")]` and branches
with `cfg(target_feature)`. Requirements are written.

**Swift** availability: a deployment target from the build, `@available`
on declarations, `if #available` in bodies, all checked by the type
checker. Libraries annotate.

Taken from TypeScript: one setting decides every lowering, exact
replacements are silent, the error names the setting that fixes it, and
it is reported during checking. Rejected: the `lib`/`target` split, since
every Wasm feature is on the "syntax" side.

## A case that separates the options

```wx
// a library
impl u32: Summable {
    func sum(xs: &[u32]) -> u32 { /* uses i32x4 inside */ }
}
pub func total<T: Summable>(xs: &[T]) -> T { T::sum(xs) }

// the root package
total(numbers)   // T = u32 reaches SIMD
```

Nothing in `total`'s signature or the root's call says SIMD. Only
following the impl selected for `u32` shows it.

## Options

### A. Report in codegen

What `wasm-target.md` says now: legalization after optimization emits the
native instruction or the replacement, or reports the extension and the
manifest key.

- Covers every case, and needs no annotations.
- Late: not in `wx check` or the editor (3). MIR has no spans, so the
  error cannot point at the use. Whether a program compiles would depend
  on what the optimizer removed.

### B. `#[requires("ext")]` on items

Rust's `target_feature`. Intrinsics, gated types (`v128`) and functions
carry the attribute; a requirement also follows from gated items named in
a signature (an `impl v128: Add` needs `simd`). A body may use what its
item requires; a use elsewhere is an error unless the target has the
extension or a replacement applies. Checked at name resolution.

- Check time, local errors, generics checked once; the generic case is
  covered because the requirement is on the impl.
- Fails 1: a library that uses SIMD behind a scalar signature must say so.
  Rejected for that.

### C. Reachability during lowering

The monomorphizing lowering (`tir/lower.rs`) visits exactly the instances
the exports reach. Each records the extensions its operations, value types
and memories need, before optimization. Lowering's `callers` map (kept
for the recursion limit) gives the chain from the use back to the root
package, so the main label can sit in the root package with the deeper
frames as notes. A side result: the exact minimum target, which `wx check`
or the MCP could print.

- Covers every case, 1 and 2 hold, independent of the optimizer.
- Fails 3 and 4: an error per instance. `wx check` stops after
  `tir::check` (`wx-cli/src/main.rs:464`) and never lowers, so like the
  recursion limit these appear only in `wx build`, unless check and the
  language server lower too.
- `notes/constant-clauses.md` names lowering errors as what WX avoids.

### D. Check only what types show

`simd` shows in any type whose layout has `v128`, `memory64` in a
memory's `Size`, `multimemory` in a second memory item. The checker can
test the root package's own types and declarations against the target.

- Simple, check time, no annotations.
- Incomplete: misses SIMD behind a library's scalar signature and
  instructions reached through core (`memory_copy`, `trunc_sat`). Could
  only be a second mechanism beside another.

### E. A `TARGET` constant in the type system

Artem's proposal. Every package sees a compile-time `TARGET` with one
`bool` per extension (`sign-ext` → `TARGET::SIGN_EXT`). Requirements are
constant clauses: `where (const TARGET::SIMD == true)`. Refined during the
discussion:

- The root knows `TARGET` exactly; a library knows only a floor, its own
  manifest's target. The root's target must cover every dependency's
  floor, reported once on `wx.json`. A SIMD library writes
  `"release": "2.0"` and no clauses.
- An intrinsic has a clause exactly when it has no replacement, so the
  closed list of shims is visible in core's source.
- The generic case works through conditional impls:
  `impl u32: Summable where (const TARGET::SIMD == true)` is checked at
  the root's call when the impl is selected.
- `if const TARGET::SIMD { … } else { … }` would let a library offer both
  paths without passing the requirement on; needs flow-sensitive facts.

Precedent: Swift availability. Keeps 3 and 4 and fits constant clauses.

- Fails 1 for code needing more than its package's floor (core's SIMD
  items, a library's optional fast path), and 2 at package level through
  the floor.
- Does not fit: `multimemory` (a count over the module, no single
  declaration is "the second"), `multivalue` (an ABI choice, not a clause
  a user writes), `memory64` (`PointerSize` is a typeset, so "`u64` as a
  pointer size needs `MEMORY64`" has no place to go yet).
- Checking every package against the root's concrete target instead would
  make library checking depend on the root and put errors inside library
  code.

### F. Inferred requirements, charged through impl selection

A reduced effect system:

- Every definition has a requirement set, computed once from its body: the
  gated operations it uses, plus the requirements of every function it
  names (calls or references) and of every impl it selects for a concrete
  type.
- A call through a generic parameter (`T::sum` in `total`) adds nothing.
  Whoever picks `T` proves `u32: Summable`, and the impls in that proof
  bring their requirements to that call. Nested impls are covered because
  the proof contains every impl it used.
- Taking a reference to a function charges its requirement there.
- Recursion is a fixpoint over the call graph. Only the root's own uses
  are compared with the target.
- Items: naming a `u64` memory charges `memory64`; `multimemory` follows
  when the root's uses reach more than one memory.

Compared with a full effect system (Koka): a fixed set of flags, union
only, not part of function types, no handlers, no syntax.

- Keeps 1 to 4.
- The requirement is not in the signature: a library adding a SIMD path
  changes what its function requires without a signature change. Tooling
  (hover, `wx_describe`) would show it and the chain behind it.
- Unverified: whether the trait solver keeps the selected impl tree after
  proving an obligation, or only the answer.
- Overlaps with the effect system planned for `unsafe`: same propagation
  (a set per definition, charged on naming and on impl selection),
  different policy (`unsafe` probably written, extensions inferred).
  Building it now risks designing that machinery before `unsafe` is
  designed. Kept as a separate pass if pursued.

### G. Each non-shimmable extension as a built-in package

Artem's proposal. Core stays `1.0`; `simd` becomes a package holding
`v128`, the vector types, their intrinsics and impls, and its manifest
needs the `simd` extension. A package's floor is its own target and its
dependencies' floors; the root's target must cover every floor in the
graph. Checked from the manifests, at check time, on `wx.json`. Using a
feature is `use package("simd")`.

- No inference, no annotations in code, check time; matches adopting
  extensions incrementally.
- Granularity is the package: a library with one SIMD fast path makes all
  its users need `simd` unless it splits into two packages.
- Item extensions (`memory64`, `multimemory`) still need rules at
  declarations.
- Falls apart on `StackScalar`: core's own typeset lists `v128` to describe
  Wasm's value types, so the type cannot simply leave core. Keeping `v128`
  in core as an opaque type needs a guarantee that no `v128` local is ever
  emitted without the package.
- Core's `memory_copy` and `trunc_sat` uses would each need a shim or a
  move (slice copy as a WX loop, `memory.copy` in a `bulk-memory`
  package).

## Side decisions along the way

- `"emulated"` (helper code chosen by the user per extension) was dropped
  from consideration: replacements are the language's closed list, not a
  per-target setting. `wasm-target.md` still lists it under "Later
  states".
- A bar proposed for the closed list: exact, inline, at a cost no user
  would want to know about. Sign extension passes; `memory.copy` does not
  (a loop); `trunc_sat` (about ten instructions) is undecided.
- Extensions the compiler introduces itself (`multivalue` for results,
  any future vectorization) never produce errors; codegen keeps a core
  path or the question is an ABI one.

## Open

1. Which of the wants above to give up, since no option keeps all.
2. `multivalue` on `1.0`: another return convention, or a requirement.
3. Whether `trunc_sat` gets a replacement.
4. Where `v128` lives, if extensions become packages or `TARGET` clauses
   attach to types.
5. For F: what the trait solver keeps after selection.
