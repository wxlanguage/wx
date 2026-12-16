# The Wasm target in `wx.json`

Status: design, not implemented (2026-12-11). Decisions below are settled
with Artem; [Open](#open) lists what is not.

Related: the `Extension:` line on each intrinsic in
`crates/wx-compiler/core/intrinsics.wx`, which records the extension its
instruction comes from until an attribute replaces it.

## Goal

A program states which WebAssembly runtime it targets: a whole release
(`2.0`), adjusted extension by extension. The compiler emits an extension's
instructions only where the target has it, and output for a program that
states nothing stays core Wasm 1.0, byte for byte.

Today using a feature is the opt-in: declaring a second memory emits
`multimemory`, a `u64`-sized memory emits memory64, a vector type emits
SIMD. The target replaces that.

## Shape

```json
{
    "entry": "main.wx",
    "target": {
        "release": "2.0",
        "extensions": {
            "simd": "absent",
            "tail-call": "native"
        }
    }
}
```

- `release` names a preset: `"1.0"`, `"2.0"` or `"3.0"`. It is the set of
  extensions that release standardized.
- `extensions` maps an extension's name to its availability, applied over
  the release: `"native"` adds one the release lacks, `"absent"` removes one
  it has. A name appears once, so a map cannot both add and remove it, as
  two lists could.
- No `target` means release `"1.0"` with no extensions.

An availability is a string, not a boolean: `true`/`false` do not say what
they mean (does the runtime lack it, or should the compiler not use it?),
and a later state is an additional string rather than a reshaped manifest.

## Extension names

An extension is named exactly as Binaryen names it: the strings of
`FeatureSet::toString` in its `src/wasm-features.h`, which are also
`wasm-opt`'s `--enable-<name>` flags. A name copies between `wx.json` and
`wasm-opt` unchanged. Binaryen divides some proposals more finely than the
specification, and WX follows it:

- `bulk-memory-opt` is only `memory.copy` and `memory.fill`, which are all
  WX emits; `bulk-memory` is the whole proposal (passive segments,
  `memory.init`, `data.drop`, the table operations) and includes it.
- `gc` includes the typed function references, which have no name of their
  own.
- `mutable-globals` (importing and exporting a mutable global) is not an
  extension here. Binaryen's MVP set is the 2017 browser MVP, which
  predates the 1.0 specification, so it names the feature separately; the
  proposal finished in 2018 and is part of 1.0 (spec version 1.0 in the
  proposals repository's finished-proposals list). Every 1.0 runtime has
  it, so WX has no name for it.

## Releases

From the specification's change history (Appendix, "Change History"),
with Binaryen's names:

| Release | Extensions it adds |
|---|---|
| `1.0` | none: core Wasm |
| `2.0` | `sign-ext`, `nontrapping-float-to-int`, `multivalue`, `reference-types`, `bulk-memory` (with `bulk-memory-opt`), `simd` |
| `3.0` | those of `2.0`, and `extended-const`, `tail-call`, `exception-handling`, `multimemory`, `memory64`, `gc`, `relaxed-simd` |

An extension in no release yet, such as `threads`, `wide-arithmetic` or
`custom-page-sizes`, is only reached through `extensions`. A new release is
one more preset.

There is no `"latest"`: the same manifest would compile differently as the
compiler learns new releases.

## Availability

Each value is one behavior of the compiler; a state that changes nothing is
not added.

| Value | The runtime | The compiler |
|---|---|---|
| `"native"` | has the extension | compiles its operations to its instructions |
| `"absent"` | lacks it | compiles an operation that has an exact inline replacement to that replacement; any other use is an error naming the extension and the manifest key that makes it `"native"` |

An exact inline replacement computes the same result with core
instructions, in place, at a cost not worth asking about:

| Extension | Operation | Replacement |
|---|---|---|
| `sign-ext` | `i32.extend8_s`, `i32.extend16_s` | `i32.shl` and `i32.shr_s` by 24 or 16 |
| | `i64.extend8_s`, `i64.extend16_s` | `i64.shl` and `i64.shr_s` by 56 or 48 |
| | `i64.extend32_s` | `i32.wrap_i64`, then `i64.extend_i32_s` |

Whether `nontrapping-float-to-int` gets one is open: it is exact inline,
but about ten instructions (a `NaN` test and two clamps).
`bulk-memory-opt` has none: a replacement is a loop, so a helper function
(see `"emulated"` below). `simd`, `multimemory` and `memory64` have none.

### Later states

Added when a behavior needs them, without changing the meaning of the two
above:

- `"emulated"`: the runtime lacks the extension, and the compiler may also
  replace its operations with helper code, such as a loop for
  `memory.copy`. Opt-in because it costs code size and time; `"absent"`
  keeps allowing exact inline replacements. With it, the values read as a
  scale of how the extension is realized: `native`, `emulated`, `absent`.
- An explicit-only state: the runtime has the extension, but the compiler
  uses it only for the program's own operations and never introduces it,
  for instance by vectorizing a loop. Meaningful once the compiler
  introduces extensions itself; today its only own use is the native
  sign extension, which is always better when the runtime has it.

A state that rejects even exactly replaceable uses is not planned: once
core writes narrow arithmetic with `SignExtend8`, it would reject all `i8`
code, or need to track which operations the program wrote itself.

## Lowering

The extension decision is made after optimization, where codegen turns an
operation into opcodes (legalization). MIR keeps the operation: the
optimizer folds `SignExtend8` as one node, and core and programs write the
operation they mean.

This lets core write `i8` and `i16` arithmetic with `i32_extend8` and
`i32_extend16` instead of the shift pairs it spells out today
(`impl i8: Add` and its siblings in `core/main.wx`). Against a `1.0`
target the replacement is the same shift pair, so output does not change
until a program makes `sign-ext` native; the snapshot suite
should show no churn.

An intrinsic then stands for its operation, native where the target allows,
rather than for exactly one instruction. The mapping stays predictable: it
depends only on the target. The intrinsic's `Extension:` line says so
(`two shifts without it`).

## Packages

Only the root package's `target` counts, as only its exports become the
module's. A dependency compiles for the target its user chose; a library
that uses SIMD fails where it does, with the extension named.

## In the compiler

- `Extension`, an enum of the known extensions, and `Release`, an enum
  whose one method lists its extensions.
- The manifest parses `extensions` values into an `Availability` enum
  (`Native`, `Absent`) and resolves `release` with `extensions` into the
  set of native extensions, one bit each.
- That set reaches the backend once, as the compilation's `Target`; codegen
  asks it whether an extension is native.
- `Release` exists only while the manifest is resolved: a new release is a
  variant and its list.

`wx.json` ignores unknown keys so a newer manifest loads on an older
compiler. Inside `target` an unknown release, extension or availability is
an error instead: a typo there would silently change the emitted code.

A JSON Schema for `wx.json` would complete these names in editors and flag
typos.

## Migration

Making an absent extension an error at its use breaks the examples that
declare several memories, a `u64`-sized memory, or vector types: each gains
a `target`. They are updated in the same change.

## Open

1. **Dependent extensions.** `relaxed-simd` needs `simd`, `gc` needs
   `reference-types`, and `bulk-memory` includes `bulk-memory-opt`. Either
   making one native also makes what it needs native (safe: no runtime has
   `gc` without reference types), or that is an error suggesting the fix.
   Making a needed extension absent while a dependent one stays native
   (`"simd": "absent"` under `3.0`, which has `relaxed-simd`) is an error
   either way.
2. **`nontrapping-float-to-int` replacement**, above.
3. **Library requirements.** A dependency declaring the extensions it needs,
   so a mismatch is reported once at the manifest rather than at each use.
4. **Profiles.** Wasm 3.0 defines a deterministic profile, which fixes
   relaxed SIMD's otherwise nondeterministic results. A separate `target`
   key if needed.
5. **Shorthand.** `"target": "2.0"` for `{ "release": "2.0" }`.
6. **Where a missing extension is reported**, and what core and libraries
   must state for it: explored in
   [wasm-target-requirements.md](wasm-target-requirements.md), not
   settled. "Availability" above reports it in codegen, which does not
   reach `wx check`.
