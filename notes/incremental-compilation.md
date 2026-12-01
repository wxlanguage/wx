# Incremental Compilation Architecture

This note documents the item-level incremental compilation prototype in
`crates/wx-compiler/src/incremental/`, developed alongside the legacy whole-program
pipeline (`vfs` + `tir`) before replacing it.

## Goals

1. **Zero redundant work on unchanged packages (including `core`)**:
   A cold CLI invocation (`wx check` / `wx build`) should not re-parse or
   re-check `core/` or unchanged dependency packages.
2. **Item-level invalidation, not crate-level cascades**:
   Editing one function body, adding an unrelated `impl`, or changing a private
   item in a dependency package must not re-check or re-lower downstream items
   that do not depend on it.
3. **One unified database for CLI and LSP**:
   In-memory edits (`wx-lsp`) and multi-process disk-cached builds (`wx-cli`)
   share the exact same query graph, fingerprints, and red-green verification.
4. **No unbounded `target/` directory**:
   Persistent CLI cache state lives in a single bounded binary file with
   compiler/schema versioning and generation-based LRU eviction.
5. **Explicit ownership**:
   `Database` is single-owned (`&mut self`) with contiguous arenas, typed 4-byte
   indices, and zero `Rc`/`Arc`/`RefCell`.

## Canonical Identities & Stable Fingerprints

Every semantic entity has a stable, insertion-order-independent 128-bit
`Fingerprint` (SipHash-1-3-128, zero external dependencies, `wasm32`-ready):

| Index (`u32`) | Interner | Identity Key |
|---|---|---|
| `PackageId` | `PackageInterner` | `Core` \| `Local(AbsolutePath)` |
| `FileId` | `FileInterner` | `Core(AbsolutePath)` \| `Local(AbsolutePath)` |
| `DefId` | `DefInterner` | `(DefParent, DefKind, DefNameKey, disambiguator)` |
| `TypeId` | `TypeInterner` | Structurally hash-consed `TypeData` |
| `InstanceId` | `InstanceInterner` | `(DefId, Box<[TypeId]>)` |

All interners are append-only and precompute fingerprints on insertion, making
`StableHash` lookups `O(1)` and ensuring interner slot order never perturbs
fingerprints across processes.

## Query Graph & Early-Cutoff Firewalls

```
Inputs:
  file_text(FileId)
  file_exists(FileId)
  package_entry(PackageId)
  package_deps(PackageId)
        │
        ▼
  parse(FileId)                    [Parsed<()>, file-local diagnostics]
        │
        ├─► file_decls(FileId, DefId)          [Firewall 1: position-agnostic decls + lazy AstIdMap]
        │         │
        │         ├─► package_module_tree(PackageId)
        │         ├─► scope_local_decls(DefId)
        │         │         └─► resolve_in_scope(DefId, SymbolU32)  [Firewall 2: per-name + per-member]
        │         └─► package_impls(PackageId)
        │                   └─► package_impl_bucket(PackageId, ImplBucketKey)  [Firewall 3: per-(Trait, Target)]
        │                             └─► reachable_impl_bucket(PackageId, ImplBucketKey)
        │
        ├─► item_signature_fp(DefId)           [Firewall 4: span-free AST signature hash]
        │         └─► signature(DefId)         [Firewall 5: resolved TypeId signature]
        │
        └─► item_body_fp(DefId)                [Firewall 6: span-free AST body hash]
                  ├─► check_body(DefId)        [ExprId-keyed diagnostics + callees]
                  └─► lower_function(InstanceId) [Position-independent mir::Code + local callee table]
                            └─► assemble_mir(PackageId) ──► backend::emit ──► Wasm
```

Key design invariants:

- **No raw `Parse(FileId)` dependency on semantic queries**:
  `file_decls`, `item_signature_fp`, and `item_body_fp` record `DepNode::FileText(file)`
  directly so disk-loaded memos verify against source text fingerprints without
  re-parsing unchanged files. `AstIdMap` is lazily hydrated only when a query
  actually needs to re-run against the AST.
- **No `ItemTree` duplication**:
  WX has no macros, so `file_decls` extracts canonical, sorted `DeclEntry`s
  directly from `parse(FileId)` without an intermediate 18-arena `ItemTree`.
- **Span-free semantic outputs**:
  `SignatureResult` and `BodyErrorKind` contain no `TextSpan`s. Body diagnostics
  store the offending `ast::ExprId` (excluded from `StableHash`) and recover
  exact spans from `parse(file)` only when rendering diagnostics.
- **Per-bucket impl isolation + per-member early cutoff**:
  Method and associated-item lookups query `reachable_impl_bucket(pkg, bucket)`
  and `resolve_in_scope(impl_def, member)`. Adding an impl for an unrelated type
  or adding an unrelated sibling method to the same impl hits early cutoff
  before `check_body` or `lower_function` re-runs.
- **Position-independent lowered MIR**:
  `LoweredFunction` contains no global `mir::FunctionId`s or `SignatureIndex`es;
  each `ExprKind::Call` indexes into that function's own `callees: Box<[InstanceId]>`
  table. `assemble_mir` assigns deterministic dense `mir::FunctionId`s and
  remaps call targets via `ExprKind::items_mut` right before `crate::backend::emit`.

## Bounded Single-File Binary Cache (`cache.rs`)

- Magic `WXIC`, schema `FORMAT_VERSION = 4`, and a 128-bit `compiler_fingerprint`
  hashing `CARGO_PKG_VERSION` + every embedded `CORE_FILES` entry. Any mismatch
  or corruption cleanly falls back to a cold rebuild.
- Stores canonical dictionaries (`strings`, `packages`, `files`, `defs`,
  topologically ordered `types`, `instances`) followed by memo entries sorted by
  `last_used_gen` (most recently used first).
- Enforces `CacheConfig::max_bytes` (default 32 MiB) on save by dropping
  least-recently-used entries once the budget is reached.
- Loaded memos enter with `Revision::DISK_UNVERIFIED` and verify lazily against
  their recorded `(DepNode, Fingerprint)` dependencies when queried.

## Benchmark Findings (Release Build)

Measured with `target/release/wx` (median of 10–20 runs):

- **CLI startup & `core/` breakdown (`examples/factorial`)**:
  - `wx --version`: `2.59 ms` (process spawn + dynamic linker + `clap`).
  - Legacy `wx check` / `wx build`: `8.45 ms` / `8.85 ms` (~5.9 ms spent re-parsing and re-checking embedded `core/` — 2 files, 2,889 lines / 74.1 KB — plus ~0.4 ms for `factorial` and Wasm emit).
  - Incremental warm `wx check` / `wx build`: `4.41 ms` / `4.54 ms` (`0` parses, `0` signatures, `0` body checks, `0` lowerings; 25 KB cache file).
- **Larger synthetic project (20 modules, 301 functions)**:
  - CLI `wx build`: legacy `16.90 ms`, incremental cold `20.32 ms`, incremental warm `15.94 ms` (`0` queries), incremental 1-function edit `14.49 ms` (`parses=1, signatures=0, bodies=1, lowerings=1, cutoffs=32`).
  - In-memory LSP keystroke refresh (`profile_incremental_vs_legacy_lsp_keystroke_refresh`, 30 iterations editing 1 function in `m0.wx`): legacy `10.39 ms` vs. incremental `3.20 ms` (**3.2x faster**).

## High-Impact Future Optimizations

1. **Cold / Immutable Package Durability (`Durability` tiers)**:
   Most packages in a real build (`core/`, registry/installed dependencies, vendored libraries) never change during a development session. Tagging inputs and memos with a durability tier (`Low` = active workspace files, `Medium` = local path dependencies, `High` = `core` and immutable installed packages) and tracking `last_changed_at: [Revision; 3]` lets `deps_are_green` skip walking the dependency list entirely in **O(1)** whenever `last_changed_at[memo.durability] <= memo.verified_at`.
   - For CLI builds, `High`-durability packages (pinned by lockfile/content hash) do not need their source files re-read or re-hashed on disk.
   - Embedded `core/` can go one step further: pre-compute its `FileDecls`, `PackageModuleTree`, `PackageImplIndex`, and resolved `SignatureResult`s at compiler build time (`build.rs`) and embed them directly in the `wx` binary, eliminating cold-start `core/` parsing completely.
2. **Compile-time `CORE_FINGERPRINT`**:
   Currently `cache::compiler_fingerprint()` hashes all 74.1 KB of `CORE_FILES` at runtime on every CLI invocation. Computing this 128-bit fingerprint once in `build.rs` removes unnecessary startup hashing.
3. **Skip rewriting unchanged cache files (dirty bit)**:
   `save_cache_file` currently re-serializes and atomically rewrites the entire cache blob even on a 0-query warm run. Tracking whether any memo was inserted or updated lets clean warm runs skip disk writes completely.
4. **Direct `didChange` updates in `wx-lsp`**:
   Currently `IncrementalWorkspace::analyze_root` calls `load_package`, which re-reads all 19 untouched `.wx` files from disk via `sync_package_modules`. Routing `didChange(path, text)` directly to `db.set_file_text(file, text)` (and only syncing disk files on `didChangeWatchedFiles`) will drop the 20-module LSP keystroke latency from ~3.2 ms to sub-millisecond.
5. **Incremental backend / per-function optimization**:
   Currently `backend::emit` runs whole-module inlining, optimization, and Wasm encoding on every `build`. Caching per-function optimized MIR (pre-inlining or keyed on inlined callee fingerprints) would further reduce rebuild times on large projects.

## Migration Path

The incremental module is intentionally isolated while its semantic coverage
grows. Remaining areas before retiring legacy `tir`:

1. Full trait bound / clause solving, typesets, and operator traits inside
   `signature` and `check_body`.
2. Const evaluation, globals, memories, static data, aggregates/structs, loops,
   and `match` lowering in `lower_function` + `assemble_mir`.
3. Body-relative `ExprId` offsets (or span re-hydration) for cached diagnostics
   when lines above an errored function shift without re-checking its body.
4. Atomic file-backed `load_cache_from_file` / `save_cache_to_file` integration
   in `wx-cli` and in-memory `Database` session integration in `wx-lsp`.
