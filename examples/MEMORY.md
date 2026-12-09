# Introductory memory examples

These small programs introduce the memory model before the larger applications.
They are not a memory-safety proof or a performance benchmark.

```sh
cargo build -p wx-cli
node examples/test_memory_examples.mjs
```

The runner builds into a temporary directory, executes the modules under Node,
checks their interfaces, and checks a deliberately invalid call. Use a Node
version with multi-memory support (tested with Node 24). Set `WX` to use a
different compiler binary. No generated Wasm is written into the examples.

## 1. Values without linear memory

[`memory_values/main.wx`](memory_values/main.wx) returns a `Reading` struct.
The host receives `[raw, calibrated]`: two Wasm results, not an address to an
allocated record. The runner verifies there are no imports or defined memories.
This does not mean execution needs no physical machine stack or engine storage.

## 2. Pointers and slices into host-managed bytes

[`memory_slices/main.wx`](memory_slices/main.wx) imports `host.buffer`. The
host creates a `WebAssembly.Memory`, chooses a range, writes its bytes, and calls
`sum(offset, length)` or `uppercase(offset, length)`. The imported memory is the
same object the host reads afterwards; no copy or allocator is required.

- `host::buffer::*u8` is one address, passed as an `i32`.
- `host::buffer::&[u8]` and `host::buffer::*[u8]` carry an address and element
  count, passed as two `i32` values. The memory identity is in the WX type, not
  another runtime argument.
- `dst.* = value` writes a byte; `bytes[i]` checks the slice length.
- Wasm also checks accesses against the whole memory. Neither check establishes
  who owns a range, whether its contents have a valid type, or how long it lives.

The module has no static data or initialization writes. In a larger program,
the host and guest must agree where literals, allocator metadata, and exchange
buffers live; an arbitrary offset is not automatically free space. Growing a
memory is also distinct from reserving an object inside it.

## 3. Two memories, one generic algorithm

[`two_memories/main.wx`](two_memories/main.wx) imports an exchange memory and
defines an unexported internal memory. A memory-generic `sum` reads both host
input and an internal string literal. Overwriting the entire host memory does
not change the internal string's sum. The host's `report` function accepts only
exchange-memory slices, whose raw ABI is still just `(offset, length)`.

Import blocks have their own scope. Inside this block, `io::&[u8]` names its
sibling memory. An enclosing type can be named as `super::Packet`, or brought
into scope with `use super::Packet;` (including aliases, groups and globs).
These `use` items are private by default. `pub use` re-exports accessible public
items through `host`, using the same rules as a module; a private item cannot be
made public this way. Neither form adds Wasm imports or exports. Nothing imports
the enclosing scope automatically. Outside the block the memory is named `host::io`.

The existing cycle checks still apply. Combining `use super::*` inside the
block with `use host::*` in its parent creates a rejected private glob cycle.
Use named imports in at least one direction instead.

[`two_memories/wrong_memory.wx.fail`](two_memories/wrong_memory.wx.fail) is
appended to the working source in a temporary package. The checker must reject
passing an internal-memory slice to `report`.

This prevents accidental mixing in ordinary typed calls. WX does not yet enforce
borrowing or pointer provenance, and explicit reinterpretation is an escape
hatch. The guest can deliberately copy internal bytes into exchange memory;
unexported memory is not a cryptographic confidentiality guarantee. The host
must interpret offsets against the memory agreed by the interface.

## 4. Application-owned WASI memory

The [`wasi`](wasi/main.wx) package declares no memory. Applications instantiate
it with their own 32-bit memory and export that memory for the Preview 1 host:

```wx
use package("wasi")::<M = heap> as wasi;

#[memory_limits{ min_pages: 1 }]
memory heap: u32;
```

[`wasi_cat`](wasi_cat/main.wx), [`wasi_wc`](wasi_wc/main.wx),
[`wasi_args`](wasi_args/main.wx), and [`wasi_sha256`](wasi_sha256/main.wx) use
this pattern. These applications choose the bump allocator; the minimum page
reserves space for its bootstrap state, including in programs without static
data. WASI itself has no allocator dependency and creates no memory or arena.

The runner also supplies an imported, host-created memory. It verifies there
are no defined memories, exercises a second package forwarding its memory
parameter to WASI, and checks that equal instances share `Fd` and `IoScratch`
types. Wrong-memory slices, descriptors from a different instance, missing
memory arguments, and 64-bit-address memories are rejected.

Package instantiation does not change Preview 1's host contract: its imports
operate on the exported `"memory"`. Instantiating this wrapper with two different
memories does not make an ordinary Preview 1 host select between them.

### Fallible I/O and caller-owned storage

The application creates one reusable workspace using its chosen allocator:

```wx
local scratch = wasi::IoScratch::new_in(arena);
local chunk = wasi::Fd::STDIN.read(scratch, buffer).or_exit();
wasi::Fd::STDOUT.write_all(scratch, chunk).or_exit();
```

Only the explicitly named `new_in` convenience allocates. `IoScratch::new`
instead accepts caller-provided descriptor and counter cells; the operations
themselves allocate nothing. `write` performs one write and returns a checked
byte count; `write_all` handles partial writes and interruptions, returning
`IO` on zero progress and propagating `AGAIN` without busy-waiting. `read`
returns a checked readonly view of the initialized prefix of the supplied
buffer. Empty buffers succeed without a host call.

`ArgsScratch::sizes` reports storage requirements. The application supplies a
pointer table, text buffer and output-view table to `ArgsScratch::read`, which
checks capacities before asking the host to fill them. It validates argument
pointers and NUL terminators before returning views. The arguments example
shows the complete allocation sequence.

Results keep payloads private. `error()` inspects failure, `unwrap()` checks
success (trapping on failure), and `or_exit()` explicitly selects a command's
process-exit policy. Ordinary operations never terminate the process.

`Fd` is deliberately a non-owning descriptor wrapper, not an owned-file claim
that today's compiler cannot enforce. There is no implicit close. Adopting a
raw number uses `from_raw_unchecked`; opening/closing descriptors remains in
`wasi::raw`, with explicit pairing in the SHA-256 command.

Borrowing contracts are documented, not yet enforced:

- Workspaces exclusively borrow their cells for their lifetime; operations
  reborrow those cells only for the call. Copies must not be used concurrently
  or reentrantly.
- All writable storage regions must be disjoint.
- Read results borrow the input buffer, not the workspace; the buffer must not
  be mutated/reclaimed while the view is live.
- Argument views borrow the text and output-view tables. The temporary pointer
  table and size-query cells can be reused after the call.
- Descriptors must remain open throughout each operation.

The raw host boundary assumes a conforming WASI implementation. Output checks
do not sandbox a malicious host that can already write the application's memory.

Run the controllable-host regressions with `node examples/wasi/test.mjs`.
They exercise partial I/O, host failures and malformed output, scratch reuse,
caller-provided storage, and the API's visibility/type boundaries.
