# Myrmic SDK for WX

Allocation-free, typed WX SDK for writing WebAssembly cells targeting the
[Myrmic](https://github.com/peeriot/myrmic) distributed edge runtime — a WX
alternative to Rust's `myrmic-sdk`.

It covers the full `myrmic-wasm-host` interface (**12 import namespaces, 65 host
functions**) together with Postcard wire encoding/decoding and typed cell
handler exports.

## Writing a cell

Instantiate the package with your cell's 32-bit linear memory and export that
memory as `"memory"` alongside your Myrmic handler exports (`init_cell`,
`command_<name>`, `event_<name>`, `on_cell_lost`). Because WX flattens structs
and enums directly into Wasm scalars, handlers accept `myrmic::Metadata` and
return `myrmic::HandlerResult` directly while matching Myrmic's
`(i64, i64, i64, i64, i32) -> i32` export ABI:

```wx
use package("myrmic")::<M = heap> as myrmic;
use package("alloc") as alloc;

#[memory_limits{ min_pages: 1 }]
memory heap: u32;

func scratch(len: u32) -> heap::*[u8] {
    local arena = alloc::BumpAllocator::<Mem = heap>::bootstrap(heap);
    arena.allocate_slice_uninit::<T = u8>(len)
}

func init(meta: myrmic::Metadata, arg_size: u32) -> myrmic::HandlerResult {
    _ = meta;
    if (myrmic::expect_void_args(arg_size).is_err()) {
        return myrmic::fail("init takes no arguments")
    }
    _ = myrmic::info("cell ready");
    myrmic::HandlerResult::Ok
}

func ping(meta: myrmic::Metadata, arg_size: u32) -> myrmic::HandlerResult {
    _ = arg_size;
    local buf = scratch(128);
    if (myrmic::publish_event_void("pong", buf).is_err()) {
        return myrmic::fail("publish failed")
    }
    _ = meta.sender;
    myrmic::HandlerResult::Ok
}

export {
    heap as "memory",
    init as "init_cell",
    ping as "command_ping",
}
```

Unused host imports are eliminated by the WX compiler, so a cell's compiled
`.wasm` only imports the namespaces and host functions it actually calls.

## Package layout

| Module | Contents |
|---|---|
| `host` | Self-contained host ABI layer: `Status`, `Result<T>`, `Option<T>`, enums, handles, `OutBuf<T>`, `Raw*` return wrappers, and all 12 Wasm import namespaces (65 functions) |
| `postcard` | Allocation-free Postcard wire `Encoder` and `Decoder` |
| `metadata` | `Sri` (128-bit UUID, Postcard binary encoding, hyphenated formatting), `Metadata`, `HandlerResult`, `fail` |
| `logging` | `LogLevel`, `log`, `trace`, `debug`, `info`, `warn`, `error` |
| `time` | `Duration`, `wait`, `now`, `uptime` |
| `runtime` | `id`, `tags_len`, `tags_raw` |
| `gpio` | `Level`, `Edge`, `Pin` (`try_get`, `read`, `set`, `wait_for_level`, `wait_for_edge`) |
| `tap` | `fnv1a_32`, `TapHandle`, `TapKind`, `Tap` (`resolve`, `wire_type_id`, `read_retained`, `read_f32`, `take_event`), `list_len`, `list_entry` |
| `outlet` | `OutletHandle`, `Outlet` (`resolve`, `wire_type_id`, `write`, `write_f32`, `write_bool`, `write_u32`), `list_len`, `list_entry` |
| `cell` | `send_command`, `publish_event`, `TimerHandle`, `create_delay`, `create_interval`, `stop_self`, `terminate_cell`, `spawn_by_name`, `spawn_by_hash`, `name_of`, `CellLost` |
| `db` | `Scope`, `Kv`, key-value, table, blob, semantic, and time-series host operations |
| `gateway` | `Fallback`, `asset_scope`, `mount_api`, `mount_with_assets`, `unmount` |
| `ble` | `ScanMode`, `ConnectionId`, `SubscriptionId`, `Passkey`, `scan_all`, `stop_scan`, `disconnect`, `unsubscribe`, `set_pair_passkey`, and raw request wrappers |

## Validate

```sh
cargo build -p wx-cli
./target/debug/wx check examples/myrmic
node examples/myrmic/test.mjs
```
