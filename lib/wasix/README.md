# WASIX networking

Typed access to the WASIX socket ABI (`wasix_32v1`) over caller-owned memory,
generic over any 32-bit-address WX memory. The package defines no memories,
globals or allocator policy; it reuses `package("wasi")`'s `Errno`, `Result`,
`Fd` and `IoScratch` for the data path.

WASIX is the WASI superset Wasmer runs in **proxy** mode: an app that listens
on a socket and answers HTTP is served as a Wasmer Edge app, with the gateway
forwarding requests to the port named by `PORT` (Edge uses `80`). The compiler
still emits an ordinary WASI Preview 1 module; the socket imports come from the
runtime.

Add a local dependency pointing at this directory and at `wasi`:

```json
{
  "entry": "main.wx",
  "dependencies": {
    "wasi": { "type": "local", "path": "../wasi" },
    "wasix": { "type": "local", "path": "../wasix" }
  }
}
```

## Types

WX enums carry their `u8`/`u16` representation, so these values cross the
`wasix_32v1` boundary unchanged; the raw imports take the enum itself, not a
loose integer.

`AddressFamily` (`__wasi_address_family_t`):

| Variant | Value |
| --- | --- |
| `Unspec` | 0 |
| `Inet4` | 1 |
| `Inet6` | 2 |
| `Unix` | 3 |

`SocketType` (`__wasi_sock_type_t`):

| Variant | Value |
| --- | --- |
| `Unused` | 0 |
| `Stream` | 1 |
| `Dgram` | 2 |
| `Raw` | 3 |
| `SeqPacket` | 4 |

`SocketStatus` (`__wasi_sock_status_t`):

| Variant | Value |
| --- | --- |
| `Opening` | 0 |
| `Opened` | 1 |
| `Closed` | 2 |
| `Failed` | 3 |

`SocketOption` (`__wasi_sock_option_t`):

| Variant | Value |
| --- | --- |
| `Noop` | 0 |
| `ReusePort` | 1 |
| `ReuseAddr` | 2 |
| `NoDelay` | 3 |
| `DontRoute` | 4 |
| `OnlyV6` | 5 |
| `Broadcast` | 6 |
| `MulticastLoopV4` | 7 |
| `MulticastLoopV6` | 8 |
| `Promiscuous` | 9 |
| `Listening` | 10 |
| `LastError` | 11 |
| `KeepAlive` | 12 |
| `Linger` | 13 |
| `OobInline` | 14 |
| `RecvBufSize` | 15 |
| `SendBufSize` | 16 |
| `RecvLowat` | 17 |
| `SendLowat` | 18 |
| `RecvTimeout` | 19 |
| `SendTimeout` | 20 |
| `ConnectTimeout` | 21 |
| `AcceptTimeout` | 22 |
| `Ttl` | 23 |
| `MulticastTtlV4` | 24 |
| `Type` | 25 |
| `Proto` | 26 |

`SocketProtocol` (`__wasi_sock_proto_t`) is a `u16` newtype, not an enum. WASIX
enumerates the whole `0..=263` range but names only part of it; the gaps are
IANA protocol numbers that a raw socket may legitimately pass. A closed WX enum
would make those numbers unrepresentable, so named values are associated
constants and every other number stays `SocketProtocol(n)`:

| Constant | Value |
| --- | --- |
| `IP` | 0 |
| `ICMP` | 1 |
| `IGMP` | 2 |
| `IPIP` | 4 |
| `TCP` | 6 |
| `EGP` | 8 |
| `PUP` | 12 |
| `UDP` | 17 |
| `IDP` | 22 |
| `TP` | 29 |
| `DCCP` | 33 |
| `IPV6` | 41 |
| `ROUTING` | 43 |
| `FRAGMENT` | 44 |
| `RSVP` | 46 |
| `GRE` | 47 |
| `ESP` | 50 |
| `AH` | 51 |
| `ICMPV6` | 58 |
| `RAW` | 255 |
| `MPTCP` | 262 |
| `MAX` | 263 (sentinel, not a protocol) |

`Ipv4(n0, n1, n2, n3)` is an address with the first octet most significant;
`Ipv4::UNSPECIFIED` is `0.0.0.0`. `Ipv4Endpoint(address, port)` is the address
plus port pair carried by `__wasi_addr_ip4_port_t`.

## API

`TcpListener::bind(scratch, address, port, backlog)` opens, binds and listens.
`accept(scratch)` waits for one connection and returns a `Connection`.
`Connection::connect(scratch, address, port)` opens the other end. A
connection's `read`, `write`, `write_all` and `close` use `IoScratch` exactly
like any WASI stream. All fallible calls return the shared `Result`, so
`error()`, `unwrap()` and `or_exit()` work unchanged.

Both socket types also expose the introspection and option calls:

| Call | Effect |
| --- | --- |
| `status(scratch)` | `SocketStatus` from `sock_status` |
| `local_endpoint(scratch)` | `Ipv4Endpoint` from `sock_addr_local` |
| `peer_endpoint(scratch)` | `Ipv4Endpoint` from `sock_addr_peer` (connections) |
| `set_flag(option, Bool)` | `sock_set_opt_flag` |
| `get_flag(scratch, option)` | `Bool` from `sock_get_opt_flag` |
| `set_size(option, u64)` | `sock_set_opt_size` |
| `get_size(scratch, option)` | `u64` from `sock_get_opt_size` |

```wx
use package("wasix")::<M = heap>::{Ipv4, SocketScratch, TcpListener};

local bound = TcpListener::bind(
    SocketScratch::new_in(arena),
    Ipv4::UNSPECIFIED,
    port,
    128,
);
if (bound.error() != wasi::Errno::SUCCESS) { wasi::exit(1) };
local listener = bound.unwrap();
local accepting = SocketScratch::new_in(arena);
loop {
    local accepted = listener.accept(accepting);
    if (accepted.error() != wasi::Errno::SUCCESS) { continue };
    local connection = accepted.unwrap();
    _ = connection.read(io, request);
    connection.write_all(io, response).or_exit();
    _ = connection.close();
}
```

`SocketScratch` holds the ABI cells the calls write: a descriptor
(`M::*u32`), a 110-byte endpoint (`M::*[u8; 110]`), a status byte, a
boolean-option byte and a 64-bit size. It borrows them for its lifetime;
operations reborrow only the cells they use. `new_in` is the only allocating
constructor, and one workspace can serve an accept loop.

## ABI notes

`__wasi_addr_port_t` is a one-byte tag followed by a two-byte-aligned union.
IPv4 therefore puts its port at bytes 2-3 (little-endian) and its four octets
at bytes 4-7; the whole struct is 110 bytes and the host reads only the fields
the tag selects. `raw::write_ipv4` zeroes the buffer first, and
`raw::read_ipv4` reads the IPv4 arm after `raw::is_ipv4` checks the tag.
`raw::*` returns the ABI's `u16` errno, which the typed layer wraps in
`Errno`.

The ABI also describes IPv6 (24-byte address, 26-byte endpoint),
Unix-domain addresses (108-byte path), CIDR forms, route and hardware-address
types, and optional timestamps. This package does not wrap them yet; decoding
an endpoint whose tag is not `Inet4` returns `Errno::AFNOSUPPORT`.

## Scope and next steps

This version covers stream sockets, the endpoint/status queries and the
flag/size options. The rest of the `wasix_32v1` surface stays separate:

- Datagrams: `sock_recv_from` / `sock_send_to`, with `riflags` (`RecvPeek`,
  `RecvWaitall`, `RecvDataTruncated`, `RecvDontWait`) and `siflags`
  (`SendDontWait`).
- Time options and the remaining address families: `sock_set_opt_time` /
  `sock_get_opt_time` use a 16-byte tagged timestamp; IPv6 and Unix endpoints
  need their own encoders.
- `sock_pair`, `sock_send_file`, multicast join/leave and `resolve` (DNS).
- Readiness: WASIX `epoll_create` / `epoll_ctl` / `epoll_wait`, or WASI Preview
  1's `poll_oneoff`, which `lib/wasi` does not wrap yet.
- HTTP: request-head parsing and response construction are application logic,
  not ABI, and belong in a separate package above this one.

## Validation

```sh
wx check examples/wasix_hello
wx build examples/wasix_hello -o /tmp/wasix_hello.wasm
wasmer run --net --env PORT=8080 /tmp/wasix_hello.wasm
curl http://127.0.0.1:8080/

cargo build -p wx-cli
node lib/wasix/test.mjs
```

`test.mjs` builds a small consumer against a fake `wasix_32v1` host and checks
that the enums lower to their ABI values, that the endpoint layout matches
`__wasi_addr_port_t`, and that status, options, connect and peer-address
results flow through the checked wrappers. `examples/wasix_hello` deploys the
same module to Wasmer Edge; ports below 1024 need privileges the local CLI
sandbox does not grant.
