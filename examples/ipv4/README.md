# IPv4 parser

An allocation-free dotted-decimal IPv4 parser. It accepts exactly four decimal
octets from 0 to 255, without leading zeros, signs, or surrounding whitespace.

```sh
cargo run -p wx-cli -- check examples/ipv4
cargo run -p wx-cli -- build examples/ipv4 -o /tmp/opencode/ipv4.wasm
cargo test -p wx-compiler ipv4_parser_agrees -- --nocapture
```

The Wasm module exports `memory` and
`parse_bytes(address: u32, length: u32) -> (Bool, u32, u32)`.
The host writes the input bytes into memory before calling the function.
The results are:

- success: `(True, network-order address, input length)`;
- failure: `(False, 0, byte offset of the error)`.

The same generic parser is also instantiated for a 64-bit memory, exported as
`memory64`, with a `parse_bytes64(u64, u64) -> (Bool, u32, u64)` entry point.

`format_bytes(value: u32, address: u32) -> u32` writes the canonical dotted
address into a caller-provided 15-byte buffer and returns the number of bytes
written (without a terminator). `format_bytes64(u32, u64) -> u64` uses `memory64`.

The caller must supply a memory range containing the input; an out-of-bounds
memory access traps. The parser does not modify input bytes.

The compiler execution test compares valid addresses and mutated byte strings
against Rust's `std::net::Ipv4Addr`, with inlining enabled and disabled.
