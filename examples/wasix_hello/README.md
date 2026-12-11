# wasix_hello

Live demo: <https://wasix-hello-melkam464.wasmer.app>

An HTTP server written in WX that runs on [WASIX](https://wasix.org), the WASI
superset Wasmer uses for [Wasmer Edge](https://docs.wasmer.io/edge) "proxy"
apps. The gateway forwards requests to the port named by the `PORT`
environment variable (Edge uses `80`), so the program opens a TCP socket with
`package("wasix")` and answers each accepted connection over ordinary WASI
streams. The compiler emits the same WASI module either way: sockets are
runtime imports, not a separate target.

## Run locally

```sh
cargo run -p wx-cli -- build examples/wasix_hello -o /tmp/wasix_hello.wasm
wasmer run --net --env PORT=8080 /tmp/wasix_hello.wasm
curl http://127.0.0.1:8080/
```

Ports below 1024 need the privileges the Wasmer CLI sandbox does not grant, so
pick a high port locally. On Wasmer Edge the app runs as root and binds `80`.

## Deploy to Wasmer Edge

`wasmer.toml` with the module and its command:

```toml
[package]
name = "<namespace>/wasix-hello"
version = "0.1.0"

[[module]]
name = "server"
source = "wasix_hello.wasm"
abi = "wasi"

[[command]]
name = "server"
module = "server"
```

No `runner` annotation: Edge's proxy mode connects to the listening server.

`app.yaml`:

```yaml
kind: wasmer.io/App.v0
name: wasix-hello
owner: <namespace>
package: .
env:
  PORT: "80"
```

Then:

```sh
wasmer deploy --owner <namespace> --app-name wasix-hello --publish-package
```

## What each piece does

- `lib/wasix` wraps the `wasix_32v1` stream socket calls as `TcpListener` and
  `Connection`, with `AddressFamily`, `SocketType`, `SocketProtocol`,
  `SocketStatus` and `SocketOption` instead of loose integers. It reuses
  `package("wasi")`'s `Errno`, `Result`, `Fd` and `IoScratch` for the data
  path.
- `lib/wasi` gained `EnvironScratch` and `find` for the `NAME=value` block, so
  the program reads `PORT` instead of hard-coding it.
- The response is a fixed CGI-style HTTP body; routing, header parsing and
  keep-alive are not implemented here.
