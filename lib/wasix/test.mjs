// WASIX wrapper tests with a controllable host: the enums must lower to the
// ABI values, the endpoint layout must match `__wasi_addr_port_t`, and the
// checked wrappers must carry results through.
// cargo build -p wx-cli && node lib/wasix/test.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../", import.meta.url));
const temporary = await mkdtemp(join(process.env.TMPDIR || tmpdir(), "wx-wasix-"));
const wx = process.env.WX || join(root, "target/debug/wx");
const source = `
import "host" as host { memory heap: u32; }
use host::heap;
use package("wasix")::<M = heap> as wasix;

// Fixed cells, disjoint from the 110-byte endpoint buffer at 2048.
func scratch() -> wasix::SocketScratch {
    local fd: u32 = 1024;
    local address: u32 = 2048;
    local status: u32 = 4096;
    local flag: u32 = 4100;
    local size: u32 = 4104;
    wasix::SocketScratch::new(
        intrinsics::transmute(fd),
        intrinsics::transmute(address),
        intrinsics::transmute(status),
        intrinsics::transmute(flag),
        intrinsics::transmute(size),
    )
}

func exercise() -> u16 {
    local workspace = scratch();
    local bound = wasix::TcpListener::bind(
        workspace,
        wasix::Ipv4(127, 0, 0, 1),
        8080,
        16,
    );
    if (bound.error() != wasix::Errno::SUCCESS) { return 100 };
    local listener = bound.unwrap();

    local current = listener.status(workspace);
    if (current.error() != wasix::Errno::SUCCESS) { return 101 };
    if (current.unwrap().value != 1) { return 102 };

    local local_address = listener.local_endpoint(workspace);
    if (local_address.error() != wasix::Errno::SUCCESS) { return 103 };
    local endpoint = local_address.unwrap();
    if (endpoint.port != 9000) { return 104 };
    if (endpoint.address.n0 != 10) { return 105 };
    if (endpoint.address.n3 != 1) { return 106 };

    local reuse = listener.get_flag(workspace, wasix::SocketOption::ReuseAddr);
    if (reuse.error() != wasix::Errno::SUCCESS) { return 107 };
    if (!reuse.unwrap()) { return 108 };

    local buffer_size = listener.get_size(
        workspace,
        wasix::SocketOption::RecvBufSize,
    );
    if (buffer_size.error() != wasix::Errno::SUCCESS) { return 109 };
    if (buffer_size.unwrap() != 65536) { return 110 };

    local setting = listener.set_flag(wasix::SocketOption::ReuseAddr, True);
    if (setting != wasix::Errno::SUCCESS) { return 111 };
    local sizing = listener.set_size(
        wasix::SocketOption::SendBufSize,
        32768,
    );
    if (sizing != wasix::Errno::SUCCESS) { return 112 };

    local connected = wasix::Connection::connect(
        workspace,
        wasix::Ipv4(192, 168, 1, 2),
        1234,
    );
    if (connected.error() != wasix::Errno::SUCCESS) { return 113 };
    local connection = connected.unwrap();
    local peer = connection.peer_endpoint(workspace);
    if (peer.error() != wasix::Errno::SUCCESS) { return 114 };
    local remote = peer.unwrap();
    if (remote.port != 1234) { return 115 };
    if (remote.address.n0 != 192 || remote.address.n3 != 2) { return 116 };
    return 0;
}
export { exercise, heap as "memory" }
`;

function command(args) {
    const result = spawnSync(wx, args, {
        cwd: root,
        encoding: "utf8",
        timeout: 60000,
    });
    if (result.error) throw result.error;
    return result;
}

try {
    await writeFile(join(temporary, "wx.json"), JSON.stringify({
        entry: "main.wx",
        dependencies: { wasix: { type: "local", path: relative(temporary, join(root, "lib/wasix")) } },
    }));
    await writeFile(join(temporary, "main.wx"), source);
    const output = join(temporary, "test.wasm");
    const built = command(["build", temporary, "-o", output]);
    assert.equal(built.status, 0, built.stdout + built.stderr);

    const module = await WebAssembly.compile(await readFile(output));
    const memory = new WebAssembly.Memory({ initial: 1, maximum: 1 });
    const bytes = new Uint8Array(memory.buffer);
    const cells = new DataView(memory.buffer);
    const endpoint = (at, port, address) => {
        bytes.fill(0, at, at + 110);
        bytes[at] = 1; // AddressFamily::Inet4
        cells.setUint16(at + 2, port, true);
        bytes.set(address, at + 4);
    };

    let opens = 0;
    const unexpected = name => () => {
        throw new Error(`unexpected ${name}`);
    };
    const instance = await WebAssembly.instantiate(module, {
        host: { heap: memory },
        wasix_32v1: {
            sock_open: (family, type, protocol, fd) => {
                assert.deepEqual(
                    [family, type, protocol],
                    [1, 1, 6],
                    "AddressFamily::Inet4, SocketType::Stream, SocketProtocol::TCP",
                );
                cells.setUint32(fd, 42 + opens, true);
                opens++;
                return 0;
            },
            sock_bind: (fd, at) => {
                assert.equal(fd, 42);
                assert.deepEqual(
                    [...bytes.slice(at, at + 8)],
                    [1, 0, 0x90, 0x1f, 127, 0, 0, 1],
                    "IPv4 tag, little-endian port 8080, octets",
                );
                return 0;
            },
            sock_listen: (fd, backlog) => {
                assert.equal(fd, 42);
                assert.equal(backlog, 16);
                return 0;
            },
            sock_accept_v2: unexpected("sock_accept_v2"),
            sock_connect: (fd, at) => {
                assert.equal(fd, 43);
                assert.deepEqual(
                    [...bytes.slice(at, at + 8)],
                    [1, 0, 0xd2, 0x04, 192, 168, 1, 2],
                    "IPv4 tag, little-endian port 1234, octets",
                );
                return 0;
            },
            sock_status: (fd, at) => {
                assert.equal(fd, 42);
                bytes[at] = 1; // SocketStatus::Opened
                return 0;
            },
            sock_addr_local: (fd, at) => {
                assert.equal(fd, 42);
                endpoint(at, 9000, [10, 0, 0, 1]);
                return 0;
            },
            sock_addr_peer: (fd, at) => {
                assert.equal(fd, 43);
                endpoint(at, 1234, [192, 168, 1, 2]);
                return 0;
            },
            sock_set_opt_flag: (fd, option, flag) => {
                assert.equal(fd, 42);
                assert.equal(option, 2, "SocketOption::ReuseAddr");
                assert.equal(flag, 1, "Bool::True");
                return 0;
            },
            sock_get_opt_flag: (fd, option, at) => {
                assert.equal(fd, 42);
                assert.equal(option, 2, "SocketOption::ReuseAddr");
                bytes[at] = 1;
                return 0;
            },
            sock_set_opt_size: (fd, option, size) => {
                assert.equal(fd, 42);
                assert.equal(option, 16, "SocketOption::SendBufSize");
                assert.equal(size, 32768n);
                return 0;
            },
            sock_get_opt_size: (fd, option, at) => {
                assert.equal(fd, 42);
                assert.equal(option, 15, "SocketOption::RecvBufSize");
                cells.setBigUint64(at, 65536n, true);
                return 0;
            },
            fd_close: () => 0,
        },
        wasi_snapshot_preview1: {
            fd_read: unexpected("fd_read"),
            fd_write: unexpected("fd_write"),
            args_sizes_get: unexpected("args_sizes_get"),
            args_get: unexpected("args_get"),
            environ_sizes_get: unexpected("environ_sizes_get"),
            environ_get: unexpected("environ_get"),
            proc_exit: unexpected("proc_exit"),
            path_open: unexpected("path_open"),
            fd_close: unexpected("fd_close"),
        },
    });
    assert.equal(instance.exports.exercise(), 0, "all wrapper checks returned");
    assert.equal(opens, 2, "bind and connect each open one socket");
    console.log("PASS WASIX: enum ABI values, endpoint layout, status, options, connect and peer address");
} finally {
    await rm(temporary, { recursive: true, force: true });
}
