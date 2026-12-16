// Allocation-free WASI API regression tests, with a controllable Preview 1 host.
// cargo build -p wx-cli && node lib/wasi/test.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../", import.meta.url));
const temporary = await mkdtemp(join(process.env.TMPDIR || tmpdir(), "wx-wasi-api-"));
const wx = process.env.WX || join(root, "target/debug/wx");
const source = `
import "host" as host { memory heap: u32; }
use host::heap;
use ptr::RawPtr;
use package("wasi")::<M = heap> as wasi;

// Host-reserved cells, disjoint from the tested payload/storage regions.
func io() -> wasi::IoScratch {
    local iovec_address: u32 = 1024;
    local count_address: u32 = 1032;
    wasi::IoScratch::new(
        intrinsics::transmute(iovec_address),
        intrinsics::transmute(count_address),
    )
}
func args() -> wasi::ArgsScratch {
    local count_address: u32 = 1040;
    local text_address: u32 = 1044;
    wasi::ArgsScratch::new(
        intrinsics::transmute(count_address),
        intrinsics::transmute(text_address),
    )
}
func environ() -> wasi::EnvironScratch {
    local count_address: u32 = 1048;
    local text_address: u32 = 1052;
    wasi::EnvironScratch::new(
        intrinsics::transmute(count_address),
        intrinsics::transmute(text_address),
    )
}
func write(bytes: heap::*[u8]) -> (u16, u32) {
    local mut scratch = io();
    local result = wasi::Fd::STDOUT.write(&mut scratch, &bytes);
    (result.error().code, if (result.error() == wasi::Errno::SUCCESS) { result.unwrap() } else { 0 })
}
func write_all(bytes: heap::*[u8]) -> u16 {
    local mut scratch = io();
    wasi::Fd::STDOUT.write_all(&mut scratch, &bytes).code
}
func read(buffer: heap::*[u8]) -> (u16, u32, u32) {
    local mut scratch = io();
    local result = wasi::Fd::STDIN.read(&mut scratch, &mut buffer);
    if (result.error() != wasi::Errno::SUCCESS) { return (result.error().code, 0, 0) };
    local bytes = result.unwrap();
    (0, ptr::address(&bytes), bytes.len())
}
func unwrap_write(bytes: heap::*[u8]) -> u32 {
    local mut scratch = io();
    wasi::Fd::STDOUT.write(&mut scratch, &bytes).unwrap()
}
func sizes() -> (u16, u32, u32) {
    local mut scratch = args();
    local result = scratch.sizes();
    if (result.error() != wasi::Errno::SUCCESS) { return (result.error().code, 0, 0) };
    local sizes = result.unwrap();
    (0, sizes.count, sizes.text_bytes)
}
func arguments(pointers: heap::*[u32], text: heap::*[u8], views: heap::*[heap::*[u8]]) -> (u16, u32, u32) {
    local mut scratch = args();
    local result = scratch.read(&mut pointers, &mut text, &mut views);
    if (result.error() != wasi::Errno::SUCCESS) { return (result.error().code, 0, 0) };
    local values = result.unwrap();
    (0, ptr::address(&values), values.len())
}
func environ_sizes() -> (u16, u32, u32) {
    local mut scratch = environ();
    local result = scratch.sizes();
    if (result.error() != wasi::Errno::SUCCESS) { return (result.error().code, 0, 0) };
    local sizes = result.unwrap();
    (0, sizes.count, sizes.text_bytes)
}
func variables(pointers: heap::*[u32], text: heap::*[u8], views: heap::*[heap::*[u8]]) -> (u16, u32, u32) {
    local mut scratch = environ();
    local result = scratch.read(&mut pointers, &mut text, &mut views);
    if (result.error() != wasi::Errno::SUCCESS) { return (result.error().code, 0, 0) };
    local values = result.unwrap();
    (0, ptr::address(&values), values.len())
}
func find_value(pointers: heap::*[u32], text: heap::*[u8], views: heap::*[heap::*[u8]], name: heap::*[u8]) -> (u32, u32) {
    local mut scratch = environ();
    local result = scratch.read(&mut pointers, &mut text, &mut views);
    if (result.error() != wasi::Errno::SUCCESS) { return (0, 0) };
    local value = wasi::find(&result.unwrap(), &name);
    (ptr::address(&value), value.len())
}
export { write, write_all, read, unwrap_write, sizes, arguments, environ_sizes, variables, find_value }
`;

function command(args) {
    const result = spawnSync(wx, args, { cwd: root, encoding: "utf8", timeout: 60000 });
    if (result.error) throw result.error;
    return result;
}

try {
    await writeFile(join(temporary, "wx.json"), JSON.stringify({
        entry: "main.wx",
        dependencies: { wasi: { type: "local", path: relative(temporary, join(root, "lib/wasi")) } },
    }));
    await writeFile(join(temporary, "main.wx"), source);
    const output = join(temporary, "test.wasm");
    const built = command(["build", temporary, "-o", output]);
    assert.equal(built.status, 0, built.stdout + built.stderr);
    const module = await WebAssembly.compile(await readFile(output));
    const memory = new WebAssembly.Memory({ initial: 1, maximum: 1 });
    const bytes = new Uint8Array(memory.buffer);
    const cells = new DataView(memory.buffer);
    const encoder = new TextEncoder();
    const decoder = new TextDecoder();
    const put = (at, text) => bytes.set(encoder.encode(text), at);
    const get = (at, length) => decoder.decode(bytes.subarray(at, at + length));
    let write = () => { throw new Error("unexpected fd_write"); };
    let read = () => { throw new Error("unexpected fd_read"); };
    let sizes = () => { throw new Error("unexpected args_sizes_get"); };
    let args = () => { throw new Error("unexpected args_get"); };
    let envSizes = () => { throw new Error("unexpected environ_sizes_get"); };
    let envGet = () => { throw new Error("unexpected environ_get"); };
    const instance = await WebAssembly.instantiate(module, {
        host: { heap: memory },
        wasi_snapshot_preview1: {
            fd_write: (...a) => write(...a),
            fd_read: (...a) => read(...a),
            args_sizes_get: (...a) => sizes(...a),
            args_get: (...a) => args(...a),
            environ_sizes_get: (...a) => envSizes(...a),
            environ_get: (...a) => envGet(...a),
        },
    });
    const api = instance.exports;
    const cleared = () => assert.deepEqual([...bytes.slice(1024, 1036)], Array(12).fill(0));
    const iovec = (at, count) => {
        assert.equal(at, 1024);
        assert.equal(count, 1);
        return [cells.getUint32(at, true), cells.getUint32(at + 4, true)];
    };

    put(2048, "hello");
    write = (fd, at, n, result) => {
        assert.equal(fd, 1);
        assert.deepEqual(iovec(at, n), [2048, 5]);
        cells.setUint32(result, 2, true);
        return 0;
    };
    assert.deepEqual(api.write(2048, 5), [0, 2], "write is one operation, not write_all");
    cleared();

    const steps = [27, 2, 1, 2]; // EINTR, then three partial writes.
    const written = [];
    write = (fd, at, n, result) => {
        const [start, length] = iovec(at, n);
        const step = steps.shift();
        if (step === 27) return 27;
        assert.ok(step <= length);
        written.push(get(start, step));
        cells.setUint32(result, step, true);
        return 0;
    };
    assert.equal(api.write_all(2048, 5), 0);
    assert.equal(written.join(""), "hello");
    assert.equal(steps.length, 0);
    cleared();

    for (const [error, count, expected] of [[0, 0, 29], [0, 6, 29], [6, 999, 6], [8, 999, 8]]) {
        let calls = 0;
        write = (fd, at, n, result) => {
            calls++;
            cells.setUint32(result, count, true);
            return error;
        };
        assert.equal(api.write_all(2048, 5), expected);
        assert.equal(calls, 1, "no busy loop on no progress or AGAIN");
        cleared();
    }
    write = () => 8; // No output cell is written on failure.
    assert.deepEqual(api.write(2048, 5), [8, 0]);
    assert.throws(() => api.unwrap_write(2048, 5), WebAssembly.RuntimeError);
    write = () => { throw new Error("empty write must not call host"); };
    assert.deepEqual(api.write(65536, 0), [0, 0]);
    assert.equal(api.write_all(65536, 0), 0);

    bytes.fill(0xcc, 2048, 2056);
    read = (fd, at, n, result) => {
        assert.equal(fd, 0);
        assert.deepEqual(iovec(at, n), [2048, 8]);
        put(2048, "abc");
        cells.setUint32(result, 3, true);
        return 0;
    };
    assert.deepEqual(api.read(2048, 8), [0, 2048, 3]);
    assert.equal(get(2048, 3), "abc");
    assert.equal(bytes[2051], 0xcc, "only initialized prefix is exposed");
    cleared();
    for (const [error, count, expected] of [[0, 0, 0], [0, 9, 29], [8, 999, 8], [27, 999, 27]]) {
        read = (fd, at, n, result) => {
            cells.setUint32(result, count, true);
            return error;
        };
        const result = api.read(2048, 8);
        assert.equal(result[0], expected);
        assert.equal(result[2], 0);
        cleared();
    }
    read = () => { throw new Error("empty read must not call host"); };
    assert.deepEqual(api.read(65536, 0), [0, 0, 0]);
    console.log("PASS I/O: partial writes, EINTR, AGAIN, no progress, invalid host counts, EOF, empty buffers, scratch reset and checked results");

    sizes = (count, size) => {
        cells.setUint32(count, 2, true);
        cells.setUint32(size, 6, true);
        return 0;
    };
    assert.deepEqual(api.sizes(), [0, 2, 6]);
    let gets = 0;
    args = (pointers, text) => {
        gets++;
        put(text, "aa\0bb\0");
        // Deliberately reorder pointers: the API must not assume packed order.
        cells.setUint32(pointers, text + 3, true);
        cells.setUint32(pointers + 4, text, true);
        return 0;
    };
    const argumentsInto = (p = 2, t = 6, v = 2) => api.arguments(2048, p, 4096, t, 8192, v);
    for (const capacities of [[1, 6, 2], [2, 5, 2], [2, 6, 1]]) {
        assert.deepEqual(argumentsInto(...capacities), [28, 0, 0]);
    }
    assert.equal(gets, 0, "insufficient storage rejected before host writes");
    assert.deepEqual(argumentsInto(), [0, 8192, 2]);
    const strings = [0, 1].map(i => get(cells.getUint32(8192 + i * 8, true), cells.getUint32(8196 + i * 8, true)));
    assert.deepEqual(strings, ["bb", "aa"]);

    args = () => 8;
    assert.deepEqual(argumentsInto(), [8, 0, 0]);
    for (const mode of ["before", "after", "unterminated"]) {
        args = (pointers, text) => {
            put(text, "aaaaaa");
            cells.setUint32(pointers, mode === "before" ? text - 1 : mode === "after" ? text + 6 : text, true);
            return 0;
        };
        assert.deepEqual(argumentsInto(), [29, 0, 0]);
    }
    sizes = () => 8;
    assert.deepEqual(api.sizes(), [8, 0, 0]);
    assert.deepEqual(argumentsInto(), [8, 0, 0]);
    sizes = (count, size) => {
        cells.setUint32(count, 0, true);
        cells.setUint32(size, 0, true);
        return 0;
    };
    args = () => { throw new Error("zero arguments must not call args_get"); };
    assert.deepEqual(argumentsInto(0, 0, 0), [0, 0, 0]);
    assert.equal(memory.buffer.byteLength, 65536, "operations never grow memory");
    console.log("PASS arguments: caller storage, capacity checks, pointer order, malformed host output, failures and empty argument lists");

    envSizes = (count, size) => {
        cells.setUint32(count, 2, true);
        cells.setUint32(size, 14, true);
        return 0;
    };
    assert.deepEqual(api.environ_sizes(), [0, 2, 14]);
    let envGets = 0;
    envGet = (pointers, text) => {
        envGets++;
        put(text, "PORT=8080\0A=1\0");
        cells.setUint32(pointers, text, true);
        cells.setUint32(pointers + 4, text + 10, true);
        return 0;
    };
    const variablesInto = (p = 2, t = 14, v = 2) => api.variables(2048, p, 4096, t, 8192, v);
    for (const capacities of [[1, 14, 2], [2, 13, 2], [2, 14, 1]]) {
        assert.deepEqual(variablesInto(...capacities), [28, 0, 0]);
    }
    assert.equal(envGets, 0, "insufficient storage rejected before environ_get");
    assert.deepEqual(variablesInto(), [0, 8192, 2]);
    const names = [0, 1].map(i => get(cells.getUint32(8192 + i * 8, true), cells.getUint32(8196 + i * 8, true)));
    assert.deepEqual(names, ["PORT=8080", "A=1"]);
    const found = name => {
        const [at, length] = api.find_value(2048, 2, 4096, 14, 8192, 2, ...(() => {
            put(12288, name);
            return [12288, name.length];
        })());
        return get(at, length);
    };
    assert.equal(found("PORT"), "8080");
    assert.equal(found("A"), "1");
    assert.equal(found("PORTX"), "");
    assert.equal(found("MISSING"), "");
    envGet = () => 8;
    assert.deepEqual(variablesInto(), [8, 0, 0]);
    envSizes = () => 8;
    assert.deepEqual(api.environ_sizes(), [8, 0, 0]);
    envSizes = (count, size) => {
        cells.setUint32(count, 0, true);
        cells.setUint32(size, 0, true);
        return 0;
    };
    envGet = () => { throw new Error("an empty environment must not call environ_get"); };
    assert.deepEqual(variablesInto(0, 0, 0), [0, 0, 0]);
    console.log("PASS environment: caller storage, capacity checks, order, lookup, failures and empty blocks");

    for (const invalid of [
        "func wrong() -> wasi::Fd { wasi::Fd(99) }",
        "func wrong(result: wasi::Result<u32>) -> u32 { result.value }",
    ]) {
        await writeFile(join(temporary, "main.wx"), source + "\n" + invalid);
        const checked = command(["check", temporary, "--message-format", "json"]);
        assert.equal(checked.status, 1, checked.stdout + checked.stderr);
        const diagnostics = checked.stderr.split("\n").filter(l => l.startsWith("{")).map(l => JSON.parse(l));
        assert.ok(diagnostics.some(d => d.severity === "error"), checked.stderr);
        assert.ok(diagnostics.every(d => d.severity !== "bug"), checked.stderr);
    }
    console.log("PASS API boundaries: private descriptor/result fields and writable scratch cells");
} finally {
    await rm(temporary, { recursive: true, force: true });
}
