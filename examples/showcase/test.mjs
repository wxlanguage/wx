// Runs every showcase module under Node (24+) and checks its behavior.
//
//   cargo build -p wx-cli && node examples/showcase/test.mjs
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import assert from "node:assert/strict";

const here = dirname(fileURLToPath(import.meta.url));
const wx = process.env.WX ?? join(here, "../../target/debug/wx");
const out = mkdtempSync(join(tmpdir(), "wx-showcase-"));

async function load(name, imports = {}) {
    const wasm = join(out, `${name}.wasm`);
    execFileSync(wx, ["build", join(here, name), "-o", wasm], { stdio: "pipe" });
    const { instance } = await WebAssembly.instantiate(readFileSync(wasm), imports);
    return instance.exports;
}

// 01: the host's bytes are scrambled with a key the host cannot see.
{
    const io = new WebAssembly.Memory({ initial: 1 });
    const m = await load("01_memories", { host: { io } });
    const bytes = new Uint8Array(io.buffer, 0, 4).fill(0);
    bytes.set([1, 2, 3, 4]);
    assert.equal(m.checksum(0, 4), 10);
    m.scramble(0, 4);
    assert.deepEqual([...bytes], [1 ^ 0x13, 2 ^ 0x37, 3 ^ 0xc0, 4 ^ 0xde]);
    assert.deepEqual(Object.keys(m).sort(), ["checksum", "scramble"]);
}

// 02: one generic function over a 32-bit and a 64-bit memory.
{
    const m = await load("02_generic_memory");
    assert.equal(m.sum_small(), 10);
    assert.equal(m.sum_big(), 150);
}

// 03: generic over globals; an imported immutable global and a mutable one.
{
    const shared = new WebAssembly.Global({ value: "i32", mutable: true }, 100);
    const m = await load("03_globals", {
        host: { step: new WebAssembly.Global({ value: "i32" }, 5), shared },
    });
    assert.equal(m.tick(), 5);
    assert.equal(m.tick(), 10);
    assert.equal(m.count.value, 10);
    assert.equal(m.tick_shared(), 101);
    assert.equal(shared.value, 101);
}

// 04: a struct is two results; a newtype and an enum are single i32s.
{
    const m = await load("04_values");
    assert.deepEqual(m.calibrate(10, 3), [10, 13]);
    assert.equal(m.to_meters(7), 7);
    assert.equal(m.from_meters(7), 7);
    assert.equal(m.next(0), 1);
    assert.equal(m.next(1), 0);
}

// 05: composition, including a pair of results feeding two parameters.
{
    const m = await load("05_calls");
    assert.equal(m.six(), 6);
    assert.equal(m.five(), 5);
    assert.equal(m.named(), 10203);
}

// 06: instructions, an operator on a user type, bulk memory.
{
    const m = await load("06_instructions");
    assert.equal(m.popcount(0b1011), 3);
    assert.equal(m.leading_zeros(1), 31);
    assert.equal(m.rotate(0x80000001, 1), 3);
    assert.equal(m.sum_x(1.5, 2, 3, 4), 4.5);
    const bytes = new Uint8Array(m.memory.buffer, 0, 8).fill(9);
    m.clear(2, 4);
    assert.deepEqual([...bytes], [9, 9, 0, 0, 0, 0, 9, 9]);
    new DataView(m.memory.buffer).setUint32(16, 41, true);
    assert.equal(m.load_store(16), 42);
}

// 07: host functions receive text from the exported memory.
{
    const messages = [];
    let memory;
    const env = {
        log: (ptr, len) => messages.push(new TextDecoder().decode(new Uint8Array(memory.buffer, ptr, len))),
        random: () => 5, // 5 % 6 + 1 = 6
        level: new WebAssembly.Global({ value: "i32", mutable: true }, 3),
    };
    const m = await load("07_host_boundary", { env });
    memory = m.memory;
    m.greet();
    assert.equal(m.roll(), 6);
    assert.deepEqual(messages, ["hello from WX", "high roll"]);
    assert.equal(m.dice_rolled.value, 1);
}

// 08: four lanes at once.
{
    const m = await load("08_simd");
    assert.equal(m.demo(), 48400); // lanes 1 and 4 of (110, 220, 330, 440)
    assert.deepEqual(m.ints(), [4, 11, 20, 31]);
}

// 09: scratch allocation that is released afterwards.
{
    const m = await load("09_allocator");
    assert.equal(m.sum_of_squares(4), 0 + 1 + 4 + 9);
    assert.equal(m.sum_of_squares(4), 14); // released, so the memory is reused
    assert.ok(m.heap_bytes_used() > 100);
}

console.log("showcase: all modules behave as documented");
