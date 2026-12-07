// Tests for Advent of Code 2026, Day 1 (Dusty Shed).
//
//   cargo build -p wx-cli
//   node examples/aoc2026_day01/test.mjs
//
// WX may name another compiler binary; the default is this checkout's.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../", import.meta.url));
const wx = process.env.WX || join(root, "target/debug/wx");
const exampleDir = join(root, "examples/aoc2026_day01");
const temporary = await mkdtemp(join(process.env.TMPDIR || tmpdir(), "wx-aoc2026-day01-"));
const wasmPath = join(temporary, "aoc2026_day01.wasm");

const built = spawnSync(wx, ["build", exampleDir, "-o", wasmPath], {
    encoding: "utf8",
    timeout: 60000,
});
if (built.error) throw built.error;
assert.equal(built.status, 0, built.stdout + built.stderr);

const memory = new WebAssembly.Memory({ initial: 1 });
const { instance } = await WebAssembly.instantiate(await readFile(wasmPath), {
    host: { input: memory },
});
const { solve } = instance.exports;

const encoder = new TextEncoder();

function run(text) {
    const bytes = encoder.encode(text);
    const neededPages = Math.ceil(bytes.length / 65536);
    const currentPages = memory.buffer.byteLength / 65536;
    if (neededPages > currentPages) {
        memory.grow(neededPages - currentPages);
    }
    new Uint8Array(memory.buffer, 0, bytes.length).set(bytes);
    return solve(0, bytes.length);
}

// Puzzle example from the prompt.
const example = await readFile(join(exampleDir, "example.txt"), "utf8");
assert.deepEqual(run(example), [186276n, 193050n]);

// No trailing newline and CRLF line endings.
// Counts: 10(3), 20(3), 30(3), 40(2), 50(1), 60(1)
assert.deepEqual(
    run("10\r\n20\r\n10\r\n30\r\n20\r\n30\r\n10\r\n20\r\n30\r\n40\r\n40\r\n50\r\n60"),
    [6000n, 120000n],
);

// Many distinct IDs (forces hash table growth) and a product exceeding u32::MAX.
const largeLines = [];
for (let i = 1; i <= 1500; i++) largeLines.push(String(i), String(i));
largeLines.push(...Array(5).fill("100001"));
largeLines.push(...Array(4).fill("100002"));
largeLines.push(...Array(3).fill("100003"));
largeLines.push("200001", "200002", "200003");
assert.deepEqual(run(largeLines.join("\n")), [
    100001n * 100002n * 100003n,
    200001n * 200002n * 200003n,
]);

console.log("aoc2026_day01: all tests passed");
