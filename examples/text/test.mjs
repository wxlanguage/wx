// Tests for the text example.
//
//   cargo build -p wx-cli
//   node examples/text/test.mjs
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
const temporary = await mkdtemp(join(process.env.TMPDIR || tmpdir(), "wx-text-"));
const wasmPath = join(temporary, "text.wasm");

const built = spawnSync(wx, ["build", join(root, "examples/text"), "-o", wasmPath], {
    encoding: "utf8",
    timeout: 60000,
});
if (built.error) throw built.error;
assert.equal(built.status, 0, built.stdout + built.stderr);

const { instance } = await WebAssembly.instantiate(await readFile(wasmPath));
const { memory, stats, slug, title, shout, describe } = instance.exports;

const INPUT = 1024;
const OUTPUT = 8192;
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });

function write(text) {
    const bytes = typeof text === "string" ? encoder.encode(text) : text;
    new Uint8Array(memory.buffer, INPUT, bytes.length).set(bytes);
    return [INPUT, bytes.length];
}

function transform(f, text, capacity = 1024) {
    const len = f(...write(text), OUTPUT, capacity);
    return decoder.decode(new Uint8Array(memory.buffer, OUTPUT, len));
}

assert.deepEqual(stats(...write("Hello, Wörld! 🦀 é")), [17, 4, 2]);
assert.deepEqual(stats(...write("   ")), [3, 0, 0]);
assert.deepEqual(stats(...write("")), [0, 0, 0]);

assert.equal(transform(slug, "  Hello, Wörld!  "), "hello-wörld");
assert.equal(transform(slug, "WX -- a Wasm language 🦀"), "wx-a-wasm-language-🦀");
assert.equal(transform(slug, "?!"), "");

assert.equal(transform(title, "hello wörld\nnew line"), "Hello Wörld\nNew Line");
assert.equal(transform(title, "élan vital"), "élan Vital");

assert.equal(transform(shout, "  wörld \n"), "[WöRLD]");
assert.equal(transform(describe, "Hello, Wörld! 🦀 é"), "17 characters, 4 words");
assert.equal(transform(describe, ""), "0 characters, 0 words");

// A buffer too small for the output traps instead of writing past it.
assert.throws(() => transform(shout, "hello", 6), WebAssembly.RuntimeError);
// Invalid UTF-8 traps.
assert.throws(() => stats(...write(new Uint8Array([0x61, 0xff]))), WebAssembly.RuntimeError);
assert.throws(() => stats(...write(new Uint8Array([0xed, 0xa0, 0x80]))), WebAssembly.RuntimeError);

console.log("text: all tests passed");
