// End-to-end transactional mock-host test suite for `examples/myrmic_thermostat`.
// Run: cargo build -p wx-cli && node examples/myrmic_thermostat/test.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../", import.meta.url));
const pkgDir = fileURLToPath(new URL("./", import.meta.url));
const wx = process.env.WX || join(root, "target/debug/wx");
const temporary = await mkdtemp(join(process.env.TMPDIR || tmpdir(), "wx-thermostat-"));

const enc = new TextEncoder();
const dec = new TextDecoder();

// ── Postcard wire helpers ────────────────────────────────────────────────────

function encodeVarint(val) {
    let n = BigInt(val);
    const out = [];
    while (n >= 0x80n) {
        out.push(Number((n & 0x7fn) | 0x80n));
        n >>= 7n;
    }
    out.push(Number(n));
    return out;
}

function decodeVarint(bytes, offset) {
    let value = 0n;
    let shift = 0n;
    let i = offset;
    while (true) {
        const b = bytes[i++];
        value |= BigInt(b & 0x7f) << shift;
        if ((b & 0x80) === 0) return [value, i];
        shift += 7n;
    }
}

function encodeF32(v) {
    const buf = new ArrayBuffer(4);
    new DataView(buf).setFloat32(0, v, true);
    return [...new Uint8Array(buf)];
}

function decodeF32(bytes, offset) {
    const view = new DataView(bytes.buffer, bytes.byteOffset + offset, 4);
    return [view.getFloat32(0, true), offset + 4];
}

function decodeF64(bytes, offset) {
    const view = new DataView(bytes.buffer, bytes.byteOffset + offset, 8);
    return [view.getFloat64(0, true), offset + 8];
}

function decodeStr(bytes, offset) {
    const [len, next] = decodeVarint(bytes, offset);
    const end = next + Number(len);
    return [dec.decode(bytes.slice(next, end)), end];
}

function decodeBytes(bytes, offset) {
    const [len, next] = decodeVarint(bytes, offset);
    const end = next + Number(len);
    return [bytes.slice(next, end), end];
}

function encodeBytes(b) {
    return [...encodeVarint(b.length), ...b];
}

function encodeConfig(targetC, hysteresisC, pollMs) {
    return Uint8Array.from([
        ...encodeF32(targetC),
        ...encodeF32(hysteresisC),
        ...encodeVarint(pollMs),
    ]);
}

function decodeModeChanged(bytes) {
    const [prev, o1] = decodeVarint(bytes, 0);
    const [next, o2] = decodeVarint(bytes, o1);
    const [tempC, o3] = decodeF32(bytes, o2);
    const [targetC, o4] = decodeF32(bytes, o3);
    assert.equal(o4, bytes.length);
    return { prev: Number(prev), next: Number(next), tempC, targetC };
}

function decodeOverheat(bytes) {
    const [tempC, o1] = decodeF32(bytes, 0);
    const [targetC, o2] = decodeF32(bytes, o1);
    assert.equal(o2, bytes.length);
    return { tempC, targetC };
}

function fnv1a32(str) {
    let h = 0x811c9dc5;
    for (const byte of enc.encode(str)) {
        h ^= byte;
        h = Math.imul(h, 0x01000193) >>> 0;
    }
    return h >>> 0;
}

const Mode = {
    Idle: 0,
    Heating: 1,
    Cooling: 2,
    SensorMissing: 3,
    Paused: 4,
};

// ── Transactional mock Myrmic host ───────────────────────────────────────────

function createMockHost(wasmModule) {
    let mem;
    const readMem = (ptr, len) => new Uint8Array(mem.buffer, ptr, len).slice();
    const writeMem = (ptr, data) => new Uint8Array(mem.buffer).set(data, ptr);
    const view = () => new DataView(mem.buffer);

    let committedKv = new Map();
    let pendingKv = new Map();
    let currentArgs = new Uint8Array(0);
    let nextTimerId = 1;

    const host = {
        // Sensor state (null = unregistered, undefined = registered but empty)
        roomTempC: 20.0,
        tapRegistered: true,
        // Actuators & hardware
        heaterOn: null,
        fanPwm: null,
        gpioSupported: true,
        ledLevel: 0,
        // Recorded side effects
        logs: [],
        errors: [],
        events: [],
        telemetry: [],
        timers: new Map(),
        cancelledTimers: [],
    };

    const imports = {
        arguments: {
            get_arguments(ptr, len) {
                if (currentArgs.length > len) return -12;
                writeMem(ptr, currentArgs);
                return currentArgs.length;
            },
        },
        error: {
            report_error(ptr, len) {
                host.errors.push(dec.decode(readMem(ptr, len)));
                return 0;
            },
        },
        logging: {
            log_host(ptr, len, level) {
                host.logs.push({ level, message: dec.decode(readMem(ptr, len)) });
                return 0;
            },
        },
        gpio: {
            is_pin_supported(pin) {
                return host.gpioSupported && pin === 2 ? 1 : 0;
            },
            set(pin, level) {
                assert.equal(pin, 2);
                host.ledLevel = level;
                return 0;
            },
        },
        tap: {
            tap_resolve(ptr, len) {
                const name = dec.decode(readMem(ptr, len));
                if (name === "room_temp_c" && host.tapRegistered) return 1;
                return -1;
            },
            tap_type_id(handle, ptr, len) {
                assert.equal(handle, 1);
                assert.equal(len, 4);
                view().setUint32(ptr, fnv1a32("f32"), true);
                return 0;
            },
            tap_read_retained(handle, bufPtr, bufLen, tsPtr, tsLen) {
                assert.equal(handle, 1);
                assert.equal(tsLen, 8);
                if (host.roomTempC === undefined) return 0;
                if (bufLen < 4) return -22;
                view().setFloat32(bufPtr, host.roomTempC, true);
                view().setBigUint64(tsPtr, BigInt(Date.now()), true);
                return 4;
            },
        },
        outlet: {
            outlet_resolve(ptr, len) {
                const name = dec.decode(readMem(ptr, len));
                if (name === "heater_on") return 10;
                if (name === "fan_pwm") return 11;
                return -1;
            },
            outlet_type_id(handle, ptr, len) {
                assert.equal(len, 4);
                const id = handle === 10 ? fnv1a32("bool") : fnv1a32("f32");
                view().setUint32(ptr, id, true);
                return 0;
            },
            outlet_write_retained(handle, ptr, len) {
                const bytes = readMem(ptr, len);
                if (handle === 10) {
                    assert.equal(bytes.length, 1);
                    host.heaterOn = bytes[0] !== 0;
                } else if (handle === 11) {
                    assert.equal(bytes.length, 4);
                    host.fanPwm = new DataView(bytes.buffer).getFloat32(0, true);
                } else {
                    return -116;
                }
                return 0;
            },
        },
        cell: {
            publish_event(ptr, len) {
                const raw = readMem(ptr, len);
                const [name, o1] = decodeStr(raw, 0);
                const hasPayload = raw[o1] !== 0;
                let payload = null;
                if (hasPayload) {
                    const [b] = decodeBytes(raw, o1 + 1);
                    payload = b;
                }
                host.events.push({ name, payload });
                return 0;
            },
            create_timer(ptr, len) {
                const raw = readMem(ptr, len);
                const [exportName, o1] = decodeStr(raw, 0);
                const [delayMs, o2] = decodeVarint(raw, o1);
                const [periodMs, o3] = decodeVarint(raw, o2);
                const hasCount = raw[o3] !== 0;
                let count = null;
                let o4 = o3 + 1;
                if (hasCount) {
                    const [c, next] = decodeVarint(raw, o4);
                    count = Number(c);
                    o4 = next;
                }
                const fixedDelay = raw[o4] !== 0;
                const id = nextTimerId++;
                host.timers.set(id, {
                    exportName,
                    delayMs: Number(delayMs),
                    periodMs: Number(periodMs),
                    count,
                    fixedDelay,
                });
                return id;
            },
            cancel_timer(id) {
                host.timers.delete(id);
                host.cancelledTimers.push(id);
                return 0;
            },
        },
        db: {
            key_put(ptr, len) {
                const raw = readMem(ptr, len);
                assert.deepEqual([...raw.slice(0, 3)], [0, 0, 0]); // Scope::private()
                const [key, o1] = decodeStr(raw, 3);
                const [val] = decodeBytes(raw, o1);
                pendingKv.set(key, val);
                return 0;
            },
            key_get(reqPtr, reqLen, rspPtr, rspLen) {
                const raw = readMem(reqPtr, reqLen);
                assert.deepEqual([...raw.slice(0, 3)], [0, 0, 0]);
                const [key] = decodeStr(raw, 3);
                const val = pendingKv.get(key);
                const rsp = val
                    ? Uint8Array.from([1, ...encodeBytes(val)])
                    : Uint8Array.from([0]);
                assert(rsp.length <= rspLen);
                writeMem(rspPtr, rsp);
                return 0;
            },
            publish_measurement(ptr, len) {
                const raw = readMem(ptr, len);
                assert.deepEqual([...raw.slice(0, 3)], [0, 0, 0]);
                const [measurement, o1] = decodeStr(raw, 3);
                const [tagCount, o2] = decodeVarint(raw, o1);
                assert.equal(tagCount, 0n);
                const [fieldCount, o3] = decodeVarint(raw, o2);
                assert.equal(fieldCount, 1n);
                const [fieldName, o4] = decodeStr(raw, o3);
                const [valVariant, o5] = decodeVarint(raw, o4);
                assert.equal(valVariant, 2n); // FieldValue::Float(f64)
                const [value] = decodeF64(raw, o5);
                host.telemetry.push({ measurement, fieldName, value });
                return 0;
            },
        },
    };

    return WebAssembly.instantiate(wasmModule, imports).then((inst) => {
        mem = inst.exports.memory;
        const call = (exportName, args = new Uint8Array(0)) => {
            currentArgs = args;
            pendingKv = new Map(committedKv);
            const rc = inst.exports[exportName](
                0x1111n,
                0x2222n,
                0x3333n,
                0x4444n,
                args.length,
            );
            if (rc === 0) {
                committedKv = pendingKv;
            }
            return rc;
        };
        return { host, inst, call, kv: () => committedKv };
    });
}

// ── Build and run scenarios ──────────────────────────────────────────────────

try {
    const outWasm = join(temporary, "thermostat.wasm");
    const built = spawnSync(wx, ["build", pkgDir, "-o", outWasm], {
        cwd: root,
        encoding: "utf8",
        timeout: 60000,
    });
    assert.equal(built.status, 0, `wx build failed:\n${built.stdout}\n${built.stderr}`);

    const wasmBytes = await readFile(outWasm);
    const mod = await WebAssembly.compile(wasmBytes);

    // 1. Verify dead-code elimination: unused namespaces (`ble`, `gateway`, `time`, `runtime`) omitted.
    const importedModules = [...new Set(WebAssembly.Module.imports(mod).map((i) => i.module))].sort();
    assert.deepEqual(importedModules, [
        "arguments",
        "cell",
        "db",
        "error",
        "gpio",
        "logging",
        "outlet",
        "tap",
    ]);

    const { host, call, kv } = await createMockHost(mod);

    // 2. Initialize with default config (21.0 C, 0.5 C hysteresis, 5000 ms poll).
    assert.equal(call("init_cell"), 0);
    assert.equal(host.timers.size, 1);
    assert.deepEqual(host.timers.get(1), {
        exportName: "command_tick",
        delayMs: 5000,
        periodMs: 5000,
        count: null,
        fixedDelay: true,
    });

    // 3. Cold room (18.5 C) -> Idle -> Heating, heater ON, fan 0.0, LED HIGH.
    host.roomTempC = 18.5;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.heaterOn, true);
    assert.equal(host.fanPwm, 0.0);
    assert.equal(host.ledLevel, 1);
    assert.equal(host.telemetry.at(-1).measurement, "climate");
    assert.equal(host.telemetry.at(-1).fieldName, "temp_c");
    assert.equal(host.telemetry.at(-1).value, 18.5);
    assert.equal(host.events.length, 1);
    assert.equal(host.events[0].name, "thermostat_mode_changed");
    assert.deepEqual(decodeModeChanged(host.events[0].payload), {
        prev: Mode.Idle,
        next: Mode.Heating,
        tempC: 18.5,
        targetC: 21.0,
    });

    // 4. Hysteresis hold (21.2 C inside 21.0 +/- 0.5) -> stays Heating, no mode-change event.
    host.roomTempC = 21.2;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.heaterOn, true);
    assert.equal(host.events.length, 1);

    // 5. Crosses upper deadband (21.6 C > 21.5 C) -> Heating -> Idle, heater OFF, LED LOW.
    host.roomTempC = 21.6;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.heaterOn, false);
    assert.equal(host.fanPwm, 0.0);
    assert.equal(host.ledLevel, 0);
    assert.equal(host.events.length, 2);
    assert.equal(decodeModeChanged(host.events.at(-1).payload).next, Mode.Idle);

    // 6. Warm room (23.5 C) -> Idle -> Cooling, proportional fan PWM = (23.5 - 21.5) / 4.0 = 0.5.
    host.roomTempC = 23.5;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.heaterOn, false);
    assert.equal(host.fanPwm, 0.5);
    assert.equal(decodeModeChanged(host.events.at(-1).payload).next, Mode.Cooling);

    // 7. Overheat (32.0 C >= 21.0 + 10.0) -> fan maxed at 1.0 + overheat_alert event.
    host.roomTempC = 32.0;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.fanPwm, 1.0);
    assert.equal(host.events.at(-1).name, "overheat_alert");
    assert.deepEqual(decodeOverheat(host.events.at(-1).payload), {
        tempC: 32.0,
        targetC: 21.0,
    });

    // 8. Window opened -> pauses HVAC immediately, turns off fan/heater, emits Paused.
    assert.equal(call("event_window_opened"), 0);
    assert.equal(host.heaterOn, false);
    assert.equal(host.fanPwm, 0.0);
    assert.equal(decodeModeChanged(host.events.at(-1).payload).next, Mode.Paused);

    // Tick while paused keeps actuators off and does not emit telemetry.
    const telemetryBeforePause = host.telemetry.length;
    host.roomTempC = 16.0;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.heaterOn, false);
    assert.equal(host.telemetry.length, telemetryBeforePause);

    // 9. Window closed -> resumes and immediately heats because room is 16.0 C.
    assert.equal(call("event_window_closed"), 0);
    assert.equal(host.heaterOn, true);
    assert.equal(decodeModeChanged(host.events.at(-1).payload).next, Mode.Heating);

    // 10. Invalid set_target (99.0 C) -> fails (-1), reports error, KV rolled back.
    const configBeforeBad = kv().get("config");
    assert.equal(call("command_set_target", Uint8Array.from(encodeF32(99.0))), -1);
    assert.match(host.errors.at(-1), /5\.0\.\.=35\.0/);
    assert.deepEqual(kv().get("config"), configBeforeBad);

    // 11. Valid set_target (24.0 C) + set_config (20.0 C, 0.5 C, 2000 ms) reschedules timer.
    assert.equal(call("command_set_target", Uint8Array.from(encodeF32(24.0))), 0);
    assert.equal(call("command_set_config", encodeConfig(20.0, 0.5, 2000)), 0);
    assert.deepEqual(host.cancelledTimers, [1]);
    assert.equal(host.timers.size, 1);
    assert.equal(host.timers.get(2).periodMs, 2000);

    // 12. Missing sensor tap -> safe shutoff (Mode::SensorMissing, heater OFF, fan 0.0).
    host.tapRegistered = false;
    assert.equal(call("command_tick"), 0);
    assert.equal(host.heaterOn, false);
    assert.equal(host.fanPwm, 0.0);
    assert.equal(host.ledLevel, 0);
    assert.equal(decodeModeChanged(host.events.at(-1).payload).next, Mode.SensorMissing);

    console.log(
        `PASS: myrmic_thermostat cell (${wasmBytes.length} bytes Wasm, 12 scenarios, 8 imported namespaces)`,
    );
} finally {
    await rm(temporary, { recursive: true, force: true });
}
