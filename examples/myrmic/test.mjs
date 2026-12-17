// End-to-end mock-host regression tests for the WX Myrmic SDK (`examples/myrmic`).
// Run: cargo build -p wx-cli && node examples/myrmic/test.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../", import.meta.url));
const temporary = await mkdtemp(join(process.env.TMPDIR || tmpdir(), "wx-myrmic-"));
const wx = process.env.WX || join(root, "target/debug/wx");

const enc = new TextEncoder();
const dec = new TextDecoder();

function runWx(args) {
    const res = spawnSync(wx, args, { cwd: root, encoding: "utf8", timeout: 60000 });
    if (res.error) throw res.error;
    return res;
}

async function buildWx(name, source) {
    const dir = join(temporary, name);
    await writeFile(join(temporary, `${name}.wx`), source);
    const manifest = {
        entry: `${name}.wx`,
        dependencies: {
            myrmic: { type: "local", path: relative(temporary, join(root, "examples/myrmic")) },
            alloc: { type: "local", path: relative(temporary, join(root, "lib/alloc")) },
        },
    };
    await writeFile(join(temporary, "wx.json"), JSON.stringify(manifest));
    const out = join(temporary, `${name}.wasm`);
    const built = runWx(["build", temporary, "-o", out]);
    assert.equal(built.status, 0, `build ${name} failed:\n${built.stdout}\n${built.stderr}`);
    return WebAssembly.compile(await readFile(out));
}

// Reference Postcard helpers in JS (matching Rust `postcard` 1.x wire format).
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

function encodeZigZag32(v) {
    const u = ((v << 1) ^ (v >> 31)) >>> 0;
    return encodeVarint(u);
}

function encodeStr(s) {
    const b = enc.encode(s);
    return [...encodeVarint(b.length), ...b];
}

function encodeBytes(b) {
    return [...encodeVarint(b.length), ...b];
}

function fnv1a32(str) {
    let h = 0x811c9dc5;
    for (const byte of enc.encode(str)) {
        h ^= byte;
        h = Math.imul(h, 0x01000193) >>> 0;
    }
    return h >>> 0;
}

// ── Test 1: Realistic Counter cell + minimal import table check ──────────────
const counterCellSource = `
use package("myrmic")::<M = heap> as myrmic;
use package("alloc") as alloc;

#[memory_limits{ min_pages = 1 }]
memory heap: u32;

func scratch(len: u32) -> heap::*[u8] {
    local arena = alloc::BumpAllocator::bootstrap(heap);
    arena.allocate_slice_uninit::<T = u8>(len)
}

func init(meta: myrmic::Metadata, arg_size: u32) -> myrmic::HandlerResult {
    if (meta.id.hi != 1 || meta.id.lo != 2 || !meta.sender.is_nil()) {
        return myrmic::fail("unexpected init metadata")
    }
    if (myrmic::expect_void_args(arg_size).is_err()) {
        return myrmic::fail("init takes no arguments")
    }
    local req = scratch(128);
    local rsp = scratch(64);
    local existing = myrmic::Kv::private().get_i32("count", &mut req, &mut rsp);
    if (existing.is_err()) { return myrmic::fail("kv get failed") };
    if (existing.unwrap().is_none()) {
        local val_buf = scratch(16);
        local put_res = myrmic::Kv::private()
            .put_i32("count", 0, &mut val_buf, &mut req);
        if (put_res.is_err()) { return myrmic::fail("kv put failed") };
    }
    _ = myrmic::info("counter initialized");
    myrmic::HandlerResult::Ok
}

func increment(meta: myrmic::Metadata, arg_size: u32) -> myrmic::HandlerResult {
    if (
        meta.id.hi != 1 || meta.id.lo != 2 || meta.sender.hi != 3 ||
            meta.sender.lo != 4
    ) {
        return myrmic::fail("unexpected command metadata")
    }
    if (arg_size == 0 || arg_size > 16) {
        return myrmic::fail("invalid increment arg size")
    }
    local arg_buf = scratch(16);
    local raw_args = myrmic::get_arguments(&mut arg_buf);
    if (raw_args.is_err()) { return myrmic::fail("failed to read args") };
    local args = raw_args.unwrap();
    local by_dec = myrmic::postcard::Decoder::new(&args).read_i32();
    if (by_dec.is_err()) { return myrmic::fail("bad increment payload") };

    local req = scratch(128);
    local rsp = scratch(64);
    local cur = myrmic::Kv::private().get_i32("count", &mut req, &mut rsp);
    if (cur.is_err()) { return myrmic::fail("kv get failed") };
    local next_val = cur.unwrap().unwrap_or(0) + by_dec.value;

    local val_buf = scratch(16);
    if (
        myrmic::Kv::private()
            .put_i32("count", next_val, &mut val_buf, &mut req)
            .is_err()
    ) {
        return myrmic::fail("kv put failed")
    }

    local evt_payload = myrmic::postcard::Encoder::new(&mut val_buf)
        .write_i32(next_val)
        .finish();
    if (evt_payload.is_err()) { return myrmic::fail("encode event failed") };
    local pub_res = myrmic::publish_event(
        "count_changed",
        myrmic::Option::some(evt_payload.unwrap()),
        &mut req,
    );
    if (pub_res.is_err()) { return myrmic::fail("publish failed") };
    myrmic::HandlerResult::Ok
}

export {
    heap as "memory",
    init as "init_cell",
    increment as "command_increment",
}
`;

// ── Test 2: Full SDK host-module & Postcard wire verification ────────────────
const fullSdkSource = `
use package("myrmic")::<M = heap> as myrmic;
use package("alloc") as alloc;
use myrmic::postcard::Decoded;

#[memory_limits{ min_pages = 1 }]
memory heap: u32;

func buf(n: u32) -> heap::*[u8] {
    local arena = alloc::BumpAllocator::bootstrap(heap);
    arena.allocate_slice_uninit::<T = u8>(n)
}

func scope() -> myrmic::Scope { myrmic::Scope::private() }

func test_logging() -> i32 {
    if (myrmic::trace("t").is_err()) { return -1 };
    if (myrmic::debug("d").is_err()) { return -2 };
    if (myrmic::info("i").is_err()) { return -3 };
    if (myrmic::warn("w").is_err()) { return -4 };
    if (myrmic::logging::error("e").is_err()) { return -5 };
    0
}

func test_time() -> i64 {
    local s = buf(32);
    if (myrmic::wait(myrmic::Duration::from_millis(1250), &mut s).is_err()) {
        return -1
    }
    local n = myrmic::now(&mut s);
    if (n.is_err()) { return -2 };
    local u = myrmic::uptime(&mut s);
    if (u.is_err()) { return -3 };
    local nd = n.unwrap();
    local ud = u.unwrap();
    intrinsics::transmute::<From = u64, Into = i64>(nd.as_millis() + ud.as_millis())
}

func test_runtime() -> i32 {
    local id_buf = buf(64);
    local id = myrmic::runtime::id(&mut id_buf);
    if (id.is_err()) { return -1 };
    local tlen_res = myrmic::runtime::tags_len();
    if (tlen_res.is_err()) { return -2 };
    local tlen = tlen_res.unwrap();
    local tbuf = buf(tlen);
    local tags = myrmic::runtime::tags_raw(&mut tbuf);
    if (tags.is_err()) { return -3 };
    intrinsics::transmute::<From = u32, Into = i32>(id.unwrap().len() * 100 + tlen)
}

func test_gpio() -> i32 {
    local maybe_pin = myrmic::Pin::try_get(4);
    if (maybe_pin.is_err()) { return -1 };
    local pin_opt = maybe_pin.unwrap();
    if (pin_opt.is_none()) { return -1 };
    local pin = pin_opt.unwrap();
    if (pin.set_high().is_err()) { return -2 };
    local hi = pin.is_high();
    if (hi.is_err() || !hi.unwrap()) { return -3 };
    if (pin.set_low().is_err()) { return -4 };
    if (pin.wait_for_high().is_err()) { return -5 };
    if (pin.wait_for_rising_edge().is_err()) { return -6 };
    0
}

func test_tap_and_outlet() -> i32 {
    local arena = alloc::BumpAllocator::bootstrap(heap);
    local id_slot = arena.allocate_value::<T = u32>(0);
    local val_buf = buf(16);
    local ts_slot = arena.allocate_value::<T = u64>(0);
    local kind_slot = arena.allocate_value::<T = myrmic::TapKind>(myrmic::TapKind::RETAINED);
    local name_buf = buf(32);

    local maybe_tap = myrmic::Tap::resolve(&"temp", &mut id_slot);
    if (maybe_tap.is_err()) { return -1 };
    local tap_opt = maybe_tap.unwrap();
    if (tap_opt.is_none()) { return -1 };
    local t = tap_opt.unwrap();
    if (t.wire_type_id() != myrmic::fnv1a_32("f32")) { return -2 };
    local reading = t.read_f32(&mut val_buf, &mut ts_slot);
    if (reading.is_err()) { return -3 };
    local reading_opt = reading.unwrap();
    if (reading_opt.is_none()) { return -3 };
    if (reading_opt.unwrap() != 22.5) { return -4 };
    local evt = t.take_event(&mut val_buf);
    if (evt.is_err()) { return -5 };
    if (evt.unwrap().is_none()) { return -5 };

    // Mismatched type_id on a u32 tap must fail before crossing boundary.
    local bad_tap = myrmic::Tap::resolve(&"counter_u32", &mut id_slot).unwrap().unwrap();
    if (bad_tap.read_f32(&mut val_buf, &mut ts_slot).status() != myrmic::Status::TYPE_MISMATCH) {
        return -6
    }

    local maybe_out = myrmic::Outlet::resolve(&"fan_pwm", &mut id_slot);
    if (maybe_out.is_err()) { return -7 };
    local out_opt = maybe_out.unwrap();
    if (out_opt.is_none()) { return -7 };
    local o = out_opt.unwrap();
    if (o.write_f32(0.75, &mut val_buf).is_err()) { return -8 };
    if (o.write_bool(True, &mut val_buf) != myrmic::Status::TYPE_MISMATCH) { return -9 };

    local tcount = myrmic::tap::list_len().unwrap();
    local ocount = myrmic::outlet::list_len().unwrap();
    local te = myrmic::tap::list_entry(0, &mut name_buf, &mut kind_slot).unwrap().unwrap();
    local oe = myrmic::outlet::list_entry(0, &mut name_buf, &mut kind_slot).unwrap().unwrap();
    if (te.kind != myrmic::TapKind::RETAINED || oe.kind != myrmic::TapKind::RETAINED) {
        return -10
    }
    intrinsics::transmute::<From = u32, Into = i32>(tcount * 10 + ocount)
}

func test_cell_ops() -> i32 {
    local arena = alloc::BumpAllocator::bootstrap(heap);
    local req = buf(256);
    local out = buf(64);
    local out_sri: heap::*[u8; 16] = intrinsics::transmute(arena.allocate(Layout::of::<T = [u8; 16]>()));
    local target = myrmic::Sri{
        hi = 0x2dc8_5832_4752_5fcc,
        lo = 0x87fb_50df_0d63_6319,
    };

    if (myrmic::send_command(target, &"ping", myrmic::Option::some(myrmic::unborrowed(&"hi")), &mut req).is_err()) {
        return -1
    }
    local timer = myrmic::create_interval(
        &"tick",
        100,
        500,
        myrmic::Option::some(3),
        True,
        &mut req,
    );
    if (timer.is_err()) { return -2 };
    if (timer.unwrap().cancel().is_err()) { return -3 };
    if (myrmic::terminate_cell(target, &mut out).is_err()) { return -4 };
    if (myrmic::stop_self(myrmic::Option::some(7)).is_err()) { return -5 };

    local child = myrmic::spawn_by_name(
        &"worker",
        myrmic::Option::some(myrmic::unborrowed(&"w1")),
        myrmic::Option::none(myrmic::empty_bytes()),
        False,
        &mut req,
        &mut out_sri,
    );
    if (child.is_err()) { return -6 };
    local sri_scratch = buf(32);
    local looked = myrmic::name_of(child.unwrap(), &mut sri_scratch, &mut out);
    if (looked.is_err()) { return -7 };
    local name = looked.unwrap();
    if (name.is_none()) { return -7 };
    intrinsics::transmute::<From = u32, Into = i32>(name.unwrap().len())
}

func test_db_gateway_ble() -> i32 {
    local req = buf(256);
    local rsp = buf(256);

    local eid = myrmic::db::tb_insert(
        scope(),
        &"items",
        myrmic::Option::none(myrmic::empty_bytes()),
        &"row1",
        &mut req,
        &mut rsp,
    );
    if (eid.is_err()) { return -1 };
    if (myrmic::db::tb_count(scope(), &"items", &mut req, &mut rsp).unwrap() != 1) { return -2 };
    if (myrmic::db::tb_append(
        scope(),
        &"items",
        myrmic::Option::some(myrmic::unborrowed(&"k2")),
        &"row2",
        &mut req,
    ).is_err()) {
        return -3
    }
    if (myrmic::db::tb_delete(scope(), &"items", &"k2", &mut req).is_err()) { return -4 };

    local blob_id = myrmic::db::blob_store_raw(scope(), &"hello blob", &mut req, &mut rsp);
    if (blob_id.is_err()) { return -5 };
    local blob = blob_id.unwrap();
    if (myrmic::db::blob_link_raw(&blob, &"/index.html", &mut req).is_err()) {
        return -6
    }
    if (myrmic::db::blob_move(scope(), &"/index.html", &"/app.html", &mut req).is_err()) {
        return -7
    }
    if (myrmic::db::blob_unlink(scope(), &"/app.html", &mut req).is_err()) { return -8 };
    if (
        myrmic::db::sem_update(
            scope(),
            &"INSERT DATA {}",
            myrmic::Option::none(myrmic::empty_bytes()),
            &mut req,
        ).is_err()
    ) {
        return -9
    }
    if (myrmic::db::publish_f64(scope(), &"temp", &"c", 23.5, &mut req).is_err()) {
        return -10
    }
    if (myrmic::gateway::mount_with_assets(
        &"/app",
        myrmic::Option::some(myrmic::unborrowed(&"/api")),
        myrmic::Option::none(myrmic::empty_bytes()),
        myrmic::Option::some(myrmic::unborrowed(&"/index.html")),
        myrmic::gateway::Fallback::Spa,
        &mut req,
    ).is_err()) { return -11 };
    if (myrmic::gateway::unmount(&"/app", &mut req).is_err()) { return -12 };

    if (myrmic::ble::scan_all(&"on_adv", myrmic::ble::ScanMode::Active, &mut req).is_err()) {
        return -13
    }
    if (myrmic::ble::stop_scan().is_err()) { return -14 };
    if (myrmic::ble::Passkey::new(1_000_000).is_some()) { return -15 };
    local pk = myrmic::ble::Passkey::new(123456);
    if (pk.is_none() || myrmic::ble::set_pair_passkey(pk.unwrap()).is_err()) {
        return -16
    }
    0
}

func test_postcard_roundtrip() -> i32 {
    local b = buf(128);
    local sri = myrmic::Sri{ hi = 0x0123_4567_89ab_cdef, lo = 0xfedc_ba98_7654_3210 };
    local enc_res = myrmic::postcard::Encoder::new(&mut b)
        .write_bool(True)
        .write_i32(-42)
        .write_i64(-1000000000000)
        .write_f32(3.5)
        .write_f64(-12.25)
        .write_str(&"myrmic")
        .finish();
    if (enc_res.is_err()) { return -1 };

    local encoded = enc_res.unwrap();
    local Decoded{ status, next, value } =
        myrmic::postcard::Decoder::new(&encoded).read_bool();
    if (status.is_err() || !value) { return -2 };
    local Decoded{ status, next, value } = next.read_i32();
    if (status.is_err() || value != -42) { return -3 };
    local Decoded{ status, next, value } = next.read_i64();
    if (status.is_err() || value != -1000000000000) { return -4 };
    local Decoded{ status, next, value } = next.read_f32();
    if (status.is_err() || value != 3.5) { return -5 };
    local Decoded{ status, next, value } = next.read_f64();
    if (status.is_err() || value != -12.25) { return -6 };
    local Decoded{ status, next, value } = next.read_str();
    if (status.is_err() || value.len() != 6 || !next.is_eof()) { return -7 };

    // Sri encode/decode roundtrip + CellLost decode
    local sri_res = sri.encode(myrmic::postcard::Encoder::new(&mut b)).finish();
    if (sri_res.is_err()) { return -8 };
    local sri_bytes = sri_res.unwrap();
    if (sri_bytes.len() != 17) { return -8 };
    local Decoded{ status, next = _, value } =
        myrmic::Sri::decode(myrmic::postcard::Decoder::new(&sri_bytes));
    if (status.is_err() || value != sri) { return -9 };
    0
}

export {
    heap as "memory",
    test_logging,
    test_time,
    test_runtime,
    test_gpio,
    test_tap_and_outlet,
    test_cell_ops,
    test_db_gateway_ble,
    test_postcard_roundtrip,
}
`;

// ── Test 3: All 65 raw imports present and matching myrmic-wasm-host ─────────
const all65ImportsSource = `
use package("myrmic")::<M = heap> as myrmic;

#[memory_limits{ min_pages = 1 }]
memory heap: u32;

func touch_all(
    r: heap::*[u8],
    w: heap::*[u8],
    sri: heap::*[u8; 16],
    ts: heap::*u64,
    kind: heap::*myrmic::TapKind,
    id: heap::*u32,
) -> i32 {
    local mut acc: i32 = 0;
    local pin = myrmic::Pin::from_raw(0);
    local tap = myrmic::TapHandle(0);
    local out = myrmic::OutletHandle(0);
    local pk = myrmic::ble::Passkey::new(0).unwrap();
    acc = acc + myrmic::host::arguments::get_arguments(&mut w).raw_code();
    acc = acc + myrmic::host::error::report_error(&r).code;
    acc = acc + myrmic::host::logging::log_host(&r, myrmic::LogLevel::Info).code;
    acc = acc + myrmic::host::time::wait_host(&r).code;
    acc = acc + myrmic::host::time::now_host(&mut w).raw_code();
    acc = acc + myrmic::host::time::uptime_host(&mut w).raw_code();
    acc = acc + myrmic::host::runtime::runtime_tags_len_host().raw_code();
    acc = acc + myrmic::host::runtime::runtime_tags_host(&mut w).code;
    acc = acc + myrmic::host::runtime::runtime_id_host(&mut w).code;
    acc = acc + myrmic::host::gpio::is_pin_supported(0).raw_code();
    acc = acc + myrmic::host::gpio::set(pin, myrmic::gpio::Level::High).code;
    acc = acc + myrmic::host::gpio::read(pin).raw_code();
    acc = acc +
        myrmic::host::gpio::wait_for_level(pin, myrmic::gpio::Level::High).code;
    acc = acc +
        myrmic::host::gpio::wait_for_edge(pin, myrmic::gpio::Edge::Any).code;
    acc = acc + myrmic::host::tap::tap_resolve(&r).raw_code();
    acc = acc +
        myrmic::host::tap::tap_read_retained(
            tap,
            &mut w,
            myrmic::host::OutBuf::new(&mut ts),
        ).raw_code();
    acc = acc + myrmic::host::tap::tap_take_event(tap, &mut w).raw_code();
    acc = acc + myrmic::host::tap::tap_list_len().raw_code();
    acc = acc +
        myrmic::host::tap::tap_list_entry(
            0,
            &mut w,
            myrmic::host::OutBuf::new(&mut kind),
        ).raw_code();
    acc = acc +
        myrmic::host::tap::tap_type_id(tap, myrmic::host::OutBuf::new(&mut id)).code;
    acc = acc + myrmic::host::outlet::outlet_resolve(&r).raw_code();
    acc = acc + myrmic::host::outlet::outlet_write_retained(out, &r).code;
    acc = acc + myrmic::host::outlet::outlet_list_len().raw_code();
    acc = acc +
        myrmic::host::outlet::outlet_list_entry(
            0,
            &mut w,
            myrmic::host::OutBuf::new(&mut kind),
        ).raw_code();
    acc = acc +
        myrmic::host::outlet::outlet_type_id(
            out,
            myrmic::host::OutBuf::new(&mut id),
        ).code;
    acc = acc + myrmic::host::cell::send_command(&r).code;
    acc = acc + myrmic::host::cell::publish_event(&r).code;
    acc = acc + myrmic::host::cell::spawn_cell_host(&r, &mut sri).code;
    acc = acc + myrmic::host::cell::terminate_cell_host(&r).code;
    acc = acc +
        myrmic::host::cell::stop_self_host(myrmic::Option::<T = u32>::none(0)).code;
    acc = acc + myrmic::host::cell::create_timer(&r).raw_code();
    acc = acc + myrmic::host::cell::cancel_timer(myrmic::TimerHandle(0)).code;
    acc = acc + myrmic::host::cell::cell_name_host(&r, &mut w).raw_code();
    acc = acc + myrmic::host::gateway::gateway_mount(&r).code;
    acc = acc + myrmic::host::gateway::gateway_unmount(&r).code;
    acc = acc + myrmic::host::db::key_put(&r).code;
    acc = acc + myrmic::host::db::key_get(&r, &mut w).code;
    acc = acc + myrmic::host::db::key_delete(&r).code;
    acc = acc + myrmic::host::db::key_prefix(&r, &mut w).code;
    acc = acc + myrmic::host::db::tb_insert(&r, &mut w).code;
    acc = acc + myrmic::host::db::tb_count(&r, &mut w).code;
    acc = acc + myrmic::host::db::tb_get(&r, &mut w).code;
    acc = acc + myrmic::host::db::tb_list(&r, &mut w).code;
    acc = acc + myrmic::host::db::tb_delete(&r).code;
    acc = acc + myrmic::host::db::tb_append(&r).code;
    acc = acc + myrmic::host::db::blob_store(&r, &r, &mut w).code;
    acc = acc + myrmic::host::db::blob_link(&r).code;
    acc = acc + myrmic::host::db::blob_unlink(&r).code;
    acc = acc + myrmic::host::db::blob_move(&r).code;
    acc = acc + myrmic::host::db::blob_resolve(&r, &mut w).code;
    acc = acc + myrmic::host::db::path_resolve(&r, &mut w).code;
    acc = acc + myrmic::host::db::paths_list(&r, &mut w).code;
    acc = acc + myrmic::host::db::sem_update(&r).code;
    acc = acc + myrmic::host::db::sem_select(&r, &mut w).code;
    acc = acc + myrmic::host::db::publish_measurement(&r).code;
    acc = acc + myrmic::host::db::find_measurement(&r, &mut w).code;
    acc = acc + myrmic::host::ble::ble_scan(&r).code;
    acc = acc + myrmic::host::ble::ble_stop_scan().code;
    acc = acc + myrmic::host::ble::ble_connect(&r).code;
    acc = acc +
        myrmic::host::ble::ble_disconnect(myrmic::ble::ConnectionId(0)).code;
    acc = acc + myrmic::host::ble::ble_subscribe(&r).raw_code();
    acc = acc +
        myrmic::host::ble::ble_unsubscribe(myrmic::ble::SubscriptionId(0)).code;
    acc = acc + myrmic::host::ble::ble_read(&r).code;
    acc = acc + myrmic::host::ble::ble_write(&r).code;
    acc = acc + myrmic::host::ble::ble_set_pair_passkey(pk).code;
    acc
}

export {
    heap as "memory",
    touch_all,
}
`;

try {
    // ── 1. Counter cell test ─────────────────────────────────────────────────
    const counterMod = await buildWx("counter_cell", counterCellSource);
    const counterImports = WebAssembly.Module.imports(counterMod)
        .map((i) => `${i.module}.${i.name}`)
        .sort();
    assert.deepEqual(counterImports, [
        "arguments.get_arguments",
        "cell.publish_event",
        "db.key_get",
        "db.key_put",
        "error.report_error",
        "logging.log_host",
    ], "unused host imports must be eliminated from minimal cells");

    const kvStore = new Map();
    const logs = [];
    const errors = [];
    const events = [];
    let currentArgs = new Uint8Array(0);
    let mem;

    const readMem = (ptr, len) => new Uint8Array(mem.buffer, ptr, len).slice();
    const writeMem = (ptr, data) => new Uint8Array(mem.buffer).set(data, ptr);

    const counterInst = await WebAssembly.instantiate(counterMod, {
        arguments: {
            get_arguments(ptr, len) {
                if (currentArgs.length > len) return -1;
                writeMem(ptr, currentArgs);
                return currentArgs.length;
            },
        },
        error: {
            report_error(ptr, len) {
                errors.push(dec.decode(readMem(ptr, len)));
                return 0;
            },
        },
        logging: {
            log_host(ptr, len, level) {
                logs.push([level, dec.decode(readMem(ptr, len))]);
                return 0;
            },
        },
        db: {
            key_put(ptr, len) {
                const raw = readMem(ptr, len);
                // Scope::private() = [0, 0, 0], then str key, then bytes value
                assert.deepEqual([...raw.slice(0, 3)], [0, 0, 0]);
                const klen = raw[3];
                const key = dec.decode(raw.slice(4, 4 + klen));
                const vlen = raw[4 + klen];
                const val = raw.slice(5 + klen, 5 + klen + vlen);
                kvStore.set(key, val);
                return 0;
            },
            key_get(reqPtr, reqLen, rspPtr, rspLen) {
                const raw = readMem(reqPtr, reqLen);
                assert.deepEqual([...raw.slice(0, 3)], [0, 0, 0]);
                const klen = raw[3];
                const key = dec.decode(raw.slice(4, 4 + klen));
                const val = kvStore.get(key);
                const rsp = val ? Uint8Array.from([1, ...encodeBytes(val)]) : Uint8Array.from([0]);
                assert(rsp.length <= rspLen);
                writeMem(rspPtr, rsp);
                return 0;
            },
        },
        cell: {
            publish_event(ptr, len) {
                events.push(readMem(ptr, len));
                return 0;
            },
        },
    });
    mem = counterInst.exports.memory;
    const { init_cell, command_increment } = counterInst.exports;

    // init_cell with void args -> succeeds, writes count = 0
    assert.equal(init_cell(1n, 2n, 0n, 0n, 0), 0);
    assert.deepEqual([...kvStore.get("count")], [0]); // postcard i32(0) = [0x00]
    assert.deepEqual(logs.at(-1), [2, "counter initialized"]);

    // init_cell with unexpected args -> fails cleanly, reports error
    assert.equal(init_cell(1n, 2n, 0n, 0n, 4), -1);
    assert.equal(errors.at(-1), "init takes no arguments");

    // command_increment by +5, then by -2 -> final count = 3
    currentArgs = Uint8Array.from(encodeZigZag32(5));
    assert.equal(command_increment(1n, 2n, 3n, 4n, currentArgs.length), 0);
    assert.deepEqual([...kvStore.get("count")], encodeZigZag32(5));

    currentArgs = Uint8Array.from(encodeZigZag32(-2));
    assert.equal(command_increment(1n, 2n, 3n, 4n, currentArgs.length), 0);
    assert.deepEqual([...kvStore.get("count")], encodeZigZag32(3));

    // Verify exact postcard EventPublishRequest { event: "count_changed", payload: Some([6]) }
    assert.deepEqual(
        [...events.at(-1)],
        [...encodeStr("count_changed"), 1, ...encodeBytes(encodeZigZag32(3))],
    );
    console.log("PASS: counter cell (init_cell, command_increment, KV, publish_event, minimal imports)");

    // ── 2. Full SDK test cell ────────────────────────────────────────────────
    const fullMod = await buildWx("full_sdk", fullSdkSource);
    let fmem;
    const fread = (ptr, len) => new Uint8Array(fmem.buffer, ptr, len).slice();
    const fwrite = (ptr, data) => new Uint8Array(fmem.buffer).set(data, ptr);
    const fview = () => new DataView(fmem.buffer);

    let pin4Level = 0;
    const recorded = {
        logs: [],
        waited: null,
        terminated: null,
        stopped: null,
        command: null,
        timerReq: null,
        cancelledTimer: null,
        mountReq: null,
        unmountReq: null,
        bleScan: null,
        bleStopped: false,
        blePasskey: null,
        outletWrites: [],
        tsPublish: null,
    };

    const fullInst = await WebAssembly.instantiate(fullMod, {
        logging: {
            log_host(ptr, len, level) {
                recorded.logs.push([level, dec.decode(fread(ptr, len))]);
                return 0;
            },
        },
        time: {
            wait_host(ptr, len) {
                recorded.waited = [...fread(ptr, len)];
                return 0;
            },
            now_host(ptr, len) {
                // Duration { secs: 1000, nanos: 500_000_000 } -> 1_000_500 ms
                const encoded = Uint8Array.from([...encodeVarint(1000), ...encodeVarint(500_000_000)]);
                fwrite(ptr, encoded);
                return encoded.length;
            },
            uptime_host(ptr, len) {
                // Duration { secs: 42, nanos: 250_000_000 } -> 42_250 ms
                const encoded = Uint8Array.from([...encodeVarint(42), ...encodeVarint(250_000_000)]);
                fwrite(ptr, encoded);
                return encoded.length;
            },
        },
        runtime: {
            runtime_id_host(ptr, len) {
                fwrite(ptr, Uint8Array.from(encodeStr("zenoh-node-1")));
                return 0;
            },
            runtime_tags_len_host() {
                return Uint8Array.from([2, ...encodeStr("linux"), ...encodeStr("edge")]).length;
            },
            runtime_tags_host(ptr, len) {
                fwrite(ptr, Uint8Array.from([2, ...encodeStr("linux"), ...encodeStr("edge")]));
                return 0;
            },
        },
        gpio: {
            is_pin_supported: (pin) => (pin === 4 ? 1 : 0),
            set: (pin, level) => { pin4Level = level; return 0; },
            read: (pin) => pin4Level,
            wait_for_level: () => 0,
            wait_for_edge: () => 0,
        },
        tap: {
            tap_resolve(ptr, len) {
                const name = dec.decode(fread(ptr, len));
                if (name === "temp") return 1;
                if (name === "counter_u32") return 2;
                return -1;
            },
            tap_type_id(handle, ptr, len) {
                assert.equal(len, 4);
                const id = handle === 1 ? fnv1a32("f32") : fnv1a32("u32");
                fview().setUint32(ptr, id, true);
                return 0;
            },
            tap_read_retained(handle, bufPtr, bufLen, tsPtr, tsLen) {
                assert.equal(tsLen, 8);
                fview().setFloat32(bufPtr, 22.5, true);
                fview().setBigUint64(tsPtr, 98765n, true);
                return 4;
            },
            tap_take_event(handle, bufPtr, bufLen) {
                fwrite(bufPtr, Uint8Array.from([1, 2, 3]));
                return 3;
            },
            tap_list_len: () => 2,
            tap_list_entry(idx, namePtr, nameLen, kindPtr, kindLen) {
                assert.equal(kindLen, 4);
                const b = enc.encode("temp");
                fwrite(namePtr, b);
                fview().setInt32(kindPtr, 0, true);
                return b.length;
            },
        },
        outlet: {
            outlet_resolve(ptr, len) {
                return dec.decode(fread(ptr, len)) === "fan_pwm" ? 5 : -1;
            },
            outlet_type_id(handle, ptr, len) {
                assert.equal(len, 4);
                fview().setUint32(ptr, fnv1a32("f32"), true);
                return 0;
            },
            outlet_write_retained(handle, ptr, len) {
                recorded.outletWrites.push([handle, [...fread(ptr, len)]]);
                return 0;
            },
            outlet_list_len: () => 1,
            outlet_list_entry(idx, namePtr, nameLen, kindPtr, kindLen) {
                assert.equal(kindLen, 4);
                const b = enc.encode("fan_pwm");
                fwrite(namePtr, b);
                fview().setInt32(kindPtr, 0, true);
                return b.length;
            },
        },
        cell: {
            send_command(ptr, len) { recorded.command = [...fread(ptr, len)]; return 0; },
            create_timer(ptr, len) { recorded.timerReq = [...fread(ptr, len)]; return 9; },
            cancel_timer(id) { recorded.cancelledTimer = id; return 0; },
            terminate_cell_host(ptr, len) { recorded.terminated = dec.decode(fread(ptr, len)); return 0; },
            stop_self_host(present, code) { recorded.stopped = [present, code]; return 0; },
            spawn_cell_host(ptr, len, outSriPtr) {
                const uuidBytes = Uint8Array.from([
                    0xaa, 0xbb, 0xcc, 0xdd, 0x11, 0x22, 0x33, 0x44,
                    0x55, 0x66, 0x77, 0x88, 0x99, 0x00, 0x12, 0x34,
                ]);
                fwrite(outSriPtr, uuidBytes);
                return 0;
            },
            cell_name_host(sriPtr, sriLen, outPtr, outLen) {
                assert.equal(sriLen, 17);
                assert.equal(fread(sriPtr, sriLen)[0], 16);
                const b = enc.encode("w1");
                fwrite(outPtr, b);
                return b.length;
            },
        },
        db: {
            tb_insert(reqPtr, reqLen, rspPtr, rspLen) {
                fwrite(rspPtr, Uint8Array.from(encodeBytes(enc.encode("id-1"))));
                return 0;
            },
            tb_count(reqPtr, reqLen, rspPtr, rspLen) {
                fwrite(rspPtr, Uint8Array.from(encodeVarint(1)));
                return 0;
            },
            tb_append: () => 0,
            tb_delete: () => 0,
            blob_store(reqPtr, reqLen, blobPtr, blobLen, rspPtr, rspLen) {
                assert.equal(dec.decode(fread(blobPtr, blobLen)), "hello blob");
                // Fake resolved BlobId bytes (scope + Sha2([0..32]))
                fwrite(rspPtr, Uint8Array.from([0, 0, 0, 0, ...Array(32).fill(0xab)]));
                return 0;
            },
            blob_link: () => 0,
            blob_move: () => 0,
            blob_unlink: () => 0,
            sem_update: () => 0,
            publish_measurement(ptr, len) { recorded.tsPublish = [...fread(ptr, len)]; return 0; },
        },
        gateway: {
            gateway_mount(ptr, len) { recorded.mountReq = [...fread(ptr, len)]; return 0; },
            gateway_unmount(ptr, len) { recorded.unmountReq = [...fread(ptr, len)]; return 0; },
        },
        ble: {
            ble_scan(ptr, len) { recorded.bleScan = [...fread(ptr, len)]; return 0; },
            ble_stop_scan() { recorded.bleStopped = true; return 0; },
            ble_set_pair_passkey(pk) { recorded.blePasskey = pk; return 0; },
        },
    });
    fmem = fullInst.exports.memory;

    assert.equal(fullInst.exports.test_logging(), 0);
    assert.deepEqual(recorded.logs, [[0, "t"], [1, "d"], [2, "i"], [3, "w"], [4, "e"]]);

    assert.equal(fullInst.exports.test_time(), 1000500n + 42250n);
    assert.deepEqual(recorded.waited, [...encodeVarint(1), ...encodeVarint(250_000_000)]);

    // "zenoh-node-1".length (12) * 100 + tagsLen (1 + 6 + 5 = 12) = 1212
    assert.equal(fullInst.exports.test_runtime(), 1212);
    assert.equal(fullInst.exports.test_gpio(), 0);
    assert.equal(fullInst.exports.test_tap_and_outlet(), 21);
    assert.equal(recorded.outletWrites.length, 1);
    assert.equal(recorded.outletWrites[0][0], 5);

    assert.equal(fullInst.exports.test_cell_ops(), 2); // "w1".length
    assert.equal(recorded.terminated, "2dc85832-4752-5fcc-87fb-50df0d636319");
    assert.deepEqual(recorded.stopped, [1, 7]);
    assert.equal(recorded.cancelledTimer, 9);
    assert.deepEqual(
        recorded.timerReq,
        [...encodeStr("tick"), ...encodeVarint(100), ...encodeVarint(500), 1, ...encodeVarint(3), 1],
    );

    assert.equal(fullInst.exports.test_db_gateway_ble(), 0);
    assert.deepEqual(
        recorded.mountReq,
        [...encodeStr("/app"), 1, ...encodeStr("/api"), 0, 1, 0, 1, ...encodeStr("/index.html"), 0],
    );
    assert.deepEqual(recorded.unmountReq, [...encodeStr("/app")]);
    assert.deepEqual(recorded.bleScan, [...encodeStr("on_adv"), 0, 1]);
    assert.equal(recorded.bleStopped, true);
    assert.equal(recorded.blePasskey, 123456);

    assert.equal(fullInst.exports.test_postcard_roundtrip(), 0);
    console.log("PASS: full SDK host wrappers and Postcard wire formats across all 12 namespaces");

    // ── 3. Verify all 65 authoritative myrmic-wasm-host imports ──────────────
    const all65Mod = await buildWx("all_65_imports", all65ImportsSource);
    const all65 = WebAssembly.Module.imports(all65Mod)
        .map((i) => `${i.module}.${i.name}`)
        .sort();
    const expected65 = {
        "arguments.get_arguments": 2,
        "ble.ble_connect": 2,
        "ble.ble_disconnect": 1,
        "ble.ble_read": 2,
        "ble.ble_scan": 2,
        "ble.ble_set_pair_passkey": 1,
        "ble.ble_stop_scan": 0,
        "ble.ble_subscribe": 2,
        "ble.ble_unsubscribe": 1,
        "ble.ble_write": 2,
        "cell.cancel_timer": 1,
        "cell.cell_name_host": 4,
        "cell.create_timer": 2,
        "cell.publish_event": 2,
        "cell.send_command": 2,
        "cell.spawn_cell_host": 3,
        "cell.stop_self_host": 2,
        "cell.terminate_cell_host": 2,
        "db.blob_link": 2,
        "db.blob_move": 2,
        "db.blob_resolve": 4,
        "db.blob_store": 6,
        "db.blob_unlink": 2,
        "db.find_measurement": 4,
        "db.key_delete": 2,
        "db.key_get": 4,
        "db.key_prefix": 4,
        "db.key_put": 2,
        "db.path_resolve": 4,
        "db.paths_list": 4,
        "db.publish_measurement": 2,
        "db.sem_select": 4,
        "db.sem_update": 2,
        "db.tb_append": 2,
        "db.tb_count": 4,
        "db.tb_delete": 2,
        "db.tb_get": 4,
        "db.tb_insert": 4,
        "db.tb_list": 4,
        "error.report_error": 2,
        "gateway.gateway_mount": 2,
        "gateway.gateway_unmount": 2,
        "gpio.is_pin_supported": 1,
        "gpio.read": 1,
        "gpio.set": 2,
        "gpio.wait_for_edge": 2,
        "gpio.wait_for_level": 2,
        "logging.log_host": 3,
        "outlet.outlet_list_entry": 5,
        "outlet.outlet_list_len": 0,
        "outlet.outlet_resolve": 2,
        "outlet.outlet_type_id": 3,
        "outlet.outlet_write_retained": 3,
        "runtime.runtime_id_host": 2,
        "runtime.runtime_tags_host": 2,
        "runtime.runtime_tags_len_host": 0,
        "tap.tap_list_entry": 5,
        "tap.tap_list_len": 0,
        "tap.tap_read_retained": 5,
        "tap.tap_resolve": 2,
        "tap.tap_take_event": 3,
        "tap.tap_type_id": 3,
        "time.now_host": 2,
        "time.uptime_host": 2,
        "time.wait_host": 2,
    };
    assert.equal(all65.length, 65);
    assert.deepEqual(all65, Object.keys(expected65).sort());

    // Instantiate and call `touch_all` to assert every typed import lowers to
    // the exact Wasm parameter count expected by `myrmic-wasm-host`.
    const importObj = {};
    let called = 0;
    for (const [key, arity] of Object.entries(expected65)) {
        const [mod, name] = key.split(".");
        importObj[mod] ??= {};
        importObj[mod][name] = (...args) => {
            assert.equal(args.length, arity, `${key} expected ${arity} Wasm params, got ${args.length}`);
            called += 1;
            return 1;
        };
    }
    const all65Inst = await WebAssembly.instantiate(all65Mod, importObj);
    const total = all65Inst.exports.touch_all(0, 0, 0, 0, 0, 0, 0, 0);
    assert.equal(called, 65);
    assert.equal(total, 65);
    console.log("PASS: all 65 myrmic-wasm-host imports and Wasm ABIs verified across 12 namespaces");
} finally {
    await rm(temporary, { recursive: true, force: true });
}
