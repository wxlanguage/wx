# Myrmic Smart Thermostat Cell

A complete, zero-allocator Myrmic WebAssembly cell built on the WX
[`myrmic`](../myrmic) SDK.

It runs in a **single 64 KiB Wasm page** (`min_pages: 1, max_pages: 1`) using a
fixed 528-byte scratch workspace right after static data — no heap allocator, no
memory growth, and dead-code-eliminated host imports (unused namespaces like
`ble`, `gateway`, `time`, and `runtime` are not imported at all).

## What it does

- **Signal Layer I/O (`tap` + `outlet`)**: reads `"room_temp_c"` (`f32`, wire
  type checked via FNV-1a-32) and drives `"heater_on"` (`bool`) and `"fan_pwm"`
  (`f32` in `0.0..=1.0`) outlets.
- **Hysteresis climate control ([config.wx](config.wx))**: heats below
  `target_c - hysteresis_c` until `target_c + hysteresis_c`, cools proportionally
  above `target_c + hysteresis_c` over a 4 °C span, and enters a safe shutoff
  (`Mode::SensorMissing`) if the sensor tap disappears.
- **Optional GPIO LED**: mirrors active heating on GPIO pin 2 when the host
  exposes GPIO hardware, degrading cleanly on edge hosts without GPIO.
- **Datalayer persistence + telemetry (`db`)**: stores Postcard-encoded `Config`,
  `State`, timer handle, and pause flag in private KV (`Kv::private()`), and
  publishes every reading to the private time-series store (`climate.temp_c`).
- **Dynamic timer & swarm events (`cell`)**: schedules a periodic `command_tick`
  interval on `init_cell`, cancels and reschedules it when `poll_ms` changes,
  publishes `thermostat_mode_changed` and `overheat_alert` events, and pauses
  HVAC immediately on `event_window_opened` / resumes on `event_window_closed`.

## Cell exports

All exports use WX's direct struct/enum flattening (`(meta: Metadata, arg_size: u32) -> HandlerResult`),
matching Myrmic's `(i64, i64, i64, i64, i32) -> i32` ABI:

| Export | Arguments (Postcard) | Behavior |
|---|---|---|
| `init_cell` | void or `Config(f32, f32, u64)` | Persists config/state and schedules periodic `command_tick` |
| `command_tick` | void | Reads temperature, updates actuators, logs telemetry, emits events |
| `command_set_target` | `f32` (`5.0..=35.0` °C) | Updates target setpoint and immediately re-evaluates |
| `command_set_config` | `Config(f32, f32, u64)` | Replaces config, reschedules timer if `poll_ms` changed |
| `event_window_opened` | any | Pauses HVAC and turns off heater/fan/LED immediately |
| `event_window_closed` | any | Unpauses and immediately runs a control step |

## Build and test

```sh
cargo build -p wx-cli
./target/debug/wx check examples/myrmic_thermostat
./target/debug/wx build examples/myrmic_thermostat -o /tmp/thermostat.wasm
node examples/myrmic_thermostat/test.mjs
```
