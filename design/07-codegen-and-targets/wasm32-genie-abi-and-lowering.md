# Wasm32 Genie ABI, Multi-Exports, WASI Ports, Closure Table, and Lowering Semantics

This specification documents the normative Wasm32 ABI and lowering contracts implemented in
`zed/backend/wasm_full/` covering ZED-002, ZED-003, ZED-019, ZED-020, ZED-021, ZED-022, ZED-025,
and ZED-026.

## 1. Multi-Export ABI, Linear-Memory Allocator, and Standalone `zed.read` (ZED-002)

Implemented in `zed/backend/wasm_full/genie_exports.zed` (`emit_multi_export_wasm_module`).

- **Multi-Export Section:** Functions annotated with `@export("wasm", name: ...)` (`#wasm`) or
  `@export("c", name: ...)` (`#c`) are emitted into the core WebAssembly Export section (`0x07`)
  alongside linear `"memory"` and `"main"`. Duplicate export names, empty export names, and
  out-of-bounds function indices fail closed with `#wasmInvalidZirOp`.
- **Linear-Memory Allocator Exports (`zed_alloc` / `zed_dealloc`):**
  - Backed by a mutable `i32` global `$__heap_ptr` initialized to `max(4096, align16(rodata_len + 256))`.
  - `zed_alloc(size: i32) -> i32`: returns `0` if `size <= 0`; otherwise rounds `size` up to an
    8-byte boundary (`(size + 7) & ~7`), grows linear memory via `memory.grow` when
    `$__heap_ptr + aligned > memory.size << 16` (returning `0` on `memory.grow == -1`), advances
    `$__heap_ptr`, and returns the previous pointer.
  - `zed_dealloc(ptr: i32, size: i32)`: performs LIFO bump-pointer rewind when
    `ptr != 0 && size > 0 && ptr + align8(size) == $__heap_ptr`; otherwise a safe no-op.
- **Standalone Host Input Import (`zed.read`):**
  - When `StandaloneModuleOpts.import_zed_read == true`, the module emits
    `(import "zed" "read" (func $read (param i32 i32) (result i32)))` at function index `0` and
    shifts all defined function indices (and `elem` table entries) by `+1`.

## 2. First-Class Lambdas and `funcref` Closure Table (`call_indirect`) (ZED-003)

Implemented in `zed/backend/wasm_full/genie_closures.zed` (`emit_closure_table_module`,
`emit_closure_init_seq`, `emit_closure_call_indirect_seq`).

- **Closure Fat-Pointer Layout in Linear Memory (`8 + 8 * n_captures` bytes):**
  - Offset `+0` (`i32`): `table_idx` — slot index in `table 0 funcref` populated by an active
    Element section (`0x09`) starting at offset `0`.
  - Offset `+4` (`i32`): `env_ptr` — pointer to captured environment (`0` for non-capturing
    lambdas, or `clos_ptr + 8` for inline captures).
  - Offset `+8 + 8*k` (`i64`/`f64`): captured free variable `k`.
- **Lifted Lambda Calling Convention:** Every lifted lambda has Wasm signature
  `(param $env_ptr i32, <user params>...) (result <ret>)`.
- **`IR_CALL_INDIRECT` Lowering:** `emit_closure_call_indirect_seq` loads `env_ptr` from
  `[clos_ptr + 4]` as argument `0`, pushes user arguments, loads `table_idx` from `[clos_ptr + 0]`,
  and emits `call_indirect (type $sig) (table 0)`.

## 3. WASI Preview 1 I/O, Clock, and Environment Ports (ZED-019)

Implemented in `zed/backend/wasm_full/wasip1.zed` and `zed/backend/wasm_full/wasip1_io.zed`.

- **Canonical `wasi_snapshot_preview1` Imports (9 total, validated by `validate_wasip1_module`):**
  - `fd_write(i32, i32, i32, i32) -> i32`
  - `fd_read(i32, i32, i32, i32) -> i32` — powers `readStdinBytes` (`fd = 0`, `m.stdin`),
    `readFile` (`fd >= 0`), and `readLine` (byte-by-byte loop terminating at `'\n'` `0x0A`, EOF
    `nread == 0`, or `max_len`, returning line byte count excluding `'\n'` or `-1` on `errno != 0`).
  - `clock_time_get(i32, i64, i32) -> i32` — powers `clockNow` (`REALTIME = 0`, `MONOTONIC = 1`).
  - `environ_sizes_get(i32, i32) -> i32` and `environ_get(i32, i32) -> i32` — power `m.env`.
  - `args_sizes_get`, `args_get`, `random_get`, and `proc_exit`.
- **Capability Gating & `@cryptosafe`:** `emit_wasip1_full_io_module` requires
  `WASM_WASI_MASK[#stdin] | WASM_WASI_MASK[#clock] | WASM_WASI_MASK[#env]` (`#permissionDenied`
  otherwise) and rejects `@cryptosafe` modules fail-closed with `#cryptosafeViolation`.

## 4. Core Lowering Extensions (ZED-020, ZED-021, ZED-022, ZED-025, ZED-026)

Implemented in `zed/backend/wasm_full/genie_ops.zed`, `zed/backend/wasm_full/genie_f64_str.zed`,
and wired into `lower_ir.zed` / `lower_helpers.zed` / `lower.zed` / `lower_validate.zed`:

- **ZED-020 (`RangeContains`, `ZIR_OP[#rangeContains]`):** Lowers `x is int[lo..=hi]` as
  `local.tee $sx; i64.const lo; i64.ge_s; local.get $sx; i64.const hi; i64.le_s; i32.and`.
- **ZED-021 (`SeqConcat` / `ArrayConcat` / `BytesConcat`):** Uniform linear-memory sequence header
  `[len: i32 @ +0, cap: i32 @ +4, payload @ +8]`. `seq_concat(a_ptr, b_ptr, elem_sz)` allocates
  `8 + (len_a + len_b) * elem_sz` via `zed_alloc`, stores the combined header, and copies both
  payloads with Wasm 2.0 bulk-memory `memory.copy` (`0xFC 0x0A 0x00 0x00`).
- **ZED-022 (`CastToInt` on Destructured / `Unknown` `f64`, `ZIR_OP[#safeCastF64ToInt]`):**
  Dispatches on runtime tag `[tag: i32 @ +0, pad: i32 @ +4, payload @ +8]` (`0=int`, `1=bool`,
  `2=f64`). Before `i64.trunc_f64_s`, guards against `NaN` (`v != v`), `v < -2^63` (`0xC3E00000...`),
  and `v >= +2^63` (`0x43E00000...`), reporting `#notFinite` (`103`) cleanly instead of a raw Wasm
  invalid-conversion trap.
- **ZED-025 (Unsigned-Safe Bit-63 `$shift`, `ZIR_OP[#safeI64Shl..=#safeI64ShrS]`):**
  Uses a single unsigned range guard `i64.ge_u(s, 64)` returning `0` (`shl`/`shr_u`) or
  `i64.shr_s(x, 63)` (`shr_s`) for `s < 0 || s >= 64`, and raw `i64.shl`/`i64.shr_u`/`i64.shr_s`
  for `0 <= s < 64` with **zero `unreachable` traps**. `shl(0xffffffff, 32)` produces
  `0xffffffff00000000` bit-for-bit identically to native x86-64 and ARM64 (enabling
  `libzed.core.hash` parity on Wasm32).
- **ZED-026 (`Utf8String(f64)` and `f32` Decimal Formatting in `$cast_to_str`):**
  `$f64_to_str(x: f64, out_ptr: i32) -> i32` formats `NaN` -> `"NaN"`, `±Inf` -> `"Inf"` / `"-Inf"`,
  `±0.0` -> `"0.0"` / `"-0.0"`, and finite decimals with exact 6-digit fractional rounding, carry
  propagation into the integer part, and trailing-zero stripping (`12.5` -> `"12.5"`,
  `0.0625` -> `"0.0625"`, `-3.14159` -> `"-3.14159"`, `9.9999999` -> `"10.0"`) with **zero
  `unreachable` traps**. `$f32_to_str` promotes via `f64.promote_f32` and delegates to `$f64_to_str`.
