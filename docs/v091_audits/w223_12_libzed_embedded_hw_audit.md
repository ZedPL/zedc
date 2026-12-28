# Pre-v0.9.1 Audit: `libzed` Embedded, Copper, MCU, Synth & GPU-Sym (`w223_12`)

- **Audit ID**: `w223_12_libzed_audit_embedded_copper_mcu`
- **Target Repository**: `ZedPL/libzed` @ `6ba4047fbce886a7411fea016eaf037419ffe9a0`
- **Compiler Baseline**: `s1_v25` (`ZedPL/zedc` @ `e66c5a81214c2c67079b8cd8c747d0f20b8186ee`)
- **Packages Audited**: `src/copper/`, `src/arduino/`, `src/mcu_emit/`, `src/embedded_synth/`, `src/gpu_sym/`
- **Scope Totals**: **69 `.zed` files** (`18,307` total lines; 40 implementation/driver files + 29 test/fixture files)

## 1. `s1_v25 check` Pass/Fail Summary

Every `.zed` file in the five audited packages was checked with `s1_v25 check <file>`:

| Package | Total `.zed` Files | PASS | FAIL | Files with Warnings | Warning Count (`W_UNCALLED_TEST_FN`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `src/copper/` | 23 | 23 | 0 | 0 | 0 |
| `src/arduino/` | 17 | 17 | 0 | 0 | 0 |
| `src/mcu_emit/` | 13 | 13 | 0 | 5 | 11 |
| `src/embedded_synth/` | 7 | 7 | 0 | 1 | 3 |
| `src/gpu_sym/` | 9 | 9 | 0 | 2 | 6 |
| **Total** | **69** | **69** | **0** | **8** | **20** |

- **Overall `s1_v25 check` Result**: **69 / 69 PASS, 0 FAIL** (`cryptosafe=0` across all 69 units).
- **Hygiene Scan (legacy-brand / sandbox-path leaks)**: **0 legacy-brand leaks**, **0 sandbox-path leaks** across all 69 `.zed` files and 5 package `README.md` files.
- **Compiler Warnings (`W_UNCALLED_TEST_FN`, 20 instances across 8 test files)**:
  - `src/mcu_emit/tests/avr8_hex_tests.zed`: `test_avr8_exhaustive_guards_and_scalars`, `test_firmware_hex_util_exhaustive`
  - `src/mcu_emit/tests/firmware_image_tests.zed`: `test_firmware_budget_exhaustive`, `test_ihex_exhaustive`, `test_uf2_exhaustive`
  - `src/mcu_emit/tests/mcu_emit_drivers_tests.zed`: `test_mcu_emit_bench_pmu_helpers`, `test_mcu_emit_parity_driver_main`
  - `src/mcu_emit/tests/rv32_tests.zed`: `test_rv32_encoder_guards_and_scalars`, `test_rv32_decoder_invalid_opcodes`
  - `src/mcu_emit/tests/thumb_tests.zed`: `test_thumb_encoder_guards_and_scalars`, `test_thumb_decoder_invalid_opcodes`
  - `src/embedded_synth/tests/embedded_synth_tests.zed`: `test_fixed_cordic_edges_and_scalar`, `test_sdf_graph_and_rtl_emit_full_ops`, `test_bench_pmu_and_parity_driver`
  - `src/gpu_sym/tests/gpu_sym_bench_tests.zed`: `test_gpu_sym_bench_pmu`
  - `src/gpu_sym/tests/gpu_sym_tests.zed`: `test_coalesce_branches`, `test_swizzle_branches`, `test_sym_equiv_branches`, `test_warp_verify_branches`, `test_parity_driver_branches`

## 2. `@noalloc` & Bounded-Stack Discipline Assessment

### 2.1 `@noalloc` and `@stack(bytes: ...)` Enforcement Gap
- **0 / 69 files** use `@noalloc` or `@stack(bytes: ...)` (unlike `zed/backend/mcu_full/cordic_fixed.zed` in `zedc`, which statically proves `@noalloc` and `@stack(bytes: ...)` at compile time).
- Multiple hot-path embedded/MCU kernels explicitly document zero-allocation invariants in docstrings yet lack compiler-checked `@noalloc` / `@stack(...)` attributes:
  - `src/embedded_synth/fixed_cordic.zed:66-460`: All 33 functions are pure scalar zero-heap `#mcu` kernels (0 `.push()`, 0 array/string allocations), including `ashr`, `ashl`, `q16_*`, `q30_*`, `cordic_sin_cos`, `cordic_atan2`, `cordic_exp`, `cordic_ln`, `cordic_sqrt`, and `verify_mcu_budget`, but none carry `@noalloc` or `@stack(...)`.
  - `src/copper/ekf_control.zed:429` (`pid_step_zero_alloc`), `src/copper/ekf_control.zed:437` (`lqr_ekf_step_zero_alloc`), `src/copper/lie_se3.zed:422` (`so3_step_zero_alloc`), `src/copper/flight_log.zed:69` (`crc32_nib`), and `src/copper/flight_log.zed:89` (`flight_log_crc32`).
  - `src/mcu_emit/avr8.zed:110,164,223,232` (`encode_avr8`, `decode_avr8`, `encode_avr8_ldi_scalar`, `decode_avr8_ldi_sum`), `src/mcu_emit/rv32.zed:269,350,448,459` (`encode_rv32`, `decode_rv32`, `encode_rv32_addi_scalar`, `decode_rv32_addi_sum`), and `src/mcu_emit/thumb.zed:227,328,396,403` (`encode_thumb_packed`, `decode_thumb_packed`, `encode_thumb_add_imm_scalar`, `decode_thumb_add_imm_sum`).
  - `src/arduino/units.zed:1-219`, `src/arduino/hal.zed:1-190`, and `src/arduino/hal_gpio_pwm_adc.zed:206-221` (pure scalar register/unit helpers).

### 2.2 Bounded-Stack & Loop Termination Discipline
- **Call-Graph Acyclicity (Positive)**: Static call-graph inspection confirmed **0 direct or mutual recursive functions** across all 69 files. Every traversal—including `src/gpu_sym/warp_verify.zed:445-492` (`verify_kernel`, explicit iterative stack with `max_steps = limit * WARP_CFG[#maxVisitFactor] + 1`)—is iterative.
- **Unbounded Loop / Heap-Growth Hotspots**:
  - `src/gpu_sym/coalesce.zed:49-55, 103, 122-124`: `verify_warp_addrs` enforces `elem_bytes > 0` but has no upper bound on `elem_bytes`, allowing `record_sector_range` to iterate `O(elem_bytes / sector_bytes)` times with `O(N^2)` linear scans and unbounded `seen` growth (see **F-03**).
  - `src/arduino/hal_serial_dma.zed:74-92, 180-187` and `src/arduino/buses.zed:232-263`: UART TX/RX and SPI TX/RX FIFOs (`utx`, `urx`, `stx`, `srx`) grow unboundedly via `hal_append_bytes` / `.push()` with no ring-capacity cap, unlike `IrqRing` (`RING_CFG[#maxCap] = 4096`).
  - `src/gpu_sym/swizzle.zed:132-136`: `is_dual_conflict_free` writes `[row_ok, tgt_ok] == [true, true]`, allocating two heap arrays per candidate inside the triple-nested `synthesize_swizzle` search loop (`:142-175`), instead of `row_ok && tgt_ok`.
  - `src/gpu_sym/sym_equiv.zed:275-277`: `check_equiv` allocates a fresh `[in0, ...]` heap array on every iteration of the exhaustive bitvector loop (bounded by `(2^8)^3 = 16,777,216` cases when `width=8, num_inputs=3`).

## 3. Concrete Security, Taint, Overflow & RC Findings

### High Severity

#### F-01: Unsanitized RTL Identifier & Width/Shift Injection (`src/embedded_synth/rtl_emit.zed`)
- **Locations**: `src/embedded_synth/rtl_emit.zed:51, 56-57, 66, 77, 81, 97, 100, 124, 129-130, 144, 156, 173, 176`
- **Category**: Taint / Code-Generation Injection & Emitter-Simulator Divergence
- **Detail**: `emit_systemverilog` and `emit_firrtl` concatenate `pipe.name` and `nd.name` directly into emitted SystemVerilog (`module <pipe.name>`, `in_<nd.name>`) and FIRRTL 3.0 (`circuit <pipe.name>`, `module <pipe.name>`, `in_<nd.name>`) without validating identifier syntax (`[A-Za-z_][A-Za-z0-9_]*`). Untrusted pipeline or node names containing whitespace, newlines, semicolons, or keywords inject arbitrary RTL statements. Additionally, `sp.width - 1` (`:77, :97`) is emitted without clamping `sp.width >= 1` (producing `[-1:0]` for `width == 0`), and `#shlConst(k)` / `#shrConst(k)` (`:56-57, :129-130`) emit unvalidated `k` while `eval_sdf_op` (`:209, :213`) clamps `k` to `[0, 30]`, causing RTL vs. simulator divergence.

#### F-02: Capability Token Bypass & Use-After-Release in HAL (`src/arduino/hal_serial_dma.zed`, `src/arduino/hal_gpio_pwm_adc.zed`)
- **Locations**: `src/arduino/hal_serial_dma.zed:74-82, 95-102, 180-187, 207-240`; `src/arduino/hal_gpio_pwm_adc.zed:206-221`
- **Category**: Access Control / Capability Safety
- **Detail**: `UartPort`, `I2cPort`, `SpiPort`, `DmaChannel`, `GpioInPin`, and `GpioOutPin` are plain copyable `struct`s, and operational entry points discard the handle without checking `b.pins` or `b.board` (`_ = port.tx` at `:75`, `_ = port.rx` at `:96`, `_ = port.cs` at `:181`, `_ = ch.channel` at `:208, :218, :228`; `gpio_write`/`gpio_read_out`/`gpio_read` at `hal_gpio_pwm_adc.zed:206,212,221`). After `release_uart` / `release_spi` / `release_dma` / `release_gpio_*`, stale handles—or forged/cross-board struct literals—continue reading and mutating bus/DMA/GPIO state with no error.

#### F-03: Signed Integer Overflow & Unbounded Loop DoS in Warp Coalescing Verifier (`src/gpu_sym/coalesce.zed`)
- **Locations**: `src/gpu_sym/coalesce.zed:49-55, 103, 122-124`
- **Category**: Integer Overflow / Proof-Soundness Bypass & Algorithmic DoS
- **Detail**: `verify_warp_addrs` checks `elem_bytes <= 0` (`:103`) with no upper bound. In `:123`, `end_sec = (addr + elem_bytes - 1) / sec_sz` can overflow 64-bit signed `int`, wrapping negative so `end_sec < start_sec`; `record_sector_range` (`:49-55`) then records 0 sectors and falsely certifies coalescing (`sectors <= optimal`). For large non-overflowing `elem_bytes`, `record_sector_range` loops `O(elem_bytes / sector_bytes)` times calling `O(N)` `record_unique_sector`, creating `O(N^2)` CPU and heap exhaustion.

#### F-04: Signed Integer Overflow Bypass in Firmware Stack/SRAM Budget & DMA Bounds (`src/mcu_emit/firmware_image.zed`, `src/arduino/hal_serial_dma.zed`)
- **Locations**: `src/mcu_emit/firmware_image.zed:214, 250-254`; `src/arduino/hal_serial_dma.zed:209, 220, 229`
- **Category**: Integer Overflow / Safety-Budget Bypass
- **Detail**:
  - In `max_call_stack_depth` (`firmware_image.zed:214`), `cand = u_dp + v_node.frame_bytes` is unchecked; large `frame_bytes` can wrap `cand` negative, failing `cand > gi(dpv, v, 0)` and under-reporting peak stack depth.
  - In `verify_firmware_budget` (`firmware_image.zed:250`), `b.static_sram_used + depth > b.sram_limit` is unchecked and can wrap negative to bypass `#sramExceeded`.
  - In `dma_mem_write` (`hal_serial_dma.zed:209`), `dma_mem_copy` (`:220`), and `dma_mem_read` (`:229`), `offset + data.len > b.analog.dma.len`, `src + count > n`, `dst + count > n`, and `offset + count > b.analog.dma.len` can overflow 64-bit signed `int` and bypass `#dmaOutOfBounds`.

#### F-05: UF2 `flags` Unchecked & Unmasked Payload Bytes; IHEX Trailing-Record Smuggling (`src/mcu_emit/firmware_image.zed`)
- **Locations**: `src/mcu_emit/firmware_image.zed:370, 380-405, 466-492`
- **Category**: Binary Parser / Firmware Integrity
- **Detail**:
  - `decode_uf2` (`:466-492`) never reads or validates the UF2 `flags` word at `bo + 8` (`0x00002000` `familyIDPresent` vs. `0x00000001` `notMainFlash`), accepting non-flash metadata blocks as executable firmware and skipping `bitAnd(raw, 255)` validation at `:491` (allowing arbitrary integers outside `0..255` into `Uf2Image.bytes`).
  - `decode_ihex` (`:370`) exits the parse loop immediately upon `saw_eof` (`:00000001FF`), silently ignoring any trailing/smuggled bytes after EOF, and never enforces `addr16 == 0` on `rt == 1` (EOF) or `rt == 4` (Extended Linear Address).
  - `emit_cortex_m_vectors` (`:112-127`) does not check 8-byte alignment of `initial_msp` or non-zero exception vectors before setting Thumb `LSB = 1`.

### Medium Severity

#### F-06: RC=2 CoW Aliasing Breaking Claimed In-Place `RC=1` Updates (`src/arduino/sketch_loop.zed`, `src/copper/flight_recorder.zed`, `src/embedded_synth/rtl_emit.zed`, `src/embedded_synth/sdf_graph.zed`)
- **Locations**: `src/arduino/sketch_loop.zed:82-83, 284`; `src/copper/flight_recorder.zed:443`; `src/embedded_synth/rtl_emit.zed:29-41`; `src/embedded_synth/sdf_graph.zed:51-55, 64-92`
- **Category**: Perceus RC / Real-Time Heap Churn
- **Detail**:
  - `irq_push_or_keep` (`sketch_loop.zed:82-83`: `irq_push(ring, ev) else #ringFull -> @sentinel ring`) keeps `ring` live across the `else` fallback, raising `ring.slots` refcount to `RC >= 2` on entry to `irq_push` and forcing an `O(cap)` CoW clone on every ISR tick in `sketch_run_ticks` (`:284`) despite the comment claiming `RC=1` in-place ownership.
  - `copper_execute_and_verify` (`flight_recorder.zed:443`: `copper_runtime_step(rt, ...) else #nonMonotonicTime -> @sentinel rt`) similarly keeps `rt` live in the fallback, breaking `RC=1` mutation of `rt.workspace` and `rt.recorder.ring.slots` on every control tick while silently swallowing `#nonMonotonicTime`.
  - `build_in_srcs` (`rtl_emit.zed:29-41`, `sdf_graph.zed:79-93`) and `build_out_edges` (`sdf_graph.zed:62-76`) share one `empty_row` across `n` slots (`RC = n + 1`) and then execute `row = adj[idx]; adj.set(idx, row.push(...))` with both `adj` and `row` live (`RC >= 2`), defeating `RC=1` in-place row append (`O(deg^2)` worst case).

#### F-07: `read_i64_le` 64-Bit Signed Overflow & Silent Integrity Clamping (`src/copper/flight_log.zed`, `src/copper/flight_recorder.zed`)
- **Locations**: `src/copper/flight_log.zed:58-59, 126-128, 151`; `src/copper/flight_recorder.zed:155, 173-175, 190, 447-452`
- **Category**: Binary Framing / Replay Integrity
- **Detail**:
  - `read_i64_le` in both `flight_log.zed:59` (`u - 2 * 0x8000000000000000`) and `flight_recorder.zed:155` (`u - FREC_C[#idx2] * FREC_C[#signBit64]`) multiplies `2 * 2^63`, which overflows signed 64-bit `int` (wrapping to `0` under two's complement).
  - `decode_record` (`flight_log.zed:126-128`) and `decode_frame` (`flight_recorder.zed:173-175`) silently clamp negative `cycle_id`/`timestamp_us` or `step_budget_us <= 0` and recompute `digest` over the clamped values instead of failing closed.
  - `flight_log_encode` (`:151`) and `flight_recorder_encode` (`:190`) silently truncate `records.len` mod `2^32`.
  - `copper_execute_and_verify` (`flight_recorder.zed:447-452`) collapses all 6 `FlightDecodeError` variants (including `#planDigestMismatch` and `#nonMonotonicReplay`) into `#badChecksum`.

#### F-08: Silent Ring-Buffer Corruption on Sentinel Fallback (`src/arduino/sketch_loop.zed`)
- **Locations**: `src/arduino/sketch_loop.zed:65, 72, 108`
- **Category**: State-Machine Integrity
- **Detail**: In `irq_push` (`:65, :72`), `slots.set(..., ev) else #outOfBounds -> @sentinel []` replaces `slots` with an empty array `[]` on out-of-bounds while still incrementing `len: rlen + 1`, permanently breaking `slots.len == cap`. In `sketch_setup` (`:108`), `#pinConflict` and `#unsupportedMode` are collapsed into `#pinOutOfRange`.

#### F-09: Fixed-Point & SDF Rate Arithmetic Overflow (`src/embedded_synth/fixed_cordic.zed`, `src/embedded_synth/sdf_graph.zed`)
- **Locations**: `src/embedded_synth/fixed_cordic.zed:80-87, 90, 102-109, 112, 127-129`; `src/embedded_synth/sdf_graph.zed:113-116, 223-235, 256-276`
- **Category**: Arithmetic Overflow / FIFO Safety Bypass
- **Detail**:
  - `fixed_cordic.zed`: `q30_mul` (`:128`) multiplies `a.raw * b.raw` directly in 64-bit `int` (overflowing whenever `|a.raw|, |b.raw| > 2^31`, unlike `zedc`'s split-limb Q40 multiply), `q16_div_checked` (`:108`) overflows on `|a.raw| > 2^47` or `INT64_MIN / -1`, and `ashr`/`ashl` (`:80-87`) negate `INT64_MIN` and do not cap `k >= 64`.
  - `sdf_graph.zed`: `propagate_sdf_rates` (`:223-235`) and `sdf_solve_schedule` (`:256-276`) perform unchecked 64-bit multiplications in `un * e.prod_rate`, `lcm_int`, and `need = get_i(q, e.src, 1) * e.prod_rate + e.init_tokens`; coprime high-rate graphs can overflow `need` negative and bypass `#fifoUnderSized` (`:273`).

### Low Severity

#### F-10: Unchecked `NaN` / Zero-Divisor Guards in Control & Timer Math (`src/copper/ekf_control.zed`, `src/copper/lie_se3.zed`, `src/arduino/hal_gpio_pwm_adc.zed`)
- **Locations**: `src/copper/ekf_control.zed:442-443`; `src/copper/lie_se3.zed:438`; `src/arduino/hal_gpio_pwm_adc.zed:155`
- **Category**: Floating-Point Safety
- **Detail**:
  - `lqr_ekf_step_zero_alloc` (`ekf_control.zed:443`) computes `1.0 / s` without guarding `s <= eps` (non-PSD covariance inputs can hit `s == 0.0`).
  - `so3_step_zero_alloc` (`lie_se3.zed:438`) divides by `sqrt(nw*nw + nx*nx + ny*ny + nz*nz)` without guarding a zero-norm input quaternion.
  - `mmio_advance_ns` (`hal_gpio_pwm_adc.zed:155`) checks `if delta < 0.0`, which evaluates to `false` for `NaN`, allowing `NaN` to poison `b.tick_ns` permanently.

## 4. Recommended Remediation Priority

1. **P0 (Security / Soundness)**: Sanitize `pipe.name`/`nd.name` and clamp `sp.width`/`k` in `rtl_emit.zed` (**F-01**); validate active pin/DMA claims and board match in `hal_serial_dma.zed` & `hal_gpio_pwm_adc.zed` (**F-02**); bound `elem_bytes` and use overflow-safe subtraction checks in `coalesce.zed`, `firmware_image.zed`, and `hal_serial_dma.zed` (**F-03, F-04**); validate UF2 `flags`/bytes and reject IHEX trailing data after EOF (**F-05**).
2. **P1 (`@noalloc` / RC=1 Discipline)**: Annotate pure scalar embedded/MCU kernels (`fixed_cordic.zed`, `avr8.zed`, `rv32.zed`, `thumb.zed`, `*_zero_alloc` in `copper`) with `@noalloc` and `@stack(bytes: ...)`; eliminate `RC >= 2` sentinel fallbacks and shared `empty_row` aliasing (**F-06**); cap UART/SPI mock FIFOs.
3. **P2 (Integrity & Hygiene)**: Fix `read_i64_le` sign-extension and fail-closed record decoding in `flight_log.zed`/`flight_recorder.zed` (**F-07**), fix `irq_push` sentinel corruption (**F-08**), add split-limb/checked overflow guards in `fixed_cordic.zed` & `sdf_graph.zed` (**F-09**), add `NaN`/zero-norm guards (**F-10**), and wrap the 20 uncalled `test_*` functions in explicit `test "..." { ... }` blocks to clear all `W_UNCALLED_TEST_FN` warnings.
