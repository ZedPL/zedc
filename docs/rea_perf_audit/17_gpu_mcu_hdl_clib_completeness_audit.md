# Secondary Pure-Zed Backends Completeness & Correctness Audit (GPU, MCU, HDL, MLIR/LLVM, Dist-Exec, Approx-Quant, & C-Library)

**Audit Scope:** Code-verified completeness, ISA/ABI/RTL correctness, CLI/driver wiring, and native runtime verification (both non-strict and strict Perceus RC) across all secondary/specialized pure-Zed backends in `/home/luke/Work/zed-impl/zed/backend/` and C-library/C11 header emission & target dispatch in `/home/luke/Work/zed-impl/zed/selfhost/{stage1_driver,zedc_full,zedc,codegen}/`:

1. **GPU Backends:** `zed/backend/gpu_full/` (CUDA PTX/C++ + Vulkan SPIR-V/GLSL), `zed/backend/gpu_verify/` (+ top-level `gpu_verify.zed`), and `zed/selfhost/codegen/gpu.zed`
2. **MCU Backends:** `zed/backend/mcu_full/`, `zed/backend/mcu_rv32/`, `zed/backend/mcu_cortex_m/`, `zed/backend/mcu_avr8/`, `zed/backend/mcu/` (+ top-level `mcu.zed`)
3. **HDL Backends:** `zed/backend/hdl_full/`, `zed/backend/hdl/` (+ top-level `hdl.zed`)
4. **MLIR/LLVM, Dist-Exec, Approx-Quant, & C-Library/C11 Header Backends:** `zed/backend/mlir_llvm/`, `zed/backend/dist_exec/`, `zed/backend/approx_quant/` (+ top-level facades), `zed/selfhost/zedc/abi_and_proof/`, `zed/selfhost/codegen/{c_abi,ffi_export}/`, `zed/selfhost/zedc_full/`, and `zed/selfhost/stage1_driver/{cli_post_retire.zed,main.zed,rt_shim.c}`

**Host & Verification Toolchain:** Linux `x86_64`, Pure-Zed `/tmp/stage2_latest` (`-> /tmp/stage2_v19`), `/tmp/rt_shim_v14.o`, `/tmp/main_shim_p6.o`, host `cc`, `objdump`, `nm`, `gdb`. Every runnable test suite was executed both non-strict (`ZED_RT_STRICT=0`) and strict (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`).

---

## 1. Executive Scorecard

| Backend Group / Subsystem | Production Files (LOC) | Test/Bench Files (LOC) | CLI/Driver Wired? | `stage2_latest check` | Native Run (`STRICT=0` / `STRICT=1`) | Completeness & Correctness Verdict |
|---|---:|---:|:---:|:---:|:---:|:---|
| **1. GPU (`gpu_full`, `gpu_verify`)** | 17 (6,821) | 10 (2,495) | **NO (0 imports)** | **27/27 PASS** | **8/10 PASS**, **2 FAIL** (`stage2_latest` bugs) | **Standalone template emitters & verifiers; 0 general ZIR->PTX/SPIR-V lowering.** `spirv_emit.zed` emits GLSL text (not binary SPIR-V); `tensor_tile_swizzle.zed` PTX/SPIR-V emitters are broken stubs; DLPack v1.1 dtype code collision; 3-way SKU drift. |
| **2. MCU (`mcu_full`, `mcu_rv32`, `mcu_cortex_m`, `mcu_avr8`, `mcu`)** | 22 (8,526) | 14 (4,595) | **NO (0 imports)** | **35/36 PASS**, **1 FAIL** (`layout_emit_tests.zed`) | **12/12 PASS** (1 bench checked; 1 blocked at `check`) | **Bit-exact encoders + solid CORDIC/Fixed math, but incomplete ISA coverage & broken/unbootable ELF/CRT0 linkers.** No ZIR->MCU codegen; `rv64_regalloc.zed` clobbers `s1`; Cortex-M/AVR8 lack ISA guards & `.data`/`.bss` startup; RV32 has two conflicting linkers. |
| **3. HDL (`hdl_full`, `hdl`)** | 11 (3,839) | 7 (1,928) | **NO (0 imports)** | **18/18 PASS** | **7/7 `STRICT=0`**, **6/7 `STRICT=1`** (`pipeline_tests.zed` leaks 2) | **`hdl/` is strong** (synthesizable SV-2012/V2001, retiming, BLAKE3); **`hdl_full/sdf_sv_emit.zed` is severely broken** (FIFOs never reset/written, wrong channel indexing, non-compiling FIRRTL). |
| **4a. MLIR/LLVM (`mlir_llvm`)** | 8 (3,014) | 6 (1,259) | **NO (0 imports)** | **14/14 PASS** | **6/6 PASS** | **Toy 16-op scalar IR emitter + planners; incompatible RC ABI.** `scf_for`/`matmul_f64` stubbed; `runtime_rc.zed` 40-byte `%struct.ZedRcObj` disagrees with `rt_shim.c` (`S1RcHdr`); `targets.zed:314` off-by-one rejects `pass_kind=10`. |
| **4b. Dist-Exec (`dist_exec`)** | 6 (1,940) | 4 (1,161) | **NO (0 imports)** | **10/10 PASS** | **4/4 PASS** | **Clean pure-Zed algorithmic planners/verifiers** (BLAKE3 wire framing, 5-check verifier, O(1) cache, wavefront scheduler); **0 runtime transport/network execution.** |
| **4c. Approx-Quant (`approx_quant`)** | 5 (1,700) | 3 (1,024) | **NO (0 imports)** | **8/8 PASS** | **3/3 PASS** | **Solid pure codecs** (20 carriers, OCP MX v1.0, NVFP4, Ozaki II CRT/Karatsuba, fast-math); **1 SKU admission bug** (`approx_quant.zed:52-55` admits `sku=5 Unverified` for INT8). |
| **4d. C-Library / C11 Header (`codegen/{c_abi,ffi_export}`, `zedc/abi_and_proof`)** | 43 (12,892) | 20 (7,224) | **NO (silent no-op in `stage1_driver`)** | **4/4 key tests PASS** | **4/4 key tests PASS** | **CRITICAL ABI & LINK BREAKAGE:** `c_lib_bridge.zed` targets retired Rust-era `zed_rt_export_invoke`/`zed_entry_<fid>` (0 symbols in `rt_shim.c`), symbol name mismatch between `emit_wrapper.zed` and `c_lib_bridge.zed`, 3 conflicting `<pfx>_str` layouts, `bindings_abi.zed` emits non-compiling headers & wrong `sizeof` assertions. |
| **5. CLI / Drivers (`stage1_driver`, `zedc_full`)** | — | — | `stage1_driver` active; `zedc_full` unwired | `target_dispatch_tests` check PASS | Probed 13 CLI invocations on `/tmp/stage2_latest` | **`stage1_driver` only builds `x86_64-unknown-linux-gnu`** and **silently ignores `--c-library` & `--backend mlir-llvm`** (emits 816-byte Linux ELF!). `zedc_full` advertises 15 targets, but its GPU/MCU/HDL dispatchers are **hardcoded stubs** that never import `gpu_full`/`mcu_full`/`hdl_full`. |

### Critical Headline Findings

1. **ZERO Secondary Backends Are Wired Into Any CLI or Compiler Driver:** A full-tree import scan across `zed/selfhost/` confirms **0 production imports** of any of the 12 packages under `zed/backend/{gpu_full,gpu_verify,mcu_full,mcu_rv32,mcu_cortex_m,mcu_avr8,mcu,hdl_full,hdl,mlir_llvm,dist_exec,approx_quant}`. Even `zed/selfhost/zedc_full/target_types.zed:130-132` claims `#gpuFull -> "zed/backend/gpu_full"`, `#hdlFull -> "zed/backend/hdl_full"`, `#mcuFull -> "zed/backend/mcu_full"`, yet `zedc_full` never imports them and instead executes hardcoded placeholder emitters in `target_dispatch.zed:316-367` and `target_emit_hw.zed:56-219`.
2. **Three Assembly-Verified `/tmp/stage2_latest` Compiler Bugs Uncovered During Testing:**
   - **P0 Loop-Exit Deletion (`gpu_verify/tests/error_intrinsics_tests.zed` hangs infinitely):** In `error_audit.zed:78-90`, `while bit >= 0` is compiled without any loop-exit comparison (`lea -0x1(%rdi),%rdi; ... jmp dc0`).
   - **P0 SysV AMD64 Mixed GP/FP Parameter ABI Mismatch (`gpu_full/tests/quant_tests.zed` fails exit 1):** In `quant_microscale.zed:415-421` (`qm_verify_ulp_bounds(..., max_ulp_limit: f64, explicit_opt_in: bool)`), caller passes 5th param (`explicit_opt_in`, 4th GP arg) in `%rcx`, while callee reads `%r8` (using total param index 4 instead of GP register index 3).
   - **P1 Perceus RC Inlining Leak (`hdl/tests/pipeline_tests.zed` fails strict mode exit 86, `g_s1_live_objects=2`):** When inlining `hdl_wavefront_time([2, 3], [4, 5])` inside `else #invalidWavefront -> @sentinel -1` (`pipeline_tests.zed:56`), the success branch (`0x42cb77..0x42cbac`) jumps straight past the drops of `%rbx` and `%r12` (`0x427fbd..0x427ff5`).
3. **C-Library (`--c-library`) Cannot Link Against `rt_shim.c` and Is a Silent No-Op in `stage1_driver`:** Running `/tmp/stage2_latest build --c-library probe.zed -o out` succeeds (`rc=0`) and silently writes an ordinary 816-byte Linux `x86_64` ELF executable. Meanwhile, `codegen/ffi_export/c_lib_bridge.zed` emits C code calling nonexistent `zed_rt_export_invoke` / `zed_entry_<fid>` symbols and mismatches `emit_wrapper.zed`'s internal symbol name (`<pfx>__impl_<zed_name>` vs `<pfx>__impl_<c_symbol>`).

---

## 2. Complete File Inventory & `PortCaps = []` Hygiene

### 2.1 Secondary Backends in `zed/backend/` (113 `.zed` files, 38,302 LOC)

| Package (+ Top-Level Facade) | Production Files (LOC) | Test / Bench Files (LOC) | `PortCaps = []` Hygiene | CLI / Driver Wiring |
|---|---:|---:|:---|:---|
| `zed/backend/gpu_full/` | 12 (5,140) | 7 (1,773) | 0 host ports / `@foreign`; 0 executable `PortCaps` decls; 1 test missing comment (`tests/dlpack_tests.zed`) | Standalone (0 imports in `selfhost/`) |
| `zed/backend/gpu_verify/` + `gpu_verify.zed` | 5 (1,681) | 3 (722) | 0 host ports; 0 exec `PortCaps`; 1 test missing comment (`tests/nan_ozaki_tests.zed`) | Standalone (0 imports) |
| `zed/backend/mcu_full/` | 6 (1,831) | 3 (889) | 0 host ports; 0 exec `PortCaps`; 2 tests missing comment (`cordic_fixed_test.zed`, `rv64_backend_test.zed`) | Standalone (search path in `manifest_roots.zed:287`, 0 imports) |
| `zed/backend/mcu_rv32/` | 4 (1,879) | 3 (1,309) | 0 host ports; 0 exec `PortCaps`; all files have `PortCaps = []` doc comment | Standalone (0 imports) |
| `zed/backend/mcu_cortex_m/` | 4 (1,846) | 3 (980) | 0 host ports; 0 exec `PortCaps`; all files have `PortCaps = []` doc comment | Standalone (0 imports) |
| `zed/backend/mcu_avr8/` | 2 (873) | 2 (561) | 0 host ports; 0 exec `PortCaps`; 1 test missing comment (`tests/edge_tests.zed`) | Standalone (0 imports) |
| `zed/backend/mcu/` + `mcu.zed` | 6 (2,097) | 3 (856) | 0 host ports; 0 exec `PortCaps`; all files have `PortCaps = []` doc comment | Standalone (0 imports) |
| `zed/backend/hdl_full/` | 3 (920) | 2 (734) | 0 host ports; 0 exec `PortCaps`; all files have `PortCaps = []` doc comment | Standalone (0 imports) |
| `zed/backend/hdl/` + `hdl.zed` | 8 (2,919) | 5 (1,194) | 0 host ports; 0 exec `PortCaps`; all files have `PortCaps = []` doc comment | Standalone (0 imports) |
| `zed/backend/mlir_llvm/` + `mlir_llvm.zed` | 8 (3,014) | 6 (1,259) | 0 host ports; 0 exec `PortCaps`; 1 test missing comment (`tests/unbox_rc_asint_tests.zed`) | Standalone (0 imports) |
| `zed/backend/dist_exec/` + `dist_exec.zed` | 6 (1,940) | 4 (1,161) | 0 host ports; 0 exec `PortCaps`; 1 test missing comment (`tests/cache_ship_tests.zed`) | Standalone (0 imports) |
| `zed/backend/approx_quant/` + `approx_quant.zed` | 5 (1,700) | 3 (1,024) | 0 host ports; 0 exec `PortCaps`; 1 test missing comment (`tests/microscale_ozaki_tests.zed`) | Standalone (0 imports) |
| **Subtotal (`zed/backend/` secondary)** | **69 (25,840)** | **44 (12,462)** | **0 host port refs; 0 executable `PortCaps` decls (doc-comment only)** | **0/12 wired into any driver** |

### 2.2 C-Library / C11 ABI & GPU Lowering Modules in `zed/selfhost/`

| Subsystem | Production Files (LOC) | Test Files (LOC) | Wiring Status |
|---|---:|---:|:---|
| `zed/selfhost/codegen/ffi_export/` (+ `ffi_export.zed`) | 11 (3,324) | 5 (1,910) | **Unwired** (0 imports in `stage1_driver/` or `zedc_full/`) |
| `zed/selfhost/codegen/c_abi/` (+ `c_abi.zed`) | 15 (3,815) | 8 (2,800) | Used only by `codegen/ffi_export` & `codegen/ffi_call` |
| `zed/selfhost/zedc/abi_and_proof/` (+ `abi_and_proof.zed`) | 17 (5,753) | 7 (2,514) | Wired into pure library `zedc/zedc_lib.zed`, **NOT** into `stage1_driver/` or `zedc_full/` |
| `zed/selfhost/codegen/gpu.zed` + `codegen/gpu/*` | 11 (~2,900) | — | Only `codegen.gpu.lower_gpu_with_placement` is called by `zedc_full/target_dispatch.zed:346` (with a hardcoded dummy `GpuProgram`) |

**`PortCaps = []` Hygiene Note:** Across all 113 files in `zed/backend/`, zero files use `port(...)`, `Port`, `Stdio`, `Fs`, `Net`, `Exec`, or `@foreign`. However, **none** contain an executable `PortCaps = [];` language declaration — purity is solely documented in `//!` comments (and omitted from 8 test files listed above).

---

## 3. Empirical Test Verification Matrix

### 3.1 `zed/backend/*` Full Suite Results (All 113 Files Checked; All 42 Runnable Test Suites Executed)

- **`/tmp/stage2_latest check`:** **112/113 PASS, 1 FAIL** (`zed/backend/mcu/tests/layout_emit_tests.zed`).
- **`/tmp/stage2_latest test` on the 17 non-`main()` multi-module suites:** **0/17 PASS** because `zed/selfhost/stage1_driver/main.zed:269` reads only a single source file (`read_source_file`) instead of `load_workspace_from_disk`, and `mcu_rv32/tests.zed` uses legacy `test { 0 -> ... }` syntax instead of `test "name" { ... }`.
- **Native execution (`emit-obj` + `cc -no-pie ... /tmp/rt_shim_v14.o [/tmp/main_shim_p6.o] -lm`):** Compiled all 25 runnable `main()` suites directly with `main_shim_p6.o`, and all 17 non-`main()` suites via a generated C harness invoking every exported `test_*` symbol (calling `s1_rc_drop` on tuple returns in `mcu_rv32/tests.zed`).

| # | Test / Bench File (`zed/backend/...`) | Entry Mode | `check` | `STRICT=0` | `STRICT=1` (`LIVE_ZERO=1`) | Notes / Root Cause |
|---|---|---:|:---:|:---:|:---:|:---|
| 1 | `gpu_full/tests/dlpack_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 2 | `gpu_full/tests/emit_schedule_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 3 | `gpu_full/tests/kernel_verify_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 4 | `gpu_full/tests/ozaki_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 5 | `gpu_full/tests/ptx_cuda_verify_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 6 | `gpu_full/tests/quant_tests.zed` | `main()` | PASS | **FAIL (rc=1)** | **FAIL (rc=1)** | **P0 `stage2_latest` SysV AMD64 ABI bug** (`%rcx` vs `%r8` in `qm_verify_ulp_bounds`) |
| 7 | `gpu_full/tests/tensor_tile_swizzle_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 8 | `gpu_verify/tests/error_intrinsics_tests.zed` | `main()` | PASS | **FAIL (HANG)** | **FAIL (HANG)** | **P0 `stage2_latest` loop-exit deletion** in `error_audit__ea_round_even_nonneg` |
| 9 | `gpu_verify/tests/nan_ozaki_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 10 | `gpu_verify_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 11 | `mcu_full/cordic_fixed_test.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 12 | `mcu_full/rv64_backend_test.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 13 | `mcu_full/cordic_fixed_bench_pmu.zed` | `bench_*` | PASS | N/A (bench) | N/A (bench) | 3 PMU benchmark fns (`check` PASS) |
| 14 | `mcu_rv32/elf_static_link_test.zed` | `main()` | PASS | **PASS** (rc=1*) | **PASS** (rc=1*) | *`main()` returns `1` on PASS, `0` on FAIL |
| 15 | `mcu_rv32/tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Tuple-return `test_*` dropped via `s1_rc_drop`; uses legacy `test { 0 -> ... }` |
| 16 | `mcu_rv32/tests/encode_linker_edge_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 17 | `mcu_cortex_m/elf_vector_link_test.zed` | `main()` | PASS | **PASS** (rc=203*) | **PASS** (rc=203*) | *`main()` returns `1_000_000 + digest % 1_000_000` on PASS (`0` on FAIL) |
| 18 | `mcu_cortex_m/tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 19 | `mcu_cortex_m/tests/edge_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 20 | `mcu_avr8/tests.zed` | `main()` | PASS | **PASS** (rc=1*) | **PASS** (rc=1*) | *`main()` returns `1` on PASS, `0` on FAIL |
| 21 | `mcu_avr8/tests/edge_tests.zed` | `main()` | PASS | **PASS** (rc=1*) | **PASS** (rc=1*) | *`main()` returns `1` on PASS, `0` on FAIL |
| 22 | `mcu/tests/layout_emit_tests.zed` | `test_*` | **FAIL** | BLOCKED | BLOCKED | **Broken test import:** `unresolved function 'rv32_enc_r'` (manifest `prelude = "codegen"` not auto-imported into `tests/`) |
| 23 | `mcu/tests/targets_fixed_cordic_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 24 | `mcu_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 25 | `hdl_full/sdf_sv_emit_test.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean (tests only string patterns, not simulation/synthesis!) |
| 26 | `hdl_full/tests/sdf_coverage_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 27 | `hdl/tests/circuits_verilog_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 28 | `hdl/tests/intrinsics_digest_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 29 | `hdl/tests/pipeline_tests.zed` | `test_*` | PASS | **PASS** (0) | **FAIL (rc=86)** | **P1 `stage2_latest` RC inlining leak:** `g_s1_live_objects=2` (`[2,3]`, `[4,5]` leaked at `0x42cb77..0x42cbac`) |
| 30 | `hdl/tests/targets_graph_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 31 | `hdl_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 32 | `mlir_llvm/tests/device_abi_layout_gpu_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 33 | `mlir_llvm/tests/llvm_text_pipeline_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 34 | `mlir_llvm/tests/mlir_unbox_rc_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 35 | `mlir_llvm/tests/targets_intrinsics_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 36 | `mlir_llvm/tests/unbox_rc_asint_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 37 | `mlir_llvm_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 38 | `dist_exec/tests/cache_ship_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 39 | `dist_exec/tests/frontier_sched_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 40 | `dist_exec/tests/verify_session_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 41 | `dist_exec_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 42 | `approx_quant/tests/formats_fast_math_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 43 | `approx_quant/tests/microscale_ozaki_tests.zed` | `main()` | PASS | **PASS** (0) | **PASS** (0) | Clean |
| 44 | `approx_quant_tests.zed` | `test_*` | PASS | **PASS** (0) | **PASS** (0) | Clean |

### 3.2 C-Library / C11 ABI & `zedc_full` Dispatch Test Suites

| Test File (`zed/selfhost/...`) | `check` | `emit-obj` | `STRICT=0` | `STRICT=1` | Notes |
|---|:---:|:---:|:---:|:---:|:---|
| `zedc/abi_and_proof/tests/bindings_tests.zed` (3 tests) | PASS | PASS | **PASS** (0) | **PASS** (0) | Passes string assertions, despite emitted C11 header being uncompilable (Section 7.4) |
| `zedc/abi_and_proof/tests/c_export_spec_tests.zed` (3 tests) | PASS | PASS | **PASS** (0) | **PASS** (0) | Clean |
| `zedc/abi_and_proof/tests/c_spec_types_structs_tests.zed` (2 tests) | PASS | PASS | **PASS** (0) | **PASS** (0) | Clean |
| `codegen/ffi_export/tests/c_lib_bridge_build_tests.zed` (4 tests) | PASS | PASS | **PASS** (0) | **PASS** (0) | Clean (never compiles/links emitted `.c` with a C compiler!) |
| `zedc_full/tests/target_dispatch_tests.zed` (3 tests) | PASS | TIMEOUT (>120s) | — | — | Full compiler transitive closure >120s in `emit-obj`; tests only check `bytes.len > 0 && blake3_hex.byte_len == 64` (`line 173`) |

---

## 4. Assembly-Verified `/tmp/stage2_latest` Compiler Bugs Discovered

1. **P0 — Loop-Exit Condition Deletion (`zed/backend/gpu_verify/error_audit.zed:78-90`):**
   - Source (`ea_floor_nonneg_u31`, inlined into `error_audit__ea_round_even_nonneg`):
     `initial bit = EA[#u31_top_bit]; (=30) ... while bit >= 0; ... bit' = bit - 1;`
   - Disassembly (`objdump -d`, `0xdc0..0xe1d`): `lea -0x1(%rdi),%rdi; ... jmp dc0` with **zero `cmp`/`test` on `%rdi`**. Verified in `gdb` running `%rdi = -902088984` indefinitely. Causes `gpu_verify/tests/error_intrinsics_tests.zed` to hang forever.
2. **P0 — SysV AMD64 Mixed GP/FP Parameter Register Index Bug (`zed/backend/gpu_full/quant_microscale.zed:415-421`):**
   - Signature: `qm_verify_ulp_bounds(refs: Vec(f64), approx: Vec(f64), mant_bits: int, max_ulp_limit: f64, explicit_opt_in: bool)`.
   - Caller (`test_quant_microscale_and_ulp`, `0x42a018`) places the 5th parameter (`explicit_opt_in`, which is the 4th GP arg because `max_ulp_limit: f64` goes in `%xmm0`) in **`%ecx`/`%rcx`** per SysV AMD64 ABI.
   - Callee (`quant_microscale__qm_verify_ulp_bounds`, `0x421e10`) reads **`%r8`** (`test %r8, %r8`), indexing by total parameter slot 4 instead of GP register slot 3! On Call 3 (`explicit_opt_in = false`), stale non-zero `%r8` bypasses the `#silentPrecisionDowngrade` check and fails `quant_tests.zed`.
3. **P1 — Missing Perceus RC Drops on Inlined `else #atom -> @sentinel` Success Branch (`zed/backend/hdl/tests/pipeline_tests.zed:56`):**
   - Expression: `(hdl_wavefront_time([2, 3], [4, 5]) else #invalidWavefront -> @sentinel -1) == 23`.
   - Verified via `gdb` at `s1_rc_atexit` + `objdump -d` (`0x427f34..0x427ff5`, `0x42cb77..0x42cbac`): `[2, 3]` (`%rbx`, allocated at `0x427f5d`) and `[4, 5]` (`%r12`, allocated at `0x427f90`) are dropped on the error path (`0x427fbd..0x427ff5`), but when `normal.len == coord.len` jumps to `0x42cb77`, it calls `pipeline__hdl_dot_slice_impl(%rbx, %r12, [0])` and then executes `jmp 0x428010`, skipping the drops of `%rbx` and `%r12` entirely. Leaks exactly 2 `S1Arr` objects (`g_s1_live_objects=2`, exit 86 in strict mode).

---

## 5. Deep Backend-by-Backend Completeness & Correctness Audit

### 5.1 GPU Backends (`zed/backend/gpu_full/`, `zed/backend/gpu_verify/`, `zed/selfhost/codegen/gpu.zed`)

**Architecture Gap:** `gpu_full` has **ZERO general ZIR-to-PTX or ZIR-to-SPIR-V lowering**. Every emitter (`cuda_emit.zed`, `cuda_ozaki_emit.zed`, `spirv_emit.zed`, `tensor_tile_swizzle.zed`) is a hardcoded GEMM / vector-add / stencil string template generator.

**Spec, Codegen, & Verifier Bugs Found:**
1. **`zed/backend/gpu_full/spirv_emit.zed` — Emits GLSL 450 Text, NOT Binary SPIR-V, Plus Integer Overflow & Missing Memory Barrier:**
   - Despite the module name, `spirv_emit.zed` emits GLSL `#version 450` text (`lines 80-310`), not binary SPIR-V words (`0x07230203`).
   - **`lines 237-255` (`spv_emit_ozaki_residue_gemm_glsl`):** Accumulates `int acc += tileA[...]*tileB[...];` in 32-bit signed `int` across the entire `K` dimension without modular reduction inside the K-loop. For centered residues up to `±125`, `125 * 125 = 15,625` per K step -> **signed 32-bit UB/overflow at `K > 137,438`** (or `K > 34,359` if uncentered `<= 250`).
   - **`lines 113, 182, 235`:** Emits bare `barrier();` without `memoryBarrierShared();` before/after shared-memory writes (required by GLSL 450 / Vulkan memory model for cross-invocation visibility).
   - **`lines 56-77`:** `#smemLimitExceeded` is declared in `SpvEmitError` but never checked or returned.
2. **`zed/backend/gpu_full/cuda_emit.zed` & `cuda_ozaki_emit.zed`:**
   - **`cuda_emit.zed:145, 153`:** Duplicate `if (M <= 0 || N <= 0 || K < 0) return;` guard emitted verbatim twice.
   - **`cuda_emit.zed:67-93`:** `#smemLimitExceeded` is declared in `CuEmitError` but never checked against per-SM shared memory capacity.
   - **`cuda_ozaki_emit.zed:185`:** Same 32-bit signed `int acc` overflow hazard at `K > 137,438` without periodic reduction or `int64_t` accumulator.
3. **`zed/backend/gpu_full/tensor_tile_swizzle.zed:333-404` — Broken PTX & Invalid SPIR-V Assembly Stubs:**
   - **`tts_emit_ptx_gemm` (`lines 333-366`):** Never loads kernel params `p_a`, `p_b`, `p_c`, or `p_k`; reads uninitialized `smem_a`/`smem_b`; never stores result to `C`; `LOOP_K` reads the exact same `[%r9]`/`[%r11]` address every iteration; uses 32-bit register addressing `[%r9]` under `.address_size 64`; emits illegal decimal float literal `mov.f32 %f0, 0.0` (PTX requires hex float `0f00000000`).
   - **`tts_emit_spirv_gemm` (`lines 369-404`):** Non-assembling SPIR-V text — missing `OpFunction`, `OpLabel`, `OpReturn`, `OpFunctionEnd`, missing `OpDecorate BuiltIn`, references undeclared SSA IDs (`%row`, `%col`, `%va`, `%vb`, `%acc0`, `%c_wg`, `%c_acq_rel`, `%gl_LocalInvocationID`), and never uses computed `%sw_addr`.
4. **`zed/backend/gpu_full/kernel_verify.zed` — SPIR-V Binary Verifier Soundness Holes:**
   - Never validates `OpCapability` (opcode 17) — its own test helper `kv_spv_hdr` (`line 445`) omits `OpCapability Shader`, producing invalid SPIR-V that passes verification.
   - **Divergent-return barrier bypass:** Never tracks `OpReturn` (opcode 253) inside a divergent branch before a subsequent `OpControlBarrier` (`if (lid < 16) return; barrier();` passes as uniform!).
   - Ignores `OpControlBarrier` Execution/Memory scope & semantics operands; `op <= 71` annotation filter (`line 397`) silently drops `OpFunctionCall` (57), `OpSpecConstant` (50), and `OpDecorateId` (332).
5. **`zed/backend/gpu_full/ptx_cuda_verify.zed` — Hardcoded `sm_86` & Lexical Bypass:**
   - **`line 418`:** Hardcodes `.target sm_86` — rejects valid `sm_80`, `sm_89`, `sm_90`, `sm_100` PTX kernels; never validates `.version` or `.address_size`.
   - **`lines 110-185`:** CUDA barrier verifier is a shallow lexical scanner defeated by aliasing (`int x = threadIdx.x; if (x < 16) __syncthreads();`) and false-positives on comments containing `__syncthreads`.
6. **`zed/backend/gpu_full/dlpack.zed:28-31` — DLPack v1.0/v1.1 `DLDataTypeCode` Enum Collision:**
   - Assigns `#fp4_e2m1 = 13, #fp6_e2m3 = 14, #fp6_e3m2 = 15`. Official `dlpack.h` (v1.0/v1.1) assigns `13 = kDLFloat8_e5m2fnuz, 14 = kDLFloat8_e8m0fnu, 15 = kDLFloat6_e2m3fn, 16 = kDLFloat6_e3m2fn, 17 = kDLFloat4_e2m1fn`. Passing Zed-tagged FP4/FP6 tensors to PyTorch/JAX/CuPy will misinterpret them as FP8!
   - `dlp_encode_managed_words` encodes a custom 11-word integer array, not C ABI `DLManagedTensorVersioned`.
7. **3-Way SKU Drift & Intrinsics Mismatch (`gpu_verify.zed`, `gpu_verify/ozaki_cert.zed`, `gpu_full/ozaki_cert.zed`, `gpu_verify/intrinsics.zed`):**
   - `sku = 5` is `#ampere_sm86` in `gpu_full/ozaki_cert.zed:13` vs `Unverified` in `gpu_verify.zed:70`, yet `gpu_verify.zed:105-110` still admits `sku = 5` for INT8 (`alphabet_id = 1`)!
   - `gpu_verify.zed:124-126` rejects `is_cryptosafe` unconditionally even for `alphabet_id = 0` (`FixedPoint`), contradicting `gpu_verify/error_audit.zed:125`.
   - `gpu_verify/intrinsics.zed:74-103` emits SPIR-V `"ExtInst.*"` names for CUDA (`fabs`/`floor`/`ceil`/`fmin`/`fmax`) and PTX `"fshl.b64"`/`"prmt.bswap"` for Metal/Vulkan.

---

### 5.2 MCU Backends (`mcu_full`, `mcu_rv32`, `mcu_cortex_m`, `mcu_avr8`, `mcu`)

**Architecture Gap:** Zero ZIR-to-MCU code generation exists in any of the 5 packages. `mcu_full/{cordic_fixed,fixed_core}.zed` and `mcu/{cordic,fixed,layout}.zed` provide solid fixed-point/CORDIC/stack-budget algorithms, and the instruction encoders in `mcu_rv32`, `mcu_cortex_m`, `mcu_avr8`, and `mcu_full/rv64_encode.zed` are bit-accurate for their implemented subsets — **but** every target has critical missing instructions, ABI/ISA guard bugs, or unbootable linkers.

1. **`zed/backend/mcu_full/` (RV64 + CORDIC/Fixed):**
   - **`rv64_regalloc.zed:41, 49, 174, 193` (P0 Live ABI Bug):** Allocates callee-saved registers starting at `s1..s11` (skipping `s0`), while prologue/epilogue saves/restores `s0..s(k-1)`. Every function using `>= 1` callee-saved register **clobbers caller's `s1`**.
   - **`rv64_linux_abi.zed:78-84, 105-120, 183`:** Emits a 120-byte bare `ET_EXEC` with **`e_flags = 0`** (`line 183`, fails LP64D ABI linking); `rv64_lower_linux_ecall` (`lines 78-84`) emits sequential moves without parallel-move cycle resolution (`[a1, a0]` clobbers `a0`); `clock_gettime` wrapper (`lines 105-120`) never checks `a0 < 0` syscall failure.
   - **`rv64_isa.zed` / `rv64_encode.zed`:** RV64IM+CSR only (**0 RV64F/D floating-point ops**, 0 RV64A atomics, 0 RV64C compressed, 0 Zba/Zbb).
2. **`zed/backend/mcu_cortex_m/` (Cortex-M0+/M4/M33):**
   - **`encode.zed`:** All 32 encoded Thumb-16/Thumb-2 ops are bit-exact, **but** missing essential codegen instructions: `LDR/STR` SP-relative/PC-literal/byte (`LDRB`/`STRB`)/halfword (`LDRH`/`STRH`), `ADD/SUB SP, #imm`, `CMP` register, `BLX`, `CPSID/CPSIE`, `DSB`/`ISB`.
   - **`linker.zed` (P0 ISA & Boot Bugs):** **Zero ARMv6-M vs ARMv7E-M/FPU guard** — silently links Thumb-2 `SDIV`/`MLA`/`VADD.F32` into Cortex-M0+ (`rp2040`, `samd21`)! Places RP2040 vector table at `0x10000000` (`line 171`), missing the mandatory 256-byte CRC32 `boot2` flash stage. Sets `default_offset = 0` (`line 393`, aliasing all unhandled fault/IRQ vectors onto `Reset_Handler`, causing silent MCU reset loops on faults).
   - **`elf_vector_link.zed:346, 358`:** Validates fixed 128-byte VTOR alignment instead of next-power-of-two `>= vec_bytes` (violates ARMv7-M Architecture Reference Manual §B3.2.5 whenever IRQ count `> 16`!). Tags STM32F407/RP2350/nRF52840 with `EF_ARM_ABI_FLOAT_HARD (0x05000400)` despite the FPU-less MCU contract.
   - **Neither linker** supports relocations or CRT0 `.data` Flash->SRAM copy / `.bss` zero-init. `hex_uf2.zed:269-275` ignores non-contiguous IHEX address gaps when building UF2 blocks.
3. **`zed/backend/mcu_rv32/` (RV32IMAC / RV32EC):**
   - **Duplicate Conflicting Linkers:** `linker.zed` (491 LOC) and `elf_static_link.zed` (495 LOC) disagree on board memory maps: `ch32v003` Flash `0x08000000` vs `0x00000000`, `rp2350` Flash 4 MiB vs 2 MiB, `esp32c3` SRAM 384 KiB vs 400 KiB.
   - **`elf_static_link.zed:240-264, 292, 408, 464` (P0 Boot/ELF Bugs):** Hardcodes `e_flags = EF_RISCV_RVC (1)` (`line 408`), omitting mandatory `EF_RISCV_RVE (8)` on `ch32v003` (RV32EC). `_start` stub (`lines 240-264`) **never copies `.data` from Flash LMA to SRAM VMA**, uses signed `BGE` instead of unsigned `BGEU` (`line 250`, breaks when SRAM addresses `>= 0x80000000`), and sets `PT_LOAD[1].p_memsz = data.len + bss_bytes` (`line 464`) which under-allocates when `bss_start` is 4-byte aligned (`line 292`).
   - **Missing Relocations & Opcodes:** Lacks `R_RISCV_PCREL_HI20/LO12_I/LO12_S`, `R_RISCV_LO12_S`, `R_RISCV_CALL`/`CALL_PLT`, `R_RISCV_RVC_BRANCH`/`JUMP`, and ~28 RV32C compressed instructions.
4. **`zed/backend/mcu_avr8/` (ATmega328P / ATmega2560 / ATtiny85):**
   - **`encode.zed`:** All 52 opcodes bit-exact, **but** missing indirect load/store (`LD`/`ST`/`LDD`/`STD` via `X`/`Y`/`Z`), `ADIW`/`SBIW`, `MOVW`, `LPM Rd, Z+`, and `ELPM` — making stack frames, pointer dereferences, and `.rodata` above 64 KB Flash on ATmega2560 impossible.
   - **`linker.zed:387-436` (P0 ISA & Boot Bugs):** `avr_link_firmware` has **zero `ATtiny85` ISA guard** (silently links illegal `JMP`/`CALL`/`MUL` into ATtiny85!), routes all unhandled interrupts to `reset_word`, emits **zero CRT0 startup** (`SPL`/`SPH` init, `r1 = 0` known-zero reg, `.data` LPM copy, `.bss` zero loop), and `avr_verify_ihex` (`lines 387-397`) ignores record addresses and `04` Extended Linear Address payloads.
5. **`zed/backend/mcu/`:**
   - **`tests/layout_emit_tests.zed:4-5` + `zed.manifest:6`:** **Fails `stage2_latest check`** (`unresolved function 'rv32_enc_r'`). `emit.zed` was renamed to `codegen.zed` (`zed.manifest:6` has `prelude = "codegen";`), but `stage2_latest` does not auto-import manifest preludes into `tests/` and `layout_emit_tests.zed` lacks `import codegen.{...};`.
   - **`targets.zed:250, 263`:** Marks `i64_ops: mcu_disp_native()` on 32-bit Cortex-M4-no-FPU and RV32IM (neither has native 64-bit integer ALU instructions).

---

### 5.3 HDL Backends (`zed/backend/hdl_full/`, `zed/backend/hdl/`)

1. **`zed/backend/hdl_full/sdf_sv_emit.zed` — Severely Broken / Stubbed RTL Emitter (P0):**
   - **`emit_systemverilog` (`lines 110-185`):** Declares `fifo_<cid>` storage and `fifo_<cid>_cnt` counters, **but NEVER resets or writes ANY FIFO or counter anywhere in the generated module!** Every FIFO remains permanently `x`/uninitialized.
   - **`sv_actor_expr` (`lines 78-91`):** Indexes `ch_<actor_id>_head` using the source **actor ID** instead of the **channel ID** — breaks on any actor with `> 1` output channel or non-identity channel numbering.
   - **`line 145`:** Emits `WILL_FIRE = CAN_FIRE` unconditionally with zero conflict arbitration across shared channels.
   - **Signed arithmetic bug:** Signed actors omit SystemVerilog `signed` wire qualifiers and emit logical shift `>>` instead of arithmetic shift `>>>`.
   - **`emit_firrtl` (`lines 190-237`) — Non-Compiling FIRRTL 1.2.0:** `ch_*_head` and `fifo_*_cnt` registers have zero connections (`<=`); hardcodes `node can_fire_r<i> = in_valid` (`line 216`); `out_valid`/`out_data` lack default/else assignments (rejected by `firtool` with `Reference is not fully initialized`); negative integer constants emit syntax error `UInt(<neg>)`.
   - **`sdf_types.zed:173-180`:** `forward_infer_widths` assumes acyclic topological order and silently mis-sizes wire bit-widths on cyclic SDF graphs with `init_tokens > 0`.
2. **`zed/backend/hdl/` (`verilog.zed`, `graph.zed`, `pipeline.zed`, `intrinsics.zed`, `digest.zed`):**
   - Much stronger than `hdl_full`: `verilog.zed` emits clean synthesizable SystemVerilog-2012 (`always_comb`, `always_ff @(posedge clk or negedge rst_n)`) and Verilog-2001 (`always @(*)`) with shift-register pipeline cuts, and `digest.zed` implements exact framed BLAKE3-256.
   - **Gaps/Bugs:** Unsigned-only datapath (no `signed` or `>>>`); `graph.zed:143` only checks operand width equality on `HDL_OP_SHR` (not binary arithmetic ops); module name hardcoded to `zed_hdl_top`; `intrinsics.zed:180-191` only synthesizes 8 bitwise/GF(2) ops and emits undefined 2-input blackbox wrappers `zed_ti_bb_<kind> u0(.a(a), .b(b), .y(y))` for all 18 other intrinsics (including 3-input `fma` and 1-input `sqrt`); `tests/pipeline_tests.zed` fails strict mode due to `stage2_latest` RC bug #3.

---

### 5.4 MLIR/LLVM, Dist-Exec, Approx-Quant, & C-Library / C11 Header Backends

1. **`zed/backend/mlir_llvm/`:**
   - **`llvm_text.zed`:** Covers only 16 toy scalar opcodes; `scf_for` is a no-op/extern stub; `matmul_f64` is a 0-arg extern stub; `line 244` emits `<int>.0` decimal float constants for `const_f64`, which `llvm-as` rejects whenever `|av| > 2^53` (inexact IEEE-754 double literal).
   - **`runtime_rc.zed:19, 127-130` (P0 ABI Mismatch vs `rt_shim.c`):** Defines a 40-byte `%struct.ZedRcObj` layout **completely incompatible with `rt_shim.c`'s 16-byte `S1RcHdr` at `-16`** (`rt_shim.c:61-64`); hardcodes `tag = 6` in `slow_cow`; omits `realloc == NULL` check; never recursively drops child RC references.
   - **`targets.zed:314`:** Off-by-one bounds check rejects documented `pass_kind == 10` (`RankSearch`).
   - **`intrinsics.zed:201`:** Declares `llvm.aarch64.crypto.pmull64` returning `vector<16xi8>` whereas LLVM's `@llvm.aarch64.crypto.pmull64(i64, i64)` returns `i128`.
2. **`zed/backend/dist_exec/`:**
   - All 5 production modules (`closure_ship`, `frontier_sched`, `session_verify`, `unit_cache`, `verify_pipe`) and all 4 test suites pass cleanly in both strict and non-strict modes. Pure algorithmic planners/verifiers only — **zero networking, IPC, serialization runtime, or compiler integration.**
3. **`zed/backend/approx_quant/`:**
   - All 4 production modules (`formats`, `microscale`, `ozaki_ii`, `fast_math`) and all 3 test suites pass cleanly in both strict and non-strict modes.
   - **Bug (`approx_quant.zed:52-55`, `ozaki_ii.zed:94-101`):** Repeats the `sku_id = 5` (`Unverified`) INT8 admission bug — `ozaki_check_hw_accum(5, 1)` returns `31` instead of `#targetBlocker`.
4. **C-Library / C11 Header Emission vs `zed/selfhost/stage1_driver/rt_shim.c` (P0 ABI & Linker Breakage):**
   - **Incompatible Runtime Bridge (`codegen/ffi_export/c_lib_bridge.zed:266-314` vs `stage1_driver/rt_shim.c`):**
     - `c_lib_bridge.zed` emits `<prefix>__bridge.c` calling `extern uint32_t zed_rt_export_invoke(...)` and `extern zed_word_t zed_entry_<fid>(void *ctx, const zed_word_t *args, size_t len)` with legacy boxed `{ uint64_t tag; uint64_t payload; }` words (`tag = 1` bool, `2` int, `3` f64, `5` atom).
     - **ZERO of those symbols exist in `rt_shim.c` or `stage1_driver` codegen!** `stage1_driver` compiles functions to native unboxed SysV AMD64 symbols `<mod>__<fn>` taking raw `int64_t` / `double` / `S1Str*` (`{ int64_t len; uint8_t bytes[]; }` preceded by 16-byte `S1RcHdr`).
   - **Guaranteed Link Failure Inside `codegen/ffi_export/` (`emit_wrapper.zed:352` vs `c_lib_bridge.zed:262`):**
     - `emit_wrapper.zed:352` calls `impl_sym = pfx ++ "__impl_" ++ plan.spec.zed_name`.
     - `c_lib_bridge.zed:262` defines `impl_sym = pfx ++ "__impl_" ++ plan.spec.c_symbol` (which is `<pfx>_<zed_name>` or custom `@export("c", name: ...)`).
     - **Every single exported function fails to link with an undefined symbol error!**
   - **Three Additional Broken Export Features in `codegen/ffi_export/`:**
     - `c_lib_bridge.zed:288`: `(void)opts;` — silently discards all optional defaulted-parameter structs!
     - `c_lib_build.zed:229`: calls `emit_c_bridge_source` with empty `atom_ids: Map()`, causing EVERY failure atom to misreport as `_result_invalidArgument`!
     - `c_lib_bridge.zed:165`: `#dlPackReadOnlyTensor(_)` return is a stub (`(void)zed_arena_ptr; (void)zed_arena_len;`) returning `res.tag = _result_ok` with `res.tensor == NULL`!
   - **Three Conflicting `<prefix>_str` C11 Struct Definitions:**
     - `codegen/ffi_export/header.zed:105`: `struct <pfx>_str { size_t len; const char *ptr; };`
     - `zedc/abi_and_proof/bindings_abi.zed:330` & `c_spec_types.zed:56`: `struct <pfx>_str { size_t len; const uint8_t *ptr; };` (`const uint8_t *` incompatible with `const char *` in C11)
     - `rt_shim.c:285`: `typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;` (flexible array member + `-16` `S1RcHdr`, not a fat pointer)
   - **Non-Compiling C11 Headers in `zedc/abi_and_proof/`:**
     - `bindings_abi.zed:223-233` (`ctype_size`): sums field sizes with **ZERO alignment or tail padding** (e.g. `struct { uint8_t a; int64_t b; }` computed as `9` instead of `16`), causing `bindings.zed:208` to emit failing `static_assert(sizeof(...) == 9)`.
     - `bindings_abi.zed:335-369`: never emits `struct <sym>_result`, `struct <sym>_opts`, `enum <sym>_result_tag`, or `#pragma pack` — yet prototypes return `struct <sym>_result` and `bindings.zed:173` references `r.tag == <sym>_result_ok` (guaranteed C11 compile error).
     - `c_export.zed:445-471` (`emit_c_header_spec`): ignores `spec.exported_types` completely (emits 0 struct definitions) and omits `#include <stddef.h>` despite emitting `size_t`/`ssize_t`.

---

## 6. CLI & Driver Target Exposure (`zedc build --target ...`)

### 6.1 Empirically Tested `/tmp/stage2_latest` (`zed/selfhost/stage1_driver/`) vs `zedc_full/` vs `zedc/`

| Target / Flag | `stage1_driver` (`cli_post_retire.zed` + `main.zed`, empirically probed) | `zedc_full` (`target_types.zed` + `target_dispatch.zed` + `target_emit_hw.zed`) | `zedc` pure library (`inspect_commands.zed` + `gpu_commands.zed`) | Status |
|---|---|---|---|---|
| `x86_64-unknown-linux-gnu` (default) | **WORKS** (`rc=0`, emits 816-byte ELF64) | Supported (`x64_full`) | `cpu` (`ready: true`, stale `"cranelift"`) | **Operational** |
| `aarch64-*`, `x86_64-{macos,windows}`, `wasm32-*` | `cli_post_retire.zed:39-57` accepts triple; `main.zed:171-199` **rejects** (`rc=2`: only `x86_64-unknown-linux-gnu`) | Supported via `native_build.zed:287-331` (**falls back to S0 interpreter constant folding `main() -> int = <const>`!**) | 7 release triples (`pure_zed_cmd.zed:30-56`) | Rejected in `stage1_driver`; S0-constant-only fallback in `zedc_full` |
| `--c-library` | **SILENT NO-OP BUG (`rc=0`)!** Accepted at `cli_post_retire.zed:254`, discarded in `parse_build_args`, emits normal Linux ELF executable! | **NOT accepted** (`cli_parse.zed`) | `c-library` marked `ready: false` (`inspect_commands.zed:143-147`) | **Broken / silent no-op** |
| `--backend mlir-llvm` | **SILENT NO-OP BUG (`rc=0`)!** Accepted at `cli_post_retire.zed:272`, discarded in `parse_build_args`! | Rejected (`cli_parse.zed:292-295`: only `pure-zed`) | Routed to `#routeDevice` (`gpu_commands.zed:186`) | **Broken / silent no-op** |
| `--target gpu` / `gpu-cuda` / `gpu-spirv` | **Rejected (`rc=2`)** (`unsupported target triple`) | Accepted (`target_types.zed:102-105`), **HARDCODED STUB** (`target_dispatch.zed:316-367` ignores ZIR, lowers dummy `copy(0, exit_code); ret(0)`) | `gpu` marked `ready: true` (`mlir-llvm`) | **Stubbed / unwired** |
| `--target mcu` / `mcu-cortex-m0` / `mcu-cortex-m4` / `mcu-rv32imac` | **Rejected (`rc=2`)** (`unsupported target triple`) | Accepted (`target_types.zed:109-113`), **HARDCODED STUB** (`target_emit_hw.zed:171-219` emits single `rv32AddA0`/`thumbAddR0` for every op/const, bare 52-byte ELF32 `e_phnum=0`, missing ARM Thumb bit) | `mcu` marked `ready: false` (`inspect_commands.zed:156`) | **Stubbed / unwired** |
| `--target mcu-avr8` / `riscv64-linux` | **Rejected (`rc=2`)** | **Rejected** (`unknownTarget`) | **Rejected** | **Unexposed** |
| `--target hdl` / `hdl-sv` / `hdl-firrtl` | **Rejected (`rc=2`)** (`unsupported target triple`) | Accepted (`target_types.zed:106-108`), **TOY STUB** (`target_emit_hw.zed:56-123`: 6 combinational ops only, ignores `clk`, emits illegal `64'sd-5`) | Not in 7-target matrix | **Stubbed / unwired** |
| `--target cluster` | **Rejected (`rc=2`)** (`unsupported target triple`) | **Rejected** (`unknownTarget`) | **Intentionally fail-closed** (`inspect_commands.zed:150-155`, `ready: false`, `TargetBlocker` `#buildability`) | **Intentionally fail-closed** |
| `--target c-library` | **Rejected (`rc=2`)** (`unsupported target triple`) | **Rejected** (`unknownTarget`) | **Intentionally fail-closed** (`inspect_commands.zed:143-147`, `ready: false`) | **Intentionally fail-closed** |

---

## 7. Prioritized P0 / P1 / P2 Fix Roadmap

### P0 — Compiler Miscompilations, Silent CLI Traps, & Unlinkable/Unbootable Artifacts

1. **Fix `/tmp/stage2_latest` Loop-Exit Deletion (`stage1_driver` codegen):** Restore loop exit branch generation for countdown loops (`while bit >= 0`), unblocking `zed/backend/gpu_verify/tests/error_intrinsics_tests.zed`.
2. **Fix `/tmp/stage2_latest` SysV AMD64 Mixed GP/FP Parameter ABI (`stage1_driver` codegen):** Track GP (`rdi,rsi,rdx,rcx,r8,r9`) and FP (`xmm0..xmm7`) argument indices independently in callee prologue lowering, unblocking `zed/backend/gpu_full/tests/quant_tests.zed`.
3. **Fail Closed on Unimplemented CLI Flags (`zed/selfhost/stage1_driver/cli_post_retire.zed:254, 272`):** Stop silently accepting and discarding `--c-library` and `--backend mlir-llvm`; return explicit exit-2 `TargetBlocker` errors until wired.
4. **Eliminate Hardcoded Stubs in `zed/selfhost/zedc_full/{target_dispatch.zed:316-367, target_emit_hw.zed:56-219}`:** Either wire actual ZIR lowering to `zed/backend/{gpu_full,hdl,mcu_*}` or fail closed with `#unsupportedCombination` / `TargetBlocker` instead of emitting dummy GPU/MCU/HDL artifacts that pass `bytes.len > 0` tests.
5. **Fix C-Library ABI & Link Breakage (`codegen/ffi_export/`, `zedc/abi_and_proof/`, `stage1_driver/rt_shim.c`):**
   - Align `emit_wrapper.zed:352` (`<pfx>__impl_<zed_name>`) and `c_lib_bridge.zed:262` (`<pfx>__impl_<c_symbol>`).
   - Rewrite `c_lib_bridge.zed` to marshal directly to `stage1_driver`'s native unboxed SysV ABI + `rt_shim.c` `S1Str`/`S1RcHdr` (or add a thin C-export runtime adapter in `rt_shim.c`), wire `opts` and `atom_ids`, and implement `#dlPackReadOnlyTensor` return.
   - Unify `<pfx>_str` (`const char *` vs `const uint8_t *`) across `codegen/ffi_export/header.zed:105` and `zedc/abi_and_proof/{bindings_abi.zed:330, c_spec_types.zed:56}`.
   - Fix `zedc/abi_and_proof/bindings_abi.zed:223-233, 335-369` (real aligned `sizeof` calculation, emit `_result`/`_opts`/`_result_tag` definitions, or delegate to `codegen/c_abi/layout.zed` + `codegen/ffi_export/header.zed`).
6. **Fix `zed/backend/hdl_full/sdf_sv_emit.zed` (`lines 78-237`):** Either rewrite `emit_systemverilog`/`emit_firrtl` to actually reset/write FIFOs, index by channel ID, arbitrate conflicts, and emit valid FIRRTL, or deprecate `hdl_full` in favor of the synthesizable `zed/backend/hdl/verilog.zed`.
7. **Fix `zed/backend/mcu_full/rv64_regalloc.zed:41, 49, 174, 193`:** Align callee-saved register allocation (`s0..s11`) with prologue/epilogue save/restore slots so caller `s1` is never clobbered.
8. **Fix MCU ISA Guards & Boot Startup (`mcu_cortex_m/linker.zed`, `mcu_rv32/elf_static_link.zed`, `mcu_avr8/linker.zed`):**
   - Enforce ARMv6-M instruction whitelist on Cortex-M0+ (`rp2040`, `samd21`) and ATtiny85 ISA whitelist on `mcu_avr8`.
   - Fix RP2040 `boot2` 256-byte offset, Cortex-M VTOR power-of-2 alignment (`elf_vector_link.zed:346, 358`), `EF_ARM_ABI_FLOAT_SOFT` for FPU-less targets, `EF_RISCV_RVE` on `ch32v003`, unsigned `BGEU` + `.data` LMA->VMA copy in RV32 `_start`, and AVR8 CRT0 (`SPL`/`SPH`, `r1=0`, `.data`/`.bss`).

### P1 — Strict RC Leak, Broken Test, Spec/ISA Drift, & Verifier Soundness

1. **Fix `/tmp/stage2_latest` Perceus RC Inlining Leak (`stage1_driver`):** Emit missing RC drops for borrowed/inlined call arguments on the success branch of `else #atom -> @sentinel` (`hdl/tests/pipeline_tests.zed:56`), restoring 0-leak strict pass (`g_s1_live_objects == 0`).
2. **Fix `zed/backend/mcu/tests/layout_emit_tests.zed`:** Add explicit `import codegen.{...};` (and update stale `prelude = "emit"` doc comment) so `/tmp/stage2_latest check` passes 113/113 across `zed/backend/`.
3. **Fix Multi-Module `/tmp/stage2_latest test` Loader (`zed/selfhost/stage1_driver/main.zed:269`):** Use `load_workspace_from_disk` instead of single-file `read_source_file`, and migrate `mcu_rv32/tests.zed` from legacy `test { 0 -> ... }` to standard `test "name" { ... }`.
4. **Fix DLPack v1.1 `DLDataTypeCode` Enum Collision (`zed/backend/gpu_full/dlpack.zed:28-31`):** Remap FP4/FP6 codes to official `15/16/17` (`kDLFloat6_e2m3fn`, `kDLFloat6_e3m2fn`, `kDLFloat4_e2m1fn`).
5. **Fix GPU Verifier Soundness & Emitter Bugs:**
   - `gpu_full/kernel_verify.zed`: Require `OpCapability`, track divergent `OpReturn` before `OpControlBarrier`, check barrier scope/memory operands, handle `OpFunctionCall`/`OpSpecConstant`/`OpDecorateId`.
   - `gpu_full/ptx_cuda_verify.zed:418`: Accept all valid `sm_<arch>` targets, check `.version`/`.address_size`.
   - `gpu_full/spirv_emit.zed` & `cuda_ozaki_emit.zed`: Add `memoryBarrierShared()`, prevent 32-bit `int acc` overflow at large `K`, enforce `#smemLimitExceeded`.
   - `gpu_full/tensor_tile_swizzle.zed:333-404`: Rewrite broken PTX/SPIR-V GEMM stubs to valid, load/store-complete code.
   - `gpu_verify.zed:70, 105-126`, `approx_quant.zed:52-55`, `ozaki_ii.zed:94-101`: Eliminate 3-way SKU drift (reject `sku=5 Unverified` for INT8) and fix `gpu_verify/intrinsics.zed:74-103` target-name cross-contamination.
6. **Unify `mcu_rv32/{linker,elf_static_link}.zed` Board Maps & Complete Missing MCU Opcodes:** Reconcile `ch32v003`/`rp2350`/`esp32c3` Flash/SRAM addresses; add missing Cortex-M (`LDR/STR` SP/byte/halfword, `BLX`, `CPSID/E`, `DSB/ISB`), RV32C + `R_RISCV_PCREL_*`/`CALL` relocs, and AVR8 (`LD`/`ST`/`LDD`/`STD`, `ADIW`/`SBIW`, `MOVW`, `LPM Rd, Z+`, `ELPM`).
7. **Fix `mlir_llvm` Spec & ABI Bugs:** Align `runtime_rc.zed` with `rt_shim.c` `S1RcHdr`, fix `targets.zed:314` off-by-one (`pass_kind == 10`), emit hex `f64` constants in `llvm_text.zed:244`, and fix `pmull64` return type (`i128`) in `intrinsics.zed:201`.

### P2 — Completeness & Hygiene

1. **Executable `PortCaps = []` Enforcement:** Migrate doc-comment-only `PortCaps = []` annotations across all 113 `zed/backend/` files (plus add comments to the 8 missing test files) to checked capability declarations once enforced by the frontend.
2. **Real Semantic Tests in `zedc_full/tests/target_dispatch_tests.zed`:** Replace `a.bytes.len > 0` smoke checks with disassembly/parse/verification checks (e.g., `spirv-val`, `verilator`/`yosys`, `llvm-objdump`, `cc -std=c11 -fsyntax-only` on emitted headers).
3. **Update `zed/selfhost/zedc/inspect_commands.zed:137-159`:** Replace stale Rust-era default backend strings (`"cranelift"`, `"wami"`, `"mlir-llvm"`, `"llvm"`) with accurate pure-Zed backend readiness metadata.
