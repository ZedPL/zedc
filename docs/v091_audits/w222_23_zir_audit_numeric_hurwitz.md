# Wave 222 Audit (w222_23): ZIR & Low-ZIR Codegen Audit for Numeric, Hurwitz, AD, FFT, Matrix, and Fusion Benchmarks

- **Task ID**: `w222_23_zir_lowzir_audit_bench_numeric`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Repository Baseline (`ZedPL/zedc`)**: `origin/main` (`1375f5a`)
- **Benchmark Corpus (`ZedPL/zed-benchmarks`)**: 22 numeric, Hurwitz algebra, automatic differentiation (AD), FFT/DSP, dense/sparse linear algebra, fusion, exact `BigInt`/`rat`, and quantized ML benchmarks (`zed-impl` directory is absent in `ZedPL/zed-benchmarks`; all audited implementations reside under `benchmarks/*/zed/` and `benchmarks/lang_suite/*/`).
- **Method**: Ran `s1_v25 check` and `s1_v25 emit-obj` on all 22 benchmark entry points (plus per-module isolation on `hurwitz_ad_shootout/zed/`), disassembled all 21 emitted ELF64 objects with `objdump -dr`, mapped backedges (`hdr..backedge`) to separate hot inner-loop calls from post-loop exit boxing and cold `s1_int_*` overflow stubs, and cross-referenced findings directly against `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

---

## Executive Summary

| Gate / Category | Result | Key Findings |
|---|---|---|
| `s1_v25 check` | **22 / 22 PASS** | Zero front-end/typecheck errors across all 22 benchmarks. |
| `s1_v25 emit-obj` | **21 / 22 PASS, 1 FAIL** | **P0**: `hurwitz_ad_shootout/zed/{main,w2_quat_vjp,w3_oct_grad,w4_hurwitz_hvp}.zed` fail with `backend error: invalid Low-ZIR for quantize_f64` / `fmt_hex14_rec`. |
| Hurwitz Scalarization | **1 PASS, 1 P1 MISS** | `hurwitz_quat_rotate::run_poses_loop` scalarizes cleanly (`0` `s1_alg_*` in inner loop), but `lang_suite/hurwitz_ad_grad::bench_hurwitz_ad_grad` keeps **3 `s1_box_alloc`**, **7 `s1_alg_*`/`s1_linalg_*`**, and **14 `s1_rc_drop`** inside the hot loop because `ir_opt_hurwitz_scalarize.zed:55` omits `s1_alg_im_vec`. |
| Loop Fusion / Deforestation | **0 / 3 FUSED (P1)** | All 3 `fusion_*` benchmarks materialize intermediate arrays (`s1_arr_empty`+`s1_arr_push_rc` or `s1_heap_alloc`+`s1_arr_from_words_rc`) with in-loop `s1_rc_drop`. `ir_opt_stream_fuse.zed` and `ir_opt_v11_loop_fusion_scev.zed` are unwired (`0` call sites in `ir_opt_pipeline.zed`). |
| BCE / FFT / Matmul / Sparse | **P1 SYSTEMIC** | **7 implemented numeric/fusion/BCE passes** in `zed/selfhost/stage1_driver/` have **0** external call sites in `ir_opt_pipeline.zed`, leaving up to 22 `s1_arr_get_checked` and 10 `s1_arr_set_checked_rc` calls inside inner numeric loops. |
| Constant `rat` LICM & RC | **P2 MISS** | `lang_suite/exact_bigint_rat::bench_exact_bigint_rat` executes **36 `s1_rat_from_str`** and **52 `s1_rc_drop`** calls for a 100% loop-invariant rational expression (`rat_step_bonus`). |

---

## 1. Full 22-Benchmark Compile & Emit Matrix

| # | Benchmark | Source Path (`zed-benchmarks`) | `check` | `emit-obj` | Object Size | Hot-Loop Audit Status |
|---|---|---|---|---|---|---|
| 1 | `hurwitz_ad_shootout` | `benchmarks/hurwitz_ad_shootout/zed/main.zed` | PASS | **FAIL** | — | **P0**: `backend error: invalid Low-ZIR for quantize_f64` |
| 2 | `lang_suite/hurwitz_ad_grad` | `benchmarks/lang_suite/hurwitz_ad_grad/hurwitz_ad_grad.zed` | PASS | PASS | 10,192 B | **P1**: Unscalarized Hurwitz (`3 s1_box_alloc`, `7 s1_alg_*`, `14 s1_rc_drop` in loop) |
| 3 | `hurwitz_quat_rotate` | `benchmarks/hurwitz_quat_rotate/zed/main.zed` | PASS | PASS | 21,312 B | **CLEAN**: Inner loop `0x1850..0x2616` has `0` `s1_alg_*`, `0` `s1_box_alloc`, `0` `s1_rc_drop` |
| 4 | `fusion_range_squares` | `benchmarks/fusion_range_squares/zed/main.zed` | PASS | PASS | 18,248 B | **P1**: Missed fusion (`s1_arr_empty:1`, `s1_arr_push_rc:2`, `s1_rc_drop:2`) |
| 5 | `fusion_pipeline_3stage` | `benchmarks/fusion_pipeline_3stage/zed/main.zed` | PASS | PASS | 29,744 B | **P1**: Missed 3-stage fusion (`s1_heap_alloc:1`, `s1_arr_from_words_rc:2`, `s1_arr_push_rc:4`, `s1_rc_drop:6`) |
| 6 | `fusion_horizontal_fanout` | `benchmarks/fusion_horizontal_fanout/zed/main.zed` | PASS | PASS | 23,704 B | **P1**: Missed horizontal fusion (`s1_heap_alloc:1`, `s1_arr_from_words_rc:2`, `s1_arr_get_unchecked:6`, `s1_rc_drop:4`) |
| 7 | `fft_radix2` | `benchmarks/fft_radix2/zed/main.zed` | PASS | PASS | 58,048 B | **P1**: Checked array ops in `butterfly_block` (`6 get_checked`, `4 set_checked_rc`) |
| 8 | `fft_dsp_shootout` | `benchmarks/fft_dsp_shootout/zed/main.zed` | PASS | PASS | 61,912 B | **P1**: Checked array ops in `split_radix_stage` (`12 get_checked`, `8 set_checked_rc`) |
| 9 | `linalg_dense_matmul` | `benchmarks/linalg_dense_matmul/zed/main.zed` | PASS | PASS | 58,896 B | **P1**: `dot2x8_panel` has `16 s1_arr_get_checked` + `2 s1_box_alloc` in loop |
| 10 | `sparse_cg_solver` | `benchmarks/sparse_cg_solver/zed/main.zed` | PASS | PASS | 116,392 B | **P1**: `csr_spmv_dot_tco` (`22 get_checked`, `2 set_checked_rc`, `8 s1_rc_drop`), `cg_update_xr_tco` (`20`/`10`, `1 s1_box_alloc`) |
| 11 | `spectral_norm` | `benchmarks/spectral_norm/zed/main.zed` | PASS | PASS | 38,168 B | **P2**: `flush16` (`16 s1_arr_push_rc`), `power_loop` (`8 s1_arr_empty`, `5 s1_rc_drop`) |
| 12 | `nbody` | `benchmarks/nbody/zed/main.zed` | PASS | PASS | 31,792 B | **P2**: Inner pair loop `0x2930..0x3cde` clean (`0` calls); outer block `0x3d3a..0x401c` has `6 s1_box_alloc`, `2 s1_rc_drop` |
| 13 | `ad_grad_rosenbrock` | `benchmarks/ad_grad_rosenbrock/zed/main.zed` | PASS | PASS | 23,376 B | **P2**: `rosen_step` (`1 get_checked`, `2 set_checked_rc`); `rosen_eval_summary` (`1 s1_box_alloc`, `2 get_checked`) |
| 14 | `lang_suite/exact_bigint_rat` | `benchmarks/lang_suite/exact_bigint_rat/exact_bigint_rat.zed` | PASS | PASS | 37,240 B | **P2**: `bench_exact_bigint_rat` (`36 s1_rat_from_str`, `52 s1_rc_drop` for constant `rat`) |
| 15 | `bigint_exact_math` | `benchmarks/bigint_exact_math/zed/main.zed` | PASS | PASS | 44,584 B | Expected `BigInt` runtime calls; formatting in `run_bench` only |
| 16 | `float16_quant_gemv` | `benchmarks/float16_quant_gemv/zed/main.zed` | PASS | PASS | 27,424 B | **P2**: `run_gemv` (`4 s1_arr_get_checked`, `5 s1_int_to_lowfloat`) |
| 17 | `ml_llama_q4_gemv` | `benchmarks/ml_llama_q4_gemv/zed/main.zed` | PASS | PASS | 59,928 B | **P2**: `gemv_q4_q8` (`5 s1_arr_get_checked`, `1 s1_arr_push_rc`), `rms_norm` (`5 get_checked`, `2 push_rc`) |
| 18 | `ml_torch_autograd` | `benchmarks/ml_torch_autograd/zed/main.zed` | PASS | PASS | 61,304 B | **P2**: `linear_dw`/`linear_dx` (`2 get_checked`, `1 push_rc`), `zed_main` (`14 get_checked`, `15 push_rc`, `49 s1_rc_drop`) |
| 19 | `ml_jax_vmap_scan` | `benchmarks/ml_jax_vmap_scan/zed/main.zed` | PASS | PASS | 43,920 B | **P2**: `run_ssm_kinematics` (`6 get_checked`, `1 set_checked_rc`, `1 s1_box_alloc`, `6 s1_rc_drop`) |
| 20 | `ml_pushdown_shootout` | `benchmarks/ml_pushdown_shootout/zed/main.zed` | PASS | PASS | 81,744 B | **P1/P2**: `q4k_row_dot` (`9 get_checked`), `run_w2_fused_mlp_vjp` (`14 get_checked`, `4 set_checked_rc`, `28 s1_rc_drop`) |
| 21 | `mandelbrot` | `benchmarks/mandelbrot/zed/main.zed` | PASS | PASS | 49,240 B | **CLEAN**: `mandel_single`/`mandel_pair` have `0` heap/RC/checked-arr calls (cold `s1_int_*` overflow stubs only) |
| 22 | `fixed_point_units_physics` | `benchmarks/fixed_point_units_physics/zed/main.zed` | PASS | PASS | 20,896 B | **CLEAN**: `run_simulation` has `0` heap/RC/checked-arr calls |

---

## 2. Detailed Engineering Findings

### Finding P0-1: `backend error: invalid Low-ZIR` on `hurwitz_ad_shootout` (AD + `quantize_f64` / `fmt_hex14_rec`)

- **Severity**: **P0 (Hard Codegen Failure)**
- **Affected Benchmarks**: `benchmarks/hurwitz_ad_shootout/zed/main.zed` and its AD workload modules.
- **Per-Module Isolation Results under `s1_v25 emit-obj`**:
  - `util.zed`: **PASS** (`10,368` B)
  - `w1_complex_jvp.zed`: **PASS** (`21,576` B)
  - `chart_svg.zed`: **PASS** (`49,448` B)
  - `neg_controls.zed`: **PASS** (`17,944` B)
  - `w2_quat_vjp.zed`: **FAIL** — `backend error: invalid Low-ZIR for fmt_hex14_rec`
  - `w3_oct_grad.zed`: **FAIL** — `backend error: invalid Low-ZIR for quantize_f64`
  - `w4_hurwitz_hvp.zed`: **FAIL** — `backend error: invalid Low-ZIR for fmt_hex14_rec`
  - `main.zed`: **FAIL** — `backend error: invalid Low-ZIR for quantize_f64`
- **Root Cause**:
  1. `zed/backend/x64_full/verify_unit.zed:105` rejects a unit with `invalid Low-ZIR for <sig.name>` whenever `ir_validate` fails on a lowered function.
  2. In `zedc` `origin/main`, commit `ac70eab` fixed two interacting defects:
     - `zed/backend/x64_full/lower_clever_helpers.zed:114-131` (`bi_val_avail_at`): cross-segment `is_bi_rc_guard` and checked-int availability across BigInt segments.
     - `zed/selfhost/stage1_driver/lower_ad_sym_alg.zed:55` (`sym_lift_num_lit`) and `:352` (`sym_const_f64_ast_impl`): replaced `num.float.f64_from_bits` with `lower_rat_f64.i64_bits_to_f64` to avoid BigInt-tagging negative `i64` IEEE-754 float bit patterns during symbolic AD lowering.
  3. The shipped `s1_v25` compiler binary predates `ac70eab` (or was bootstrapped before those fixes landed), so compiling any module with reverse-mode AD `grad(...)` containing negative float literals poisons the Low-ZIR verification of co-compiled helper functions (`quantize_f64`, `fmt_hex14_rec`, or `trunc_i`).
- **Verified Minimal 12-Line Standalone Reproducer**:
  ```zed
  //! Minimal 12-line reproducer: `s1_v25 check` passes (rc=0); `s1_v25 emit-obj` fails (rc=1)
  //! with `backend error: invalid Low-ZIR for quantize_f64`.
  quantize_f64(v: f64) -> int {
      scaled = v * 1000000.0;
      if scaled >= 0.0 {
          trunc(scaled + 0.5) else #notFinite -> @sentinel 0
      } else {
          trunc(scaled - 0.5) else #notFinite -> @sentinel 0
      }
  }

  local f_neg(x: f64, y: f64) -> f64 = -1.5 * x * x + 0.25 * x * y - 0.75 * y * y;

  main(m: MainArgs) {
      g = grad(f_neg, 1.25, -0.5);
      q = quantize_f64(g[0] + g[1]);
      m.stdout <- "${q}\n";
  }
  ```
  - Observed `s1_v25 check`: `ok: functions=3 structs=0 consts=0 blocks=20 insts=154 cryptosafe=0 main=true` (`rc=0`).
  - Observed `s1_v25 emit-obj`: `backend error: invalid Low-ZIR for quantize_f64` (`rc=1`).
- **Recommended Action**: Re-bootstrap `s1_v25` (to `s1_v26+`) from `origin/main` including `ac70eab`, and add the 12-line reproducer above as an end-to-end `emit-obj` regression test alongside `audit_63h_quantize_f64_trunc_sentinel_low_zir_rtg_tests.zed`.

---

### Finding P1-1: Hot-Loop Hurwitz Boxing & RC Churn in `lang_suite/hurwitz_ad_grad` (`s1_alg_im_vec` Missing from Scalarizer)

- **Severity**: **P1 (Severe Hot-Loop Boxing & RC Regression)**
- **Affected Symbol**: `zed$entry$bench_hurwitz_ad_grad` (`benchmarks/lang_suite/hurwitz_ad_grad/hurwitz_ad_grad.zed:69-114`, 583 insns, loop span `0x7d0..0x11f9`).
- **Measured Hot-Loop Calls (per iteration)**:
  - `s1_box_alloc`: **3** (allocates boxed `quat` structs for `q_cur`, `q_unit`, `pv` on every step)
  - `s1_alg_binary`: **3** (Hamilton `alg_mul` calls)
  - `s1_alg_unary`: **1** (`conj`)
  - `s1_alg_im_vec`: **2** (`im(q_next)` at line 90, `im(rot)` at line 101 — each allocates a 3-element `f64` array!)
  - `s1_alg_re_f64`: **1** (`re(q_next)` at line 94)
  - `s1_linalg_norm_sq`: **1** (`normSq(q_next)` at line 88)
  - `s1_arr_get_unchecked`: **5** (reading `iq[0..2]` and `ir[0..1]`)
  - `s1_rc_drop`: **14** (dropping all temporary boxed quaternions and imaginary vectors every iteration)
- **Contrast with `hurwitz_quat_rotate::run_poses_loop`**:
  - `zed$entry$run_poses_loop` (617 insns, inner loop `0x1850..0x2616`) has **0 `s1_box_alloc`**, **0 `s1_alg_*`**, and **0 `s1_rc_drop`** inside the loop (its single `s1_box_alloc` at `0x2655` is post-loop return-tuple boxing after `0x2647`).
- **Exact Root Cause**:
  - `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:407` wires `optimize_hurwitz_scalarize_fn` (pass `#38`).
  - `zed/selfhost/stage1_driver/lower_num_alg.zed:147` lowers `im(q)` on quaternion/octonion values to the runtime helper `"s1_alg_im_vec"`.
  - However, `zed/selfhost/stage1_driver/ir_opt_hurwitz_scalarize.zed:47-60` (`resolve_syms`) ONLY registers `s_im: ext_id(exts, fc, "s1_alg_im_cf")` (complex scalar imaginary part) and **omits `"s1_alg_im_vec"` completely**.
  - Because `s1_alg_im_vec` is unrecognized, `ir_opt_hurwitz_scalarize` classifies `q_next` and `rot` as escaping to an unknown external call and fails closed for the entire connected quaternion subgraph.
- **Recommended Action**: Add `s_im_vec: ext_id(exts, fc, "s1_alg_im_vec")` to `HsAlgSyms` in `ir_opt_hurwitz_scalarize.zed:47-60`, and when all uses of `s1_alg_im_vec(q)` are constant-index `s1_arr_get_unchecked`/`s1_arr_get_checked` (plus `.len` checks `0 < d - 1` and `s1_rc_drop`), rewrite `im(q)[k]` directly to the scalarized component `q_{k+1}` with zero array allocation.

---

### Finding P1-2: Missed Loop Fusion / Deforestation Across All 3 `fusion_*` Benchmarks

- **Severity**: **P1 (Missed Zero-Allocation Deforestation)**
- **Affected Benchmarks & Measured In-Loop Calls**:
  1. `fusion_range_squares::pipeline_range` (`benchmarks/fusion_range_squares/zed/main.zed:71`, 334 insns, loop `0xea1..0x136a`):
     - `gen_squares` and `sum_all` are inlined, but the intermediate `[int]` array is still materialized: `s1_arr_empty:1`, `s1_arr_push_rc:2`, `s1_arr_get_unchecked:2`, `s1_rc_drop:2`.
  2. `fusion_pipeline_3stage::pipeline_3stage` (`benchmarks/fusion_pipeline_3stage/zed/main.zed:85`, 522 insns, loop `0x1550..0x1c9e`):
     - Both intermediate arrays (`scale_up` and `keep_even`) are materialized: `s1_heap_alloc:1`, `s1_arr_from_words_rc:2`, `s1_arr_empty:4`, `s1_arr_push_rc:4`, `s1_arr_get_unchecked:6`, `s1_rc_drop:6`.
  3. `fusion_horizontal_fanout::pipeline_horiz` (`benchmarks/fusion_horizontal_fanout/zed/main.zed:87-90`, 383 insns, loop `0x1320..0x1889`):
     - `produce(xs)` allocates the full array and is traversed twice (`sum_all` + `max_all`): `s1_heap_alloc:1`, `s1_arr_from_words_rc:2`, `s1_arr_empty:2`, `s1_arr_get_unchecked:6`, `s1_rc_drop:4`.
- **Exact Root Cause**:
  1. The only deforestation pass wired into `zed/selfhost/stage1_driver/ir_opt_pipeline.zed` is `ir_opt_v7_deforest.zed` (invoked via `ir_opt_v7_stream_switch.zed:15`, pass `#25` at `ir_opt_pipeline.zed:400`).
  2. `ir_opt_v7_deforest.zed:2` ONLY matches single-consumer `s1_arr_empty` + `s1_arr_push_rc` loops — it cannot match presized comprehensions (`for x in xs { ... }`, which lower to `s1_heap_alloc` + direct stores + `s1_arr_from_words_rc`), nor multi-consumer horizontal fan-out (`pipeline_horiz`), nor `gen_squares`'s `r = i mod 1021` loop (rejected by `is_pure` / modulo checks or post-inlining pass ordering).
  3. The newer passes explicitly designed to handle these cases — `zed/selfhost/stage1_driver/ir_opt_stream_fuse.zed` (`optimize_stream_fuse_fn:450`, which supports presized `s1_heap_alloc` + `s1_arr_from_words_rc` and up to 4 fixed-point rounds for `build -> map -> fold` chains) and `zed/selfhost/stage1_driver/ir_opt_v11_loop_fusion_scev.zed` (`optimize_v11_loop_fusion_scev_fn:217`) — have **0 call sites** in `ir_opt_pipeline.zed` (completely unwired).
- **Recommended Action**: Wire `optimize_stream_fuse_fn` and `optimize_v11_loop_fusion_scev_fn` into `ir_opt_pipeline.zed` *after* `optimize_pgo_inline_workspace` (line 453) so cross-function pipelines (`sum_all(keep_even(scale_up(xs)))`) are fused after inlining exposes producer and consumer in the same `IrFunc`. Extend horizontal multi-consumer fusion for `pipeline_horiz`.

---

### Finding P1-3: 7 Implemented Numeric/BCE/Fusion Passes Are Unwired from `ir_opt_pipeline.zed`, Leaving Checked Array Calls & Boxing in Hot Numeric Loops

- **Severity**: **P1 (Systemic Pipeline Gap)**
- **Unwired Pass Inventory in `zed/selfhost/stage1_driver/`** (verified `0` external imports/callers outside their own defining module and tests):
  1. `ir_opt_stream_fuse.zed:450` (`optimize_stream_fuse_fn`)
  2. `ir_opt_v11_loop_fusion_scev.zed:217` (`optimize_v11_loop_fusion_scev_fn`)
  3. `ir_opt_fft_butterfly.zed:414` (`optimize_fft_butterfly_fn`)
  4. `ir_opt_matmul_reg_jam.zed:414` (`optimize_matmul_reg_jam_with_stats`)
  5. `ir_opt_iv_nonneg_bce.zed:338` (`optimize_iv_nonneg_bce_fn_ext`)
  6. `ir_opt_v11_dense_tensor_bce_licm.zed:382` (`optimize_v11_dense_tensor_bce_licm_fn`)
  7. `ir_opt_nbody_outer_licm.zed:450` (`optimize_nbody_outer_licm_fn`)
- **Direct Codegen Impact Measured in Emitted x86-64 Disassembly**:

| Benchmark | Hot Kernel Function | In-Loop `s1_arr_get_checked` | In-Loop `s1_arr_set_checked_rc` | In-Loop `s1_box_alloc` | In-Loop `s1_rc_drop` | Unwired Pass Targeting Kernel |
|---|---|---:|---:|---:|---:|---|
| `fft_dsp_shootout` | `split_radix_stage` (1,776 insns) | **12** | **8** | 0 | 0 | `ir_opt_fft_butterfly`, `ir_opt_iv_nonneg_bce` |
| `fft_dsp_shootout` | `stencil_step` (493 insns) | **5** | **1** | 0 | 0 | `ir_opt_iv_nonneg_bce`, `ir_opt_v11_dense_tensor_bce_licm` |
| `fft_radix2` | `butterfly_block` (993 insns) | **6** | **4** | 0 | 0 | `ir_opt_fft_butterfly`, `ir_opt_iv_nonneg_bce` |
| `fft_radix2` | `bit_reverse_permute` (610 insns) | **4** | **4** | 0 | 0 | `ir_opt_iv_nonneg_bce` |
| `linalg_dense_matmul` | `dot2x8_panel` (1,184 insns) | **16** | 0 | **2** (`0x381c`, `0x3ea8`) | 0 | `ir_opt_matmul_reg_jam`, `ir_opt_v11_dense_tensor_bce_licm` |
| `sparse_cg_solver` | `csr_spmv_dot_tco` (2,987 insns) | **22** | **2** | 0 | **8** | `ir_opt_iv_nonneg_bce`, `ir_opt_v11_dense_tensor_bce_licm` |
| `sparse_cg_solver` | `cg_update_xr_tco` (2,891 insns) | **20** | **10** | **1** | **4** | `ir_opt_iv_nonneg_bce` |
| `sparse_cg_solver` | `xpay_tco` (1,300 insns) | **10** | **5** | 0 | **1** | `ir_opt_iv_nonneg_bce` |
| `ml_pushdown_shootout` | `q4k_row_dot` (626 insns) | **9** | 0 | 0 | 0 | `ir_opt_iv_nonneg_bce`, `ir_opt_v11_dense_tensor_bce_licm` |
| `ml_pushdown_shootout` | `run_w2_fused_mlp_vjp` (2,850 insns) | **14** | **4** | 0 | **28** | `ir_opt_v11_dense_tensor_bce_licm`, `ir_opt_stream_fuse` |
| `ml_llama_q4_gemv` | `gemv_q4_q8` (629 insns) | **5** | 0 | 0 | 0 | `ir_opt_iv_nonneg_bce` |
| `float16_quant_gemv` | `run_gemv` (677 insns) | **4** | 0 | 0 | 0 | `ir_opt_iv_nonneg_bce` |
| `ad_grad_rosenbrock` | `rosen_step` (298 insns) | **1** | **2** | 0 | 0 | `ir_opt_iv_nonneg_bce` |

- **Recommended Action**: Wire these 7 already-implemented, `ir_validate`-gated passes into `ir_opt_pipeline.zed` under a verified post-inlining stage, and add a CI assertion verifying that every `ir_opt_*.zed` pass in `zed/selfhost/stage1_driver/` is either invoked by `ir_opt_pipeline.zed` or explicitly marked experimental.

---

### Finding P2-1: Missed Constant `rat` LICM & Redundant RC Churn in `lang_suite/exact_bigint_rat`

- **Severity**: **P2 (Redundant Heap Allocation & RC Ops in Hot Loop)**
- **Affected Symbol**: `zed$entry$bench_exact_bigint_rat` (`benchmarks/lang_suite/exact_bigint_rat/exact_bigint_rat.zed:42-61`, 1,545 insns).
- **Measured Calls Inside Loops**:
  - `s1_rat_from_str`: **36** (18 inside loop 1 `0x1810..0x2256`, 18 inside loop 2 `0x259b..0x2e85`)
  - `s1_rat_cmp`: **10**, `s1_rat_div`: **8**, `s1_rat_add`: **6**, `s1_rat_mul`: **2**
  - `s1_rc_drop`: **52** (26 inside loop 2 `0x259b..0x2e85` + 26 post-loop `0x2371..0x24c6`)
- **Exact Root Cause**:
  1. `rat_step_bonus` (`exact_bigint_rat.zed:46-49`) evaluates `r2 = (1r + rat_div(1r, 2r) + rat_div(1r, 3r)) * rat_div(3r, 4r) + rat_div(1r, 5r)`, which is 100% loop-invariant (`63/40 > 1r`).
  2. `ir_opt_licm_rat.zed` IS wired via `ir_opt_licm_arr.zed:32` (pass `#14` at `ir_opt_pipeline.zed:389`), **but** pass `#14` runs *before* `optimize_pgo_inline_workspace` (`ir_opt_pipeline.zed:453`) inlines `rat_step_bonus` into `bench_exact_bigint_rat`.
  3. Furthermore, each `rat_div(a, b)` expands to a diamond `if b != 0r { a / b } else { 0r }` (`exact_bigint_rat.zed:43`), preventing single-block `s1_rat_from_str` hoisting without constant-folding `b != 0r` first.
- **Recommended Action**: Run `optimize_rat_licm_fn` again in the post-inlining optimization pass (after `optimize_pgo_inline_workspace` and SCCP/CFG simplification), and fold constant `s1_rat_cmp(const_rat_a, const_rat_b)` in `ir_opt_sccp.zed` so `rat_div(1r, 2r)` collapses to a single preheader constant `rat`.

---

### Finding P2-2: Outer-Loop Struct Boxing in `nbody::advance_n` & Temporary Array Allocations in `spectral_norm`

- **Severity**: **P2 (Outer-Loop Heap Allocation & RC)**
- **`nbody::advance_n`** (`benchmarks/nbody/zed/main.zed`, 1,155 insns):
  - The inner pair-force physics loop (`0x2930..0x3cde`, 922 FP ops) is **completely clean** (`0` `s1_box_alloc`, `0` `s1_rc_drop`).
  - However, the outer step epilogue (`0x3d3a..0x401c`, enclosed in `0x26ab..0x4095`) executes **6 `s1_box_alloc`** (`0x3d3a`, `0x3da7`, `0x3e11`, `0x3e84`, `0x3efd`, `0x3f7b`) and **2 `s1_rc_drop`** (`0x401c`, `0x411f`). Wiring `ir_opt_nbody_outer_licm.zed:450` (currently unwired) eliminates this per-step re-boxing.
- **`spectral_norm`**:
  - `flush16` executes **16 `s1_arr_push_rc`** per call, and `power_loop` allocates **8 `s1_arr_empty`** with **5 `s1_rc_drop`** per power iteration.

---

## 3. Prioritized Remediation Roadmap

1. **P0 (Immediate)**: Re-bootstrap `s1_v25` from `origin/main` (including `ac70eab`) so `hurwitz_ad_shootout` (`w2_quat_vjp`, `w3_oct_grad`, `w4_hurwitz_hvp`, `main`) emits valid Low-ZIR; add the 12-line `quantize_f64` + `grad(f_neg, ...)` test to CI.
2. **P1 (High Impact — Hurwitz)**: Extend `ir_opt_hurwitz_scalarize.zed:47-60` to recognize `s1_alg_im_vec` + constant-index array projections so `lang_suite/hurwitz_ad_grad` reaches `0` `s1_box_alloc` / `0` `s1_alg_*` / `0` `s1_rc_drop` in its hot loop (matching `hurwitz_quat_rotate`).
3. **P1 (High Impact — Pipeline Wiring)**: Wire the 7 dead passes (`ir_opt_stream_fuse`, `ir_opt_v11_loop_fusion_scev`, `ir_opt_fft_butterfly`, `ir_opt_matmul_reg_jam`, `ir_opt_iv_nonneg_bce`, `ir_opt_v11_dense_tensor_bce_licm`, `ir_opt_nbody_outer_licm`) into `ir_opt_pipeline.zed` after `optimize_pgo_inline_workspace`.
4. **P2 (Medium Impact — `rat` LICM)**: Re-run `optimize_rat_licm_fn` post-inlining and fold constant `s1_rat_cmp` in SCCP to eliminate all 36 in-loop `s1_rat_from_str` and 52 `s1_rc_drop` calls in `lang_suite/exact_bigint_rat`.
