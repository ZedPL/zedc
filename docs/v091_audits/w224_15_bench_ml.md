# Wave 224 Audit (w224_15): C-Parity, Tensor Allocation & Low-ZIR Codegen Audit for Neural-Net, Transformer, K-Means, Decision-Tree/XGBoost, and Classifier ML Benchmarks

- **Task ID**: `w224_15_bench_audit_ml_nn_kmeans_xgb`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Repository Baseline (`ZedPL/zedc`)**: `origin/main` (`27b40723`)
- **Benchmark Corpus (`ZedPL/zed-benchmarks`)**: `main` (`c026069c`) — **7/7 ML/tensor/AD benchmarks** (`ml_llama_q4_gemv`, `ml_torch_autograd`, `ml_jax_vmap_scan`, `ml_pushdown_shootout`, `float16_quant_gemv`, `linalg_dense_matmul`, `ad_grad_rosenbrock`)
- **Companion Corpus (`ZedPL/zedc/benchmarks/c_vs_zed/`)**: **15 companion ML benchmarks** covering the benchmark families absent from `ZedPL/zed-benchmarks` — K-Means (4/4), Decision-Tree/XGBoost (2/2), SVM/Linear Classifiers (2/2), plus representative Transformer (4) and Neural-Net (3) suites.
- **Method**: Verified all 22 benchmarks through `s1_v25 check`, `s1_v25 emit-obj`, and `gcc -O3 -ffp-contract=off -lm`; disassembled all 22 emitted ELF64 objects with `objdump -d -r` separating loop-interior relocations (true non-trampoline backedges) from cold slow-path stubs; audited C-vs-Zed source parity line-by-line; and cross-referenced tensor allocation and bounds-check root causes against `zed/selfhost/stage1_driver/`.

## Executive Summary

| Audit Dimension | Result | Concrete Finding |
|---|---|---|
| Compile & Emit Gate (`22` ML benchmarks) | **22 / 22 PASS** | `s1_v25 check`, `s1_v25 emit-obj`, and `gcc -O3 -ffp-contract=off -lm` all pass across all 7 `zed-benchmarks` + 15 `zedc` ML workloads (`2` `W_REDUNDANT_BLOCK_RETURN` warnings in `transformer.zed` and `nn_train/mlp_backprop.zed`). |
| Corpus Coverage Gap (`ZedPL/zed-benchmarks`) | **P1 GAP** | `ZedPL/zed-benchmarks` contains **0** K-Means, **0** Decision-Tree/XGBoost, and **0** Logistic-Regression benchmarks. Companion `ZedPL/zedc/benchmarks/c_vs_zed/` covers K-Means (4) and XGBoost/Tree-ML (2), but **neither repository has a dedicated Logistic-Regression benchmark** (closest linear/kernel classifiers are `ml_svm_smo_rbf_kernel` and `w97_svm_pegasos`). |
| Per-Step Heap Tensor Churn (`push`-rebuilt arrays) | **P1 HIGH** | In `zed-benchmarks`, `ml_llama_q4_gemv` allocates **~33 heap arrays/decode step** (`2.564x` slower than C) and `ml_torch_autograd` allocates **23 heap arrays + 5 boxed structs/step** (`2.966x` slower than C) via `initial .out = []; out' = out.push(...)`, vs **0 heap allocs/step** (stack buffers + in-place updates) in C. By contrast, `ml_jax_vmap_scan` updates flat buffers in place and beats C (`0.887x`). |
| Quantized Tensor Footprint Bloat (`[int]` vs `uint8_t`/`int8_t`) | **P1 HIGH** | `ml_llama_q4_gemv/zed/main.zed:78,81`, `ml_pushdown_shootout/zed/w1_q4k_gemv.zed:23`, and `float16_quant_gemv/zed/main.zed:242` store 4-bit/8-bit/16-bit quantized weights and scales in `[int]` (8 B/elem) instead of packed `uint8_t`/`uint16_t` (1–2 B/elem in C), causing **4x–8x L1/L2 cache footprint bloat** (`w1_q4k_gemv` hits `26.61x` C instructions and `10,084 KB` RSS). |
| Unwired Tensor/BCE/Fusion/CoW Passes (`stage1_driver`) | **P1 SYSTEMIC** | **9 implemented ML/tensor optimization passes** in `zed/selfhost/stage1_driver/` have **0 non-test call sites** in `ir_opt_pipeline.zed` / `ir_opt_pipeline_beyond_perceus.zed` (including `ir_opt_v11_dense_tensor_bce_licm`, `ir_opt_iv_nonneg_bce`, `ir_opt_v12_avx2_fma_unroll4`, `ir_opt_v12_flat_arr_ptr_hoist`, `ir_opt_v12_loop_cow_hoist`, `ir_opt_v11_unique_field_arr_steal`). |
| Cold `@sentinel []` Array Materialization & Checked Indexing | **P2 MEDIUM** | In-place mutation helpers (`util.zed:31`, `w97_kmeans_lloyd/bench.zed:180,186`, `cnn_mnist_train.zed`) emit `s1_arr_empty` + `s1_arr_set_checked_rc` + `s1_rc_drop[_tagged]` inside hot loops. `ml_xgboost_hist_split` emits **928 `s1_rc_drop`**, **139 checked array ops** (`61` in-loop), and **197 `g_s1_bigint_active`** loads. |

## 1. Full 22-Benchmark Compile, Emit & Low-ZIR Allocation Telemetry Matrix

All 22 benchmarks were verified with `s1_v25 check`, `s1_v25 emit-obj`, `gcc -O3 -ffp-contract=off -lm`, and `objdump -d -r`.

- **Columns**: `Fns`/`Insts` = Low-ZIR totals from `s1_v25 check`; `ObjB` = emitted ELF64 `.o` size; `Alloc(Lp/Tot)` = sum of `s1_arr_empty`, `s1_arr_push_rc`, `s1_arr_from_words_rc`, `s1_arr_new`, `s1_arr_clone`, `s1_heap_alloc`, `s1_box_alloc`, `s1_box_pair_rc` (in-loop / total); `Chk(Lp/Tot)` = `s1_arr_get_checked` + `s1_arr_set_checked_rc`; `RC(Lp/Tot)` = `s1_rc_dup` + `s1_rc_drop`; `BI` = `g_s1_bigint_active`; `Box` = `s1_box_alloc` + `s1_box_pair_rc`; `Push` = `s1_arr_push_rc`.

### Tier 1: `ZedPL/zed-benchmarks` (7 / 7 ML & Tensor Benchmarks)

| # | Benchmark | Family | Fns | Insts | ObjB | Alloc(Lp/Tot) | Chk(Lp/Tot) | RC(Lp/Tot) | BI | Box | Push |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ml_llama_q4_gemv` | Transformer (Q4xQ8) | 26 | 2,603 | 59,928 | 16 / 62 | 10 / 39 | 11 / 77 | 73 | 3 | 33 |
| 2 | `ml_torch_autograd` | Neural-Net (MLP+AdamW) | 22 | 2,034 | 61,304 | 17 / 56 | 3 / 26 | 13 / 83 | 73 | 3 | 30 |
| 3 | `ml_jax_vmap_scan` | Neural-Net / SSM | 14 | 1,413 | 43,920 | 3 / 16 | 7 / 8 | 59 / 74 | 74 | 2 | 6 |
| 4 | `ml_pushdown_shootout` | Q4K + MLP VJP + Scan | 34 | 2,674 | 81,744 | 14 / 78 | 20 / 34 | 71 / 96 | 105 | 3 | 24 |
| 5 | `float16_quant_gemv` | Quantized GEMV | 20 | 986 | 27,424 | 1 / 19 | 3 / 7 | 29 / 69 | 44 | 1 | 9 |
| 6 | `linalg_dense_matmul` | Dense f64 GEMM | 20 | 2,261 | 58,896 | 23 / 44 | 9 / 30 | 75 / 94 | 127 | 3 | 17 |
| 7 | `ad_grad_rosenbrock` | Reverse-Mode AD | 12 | 866 | 23,376 | 0 / 3 | 2 / 5 | 41 / 49 | 31 | 1 | 1 |

### Tier 2: `ZedPL/zedc/benchmarks/c_vs_zed/` (15 Companion Benchmarks for Missing & Extended Families)

| # | Benchmark | Family | Fns | Insts | ObjB | Alloc(Lp/Tot) | Chk(Lp/Tot) | RC(Lp/Tot) | BI | Box | Push |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | `ml_k_means_lloyd_elkan_f64` | K-Means (Elkan) | 35 | 2,282 | 93,912 | 25 / 59 | 38 / 86 | 103 / 107 | 111 | 11 | 0 |
| 9 | `ml_kmeans_pp_hnsw_ann` | K-Means++ / HNSW | 58 | 4,143 | 160,696 | 22 / 97 | 83 / 145 | 138 / 153 | 380 | 14 | 0 |
| 10 | `ml_kmeans_pp_lloyd_simd` | K-Means++ (Lloyd) | 35 | 3,142 | 79,264 | 13 / 32 | 38 / 60 | 96 / 101 | 115 | 5 | 0 |
| 11 | `w97_kmeans_lloyd` | K-Means (Lloyd) | 24 | 2,203 | 59,328 | 11 / 52 | 14 / 79 | 130 / 145 | 58 | 1 | 9 |
| 12 | `ml_xgboost_hist_split` | Decision-Tree / XGB | 25 | 9,357 | 185,136 | 59 / 101 | 61 / 139 | 167 / 928 | 197 | 7 | 0 |
| 13 | `ml_speculative_tree_verify` | Tree Speculative Verify | 69 | 4,187 | 144,112 | 4 / 97 | 81 / 151 | 21 / 106 | 227 | 9 | 0 |
| 14 | `ml_svm_smo_rbf_kernel` | Linear/RBF Classifier | 30 | 3,043 | 67,568 | 11 / 26 | 26 / 57 | 103 / 108 | 135 | 5 | 0 |
| 15 | `w97_svm_pegasos` | Linear Classifier (SVM) | 20 | 1,860 | 37,072 | 2 / 38 | 1 / 24 | 5 / 54 | 28 | 4 | 3 |
| 16 | `transformer` | Transformer Decode | 35 | 2,000 | 85,192 | 50 / 116 | 28 / 40 | 86 / 100 | 141 | 4 | 52 |
| 17 | `transformer_attn` | Transformer Attention | 27 | 3,647 | 95,448 | 9 / 46 | 2 / 128 | 0 / 70 | 86 | 6 | 5 |
| 18 | `ml_llama3_gqa_rope_swiglu` | Transformer (Llama3) | 32 | 2,956 | 88,968 | 11 / 39 | 5 / 62 | 110 / 112 | 99 | 11 | 0 |
| 19 | `ml_microgpt_adam_train` | Transformer Train | 47 | 3,980 | 146,976 | 22 / 106 | 71 / 161 | 94 / 112 | 94 | 15 | 0 |
| 20 | `nn_train/mlp_backprop` | Neural-Net (MLP) | 31 | 2,477 | 86,560 | 51 / 89 | 78 / 120 | 101 / 106 | 82 | 4 | 50 |
| 21 | `ml_adamw_mlp_backprop_f64` | Neural-Net (AdamW) | 35 | 2,282 | 87,400 | 27 / 64 | 21 / 56 | 94 / 97 | 80 | 13 | 0 |
| 22 | `cnn_mnist_train` | Neural-Net (CNN) | 33 | 9,217 | 113,280 | 20 / 71 | 70 / 190 | 13 / 90 | 76 | 4 | 0 |

## 2. Detailed C-vs-Zed Parity & Tensor Allocation Findings

### Finding P1-1: Missing Benchmark Families in `ZedPL/zed-benchmarks` (K-Means, Decision-Tree/XGBoost, Logistic Regression)

- **Severity**: **P1 (Corpus Coverage Gap)**
- **Evidence**:
  - `zed-benchmarks/manifest.json` registers only 3 ML benchmarks (`ml_llama_q4_gemv`, `ml_torch_autograd`, `ml_jax_vmap_scan`), supplemented by `ml_pushdown_shootout`, `float16_quant_gemv`, `linalg_dense_matmul`, and `ad_grad_rosenbrock`.
  - **0 K-Means**, **0 Decision-Tree / XGBoost**, and **0 Logistic-Regression** benchmarks exist under `zed-benchmarks/benchmarks/`.
  - `ZedPL/zedc/benchmarks/c_vs_zed/` already has mature C-vs-Zed pairs for K-Means (`ml_k_means_lloyd_elkan_f64`, `ml_kmeans_pp_hnsw_ann`, `ml_kmeans_pp_lloyd_simd`, `w97_kmeans_lloyd`) and GBDT/XGBoost (`ml_xgboost_hist_split`), but **no dedicated Logistic-Regression benchmark exists in either repository**.
- **Recommended Action**: Port `w97_kmeans_lloyd` (or `ml_k_means_lloyd_elkan_f64`) and `ml_xgboost_hist_split` into `ZedPL/zed-benchmarks/benchmarks/`, and add a deterministic L2-regularized mini-batch / L-BFGS logistic-regression C-vs-Zed benchmark pair with bit-exact log-loss and FNV-1a weight checksum parity.

### Finding P1-2: Per-Step Heap Tensor Allocation Churn in `ml_llama_q4_gemv` and `ml_torch_autograd`

- **Severity**: **P1 (High — Primary Cause of 2.56x–2.97x Slowdown vs C)**
- **Affected Benchmarks**:
  - `zed-benchmarks/benchmarks/ml_llama_q4_gemv/{c/main.c, zed/main.zed}` (recorded `results/ml_benchmarks.json`: **2.564x** vs C, `138.188 ms` vs `53.892 ms`, bit-exact parity `chk=2e58920687a36ebf` at `n=120`)
  - `zed-benchmarks/benchmarks/ml_torch_autograd/{c/main.c, zed/main.zed}` (recorded `results/ml_benchmarks.json`: **2.966x** vs C, `104.297 ms` vs `35.160 ms`, bit-exact parity `chk=c2d0de7a8fd1c486` at `n=120`)
  - `zed-benchmarks/benchmarks/ml_pushdown_shootout/{c/ml_pushdown_shootout.c, zed/w2_fused_mlp_vjp.zed}` (`REPORT.md`: **7.98x** C instructions, bit-exact parity `chk=459f02930594ac` on `--test`)
  - Companion `zedc/benchmarks/c_vs_zed/transformer/transformer.zed` (`52 s1_arr_push_rc`, `50` in-loop allocs) and `zedc/benchmarks/c_vs_zed/nn_train/mlp_backprop.zed` (`50 s1_arr_push_rc`, `51` in-loop allocs)
- **Concrete Source Parity Contrast**:
  1. **`ml_llama_q4_gemv`**:
     - C (`c/main.c:136-191`) allocates weights once (`malloc` at `:22-23`) and uses fixed stack arrays (`xn[D]`, `q[D]`, `k[D]`, `v[D]`, `attn_out[D]`, `ao[D]`, `x1[D]`, `gt[H]`, `up[H]`, `act[H]`, `mo[D]`, `kv_k[KV_WIN*D]`, `kv_v[KV_WIN*D]`) — **0 heap allocations per decode step**.
     - Zed (`zed/main.zed:455-496`) allocates **~33 fresh heap arrays per decode step** via `initial .out: [f64] = []; out' = out.push(...)`: `rms_norm` (`:307-309`, x2), `quantize_q8` (`:243-261`, x4 -> 8 arrays + 4 `Q8Vec` boxes), `mk_rope_sincos` (`:187-192`, 2 arrays + tuple box), `rope_apply_tab` (`:201-212`, x2), `gemv_q4_q8` (`:271-292`, x7), `attn_step` (`:317-351`, 1 output + `N_HEADS * 2 = 8` inner-loop `sc`/`ex` arrays at `:321-339`), and 3 residual/SwiGLU loops (`:479-495`).
     - Emitted x64 confirms `zed$entry$attn_step` (`s1_arr_empty:2, s1_arr_push_rc:2, s1_rc_drop:2`), `zed$entry$rms_norm` (`s1_arr_empty:1, s1_arr_push_rc:2, s1_arr_get_checked:5`), and `zed$entry$gemv_q4_q8` (`s1_arr_push_rc:1, s1_arr_get_checked:2`) all allocate inside loops.
  2. **`ml_torch_autograd`**:
     - C (`c/main.c:73-143`) uses **100% stack scratch buffers** and updates `w, m, v` **in place** in `adamw_update` (`:73-85`) — **0 heap allocations per training step**.
     - Despite the header comment claiming `Perceus RC=1 reuse` (`zed/main.zed:6`), Zed allocates **23 fresh heap arrays + 5 boxed structs per training step**: `linear_fwd` (`:177-189`, x2), `a1`/`sig1` (`:377-383`, x2), `dl` (`:388-392`), `linear_dw` (`:195-205`, x2), `linear_db` (`:211-218`, x2), `linear_dx` (`:223-234`), `dh1` (`:399-404`), and `adamw_update` (`:248-260`, x4 -> **12 fresh `nw`/`nm`/`nv` arrays + 4 `ParamOpt` boxes**), plus `MlpState` (`:409-414`).
     - Emitted x64 confirms `zed$entry$adamw_update` executes `6 s1_arr_push_rc`, `1 s1_box_alloc`, `4 s1_rc_drop`, and `3 s1_arr_get_checked` in its hot loop.
  3. **`ml_pushdown_shootout` (`w2_fused_mlp_vjp`)**:
     - C (`ml_pushdown_shootout.c`) uses stack arrays (`MLP_D = 32`) with 0 heap allocations per token.
     - Zed allocates 4 heap arrays per token (`z`, `h` in `fwd_token` at `w2_fused_mlp_vjp.zed:38-53`; `dy_g`, `xh` in `run_w2_fused_mlp_vjp` at `:76-88`), yielding `6 s1_arr_empty`, `9 s1_arr_get_checked`, `4 s1_arr_set_checked_rc`, and `28 s1_rc_drop` inside `run_w2_fused_mlp_vjp`.
  4. **Control Comparison (`ml_jax_vmap_scan`)**:
     - `zed-benchmarks/benchmarks/ml_jax_vmap_scan/zed/main.zed:168-245` preallocates flat arrays once and updates them in place, achieving **0.887x vs C** (`10.071 ms` vs `11.350 ms`, `chk=32d0476c42db1755`) — directly proving that eliminating per-step `.push()` tensor reconstruction closes and beats the C performance gap.
- **Compiler Root Cause**:
  - `zed/selfhost/stage1_driver/ir_opt_stack_local_arr_helpers.zed:16,24-34` caps stack promotion at `#max_arr -> 64` fixed-size non-escaping arrays and rejects all E1 (returned) and E6 (loop-backedge) allocations, so any function returning a `.push()`-built `[f64]` tensor (`rms_norm`, `linear_fwd`, `adamw_update`, `fwd_token`) cannot be stack-promoted.
  - `zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed:4-10` only scalarizes **2-word** tuple/struct returns into `(rax, rdx)`, leaving 3+ field structs (`ParamOpt` 3 fields, `MlpState` 4 fields, `BoundBuf` 6 fields, `DataBuf` 6 fields) heap-boxed via `s1_box_alloc`.

### Finding P1-3: 4x–8x Quantized Tensor Memory Bloat (`[int]` vs `uint8_t`/`int8_t`/`uint16_t`)

- **Severity**: **P1 (High — Cache-Footprint & Memory-Bandwidth Parity Violation)**
- **Affected Benchmarks**:
  - `zed-benchmarks/benchmarks/ml_llama_q4_gemv/zed/main.zed:78,81` (`Q4Matrix.qs: [int]`, `Q8Vec.qs: [int]`) vs `c/main.c:13,41` (`uint8_t *qs`, `int8_t *qs`) — **8x bloat**.
  - `zed-benchmarks/benchmarks/ml_pushdown_shootout/zed/w1_q4k_gemv.zed:23` (`Q4KMatrix { sc: [int], mn: [int], qs: [int] }`) vs `c/ml_pushdown_shootout.c:69-71` (`uint8_t *sc, *mn, *qs`) — **8x bloat** (explaining `REPORT.md`'s `10,084 KB` RSS and `26.61x` instruction ratio on `w1` with `n=8192`).
  - `zed-benchmarks/benchmarks/float16_quant_gemv/zed/main.zed:242` (`scales: [int], qbytes: [int]`) vs `c/main.c:152-153` (`uint16_t *scales`, `uint8_t *qbytes`) — **4x bloat on f16 scales, 8x bloat on q4 bytes**.
- **Recommended Action**: Migrate packed quantized tensor buffers in benchmarks to `Bytes` / packed `u8` slices (or wire byte-array specialization in `stage1_driver`) so Zed matches C's 1 B/byte and 2 B/f16 memory footprint.

### Finding P1-4: 9 Implemented ML/Tensor Optimization Passes Are Unwired in `stage1_driver`

- **Severity**: **P1 (Systemic Compiler Pipeline Gap)**
- **Evidence** (verified by zero non-test imports across `zed/selfhost/stage1_driver/*.zed`):

| Unwired Pass (`zed/selfhost/stage1_driver/`) | Non-Test Call Sites | Directly Affected ML Benchmarks |
|---|---:|---|
| `ir_opt_v11_dense_tensor_bce_licm.zed` | **0** | `linalg_dense_matmul`, `ml_torch_autograd`, `cnn_mnist_train`, `ml_xgboost_hist_split`, `ml_k_means_lloyd_elkan_f64` |
| `ir_opt_iv_nonneg_bce.zed` | **0** | All 22 ML benchmarks (`774` in-loop / `1,580` total `s1_arr_get_checked` + `s1_arr_set_checked_rc` relocs) |
| `ir_opt_v11_loop_fusion_scev.zed` | **0** | `ml_llama_q4_gemv` (`rms_norm`+`quantize_q8`, `SiLU`+mul), `ml_torch_autograd` (`linear`+`SiLU`), `transformer` |
| `ir_opt_stream_fuse.zed` | **0** | `ml_llama_q4_gemv`, `ml_torch_autograd`, `nn_train/mlp_backprop` |
| `ir_opt_v12_avx2_fma_unroll4.zed` | **0** | `linalg_dense_matmul`, `ml_llama_q4_gemv`, `ml_pushdown_shootout`, `ml_kmeans_pp_lloyd_simd` |
| `ir_opt_v12_flat_arr_ptr_hoist.zed` | **0** | `ml_xgboost_hist_split` (`build_hist`: `27` checked ops, `infer_add`: `22`), `ml_k_means_lloyd_elkan_f64` |
| `ir_opt_v12_loop_cow_hoist.zed` | **0** | `w97_kmeans_lloyd`, `cnn_mnist_train`, `ml_pushdown_shootout/w2`, `ml_microgpt_adam_train` |
| `ir_opt_matmul_reg_jam.zed` | **0** | `linalg_dense_matmul`, `ml_torch_autograd`, `transformer`, `nn_train/mlp_backprop` |
| `ir_opt_v11_unique_field_arr_steal.zed` | **0** | `ml_torch_autograd` (`ParamOpt`), `ml_k_means_lloyd_elkan_f64` (`DataBuf`/`BoundBuf`), `ml_adamw_mlp_backprop_f64` |

### Finding P2-1: Companion K-Means, XGBoost & Neural-Net Hotspots (`s1_rc_drop`, `@sentinel []`, Boxed State, `g_s1_bigint_active`)

- **Severity**: **P2 (Medium — Hot-Loop Overhead in Companion `zedc` ML Benchmarks)**
- **Concrete Findings with Exact File+Line Numbers**:
  1. **Decision-Tree / XGBoost (`zedc/benchmarks/c_vs_zed/ml_xgboost_hist_split/ml_xgboost_hist_split.zed`)**:
     - Highest RC and IR footprint in the entire 22-benchmark corpus: `9,357` Low-ZIR insts, `185,136` B object, **928 `s1_rc_drop`** (`167` in-loop), **139 checked array ops** (`61` in-loop), and **197 `g_s1_bigint_active`** loads.
     - `build_hist` (`:221-285`) retains `15 s1_arr_get_checked` + `12 s1_arr_set_checked_rc` inside its histogram accumulation loop (unrolled 10-way feature bin extraction with `else #outOfBounds -> @sentinel 0` at `:189-198, 243-281`), and `infer_add` (`:553`) retains `21 s1_arr_get_checked` + `1 s1_arr_set_checked_rc`.
  2. **K-Means Family (`ml_k_means_lloyd_elkan_f64`, `ml_kmeans_pp_hnsw_ann`, `ml_kmeans_pp_lloyd_simd`, `w97_kmeans_lloyd`)**:
     - `ml_k_means_lloyd_elkan_f64.zed:332,372`: `elkan_assign` (`2 s1_box_alloc`, `6 s1_rc_drop`, `6` checked ops in-loop) and `elkan_update_centroids` (`1 s1_box_alloc`, `7 s1_rc_drop`, `11` checked ops in-loop) box `BoundBuf`/`DataBuf` (`:43-46`) across iterations.
     - `ml_kmeans_pp_hnsw_ann.zed`: **380 `g_s1_bigint_active`** loads, **14 `s1_box_alloc`**, and **145 checked array ops** (`83` in-loop across `hnsw_search_layer` and `hnsw_link_reverse`).
     - `w97_kmeans_lloyd/bench.zed:177-187`: `zero_f64_inplace` and `zero_int_inplace` write `a' = ((a.set(idx, 0.0)) else #outOfBounds -> @sentinel [])`, which causes `s1_v25` to emit `4 s1_arr_empty` + `4 s1_arr_set_checked_rc` + `4 s1_rc_drop_tagged` per unrolled zeroing loop. The identical pattern appears in `ml_pushdown_shootout/zed/util.zed:31` (`set_f` with `else { [] }`) and `cnn_mnist_train.zed` (`maxpool_conv2d_bwd`: `10 s1_arr_empty`, `10 s1_arr_set_checked_rc`, `10 s1_rc_drop_tagged`).
  3. **Linear/Kernel Classifiers (`ml_svm_smo_rbf_kernel`, `w97_svm_pegasos`)**:
     - `w97_svm_pegasos/bench.zed` is the cleanest companion classifier (`2` in-loop allocs, `1` in-loop checked op, `5` in-loop RC, `28` `g_s1_bigint_active`), whereas `ml_svm_smo_rbf_kernel.zed` retains `135` `g_s1_bigint_active` and `26` in-loop checked array ops (`train_and_eval_problem` + `get_kernel_row`).
  4. **Checker Hygiene Warnings (`W_REDUNDANT_BLOCK_RETURN`)**:
     - `zedc/benchmarks/c_vs_zed/transformer/transformer.zed:212,355` and `zedc/benchmarks/c_vs_zed/nn_train/mlp_backprop.zed:131,268` emit `W_REDUNDANT_BLOCK_RETURN` under `s1_v25 check` because trailing anonymous record literals are returned instead of dot-setting.

### Finding P2-2: `linalg_dense_matmul` Nested `[[f64]]` Row-of-Arrays vs Flat C `double*` Layout

- **Severity**: **P2 (Medium — Layout Parity & Panel-Packing Allocation Overhead)**
- **Evidence**:
  - C (`zed-benchmarks/benchmarks/linalg_dense_matmul/c/main.c:32-33,103-105`) allocates 3 flat contiguous `double*` matrices (`a`, `b`, `c`) via `calloc`.
  - Zed (`zed-benchmarks/benchmarks/linalg_dense_matmul/zed/main.zed:201-259`) constructs nested `[[f64]]` arrays-of-arrays (`fill_a_rows`, `fill_b_panels8`, `fill_b_tail_cols`) via `.push()` (`23` in-loop / `44` total allocs, `94` `s1_rc_drop`, `127` `g_s1_bigint_active`), though `dot2x8_panel` (`:277`) cleanly uses unchecked loads (`4 s1_arr_get_unchecked`, `0` allocs).

## 3. Prioritized Remediation Roadmap

1. **Benchmark Corpus Parity (P1)**: Add K-Means (`w97_kmeans_lloyd` / Elkan), Decision-Tree/XGBoost (`ml_xgboost_hist_split`), and a new L2-regularized Logistic-Regression C-vs-Zed pair to `ZedPL/zed-benchmarks`.
2. **Zero-Alloc In-Place Tensor Buffers in `zed-benchmarks` (P1)**: Refactor `ml_llama_q4_gemv/zed/main.zed`, `ml_torch_autograd/zed/main.zed`, and `ml_pushdown_shootout/zed/w2_fused_mlp_vjp.zed` to preallocate scratch tensors once outside the step loop and mutate them in place (`RC == 1`), matching `ml_jax_vmap_scan` (`0.887x` vs C).
3. **Packed Byte Storage for Quantized ML Tensors (P1)**: Replace `[int]` weight/scale buffers in `ml_llama_q4_gemv`, `ml_pushdown_shootout/w1_q4k_gemv`, and `float16_quant_gemv` with packed byte buffers (`Bytes`) to eliminate 4x–8x cache bloat.
4. **Wire Existing Tensor/BCE/CoW Passes in `stage1_driver` (P1)**: Wire `ir_opt_v11_dense_tensor_bce_licm`, `ir_opt_iv_nonneg_bce`, `ir_opt_v12_flat_arr_ptr_hoist`, `ir_opt_v12_loop_cow_hoist`, and `ir_opt_v11_unique_field_arr_steal` into `ir_opt_pipeline.zed` / `ir_opt_pipeline_beyond_perceus.zed` (gated by `ir_validate`), and sink cold `@sentinel []` (`s1_arr_empty`) out of hot loops.
5. **Cleanup Warnings (P2)**: Convert the 4 trailing anonymous record returns in `transformer.zed:212,355` and `nn_train/mlp_backprop.zed:131,268` to dot-setting to achieve `0` warnings across all 22 ML benchmarks.
