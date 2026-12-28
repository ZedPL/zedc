# Wave w224_03 Audit: Matmul, GEMM, and LU/QR/Cholesky Linear Algebra Benchmarks (`ZedPL/zed-benchmarks`)

- **Task ID**: `w224_03_bench_audit_matmul_gemm_lu`
- **Target Repositories**: `ZedPL/zed-benchmarks` (`c026069`), `ZedPL/zedc` (`e66c5a81`)
- **Compiler Audited**: `s1_v25` (`x86_64-unknown-linux-gnu` native ELF64 codegen) vs `gcc -std=c11 -O3 -march=native -ffp-contract=off`
- **Audit Scope**: Packed `f64`/`f32` arrays, SIMD vectorization, IR/codegen efficiency, C parity, and LU/QR/Cholesky coverage

---

## 1. Executive Summary & Coverage Matrix

Across all 102 benchmark directories in `ZedPL/zed-benchmarks`, **7** implement dense/sparse linear algebra, GEMV/matmul, or matrix-pivoting kernels. Every one of the 7 passes `s1_v25 check` (`7/7 PASS`) and `s1_v25 emit-obj` (`7/7 PASS`), and all 7 C11 baselines compile cleanly with `-std=c11 -O3 -march=native -ffp-contract=off -Wall -Wextra`.

However, disassembly of the emitted `s1_v25` ELF64 objects (`objdump -d -r`) and source-level parity inspection reveal **five systemic gaps**:

1. **Zero Packed SIMD Across All 7 Linear Algebra Benchmarks (`0` vs `357` in C11)**: `s1_v25` emits **0** packed SSE/AVX/AVX2 floating-point instructions (`addpd`/`mulpd`/`vaddpd`/`vmulpd`/`vfmadd*`/`addps`/`mulps`/`movupd`) across all 7 `.o` files (only scalar `addsd`/`mulsd`/`divsd`/`subsd`), whereas GCC emits `357` packed SIMD FP instructions across the C11 baselines (`131` in `ml_llama_q4_gemv`, `108` in `ml_pushdown_shootout`, `47` in `sparse_cg_solver`, `34` in `solver_shootout`, `26` in `linalg_dense_matmul`, `11` in `spectral_norm`).
2. **Zero LU, QR, or Cholesky Benchmarks in `ZedPL/zed-benchmarks`**: There are **0** dedicated LU, QR (Householder/Givens), or Cholesky (`LL^T` / `LDL^T`) factorization benchmarks anywhere in `benchmarks/` or `manifest.json`. The closest dense elimination kernel is `benchmarks/solver_shootout/zed/w4_simplex_lp.zed` (9x17 Gauss-Jordan Simplex tableau pivoting).
3. **Zero `[f32]` Linear Algebra Benchmarks + Missing Packed `f32` Lowering in `s1_v25`**: None of the 7 benchmarks use `f32`, `f32x4`, or `f64x2` (`0` occurrences). A controlled `s1_v25` probe (`dot_f32(a: [f32], b: [f32], n)`) proves `[f32]` arrays still lower to 8-byte `S1_ARR_AUX_PACKED_F64` (`0x4000`, `s1_arr_from_words_rc`, stride `8`) rather than 4-byte `S1_ARR_AUX_PACKED_F32` (`s1_arr_f32_new`), AND every `f32` multiply/add emits a PLT call to `s1_f64_bits_unary(14, bits)` instead of native `mulss`/`addss` or inline `cvtsd2ss`+`cvtss2sd`.
4. **C-vs-Zed Algorithmic & CLI Parity Asymmetries**:
   - `linalg_dense_matmul` compares a cache-hostile naive `i-j-k` strided C loop that materializes `C[N][N]` (`c/main.c:58-69, 105`) against a hand-packed `2x8` tiled Zed micro-kernel that never allocates `C` (`zed/main.zed:209-239, 277-344, 417-447`).
   - `spectral_norm` has a **10x CLI default mismatch** (`c/main.c:40` defaults to `N = 2000`; `zed/main.zed:302-303` defaults to `N = 200`, `100x` less work) plus a 16-row strip-mined closed-form denominator rewrite in Zed (`zed/main.zed:177-237`) vs 1-row scalar C (`c/main.c:14-32`).
   - `float16_quant_gemv/README.md:9,11` contradicts both `c/main.c:66-72,128` and `zed/main.zed:171-177,267` (truncation toward zero vs claimed `round(dot * 1024)`, normal-only `f16` decode vs claimed subnormal support).
   - `sparse_cg_solver/README.md:15` claims every `.set` uses `else #outOfBounds -> []`, contradicting `zed/main.zed:108` (`if i >= 0 && i < xs.len { xs.set(i, v) } else { xs }`).
5. **Hot-Loop `s1_v25` Codegen Bottlenecks**:
   - In `linalg_dense_matmul` (`dot2x8_panel`), `a0[k]`/`a1[k]` (`zed/main.zed:298-299`) lower to two PLT `call s1_arr_get_unchecked` inside the `k` loop (`0x3384`, `0x3396`), clobbering all caller-saved `xmm0..xmm15` and forcing **all 16 `Tile2x8` accumulators to spill to stack** every `k` iteration.
   - In `sparse_cg_solver` (`csr_spmv_dot_tco`, `cg_update_xr_tco`, `xpay_tco`), tail-recursive functions bypass `s1_v25`'s `loop`-level LICM/BCE/RC-hoist passes, re-executing `g_s1_bigint_active` checks (`225` sites), `0x4000`/`RC==1` checks, and `movq` GPR<->XMM sentinel comparisons on every iteration. By contrast, `loop`-structured `w4_simplex_lp$pivot` hoists `RC==1`, `0x4000`, and bounds checks cleanly and 4x-unrolls raw `movsd`/`mulsd` (`0x1f310-0x1f339`).

---

## 2. Measured `s1_v25` vs C11 Instruction & Codegen Audit Table

| Benchmark | `s1_v25` Check / Emit | Obj Size | Zed Packed SIMD | Zed Scalar FP | C11 Packed SIMD | Zed `arr_get` (chk / unchk) | Zed `arr_set_chk` | Zed `bigint_chk` | Uses `[f32]` / SIMD API |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :---: |
| `linalg_dense_matmul` | PASS / PASS | `58,896 B` | `0` | `911` | `26` | `30 / 14` | `0` | `127` | No / No |
| `float16_quant_gemv` | PASS / PASS | `27,424 B` | `0` | `82` | `0` | `7 / 1` | `0` | `44` | No / No |
| `ml_llama_q4_gemv` | PASS / PASS | `59,928 B` | `0` | `1,177` | `131` | `36 / 1` | `3` | `73` | No / No |
| `sparse_cg_solver` | PASS / PASS | `116,392 B` | `0` | `2,609` | `47` | `85 / 1` | `20` | `225` | No / No |
| `spectral_norm` | PASS / PASS | `38,168 B` | `0` | `1,207` | `11` | `12 / 1` | `0` | `56` | No / No |
| `solver_shootout` (`w4`) | PASS / PASS | `255,792 B` | `0` | `209` | `34` | `126 / 14` | `77` | `518` | No / No |
| `ml_pushdown_shootout` (`w1`,`w2`) | PASS / PASS | `81,744 B` | `0` | `1,676` | `108` | `29 / 2` | `5` | `105` | No / No |

---

## 3. Detailed Per-Benchmark C-vs-Zed Parity & IR Findings

### 3.1 `benchmarks/linalg_dense_matmul` (Dense `N x N` `f64` Matmul)

- **Finding M1 (High — Unfair C vs Zed Algorithmic Asymmetry)**:
  - `benchmarks/linalg_dense_matmul/c/main.c:58-69` implements a naive `i-j-k` triple loop accessing `b[k * cols + j]` with stride `N * 8` bytes (`2,048 B` at `N = 256`), defeating cache spatial locality and GCC inner-loop vectorization, and allocates + writes the full `N x N` output matrix `c` (`c/main.c:105, 66`) before a second pass computes `trace` and `checksum` (`c/main.c:112-118`).
  - `benchmarks/linalg_dense_matmul/zed/main.zed:209-239, 277-344, 417-447` pre-packs `B` into contiguous 8-column panels (`fill_b_panels8`), runs a `2 x 8` register-tiled micro-kernel (`dot2x8_panel`), and **never materializes `C`** (folds `Tile2x8` directly into `score_row4`).
  - *Recommendation*: Update `c/main.c` to `i-k-j` (or matched `2 x 8` packed-B tiling) and either materialize `C` in both or stream-digest in both for apples-to-apples parity.
- **Finding M2 (High — Unbacked `F64X2` SIMD Claim & `s1_v25` Spill Catastrophe in `dot2x8_panel`)**:
  - `benchmarks/linalg_dense_matmul/zed/main.zed:5-6` claims *"the compiler auto-vectorizes the inner `k` loop into 128-bit `F64X2` SIMD loads and multiply-add lanes"*.
  - Disassembly of `zed$entry$dot2x8_panel` (`1,569` instructions) shows **`0` packed SIMD instructions** (`64` scalar `mulsd`/`addsd`).
  - Worse, `va0 = a0[k]` and `va1 = a1[k]` (`zed/main.zed:298-299`) lower to two PLT calls `call s1_arr_get_unchecked` **inside** the hot `k` loop (`dot2x8_panel+0x2b4`, `dot2x8_panel+0x2c6`). Because System V AMD64 treats all `xmm0..xmm15` as caller-saved, **all 16 `Tile2x8` accumulators (`c00..c17`) spill to stack slots `-0x70(%rbp)..-0xe8(%rbp)`** on every `k` iteration.
  - While `bp[k8 + 0..7]` (`zed/main.zed:300-320`) gets hoisted bounds checks (`dot2x8_panel+0x143..0x20b`) and inline `movsd (%rsi,%rdi,8)` via `S1_ARR_AUX_PACKED_F64` (`0x4000`), the `0x4000` header check (`-0x8(%r12)`) and `bp->data` load (`0x10(%r12)`) are NOT hoisted out of the `k` loop (`dot2x8_panel+0x2cb..0x3aa`), repeating `test %r8, %r8` 8 times per iteration.
- **Finding M3 (Medium — Nested `[[f64]]` Layout vs Flat Contiguous Matrix)**:
  - `benchmarks/linalg_dense_matmul/zed/main.zed:192, 209` represent `A` and `B` panels as `[[f64]]` (arrays of individually heap-allocated `[f64]` rows) rather than flat 1D `[f64]` buffers as in `c/main.c:32-38, 103-105`, adding pointer indirection and per-row RC headers.
- **C Baseline Verification**: `n=16 trace=-2.300781 checksum=19.656250`; `n=64 trace=2.808594 checksum=-44.554688`; `n=256 trace=2.308594 checksum=-28.375000` (matches `README.md:17-19`).

### 3.2 `benchmarks/float16_quant_gemv` (4-bit / `f16` Block-Quantized GEMV)

- **Finding Q1 (High — 4x/8x Memory Bloat from `[int]` vs `uint16_t`/`uint8_t`)**:
  - `benchmarks/float16_quant_gemv/c/main.c:152-153` stores `scales` as `uint16_t*` (2 B/elem) and `qbytes` as `uint8_t*` (1 B/elem).
  - `benchmarks/float16_quant_gemv/zed/main.zed:214-239` stores both as `[int]` (8 B/elem `FlatI64`), inflating `scales` by **4x** and `qbytes` by **8x** (defeating the bandwidth advantage of Q4 quantization).
- **Finding Q2 (Medium — Scalar-Only Codegen, Per-Row 53-Bit Float Truncation Loop, & `div 16` Nibble Unpack)**:
  - `zed$entry$run_gemv` (`769` insts) emits `0` packed SIMD, `12` `g_s1_bigint_active` checks, `9` `s1_int_drop`, `7` `s1_int_bitand`, `5` `s1_int_to_lowfloat`, and `4` `s1_arr_get_checked` fallbacks (`zed/main.zed:252,258,261-262`).
  - `trunc_to_int` (`zed/main.zed:180-197`) runs a 53-iteration loop per output row instead of a single `cvttsd2si` (`c/main.c:128`).
- **Finding Q3 (Low — README Specification Drift)**:
  - `benchmarks/float16_quant_gemv/README.md:9` claims subnormal `f16` support, but both `c/main.c:66-72` and `zed/main.zed:171-177` compute `pow2(exp - 15) * (1.0 + mant / 1024.0)` (invalid for `exp == 0` subnormals/zero and `exp == 31` Inf/NaN).
  - `README.md:11` claims `round(dot * 1024)` (half-away-from-zero), whereas both `c/main.c:128` and `zed/main.zed:267` truncate toward zero.
- **C Baseline Verification**: `N=64`: `rows=64 cols=128 groups=4 sum_q1024=-2840066 chk=53930999`; `N=512`: `rows=512 cols=128 groups=4 sum_q1024=-28325985 chk=fda1dce4`.

### 3.3 `benchmarks/ml_llama_q4_gemv` & `benchmarks/ml_pushdown_shootout` (`w1_q4k_gemv`, `w2_fused_mlp_vjp`)

- **Finding L1 (High — 8x Byte-Array Bloat & Zero SIMD vs 131/108 AVX2 Instructions in C11)**:
  - `benchmarks/ml_llama_q4_gemv/zed/main.zed:78, 81` (`Q4Matrix.qs: [int]`, `Q8Vec.qs: [int]`) and `benchmarks/ml_pushdown_shootout/zed/w1_q4k_gemv.zed:23` (`sc`, `mn`, `qs: [int]`) store byte-quantized weights/activations as 64-bit `[int]` arrays (`8x` larger than `uint8_t`/`int8_t` in `ml_llama_q4_gemv/c/main.c:13,149` and `ml_pushdown_shootout/c/ml_pushdown_shootout.c:69-71`).
  - `s1_v25` emits **`0` packed SIMD** in both `ml_llama_q4_gemv.o` and `ml_pushdown_shootout.o`, whereas C11 `-O3 -march=native` emits **`131`** packed AVX2/FMA instructions in `ml_llama_q4_gemv` and **`108`** in `ml_pushdown_shootout`.
  - `zed$entry$gemv_q4_q8` (`751` insts) contains `12` `s1_int_drop`, `11` `g_s1_bigint_active`, and `5` `s1_arr_get_checked`; `w1__q4k__gemv$q4k_row_dot` (`710` insts) contains `14` `g_s1_bigint_active`, `10` `s1_int_drop`, and `9` `s1_arr_get_checked`.
  - `BENCHMARK_REPORT.md:42` reports `ml_llama_q4_gemv` at `2.564x` wall / `2.982x` cycles vs C11; `ml_pushdown_shootout/REPORT.md:50-51` reports `w1_q4k_gemv` at `26.61x` instructions (`15.68x` cycles) and `w2_fused_mlp_vjp` at `7.98x` instructions (`7.41x` cycles) vs C11.
- **Finding L2 (Medium — Per-Token Heap Allocations in `ml_llama_q4_gemv` & `w2_fused_mlp_vjp`)**:
  - `ml_llama_q4_gemv/zed/main.zed:270-294, 306-310, 478-496` allocate fresh `[f64]` vectors via `.push` on every projection/norm/residual add per decode step (`33` `s1_arr_push_rc` sites), whereas `c/main.c:146-149` reuses fixed stack buffers (`double q[D], k[D], ...`).
  - Similarly `w2_fused_mlp_vjp.zed:37-56, 75-92` rebuilds `z`, `h`, `dy_g`, `xh` via `.push` every token (`10` `s1_arr_push_rc`, `28` `s1_rc_drop` in `run_w2_fused_mlp_vjp`) vs stack arrays in `ml_pushdown_shootout.c:161`.

### 3.4 `benchmarks/sparse_cg_solver` (CSR SpMV + Conjugate Gradient)

- **Finding C1 (High — TCO Kernels Bypass `s1_v25` Loop LICM/BCE/RC-Hoist Passes)**:
  - `benchmarks/sparse_cg_solver/zed/main.zed:170-224` (`csr_spmv_dot_tco`, `4,089` insts), `244-278` (`cg_update_xr_tco`, `3,794` insts), and `281-295` (`xpay_tco`, `1,610` insts) are written as self-tail-recursive functions rather than `loop` constructs.
  - Disassembly of `zed$entry$xpay_tco` (`0xcf00..0xd058`) proves that `s1_v25` does **not** hoist `g_s1_bigint_active`, `p->hdr & 0x4008 == 0x4000`, `p->rc == 1`, `r->hdr & 0x4000`, or bounds checks across the TCO backedge, and emits redundant `xor %r15d,%r15d; cmp $0x322fdf93,%r15; movq %xmm0,%rax; cmove; movq %r15,%xmm0` sentinel checks on every element load. Across the object: `225` `g_s1_bigint_active` checks, `85` `s1_arr_get_checked`, `20` `s1_arr_set_checked_rc`, and `0` packed SIMD (vs `47` AVX2 `vaddpd`/`vsubpd`/`vmulpd` in C11).
- **Finding C2 (Medium — README vs Source Discrepancy on `.set` Fallback & Unbounded `i: int`)**:
  - `benchmarks/sparse_cg_solver/README.md:15` states *"Every `.set` uses `else #outOfBounds -> []`"*, but `zed/main.zed:108` defines `local set_f(xs: [f64], i: int, v: f64) -> [f64] = if i >= 0 && i < xs.len { xs.set(i, v) } else { xs };` — taking unbounded `i: int` and keeping `xs` live in the `else` branch.
- **Finding C3 (Low — `col_idx` / `row_ptr` Width)**:
  - `c/main.c:119-120` uses 32-bit `int*` (`4 B`), whereas `zed/main.zed:122-123` uses 64-bit `FlatI64` (`8 B`, `2x` index bandwidth).

### 3.5 `benchmarks/spectral_norm` (Power Iteration `A^T A u`)

- **Finding S1 (High — 10x Default CLI Size Mismatch)**:
  - `benchmarks/spectral_norm/c/main.c:40` defaults to `N = 2000`; `benchmarks/spectral_norm/zed/main.zed:302-303` defaults to `N = 200` (`100x` fewer `O(N^2)` ops when run with no arguments).
- **Finding S2 (Medium — Algorithmic Asymmetry & 26-Param Register Spill)**:
  - `zed/main.zed:177-237` (`eval_mat_16`) strip-mines 16 rows with closed-form `d_k = d + k*rs + k*(k-1)/2` and `uj / d_k` vs C's 1-row `1.0 / d * u[j]` (`c/main.c:9-32`).
  - Under `s1_v25`, `eval_mat_16` hoists `u`'s `0x4000` check and `u->data` (`0x25ea..0x260b`), but its 21 live `f64` parameters exceed x86-64's 16 `xmm` registers, forcing stack spills (`-0x58(%rbp)..-0xb0(%rbp)`), a per-iteration `g_s1_bigint_active` check (`0x2650`), and `0` packed SIMD (`divpd`/`addpd`).

### 3.6 `benchmarks/solver_shootout/zed/w4_simplex_lp.zed` (9x17 Gauss-Jordan Tableau Pivoting)

- **Finding P1 (Positive Control for `s1_v25` `loop` Hoisting, Still Scalar-Only)**:
  - `w4_simplex_lp.zed:110-139` uses structured `loop c` over a flat 1D `[f64]` tableau (`153` elements). Disassembly of `w4__simplex__lp$pivot` (`0x1f256..0x1f339`) confirms `s1_v25` hoists `RC == 1`, `0x4000`, bounds, and data pointer out of the inner loop and 4x-unrolls raw `movsd`/`mulsd` with zero inner-loop calls or RC traffic.
  - However, it still emits `0` packed SIMD (vs `34` AVX2 instructions in C11 `solver_shootout`), and `trunc_nonneg_f64` (`w4_simplex_lp.zed:148-160`) uses a 53-iteration bit loop instead of `cvttsd2si`. `solver_shootout/REPORT.md:57` records `w4_simplex_lp` at `39.51x` instructions / `10.74x` cycles vs C11.

---

## 4. Compiler-Level Packed `f32` & SIMD Findings in `ZedPL/zedc`

1. **Packed `[f32]` Arrays Not Wired to `S1_ARR_AUX_PACKED_F32`**:
   - Runtime and dense-array support for 4-byte packed `f32` already exists (`zed/selfhost/stage1_driver/rt_abi_spec.zed:84` `s1_arr_f32_new`, `zed/selfhost/stage1_driver/lower_arr_dense.zed:187`, `zed/selfhost/stage1_driver/tests/rt_shim_ecs_v091_tests.c:74-95`).
   - Yet compiling a standalone `[f32]` dot-product kernel with `s1_v25 emit-obj` emits `s1_arr_from_words_rc` (8-byte `0x4000` `PACKED_F64`, `lea 0x8(%rbx)` stride) AND two PLT calls `call s1_f64_bits_unary` (`uop = 14`) per `acc + va * vb` iteration (`dot_f32+0x162`, `dot_f32+0x181`), contradicting the inline `IR_F32_ROUND_INLINE` (`cvtsd2ss`+`cvtss2sd`) path noted in `zed/selfhost/stage1_driver/lower_float_ieee.zed:77-84`.
2. **User Explicit SIMD (`f32x4`/`f64x2`) vs Benchmark Adoption & Auto-Vectorization**:
   - `zed/selfhost/stage1_driver/lower_simd_user.zed:24-499` (wired via `lower_builtins_ext.zed:35,70`) implements explicit `f32x4_*`/`f64x2_*`/`i32x4_*`/`u8x16_*` builtins across x64 AVX2, ARM64 NEON, and RV64 RVV.
   - None of the 7 linear algebra benchmarks call these builtins yet, and `s1_v25` currently has **no** x86-64 scalar-loop auto-vectorizer converting `[f64]`/`[f32]` `loop` kernels into `addpd`/`mulpd`/`vfmadd*` or `addps`/`mulps`.

---

## 5. Missing LU / QR / Cholesky Coverage & Recommended Additions

`ZedPL/zed-benchmarks` currently has **zero** direct dense matrix factorization benchmarks. To close linear algebra parity coverage for `v0.9.1+`, add three C11-vs-Zed parity benchmarks over flat 1D `[f64]` (and `[f32]` once `s1_arr_f32_new` + inline `mulss`/`addss` land):

1. **`linalg_lu_pivoted`** (`N = 128..512`, `PA = LU` with partial pivoting + triangular solve `Ly = Pb`, `Ux = y`): Exercises row swaps (`RC == 1` in-place `.set`), rank-1 trailing-submatrix update (`A[i,j] -= L[i,k] * U[k,j]`, SIMD-friendly), and backward residual verification `||Ax - b||_inf / ||b||_inf`.
2. **`linalg_cholesky_spd`** (`N = 128..512`, `A = L L^T` on diagonally dominant SPD matrix): Exercises `sqrt`, triangular inner dot products, and exact symmetry/reconstructed residual parity (`||L L^T - A||_F`).
3. **`linalg_qr_householder`** (`M x N = 256 x 128`, Householder QR `A = Q R`): Exercises vector norm, Householder reflector scaling, rank-1 trailing-panel updates, and orthogonality check `||Q^T Q - I||_F`.

---

## 6. Prioritized Action Plan

1. **P0 (`zedc` `s1_v25`)**: Lower `s1_arr_get_unchecked` on `[f64]` to the same inline `0x4000` fast path as `s1_arr_get_checked`, and hoist the `0x4000` header check + `data` pointer out of `loop` bodies (eliminates the 16-register stack spill in `linalg_dense_matmul::dot2x8_panel`).
2. **P0 (`zedc` `s1_v25`)**: Wire `[f32]` arrays to `s1_arr_f32_new` (`S1_ARR_AUX_PACKED_F32`, 4-byte stride) and lower `IR_F32_ROUND_INLINE` / native `mulss`/`addss` without `s1_f64_bits_unary` PLT calls.
3. **P1 (`zedc` `s1_v25`)**: Add an x86-64 `F64X2`/`F32X4` (SSE2/AVX2) inner-loop vectorizer for hoisted `loop` kernels (like `dot2x8_panel` and `w4_simplex_lp$pivot`) and extend loop LICM/BCE/RC-hoist to self-tail-recursive (`TCO`) loops (or rewrite `sparse_cg_solver` kernels as structured `loop`s).
4. **P1 (`zed-benchmarks`)**: Fix C-vs-Zed parity asymmetries (`linalg_dense_matmul` `i-k-j`/tiled C baseline, `spectral_norm` default `N=2000`, `float16_quant_gemv`/`sparse_cg_solver` README accuracy) and add `linalg_lu_pivoted`, `linalg_cholesky_spd`, and `linalg_qr_householder`.
