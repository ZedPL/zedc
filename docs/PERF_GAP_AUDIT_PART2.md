# Performance Gap Audit — Part 2: Numeric, Tensor, Search, and Network/Crypto Benchmarks (`benchmarks/c_vs_zed/`)

**Base Commit:** `706b039e911c49ef98a530247f84a53a78dee36e`  
**Audit Scope:** 9 benchmarks under `benchmarks/c_vs_zed/`:
`sat_dpll`, `fft_audio_eq`, `microgpt`, `chess_perft`, `transformer_attn`, `nbody`, `mandelbrot_avx`, `clevernet_bench`, `clevernet_h2_tls`.  
**Baseline Compiler:** `gcc -std=c99 -O3 -march=native -ffp-contract=off -lm` vs. Pure-Zed `stage2` (`emit-obj` + `rt_shim.o`).  
**Measurement Host:** Intel Xeon 6985P-C (Granite Rapids, Core-0 pinned via `taskset -c 0`; AVX2, FMA, AVX-512F/DQ/BW/VL/IFMA/VNNI/VPOPCNTDQ, AES-NI/VAES, PCLMULQDQ/VPCLMULQDQ, GFNI; 48 KiB L1d, 2 MiB L2, 504 MiB L3).

---

## 1. Executive Scorecard & Empirical Disassembly Summary

All 9 benchmarks achieve **100% bit-identical stdout SHA-256 parity** against C99 `-O3` at both `SCALE_1X=1` and `SCALE_8X=8`, with **0 leaks** (`ZED_S1_VERIFY_LIVE_ZERO=1`, exit code `0`). Current Core-0 median wall-clock ratios range from **1.46x** (`clevernet_h2_tls`) to **13.18x** (`chess_perft`).

### 1.1 Timing, Parity, and Scaling (`taskset -c 0`, median of 5 runs at `8x`, 3 runs at `1x`)

| Benchmark | 1x / 8x Parity | 8x SHA-256 (prefix) | GCC `-O3` 8x (ms) | Zed 8x (ms) | **Zed / GCC** | GCC 1x (ms) | Zed 1x (ms) | Zed 8x/1x | Projected Target |
| :--- | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `clevernet_h2_tls` | PASS / PASS | `56b9e43dfde0` | 3240.47 | 4723.02 | **1.46x** | 410.31 | 586.98 | 8.05x | **0.15x–0.75x** |
| `mandelbrot_avx` | PASS / PASS | `54fcec9bfdf4` | 97.79 | 280.53 | **2.87x** | 12.83 | 35.08 | 8.00x | **0.28x–0.40x** |
| `sat_dpll` | PASS / PASS | `de362142f4a0` | 15.36 | 77.87 | **5.07x** | 3.52 | 13.59 | 5.73x | **0.75x–0.92x** |
| `clevernet_bench` | PASS / PASS | `a3432902924f` | 71.35 | 419.05 | **5.87x** | 10.05 | 52.96 | 7.91x | **0.65x–0.85x** |
| `microgpt` | PASS / PASS | `af9437f7e897` | 6.85 | 49.39 | **7.21x** | 2.11 | 8.84 | 5.59x | **0.70x–0.90x** |
| `nbody` | PASS / PASS | `507223d48582` | 14.86 | 132.20 | **8.90x** | 2.30 | 9.69 | 13.65x | **0.45x–0.68x** |
| `transformer_attn` | PASS / PASS | `8a37e758449e` | 24.05 | 228.85 | **9.52x** | 4.86 | 36.17 | 6.33x | **0.60x–0.85x** |
| `fft_audio_eq` | PASS / PASS | `96c92ed766ba` | 5.60 | 63.56 | **11.34x** | 1.67 | 8.87 | 7.17x | **0.45x–0.70x** |
| `chess_perft` | PASS / PASS | `57f53e3b7905` | 302.35 | 3984.87 | **13.18x** | 14.16 | 172.36 | 23.12x | **0.72x–0.95x** |

### 1.2 Static Disassembly Telemetry (`objdump -d -M intel` on Hot Functions)

| Benchmark | Zed Hot Insns | `g_s1_bigint_active` Guards | `s1_int_*` Calls | `s1_arr_*` Calls | `s1_rc` / `s1_box` Calls | Zed Stack Mem Ops (% of Insns) | Zed `ymm`/`zmm` | GCC `ymm`/`zmm` (+ `pd128`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `sat_dpll` | 17,356 | 762 | 762 | 101 | 43 | 8,322 (47.9%) | 0 | 47 (+5) |
| `fft_audio_eq` | 9,797 | 318 | 318 | 43 | 12 | 4,833 (49.3%) | 0 | 46 (+0) |
| `microgpt` | 14,084 | 489 | 489 | 68 | 31 | 7,786 (55.3%) | 0 | 2,336 (+0) |
| `chess_perft` | 14,547 | 580 | 580 | 83 | 44 | 6,148 (42.3%) | 0 | 0 (+11) |
| `transformer_attn` | 13,956 | 536 | 536 | 60 | 2 | 7,834 (56.1%) | 0 | 893 (+0) |
| `nbody` | 9,067 | 276 | 276 | 93 | 33 | 4,480 (49.4%) | 0 | 7 (+0) |
| `mandelbrot_avx` | 2,401 | 62 | 62 | 2 | 1 | 1,520 (63.3%) | 0 | 1 (+1) |
| `clevernet_bench` | 16,669 | 753 | 753 | 85 | 37 | 7,841 (47.0%) | 0 | 5 (+0) |
| `clevernet_h2_tls` | 6,883 | 335 | 335 | 18 | 2 | 3,274 (47.6%) | 0 | 18 (+4) |
| **Total (9 Suites)** | **104,760** | **4,111** | **4,111** | **553** | **205** | **52,038 (49.7%)** | **0** | **3,353 (+21)** |

---

## 2. Five Systemic Root Causes Across All 9 Benchmarks

Empirical inspection of both `.zed`/`.c` sources and `objdump -d` output reveals five systemic bottlenecks responsible for >90% of the gap:

1. **Per-Operation BigInt Global-Flag Guards & Out-of-Line Bitwise Runtime Calls (`4,111` sites):**
   Every integer add, sub, mul, cmp, div, mod, and drop in hot loops emits `mov r11, [rip+<g_s1_bigint_active>]; test r11, r11; jne slow_path` plus a cold spill/call stub (`s1_int_drop`, `s1_int_dup`, `s1_int_cmp_slow`, `s1_int_add_slow`, `s1_int_mul_slow`). Even worse, bitwise ops (`shr`, `shl`, `bitAnd`, `bitXor`, `bitOr`) lower to direct `call s1_int_shr` / `call s1_int_bitand` / `call s1_int_bitxor` / `call s1_int_bitor` rather than 1-cycle x86-64 instructions.
   - **Why existing pass missed it:** `zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed` (`optimize_bigint_elim_workspace`) and `ir_opt_int_range.zed` fail to prove `safe_i62` when loop bounds arrive via function parameters (e.g., `max_iter` in `escape_pixel`), array loads (`a[i]`), or modular 32/63-bit bitmasks (`bitAnd(x, M32)`).
   - **Fix:** Strengthen interprocedural constant/range seeding in `ir_opt_bigint_elim_facts.zed` (propagate `int62` bounds across call edges, bitmask outputs `[0, mask]`, and `[int]` arrays whose stores are all `safe_i62`), add whole-program BigInt-unreachable dead-guard stripping (when no `s1_int_*` BigInt producer is reachable, `g_s1_bigint_active == 0` globally), and emit inline x86-64 `and`/`or`/`xor`/`shl`/`sar` for `safe_i62` operands in `zed/backend/x64_full/lower_bigint.zed`.

2. **Uneliminated Checked Array Loads/Stores & COW Checks (`553` `s1_arr_*` sites):**
   Even when `.zed` loops explicitly guard `a.len` in the `while` header (e.g., `microgpt.zed`, `transformer_attn.zed`), inner loops still call `s1_arr_get_checked` and `s1_arr_set_checked_rc`. Helper wrappers (`gi`/`si`/`gf`/`sf`/`gb`/`sb`/`at`/`at0`/`set_at`) and struct-carried arrays (`PropRes`, `QuadTree`, `PipeAcc`, `StreamState`) block `ir_opt_arr_uniq.zed` (`optimize_arr_uniq_workspace`) and `ir_opt_licm_arr.zed` (`optimize_arr_licm_workspace`).
   - **Fix:** Run forced leaf inlining of `<= 15`-op array accessors *before* `ir_opt_arr_uniq.zed`, hoist compound preheader bounds (`off >= 0 && off + N <= a.len`) to prove loop-body indices in-bounds, extend `ir_opt_arr_uniq.zed` to track unique arrays threaded through single-owner structs (`ir_opt_escape_sroa.zed` + `ir_opt_field_steal.zed`), and hoist `data_p` + `rc == 1` checks out of nested loops.

3. **Zero SIMD / AVX2 / AVX-512 Emission (`0` vs. GCC's `3,353` `ymm`/`zmm` instructions):**
   `zed/backend/x64_full/simd_avx2_match.zed` only matches strict 4-block counted loops for a narrow set of kernels (`#dotF64`, `#axpyF64`, `#outerAcc4F64`, `#map*F64`), and `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed` is defeated by compound `while` bounds guards, `s1_arr_get_checked` calls, and 2-operand legacy SSE2 lowering.
   - **Fix:** Run `ir_opt_arr_uniq` + `ir_opt_licm_arr` + `ir_opt_bigint_elim` *before* `simd_avx2_match.zed` and `ir_opt_slp_f64.zed` so inner loops expose clean raw-pointer `f64` loads/stores; emit 3-operand VEX (`vaddsd`/`vmulsd`) for scalar FP and 4-wide `ymm` / 8-wide `zmm` strict-IEEE-754 (FMA-off) vectorization for GEMV/GEMM, FFT butterflies, N-body force pairs, Mandelbrot lockstep 4/8-lane strips, and SwiGLU/softmax polynomial `exp`.

4. **Catastrophic Register Spilling & Branch Double-Materialization (`49.7%` stack memory ops):**
   Every out-of-line `s1_*` call clobbers all caller-saved GPRs and XMMs, forcing `zed/backend/x64_full/regalloc.zed` to spill live loop state to `[rbp-...]`. Furthermore, short-circuit `&&` in `while` headers (empirically seen in `escape_pixel` at `0x402fe1`–`0x402ffe`) emits an 8-instruction chain (`setae -> movzx -> test -> setne -> movzx -> mov -> test -> je`) instead of a single `ucomisd; jb`.
   - **Fix:** Thread short-circuit boolean branches directly in `ir_opt_cfg_simplify.zed` / `x64_peephole.zed`; add cold-stub register-preservation convention (`preserve_most` / callee-saved slow stubs in `x64_cold_stubs.zed`) so rare `s1_int_*_slow` paths never clobber hot loop registers in `regalloc.zed`.

5. **Allocation & Element-Width Asymmetries vs. C99:**
   - **Per-node/per-step heap `.push()` churn:** `chess_perft` (`gen_moves` allocates `[]` at every internal node), `nbody` (`compute_accel_bh` rebuilds `QuadTree()` from scratch every timestep; `kick_drift_3d`/`kick_3d`/`compute_accel_direct` rebuild arrays via `.push()`), and `sat_dpll` (`count_lit_occ` allocates two 40-element arrays per `pick_branch`).
   - **8x byte-array / 2x int32-array footprint:** `[int]` uses 8-byte slots where C uses `uint8_t` (`clevernet_bench`, `clevernet_h2_tls`) or `int32_t` (`sat_dpll`, `chess_perft`).
   - **Struct/tuple boxing on hot returns:** `Force2` in `nbody::qt_force` (triggers `s1_f64_to_bits`/`s1_f64_from_bits`!), `PropRes`/`BtRes` in `sat_dpll`, and 3-tuples in `chess_perft::make_move`.

---

## 3. Per-Benchmark Line-by-Line Parity Audit & Action Plans

### 3.1 `sat_dpll` — 2-Watched-Literal 3-SAT DPLL Solver (`5.07x` -> target `0.75x–0.92x`)

- **Source Parity Audit (`sat_dpll.c` 465 LOC vs. `sat_dpll.zed` 499 LOC):**
  - **Algorithmic Parity:** **EXACT.** Both generate `32 * scale` deterministic 3-SAT formulas (`NUM_VARS=40`, `NUM_CLAUSES=168`, alternating planted-SAT and phase-transition UNSAT) with identical LCG (`1103515245 * s + 12345 mod 2147483647`), identical intrusive 2WL watch-list manipulation (`propagate` / `prop_literal`, `reattach_rest`), identical pure-literal + VSIDS-like conflict-activity branching (`pick_branch`, `act_inc` rescaling at `> 100000`), and identical iterative backtracking (`backtrack`, `unwind_trail`).
  - **Structural Asymmetries Found:**
    1. `count_lit_occ` (`sat_dpll.zed:221-249`) allocates two fresh 40-element heap arrays via `make_filled(NUM_VARS, 0)` (80 `.push()` calls + 2 heap allocations) on *every* `pick_branch` call; `sat_dpll.c:208-213` uses zero-alloc stack `int pos_cnt[40], neg_cnt[40]`.
    2. `PropRes` (9 fields, 5 arrays) is re-constructed on every `prop_literal` return (`sat_dpll.zed:201-211`) and `pr_with` (`sat_dpll.zed:76-86`), causing RC refcount traffic across 5 arrays per literal propagated.
    3. `sat_dpll.zed:42-44` wraps every access in `gi`/`si` helpers; `sat_dpll.c` uses compact 32-bit `int` arrays (clauses = 2 KiB vs. Zed 4 KiB).
- **Disassembly Evidence (`sat_dpll_z` vs. `sat_dpll_c`):**
  - `prop_literal`: **5,877 insns**, 148 `s1_int_drop`, 62 `s1_int_cmp_slow`, 54 `s1_int_dup`, 15 `s1_arr_set_checked_rc`, 12 `s1_arr_get_checked`, 2,986 stack mem ops.
  - `solve_formula`: **7,871 insns**, 154 `s1_int_drop`, 77 `s1_int_cmp_slow`, 19 `s1_arr_set_checked_rc`, 18 `s1_arr_get_checked`, 17 `s1_rc_drop`.
  - GCC inlined the entire solver into `main`: **1,076 insns** total, 47 `ymm` + 5 `pd128` instructions, 143 stack mem ops, 0 helper calls.
- **Concrete Action Plan (`< 1.0x`):**
  1. **Algebraic / Allocation:** Reuse pre-allocated `pos_cnt`/`neg_cnt` scratch arrays across `pick_branch` calls (or lower non-escaping fixed-size `make_filled(40, 0)` to stack/bump arena via `ir_opt_bump_arena.zed`); unroll the 3-literal inner loop in `count_lit_occ` (`sat_dpll.zed:230-243`) directly onto `l0, l1, l2` (eliminating inner loop control + `k == 0 / k == 1` branch chain).
  2. **Zero-Aliasing / COW:** Scalarize `PropRes` and `BtRes` across `propagate` / `prop_literal` / `backtrack` via `ir_opt_escape_sroa.zed` + `ir_opt_field_steal.zed`; hoist `rc == 1` and `data_p` for `cl`, `wh`, `wn`, `val`, `tr` at `solve_formula` entry (`ir_opt_arr_uniq.zed`).
  3. **Vectorization:** Emit AVX2 `vpxor` + 2x`vmovdqu` zeroing of `pos_cnt`/`neg_cnt` and branchless `cmov` / AVX2 `vpcmpgtq` max-activity scan in `pick_branch` (matching GCC's 47 `ymm` insns).
  4. **x64 Codegen:** Whole-program `int32` range proof in `ir_opt_bigint_elim.zed` (`NUM_VARS=40`, `NUM_CLAUSES=168`, `act_inc <= 100000`) eliminates all **762** `g_s1_bigint_active` guards and replaces `s1_int_shr`/`s1_int_bitand`/`s1_int_bitxor` with 1-cycle `sar`/`and`/`xor`. Pack `[int]` arrays whose element range is proven `int32` into 32-bit flat storage (`i32` array specialization) to match C's L1d footprint.

---

### 3.2 `fft_audio_eq` — 512-Point Overlap-Add Parametric Audio Equalizer (`11.34x` -> target `0.45x–0.70x`)

- **Source Parity Audit (`fft_audio_eq.c` 317 LOC vs. `fft_audio_eq.zed` 438 LOC):**
  - **Algorithmic Parity:** **EXACT.** Both run `64 * scale` frames of 512-point radix-2 Cooley-Tukey FFT, dual sqrt-Hann COLA window, 50% hop (256 samples), 5-band Hermitian EQ gain, IFFT, RMS/peak metering, and 16-bit LE PCM FNV-1a64 using identical 16-term Taylor `sin_t`/`cos_t` and 8-iter Newton `sqrt_pure`.
  - **Structural Asymmetries Found:**
    1. Every butterfly in `fft_stage` (`fft_audio_eq.zed:265-282`) calls `gf()` 6 times and `sf()` 4 times, and multiplies `wi = sign * gf(tw_im, tw)` inside the innermost loop.
    2. `synth_hop` (`fft_audio_eq.zed:319-326`) uses `mod 2147483648`, `mod 1024`, `div 64`, `mod 512`, which lower to 9 `idiv` (`s1_int_mod_slow` x8, `s1_int_div_slow` x2) per sample instead of bitmasks/shifts.
- **Disassembly Evidence (`fft_audio_eq_z` vs. `fft_audio_eq_c`):**
  - GCC `fft512`: **94 insns**, **0 stack spills**, **0 calls**, scalar `vmovsd`/`vmulsd`/`vaddsd` (GCC did **not** vectorize `fft512`!). GCC `main`: 798 insns, 46 `ymm`.
  - Zed `fft_stage`: **2,693 insns**, 49 `s1_int_drop`, 25 `s1_int_cmp_slow`, 6 `s1_arr_get_checked`, 4 `s1_arr_set_checked_rc`, 1,497 stack mem ops. `fft512`: **4,138 insns**, 2,195 stack mem ops.
- **Concrete Action Plan (`< 1.0x` — BEATS GCC!):**
  1. **Algebraic:** Specialize forward/inverse twiddle sign (`tw_im_inv = -tw_im` precomputed once in `EqTables`, or split `fft_stage_fwd`/`fft_stage_inv`) to remove the inner-loop `sign * tw_im[tw]` multiply; strength-reduce all power-of-2 `div`/`mod` (`2147483648`, `1024`, `512`, `256`, `64`, `blen`) to `bitAnd`/`shr` in `ir_opt_int_range.zed` + `fast_rem_bounds.zed`.
  2. **Zero-Aliasing / COW:** Inline `gf`/`sf` before `ir_opt_arr_uniq.zed`; hoist `re`, `im`, `tw_re`, `tw_im` `data_p` + `rc == 1` out of `fft_stage` and prove `0 <= p, q < 512`, `0 <= tw < 256` from `blen <= 512`, cutting all 10 `s1_arr_*` calls per butterfly to 0.
  3. **Vectorization (Beats Scalar GCC `fft512`!):**
     - For `blen >= 8` (`half >= 4`, 7 of 9 FFT stages = **78% of all butterflies**!), `p = i + k` and `q = p + half` are contiguous 4-wide `f64` vectors! Emit 4-wide AVX2 (`vmovupd`, `vmulpd`, `vaddpd`, `vsubpd` with FMA disabled for bit-exact IEEE-754 parity) in `simd_avx2_lower.zed` + `ir_opt_slp_f64.zed` (gathering `tw_re[k*step]` via `vgatherdpd` or pre-permuted stage twiddle table).
     - Vectorize 4-wide AVX2 windowing (`in_buf * hann`), EQ scaling (`re * g`, `im * g`), and OLA (`ola + ir * inv_n * hann`).
  4. **x64 Codegen:** `ir_opt_bigint_elim.zed` proves `FFT_N=512`, `frames=512`, `lcg < 2^31` `safe_i62`, eliminating all **318** `g_s1_bigint_active` guards and shrinking `fft_stage` from 2,693 insns to ~85 insns.

---

### 3.3 `microgpt` — 1-Layer Autoregressive Transformer + Adam (`7.21x` -> target `0.70x–0.90x`)

- **Source Parity Audit (`microgpt.c` 635 LOC vs. `microgpt.zed` 498 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical 4,192-parameter Transformer (`vocab=27, n_embd=16, n_head=4, head_dim=4, block_size=16, mlp_dim=64`), 32-name corpus, `16 * scale` Adam steps (`beta1=0.85, beta2=0.99`), 4x12 KV-cache sampling, and identical [5/5] Padé `exp_approx` / odd-series `log_approx`. (Note: `microgpt.zed:344` zeroes only `0..688` (`WTE`/`WPE`) and overwrites weight grads in `mm_tn`, avoiding redundant zeroing of `688..4192` — mathematically identical.)
  - **Structural Asymmetries Found:**
    1. `attn_fwd` (`microgpt.zed:167`) recomputes `1.0 / p2.se` inside the `j` loop, and `seq_fwd_loss` (`microgpt.zed:229`) recomputes `1.0 / se` inside the `k` loop; `microgpt.c:281,329` hoists `inv_s = 1.0 / sum_e`.
    2. `gpt_step_fwd` (`microgpt.zed:188`) and `seq_bwd` (`microgpt.zed:359`) recompute `1.0 / sqrt(4.0)` instead of constant `0.5`.
    3. Compound length guards (`while o < od && dr + od <= a.len && sr + id <= a.len && w + od * id <= p.len`) in `mv_fwd`/`mm_tn`/`mm_nn`/`adam` are evaluated every iteration and prevent `simd_avx2_match.zed` from recognizing counted loops.
- **Disassembly Evidence (`microgpt_z` vs. `microgpt_c`):**
  - GCC `main` (inlined): **4,419 insns**, **2,336 `ymm`/`zmm`** AVX2/AVX-512 instructions!
  - Zed: `mv_fwd` (2,488 insns, 58 `s1_int_drop`, 9 `s1_arr_get_checked`), `mm_tn` (1,535 insns), `mm_nn` (1,830 insns), `attn_fwd` (2,868 insns, 4 `s1_box_pair_rc`), `attn_bwd_row` (3,012 insns), `run_training` (2,351 insns, 3 `s1_int_mod_slow`). **0 SIMD**, **489** BigInt guards, **7,786** stack mem ops.
- **Concrete Action Plan (`< 1.0x`):**
  1. **Algebraic:** Hoist loop-invariant reciprocals (`1.0 / p2.se`, `1.0 / se`) in `ir_opt_fp_licm.zed`; constant-fold `1.0 / sqrt(4.0) -> 0.5`; fold `step mod 32 -> bitAnd(step, 31)` in `ir_opt_int_range.zed`.
  2. **Zero-Aliasing / COW:** Hoist loop-invariant compound length guards (`dr + od <= a.len && ...`) to loop preheaders (`ir_opt_licm_arr.zed`), prove `a.len` invariant across `.set()`, and hoist `rc == 1` + `data_p` for `acts`, `dacts`, `ps`, `gs`, `mb`, `vb` (`ir_opt_arr_uniq.zed`).
  3. **Vectorization:** Once preheader guards are hoisted, enable `simd_avx2_lower.zed` + `ir_opt_slp_f64.zed` on:
     - `mv_fwd` (`#dotOffF64`, 4-wide `ymm` dot product with strict-order horizontal sum `x0+x1+x2+x3` matching the existing 4-wide unroll at `microgpt.zed:133`),
     - `mm_tn` & `mm_nn` (`#outerAcc4F64`, 4-wide `ymm` across output column `i` — bit-exact because each lane accumulates an independent `(o, i)` element in exact `t`/`o` order!),
     - `adam_step` (`microgpt.zed:405-415`): 4-wide `vsqrtpd` + `vdivpd` + `vmulpd` + `vaddpd` across all 4,192 parameters,
     - `rms_pos` / `rms_bwd`: 4x`ymm` unrolled norm + scale (`N_EMBD = 16`).
  4. **x64 Codegen:** `ir_opt_bigint_elim.zed` proves all tensor offsets (`< 6576`) `safe_i62` -> 0 BigInt guards; specialize `mv_fwd`/`mm_tn`/`mm_nn` on constant dims `(16, 16)`, `(64, 16)`, `(16, 64)`, `(27, 16)` via `ir_opt_pgo_inline.zed`.

---

### 3.4 `chess_perft` — Legal Move Gen, Perft(4), and Alpha-Beta (`13.18x` -> target `0.72x–0.95x`)

- **Source Parity Audit (`chess_perft.c` 496 LOC vs. `chess_perft.zed` 491 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical 70-slot mailbox board, Zobrist table (1,050 63-bit keys from xorshift32), pseudo-legal move gen + king-in-check filter, `perft(4)` on Startpos + Kiwipete (+ 3 extra positions at `8x`), and Alpha-Beta (`depth=3` at `1x`, `4` at `8x`) with MVV-LVA selection sort and FNV-1a64.
  - **Severe Structural Asymmetries Found (Root of the `13.18x` Gap):**
    1. `gen_moves` (`chess_perft.zed:216`) allocates a fresh heap `[int]` (`initial .m = []`) and grows it via `.push()` at **every single internal node** (~150k+ allocations at `8x`!), whereas `chess_perft.c:322` uses a zero-alloc stack array `int mvs[256]`.
    2. `sort_moves` (`chess_perft.zed:341`) allocates a second heap `[int]` (`scs0`) at every internal `alphabeta` node.
    3. `DR` and `DF` (`chess_perft.zed:5,7`) are module-level `[int]` arrays accessed via `s1_const_cache_get` + `s1_arr_get_checked` inside `is_sq_attacked` and `gen_dir`!
    4. `make_move` (`chess_perft.zed:237-274`) chains 11 `sb(...)` calls and returns a boxed 3-tuple `([int], int, int)`; `unmake_move` chains 11 `sb(...)` calls.
    5. `castle_mask` (`chess_perft.zed:21-22`) and `mat_val` (`chess_perft.zed:24-25`) are 6-branch `if/else` chains instead of constant lookup tables.
- **Disassembly Evidence (`chess_perft_z` vs. `chess_perft_c`):**
  - `make_move`: **5,001 insns** (vs. GCC **273 insns**, **18.3x bloat!**), 90 `s1_int_drop`, 45 `s1_int_cmp_slow`, 30 `s1_int_dup`, 21 `s1_arr_get_checked`, 11 `s1_arr_set_checked_rc`, 11 `s1_int_bitxor`.
  - `unmake_move`: **1,653 insns** (vs. GCC **92 insns**, **18.0x bloat!**), 11 `s1_arr_set_checked_rc`, 7 `s1_int_shr`.
  - `is_sq_attacked`: **2,727 insns** (vs. GCC **177 insns**, **15.4x bloat!**), 50 `s1_int_drop`, 36 `s1_int_cmp_slow`, 2 `s1_const_cache_get`.
- **Concrete Action Plan (`< 1.0x`):**
  1. **Algebraic / Allocation:**
     - Eliminate per-node heap allocation in `perft`/`alphabeta` via a pre-allocated ply-indexed move buffer (`[int]` of size `MAX_PLY * 256` passed down with `ply_base`) or stack-allocated fixed-capacity buffer lowering in `ir_opt_bump_arena.zed`.
     - Lower module-level constant `[int]` arrays (`DR`, `DF`) to `.rodata` static tables (`ir_opt_licm_arr_const.zed` / `rodata.zed`) — zero `s1_const_cache_get`, zero `s1_rc_drop`!
     - Lower `castle_mask(sq)` and `mat_val(pt)` to dense `.rodata` LUTs (`x64_switch_opt.zed` / `switch_lut.zed`), turning 6 conditional branches into 1 indexed load.
  2. **Zero-Aliasing / COW:** `b` (len 70) is strictly unique (`RC=1`) throughout `perft` and `alphabeta`. Hoist `rc == 1`, `len == 70`, and `data_p` once at entry (`ir_opt_arr_uniq.zed` + `ir_opt_inplace_contract.zed`), collapsing all 22 `s1_arr_set_checked_rc` and 24 `s1_arr_get_checked` in `make_move`/`unmake_move` to direct `[r_board + sq*8]` loads/stores.
  3. **Vectorization / SWAR:** Unroll the 8 knight offsets and 8 ray directions in `is_sq_attacked` (using 16-byte `xmm` packed bounds/offset checks where profitable, matching/beating GCC's 6 `pd128` in `gen_moves`), and replace `perft`'s boxed 3-tuple return from `make_move` with multi-register `(rax, rdx, rcx)` return (`lower_abi.zed`).
  4. **x64 Codegen:** `ir_opt_bigint_elim.zed` proves all squares (`0..69`), pieces (`0..14`), moves (`< 2^17`), and 63-bit Zobrist hashes `safe_i62` (with modular `bitXor` on 63-bit ints), eliminating all **580** `g_s1_bigint_active` guards and shrinking `make_move`/`unmake_move`/`is_sq_attacked` to `< 150` insns each (smaller than GCC's 273/92/177 via `cmov` + `.rodata` LUTs!).

---

### 3.5 `transformer_attn` — Full Transformer Block (RoPE + Causal MHA + SwiGLU + Backprop) (`9.52x` -> target `0.60x–0.85x`)

- **Source Parity Audit (`transformer_attn.c` 482 LOC vs. `transformer_attn.zed` 498 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical `S=32, D=64, H=4, d_h=16, D_ff=128, N_PARAMS=41088` block, `2 * scale` micro-steps, 2-step grad accum + SGD (`lr=0.25`), RMSNorm, RoPE, causal MHA, SwiGLU, MSE loss, full analytical backprop, and identical Horner `fast_exp`/`fast_sincos`.
  - **Severe Structural Asymmetries Found:**
    1. `mm_nt` (`transformer_attn.zed:156`), `mm_tn_acc` (`182-183`), `mm_nn` (`206, 209`), and `apply_rope` (`246`) flatten 2D `(i, j)` loops into a 1D `idx` loop and compute `idx div n` / `idx mod n` inside the loop — emitting **`s1_int_div_slow` and `s1_int_mod_slow` (`idiv`!) on every single output element**!
    2. Compound bounds checks (`while idx < 32 * n && ao >= 0 && ...`) sit inside the loop header and defeat `simd_avx2_match.zed`.
- **Disassembly Evidence (`transformer_attn_z` vs. `transformer_attn_c`):**
  - GCC: `apply_rope.constprop.0` = **441 insns (297 `ymm`/`zmm`, 0 spills)**; `main` = **2,781 insns (596 `ymm`/`zmm`)**, total **893 vector instructions** (while keeping `fast_exp.part.0` scalar!).
  - Zed: `mm_nt` (2,473 insns, 2 `idiv`, 55 `s1_int_drop`, 9 `s1_arr_get_checked`), `mm_tn_acc` (2,561 insns, 2 `idiv`), `mm_nn` (2,575 insns, 2 `idiv`), `apply_rope` (1,359 insns, 2 `idiv`). **0 SIMD**, **536** BigInt guards, **7,834** stack mem ops.
- **Concrete Action Plan (`< 1.0x` — BEATS GCC!):**
  1. **Algebraic:** Strength-reduce `idx div n` / `idx mod n` for power-of-2 `n in {32, 64, 128}` (`ir_opt_int_range.zed` + `fast_rem_bounds.zed`) or restore nested 2D `(i, j)` loops with pointer increments; constant-fold `1.0 / sqrt(16.0) -> 0.25`.
  2. **Zero-Aliasing / COW:** Hoist preheader bounds (`ao + 32*k <= cur.len`, `wo + n*k <= w.len`, `rc == 1`, `data_p`) via `ir_opt_arr_uniq.zed` + `ir_opt_licm_arr.zed`.
  3. **Vectorization (Beats GCC!):** Every dimension (`S=32, D=64, d_h=16, D_ff=128`) is a multiple of 4 (AVX2) and 8 (AVX-512):
     - Emit 4x4 register-blocked `ymm` (or 8-wide `zmm`) `#outerAcc4F64` micro-kernels in `simd_avx2_lower.zed` for `mm_nt`, `mm_tn_acc`, `mm_nn` (strict `k`-order accumulation = 100% bit-identical to scalar!).
     - Vectorize `apply_rope` 4-wide using `vmovupd` + `vshufpd`/`vaddsubpd`.
     - **Vectorize `fast_exp` 4-wide (`ymm`) inside SwiGLU (`4,096` elements fwd + `4,096` bwd) and attention softmax!** GCC kept `fast_exp.part.0` scalar — 4-wide SIMD Horner `fast_exp` + `2^k` via IEEE-754 exponent bit-shift (`vpsllq` + `vpaddq` instead of the `while e > 0` exponentiation-by-squaring loop!) yields a **3–5x speedup over GCC** on SwiGLU & softmax!
  4. **x64 Codegen:** `ir_opt_bigint_elim.zed` removes all **536** `g_s1_bigint_active` guards and **7,834** stack spills.

---

### 3.6 `nbody` — 3D Direct + 2D Barnes-Hut Quadtree Velocity-Verlet (`8.90x` -> target `0.45x–0.68x`)

- **Source Parity Audit (`nbody.c` 388 LOC vs. `nbody.zed` 460 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical initial orbital conditions, Plummer softening (`0.04`), `DT=0.005`, `BH_THETA2=0.25`, `BH_MAX_DEPTH=16`, `direct_n=128/steps=45` and `bh_n=256/steps=80` at `8x`, energy conservation, and position checksums.
  - **Severe Structural Asymmetries Found (Root of the `8.90x` Gap & `13.65x` 8x/1x Scaling):**
    1. `compute_accel_bh` (`nbody.zed:399-404`) allocates a brand-new `QuadTree()` (11 empty heap arrays growing via `.push()`) on **every single timestep** (80 timesteps!), whereas `nbody.c:339,324` allocates once (`qt_alloc`) and resets `qt->len = 0`.
    2. `compute_accel_direct` (`110-112`), `kick_drift_3d` (`184-189`), and `kick_3d` (`206-208`) allocate brand-new heap `[f64]` arrays via `.push()` on every timestep instead of in-place `RC=1` `.set()`.
    3. `run_bh` (`423-425`, 2D!) calls `kick_drift_3d` and `kick_3d`, wasting 33% allocation/copy work on unused `z`/`vz`/`az` arrays.
    4. `qt_force` (`366-388`) returns a heap-boxed `Force2` struct on every recursive call (4 calls/internal node), emitting `s1_f64_to_bits` (4), `s1_f64_from_bits` (4), and `s1_rc_drop` (12) per call!
    5. `qt_set_com`/`qt_set_body`/`qt_set_child` rebuild the 11-field `QuadTree` struct on every mutation.
- **Disassembly Evidence (`nbody_z` vs. `nbody_c`):**
  - GCC: `compute_accel_direct` = **113 insns** (SCALAR! `call sqrt@plt`, `0 ymm`!), `qt_force` = **119 insns**, `qt_insert` = **130 insns**.
  - Zed: `compute_accel_direct` = **1,130 insns**, `qt_force` = **2,092 insns**, `qt_insert` = **3,763 insns**, `compute_accel_bh` = **985 insns** (13 `s1_arr_empty`, 13 `s1_arr_push_rc`). **0 SIMD**, **276** BigInt guards, **93** `s1_arr_*`, **4,480** stack mem ops.
- **Concrete Action Plan (`< 1.0x` — BEATS GCC!):**
  1. **Algebraic / Allocation:**
     - Reuse `Bodies` buffers in-place (`RC=1` `.set()`) across all timesteps, add 2D `kick_drift_2d`/`kick_2d` for BH, and reuse a single pre-allocated `QuadTree` arena across timesteps (passing `qt_len` instead of `.push()`).
     - Unbox `Force2` return into `(xmm0, xmm1)` register pair (`ir_opt_escape_sroa.zed` + `lower_abi.zed`) — eliminates `s1_f64_to_bits`/`s1_f64_from_bits`/`s1_rc_drop` in `qt_force`, or transform `qt_force` to iterative stack traversal.
     - Inline `qt_set_com`/`qt_set_body`/`qt_set_child` + `ir_opt_field_steal.zed` to eliminate 11-field `QuadTree` rebuilds.
  2. **Zero-Aliasing / COW:** Replace `get_f`/`get_i` `@sentinel` wrappers with hoisted `b.n <= b.x.len && ...` preheader guards (`ir_opt_arr_uniq.zed` + `ir_opt_licm_arr.zed`), exposing raw `f64*` base pointers in `compute_accel_direct` and `qt_force`.
  3. **Vectorization (Beats Scalar GCC `compute_accel_direct`!):** Split the `j` loop in `compute_accel_direct` around `j == i` (`0..<i` and `(i+1)..<n`, removing the branch!) and vectorize 4-wide (`ymm`) with hardware **`vsqrtpd`** + **`vdivpd`** (strict IEEE-754 bit-exact!) — computing 4 pairwise interactions per iteration vs. GCC's scalar `sqrt@plt` (2.5x–3.5x faster than GCC!). Also emit inline hardware `sqrtsd` in `qt_force` (beating GCC's `sqrt@plt`!).
  4. **x64 Codegen:** `ir_opt_bigint_elim.zed` removes all **276** `g_s1_bigint_active` guards.

---

### 3.7 `mandelbrot_avx` — Deep-Zoom Mandelbrot Escape-Time (`2.87x` -> target `0.28x–0.40x`)

- **Source Parity Audit (`mandelbrot_avx.c` 178 LOC vs. `mandelbrot_avx.zed` 262 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical deep-zoom coordinates `(-0.743643887037151, 0.131825904205330)`, `SPAN=0.002`, `MAX_ITER=256`, `512x1024` at `8x`, cardioid + period-2 bulb fast rejection, strict IEEE-754 escape loop (`zx2 + zy2 <= 4.0`), 16-bin histogram, and FNV-1a64.
  - **Structural Asymmetry Found:** `mandelbrot_avx.c:118-127` unrolls 4 pixels per row into `row_buf`, whereas `mandelbrot_avx.zed:168-188` evaluates 1 pixel per iteration and folds split-32 FNV-1a + `bump_hist` inline (with `s1_int_bitand`/`s1_int_mul_slow`/`s1_int_shr`/`s1_int_bitxor`).
- **Disassembly Evidence (`mandelbrot_avx_z` `escape_pixel` at `0x402fc0`–`0x40308a`):**
  - **3 redundant `g_s1_bigint_active` global loads+tests+branches per inner Mandelbrot iteration** (`0x402fc0`, `0x403054`, `0x403064`) + `jo` overflow branch (`0x40304e`), despite `0 <= it <= 256`!
  - **8-instruction redundant boolean double-materialization** (`setae bl -> movzx rbx -> test rbx -> setne r12b -> movzx r12 -> mov rbx,r12 -> test rbx -> je`) instead of a single `ucomisd; jb`!
  - **Legacy 2-operand SSE2** (`movsd`+`addsd`/`mulsd`) adding 7 register-to-register `movsd` copies per iteration.
  - **GCC `main` ALSO kept `escape_pixel` scalar** (`ymm=1, pd128=1`, 602 insns)!
- **Concrete Action Plan (`< 1.0x` — CRUSHES GCC at `~0.28x`!):**
  1. **Algebraic / Vectorization (4-Wide AVX2 / 8-Wide AVX-512 Lockstep):**
     - Strip-mine `render_row` 4-wide (`ymm`, or 8-wide `zmm` on AVX-512F) in `simd_avx2_lower.zed` / `ir_opt_slp_f64.zed`:
       - Vectorize cardioid + period-2 bulb check across 4 lanes (`vcmppd` + `vmovmskpd`; if mask `== 0xF`, immediately return `[256, 256, 256, 256]`).
       - Lockstep inner loop: `vaddpd`, `vmulpd`, `vsubpd` (zero FMA -> 100% bit-exact IEEE-754!), `vcmppd` (`<= 4.0`), `vmovmskpd eax, ymm_m`; `test eax, eax; jz done`; `vpsubq ymm_it, ymm_it, ymm_m` (branchless per-lane increment).
     - Because GCC stayed scalar, 4-wide AVX2 delivers **~3.3x–3.8x over GCC (`~0.28x`)**, and 8-wide AVX-512 delivers up to **~6x (`~0.17x`)**!
  2. **Zero-Aliasing / COW:** Hoist `hist` (len 16) `rc == 1` + `data_p` out of `render_row` (`ir_opt_arr_uniq.zed`), turning `bump_hist` into `inc QWORD PTR [r_hist + bin*8]`.
  3. **x64 Codegen:**
     - Interprocedural constant propagation of `MAX_ITER = 256` into `escape_pixel` in `ir_opt_bigint_elim.zed` eliminates all 3 per-iteration `g_s1_bigint_active` checks + `jo` (and all 62 guards in the binary).
     - Short-circuit branch threading in `ir_opt_cfg_simplify.zed` / `x64_peephole.zed` collapses the 8-insn boolean materialization to `ucomisd; jb`.
     - Inline native 64-bit `imul`/`xor`/`shr`/`and` for FNV-1a in `render_row` (eliminating `render_row`'s 1,308 stack mem ops!).

---

### 3.8 `clevernet_bench` — HTTP/1.1 + HTTP/2 Zero-Copy Frame & Router (`5.87x` -> target `0.65x–0.85x`)

- **Source Parity Audit (`clevernet_bench.c` 694 LOC vs. `clevernet_bench.zed` 498 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical `1024 * scale` batches of 16 pipelined HTTP/1.1 keep-alive requests + 16 multiplexed HTTP/2 binary frames (9-byte headers, RFC 7541 HPACK indexed/literal blocks, interleaved DATA frames) across `/r0../r7`, dynamic `X-Req-Id` and `X-Route-Tag`, per-route FNV-32 + global FNV-64.
  - **Severe Structural Asymmetries Found:**
    1. **8x Element-Width Bloat:** `clevernet_bench.zed` represents all wire byte buffers (`h1`, `h2`, `pd`, `resp`) as `[int]` (64-bit slots = 8 bytes/char) vs. C's `uint8_t` (1 byte/char).
    2. `copy_slice` (`clevernet_bench.zed:39-43`) copies 1 `int64` per iteration via `s1_arr_get_checked` + `s1_arr_set_checked_rc`, whereas C calls `memcpy@plt` (AVX2 `vmovdqu`).
    3. `serialize_h1_resp` and `serialize_h2_resp` chain 7–21 `.set()` calls + `put_dec` (`v div 10` -> `idiv`) + `at(...)` `@sentinel` wrappers.
    4. `fold_resp` computes split-32 FNV-64 + FNV-32 with 3 `s1_int_mul_slow`, 4 `s1_int_bitand`, 2 `s1_int_bitxor` per response byte.
- **Disassembly Evidence (`clevernet_bench_z` vs. `clevernet_bench_c`):**
  - `serialize_h2_resp`: **4,989 insns** (vs. GCC **542 insns**, **9.2x bloat!**), 112 `s1_int_drop`, 27 `s1_rc_drop`, 21 `s1_arr_set_checked_rc`, 2 `idiv`.
  - `serialize_h1_resp`: **3,601 insns**, 84 `s1_int_drop`, 8 calls to `copy_slice`.
  - `parse_h1_headers`: **3,144 insns**, 81 `s1_int_drop`, 14 `s1_arr_get_checked`.
  - Total hot functions: **16,669 insns**, **753** BigInt guards, **85** `s1_arr_*`, **37** `s1_rc/box`, **7,841** stack mem ops.
- **Concrete Action Plan (`< 1.0x`):**
  1. **Algebraic:**
     - `fast_div_const.zed` magic-multiply (`mul 0xcccccccd >> 35`) + 2-digit `00..99` lookup table for `put_dec`, eliminating all `idiv` in `serialize_h1_resp`/`serialize_h2_resp`.
     - Fuse native 64-bit modular FNV-64 (`imul r, 0x100000001b3`) + 32-bit FNV-32 in `fold_resp` (recognizing split-32 `(hi, lo)` pattern or allowing unchecked `u64` wraparound in `ir_opt_bigint_elim.zed`).
  2. **Zero-Aliasing / Packed Representation:**
     - Specialize byte-range `[int]` (`[0..255]` proven by `ir_opt_int_range.zed`) into packed `u8` flat buffers (`ir_opt_str_bytes.zed` + `lower_arr_fast.zed`), cutting cache footprint 8x and lowering `copy_slice` to inline `vmovdqu` 16/32-byte copies (eliminating C's `memcpy@plt` call overhead for short 8–35B headers!).
     - Hoist `rc == 1` + `data_p` for `resp` (512B) and `st` (18 slots) at `run_h1`/`run_h2` entry (`ir_opt_arr_uniq.zed`), eliminating all 28 `s1_arr_set_checked_rc` and 27 `s1_rc_drop` calls.
  3. **Vectorization (Beats Scalar GCC HTTP/1.1 Parser!):** Use `zed/backend/x64_full/avx512_swar.zed` (`vpcmpeqb` + `vpmovmskb` + `tzcnt`) to scan 16–32 bytes/cycle for `\n`, `:`, `' '`, `\r`, `?` in `parse_h1_req`/`parse_h1_headers` and for case-insensitive `eq_pool` (`vpor 0x20` + `vpcmpeqb`) — beating GCC's scalar byte-by-byte header scanner!
  4. **x64 Codegen:** `ir_opt_bigint_elim.zed` removes all **753** `g_s1_bigint_active` guards; inline `at`, `copy_slice`, `hpack_varint`, `classify_method`.

---

### 3.9 `clevernet_h2_tls` — HTTP/2 + HPACK + TLS 1.3 AES-128-GCM (`1.46x` -> target `0.15x–0.75x`)

- **Source Parity Audit (`clevernet_h2_tls.c` 542 LOC vs. `clevernet_h2_tls.zed` 500 LOC):**
  - **Algorithmic Parity:** **EXACT.** Identical `4096 * scale` frames across 8 routes & 64 multiplexed HTTP/2 streams, 9-byte H2 framing, HPACK encode/decode, constant-time table-free AES-128-CTR (`gf_mul`/`gf_sq`/`gf_inv` S-box), 128-bit `gf128_mul` GHASH, tag verification, and FNV-1a64.
  - **Why `clevernet_h2_tls` is ALREADY at `1.46x`:** Over 95% of CPU time in both C (`3,240ms`) and Zed (`4,723ms`) is spent in bit-by-bit `sbox_byte` (160 calls per AES block) and 128-iteration `gf128_mul`. Crucially, **GCC `-O3` did NOT inline `gf_mul` (64 calls) or `gf_sq` (56 calls) inside `aes128_encrypt_block`**, and did NOT use AES-NI or PCLMULQDQ!
  - **Structural Asymmetries Found:**
    1. `gf128_mul` (`clevernet_h2_tls.zed:187-190,195`) multiplies `bit * v0` and `lsb * 3774873600` (`s1_int_mul_slow` x4!), whereas `clevernet_h2_tls.c:215-224` uses branchless mask `(0u - bit) & v0`.
    2. `sbox_byte` (`1,830 insns`) emits **33 `s1_int_shr`, 25 `s1_int_drop`, 13 `s1_int_bitand`, 5 `s1_int_bitxor`** calls!
- **Disassembly Evidence (`clevernet_h2_tls_z` vs. `clevernet_h2_tls_c`):**
  - GCC: `gf128_mul` = **76 insns, 0 spills, 0 calls**; `gf_sq` = **35 insns**; `gf_mul` = **88 insns**; `aes128_encrypt_block` = **2,930 insns** (64 `call gf_mul`, 56 `call gf_sq`).
  - Zed: `gf128_mul` = **1,008 insns, 575 stack mem ops**; `sbox_byte` = **1,830 insns**; `aes128_encrypt` = **1,141 insns**; `step_frame` = **11,276 insns**. Total hot: **6,883 insns**, **335** BigInt guards, **3,274** stack mem ops.
- **Concrete Action Plan (`< 1.0x` — Easiest Win to `< 0.75x`, ISA Tier to `< 0.15x`!):**
  1. **Tier 1 — Pure x64 Codegen (Drops Immediately to `~0.70x–0.85x`):**
     - `ir_opt_bigint_elim.zed` proves all AES/GHASH values are `u32` (`bitAnd(..., M8)` / `bitAnd(..., M32)`) -> eliminates all **335** `g_s1_bigint_active` guards and replaces all `s1_int_shr`/`s1_int_bitand`/`s1_int_bitxor`/`s1_int_bitor` with 1-cycle `shr`/`and`/`xor`/`or`.
     - Replace `bit * v` with `(0 - bit) & v` (`neg` + `and`) in `gf128_mul` and `gf_mul` (`bv_peephole.zed` / `x64_peephole.zed`), and pack the 128-bit GHASH state into two 64-bit register pairs using `shrd` (2x fewer shift/or ops than GCC's 4x32-bit `gf128_mul`!).
     - Inline `gf_sq` and unrolled `gf_mul` into `sbox_byte`, and inline `sub_word`/`shift_col` into `aes128_encrypt` (eliminating the 120 `call` instructions per block that GCC left in `aes128_encrypt_block`!).
  2. **Tier 2 — Algebraic / SWAR & Hardware ISA (Drops to `< 0.15x`!):**
     - **4-byte SWAR / 16-byte Bitsliced Constant-Time S-box** (or GF(2^4)^2 Canright tower-field S-box): computes all 4 bytes of `sub_word` (or all 16 bytes of a round) in parallel in registers (0 cache-timing side channels, ~4–8x faster than GCC's scalar `gf_inv`).
     - **Hardware ISA Idiom Recognition (`loop_idioms_simd.zed`):** Granite Rapids supports `aes`/`vaes`, `pclmulqdq`/`vpclmulqdq`, and `gfni`. Recognizing the 128-bit carry-less multiply + `0xE1000000` reduction in `gf128_mul` -> `pclmulqdq` and AES round -> `aesenc`/`aesenclast` drops runtime from `4,723ms` to `< 50ms` (`< 0.02x` vs. scalar C99).
  3. **Zero-Aliasing / COW:** Hoist `pt`, `ct`, `dec`, `aad` `rc == 1` + `data_p` out of `step_frame` (`ir_opt_arr_uniq.zed` + `ir_opt_escape_sroa.zed` on `PipeAcc`).

---

## 4. Prioritized Compiler Implementation Roadmap (All 9 Below `1.0x`)

| Priority | Compiler / Backend Workstream | Target Repo Files | Benchmarks Unlocked | Expected Speedup |
| :---: | :--- | :--- | :--- | :--- |
| **P0** | **Whole-Program `safe_i62` BigInt & Bitwise Call Elimination** (interproc param/array/bitmask ranges + inline `and`/`or`/`xor`/`shl`/`sar` + `neg`/`and` for `{0,1} * x`) | `zed/selfhost/stage1_driver/ir_opt_bigint_elim*.zed`, `ir_opt_int_range*.zed`, `zed/backend/x64_full/lower_bigint.zed` | **ALL 9** (removes 4,111 BigInt guards + ~50% stack spills) | **2.5x–4.5x** across all 9 (`clevernet_h2_tls` immediately `< 0.85x`!) |
| **P1** | **Preheader Bounds/RC/Ptr Hoisting + Struct-Field Array Uniqueness + Leaf Accessor Inlining** (inline `gi`/`si`/`gf`/`sf`/`gb`/`sb`/`at` before `arr_uniq`; hoist compound `while` bounds; `.rodata` const arrays) | `zed/selfhost/stage1_driver/ir_opt_arr_uniq*.zed`, `ir_opt_licm_arr*.zed`, `ir_opt_escape_sroa*.zed`, `ir_opt_field_steal*.zed` | **ALL 9** (removes 553 `s1_arr_*` + 205 `s1_rc/box` sites) | **2.0x–3.5x** on `fft_audio_eq`, `chess_perft`, `sat_dpll`, `nbody`, `clevernet_bench` |
| **P2** | **Short-Circuit Branch Threading + Cold-Stub Regalloc Preservation + Power-of-2 / `div 10` Strength Reduction** | `zed/selfhost/stage1_driver/ir_opt_cfg_simplify.zed`, `zed/backend/x64_full/regalloc.zed`, `x64_cold_stubs.zed`, `x64_peephole.zed`, `fast_rem_bounds.zed` | **ALL 9** (fixes 8-insn bool chain in `mandelbrot_avx` + `idiv` in `transformer_attn`/`fft_audio_eq`/`clevernet_bench`) | **1.3x–1.8x** across all 9 |
| **P3** | **Strict-IEEE-754 AVX2 (`ymm`) / AVX-512 (`zmm`) Vectorizer** (GEMV/GEMM `#outerAcc4F64`/`#dotOffF64`, FFT butterflies `half >= 4`, N-body 4-wide `vsqrtpd`/`vdivpd`, Mandelbrot 4/8-wide lockstep, 4-wide Horner `fast_exp`, Adam `vsqrtpd`) | `zed/backend/x64_full/simd_avx2_match.zed`, `simd_avx2_lower.zed`, `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed` | `mandelbrot_avx`, `fft_audio_eq`, `nbody`, `transformer_attn`, `microgpt` | **2.5x–4.5x** (pushes all 5 numeric/tensor suites to **`0.28x–0.85x`**!) |
| **P4** | **Bump-Arena / Stack Fixed-Buffer Reuse + Packed `u8`/`i32` Flat Arrays + SWAR Delimiter Scan & Crypto ISA Idioms** | `zed/selfhost/stage1_driver/ir_opt_bump_arena.zed`, `ir_opt_str_bytes*.zed`, `zed/backend/x64_full/avx512_swar.zed`, `loop_idioms_simd.zed` | `chess_perft`, `sat_dpll`, `nbody`, `clevernet_bench`, `clevernet_h2_tls` | **1.5x–3.0x** (closes `chess_perft`, `sat_dpll`, `clevernet_bench` to **`0.65x–0.92x`**; `clevernet_h2_tls` to **`< 0.15x`**) |

### Closing Verification Criteria
Once **P0–P4** land, re-run `scripts/bench_c_vs_zed_pmu.sh` on Core-0 (`--only` across all 9 benchmarks) and verify:
1. **100% bit-identical SHA-256 stdout** at `1x` and `8x`, with `ZED_S1_VERIFY_LIVE_ZERO=1` exit `0`.
2. **Retired instructions ratio (`Zed / GCC`) `< 1.00x`** and **wall-clock ratio `< 1.00x`** on all 9 benchmarks.
3. **`1x -> 8x` scaling** within `< 10.5x` on all `O(N)` and `O(N log N)` benchmarks (with `nbody` dropping from `13.65x` back to `~6.5x` once per-step `QuadTree` allocation is eliminated).
