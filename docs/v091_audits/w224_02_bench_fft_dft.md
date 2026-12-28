# Pre-v0.9.1 Audit: FFT, DFT, Convolution, and Signal-Processing Benchmarks (`w224_02`)

- **Scope:** All FFT, DFT, convolution, and signal-processing benchmarks in `ZedPL/zed-benchmarks`
  (audited at `c026069c`) evaluated against `ZedPL/zedc` (`e66c5a81`) and `s1_v25` x86-64 codegen.
- **Compiler & Reference Toolchains:** `s1_v25` (`check`, `fmt --check`, `emit-obj`, `run`) vs.
  `gcc -std=c11 -O3 -march=native -ffp-contract=off -Wall -Wextra -lm`.

## 1. Benchmark Inventory & Coverage Gap

A full scan of `ZedPL/zed-benchmarks/benchmarks/` and `manifest.json` finds **two** FFT/DSP
benchmarks and **zero** standalone DFT, 1D/2D convolution, FIR/IIR/biquad, or STFT benchmarks:

| Benchmark (`ZedPL/zed-benchmarks`) | Kernels | `s1_v25 check` | `s1_v25 fmt --check` | `s1_v25 run` | `s1_v25 emit-obj` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `benchmarks/fft_dsp_shootout/` | Split-Radix DIF FFT + 2D 5-pt Jacobi stencil | PASS (`25` fns, `1891` insts) | **FAIL** (format drift) | **FAIL** (`main` arity) | PASS (`61,912 B` `.o`) |
| `benchmarks/fft_radix2/` | Radix-2 Cooley-Tukey FFT/IFFT | PASS (`28` fns, `1725` insts) | **FAIL** (format drift) | **FAIL** (`main` arity) | PASS (`58,048 B` `.o`) |
| DFT / 1D-2D Convolve / FIR-IIR / STFT | *Absent from `ZedPL/zed-benchmarks`* | — | — | — | — |

**Coverage Gap:** `ZedPL/zedc/benchmarks/c_vs_zed/` already contains 25+ signal-processing, FFT,
and convolution benchmarks (including `fft2d_conv`, `fft_stockham_radix4`, `dsp_fft_radix4_f64`,
`math_fft_bluestein_arbitrary`, `audio_biquad_convolver_fft`, `audio_fft_convolver_biquad_eq`,
`dsp_polyphase_fir_resamp`, `dsp_stft_phase_vocoder`, `ml_conv2d_im2col_gemm`,
`ml_conv2d_winograd_f23`, `w96_fft_radix4_1d`) that are not yet mirrored in `ZedPL/zed-benchmarks`.
Additionally, `benchmarks/fft_radix2/README.md:16` still lists all Zed AOT metrics as `*Pending*`.

---

## 2. C-vs-Zed Parity, CLI, & Documentation Findings

### P1. Legacy `main(m: MainArgs)` Entry Signature Breaks `s1_v25 run` (Both Benchmarks)
- **Locations:** `benchmarks/fft_dsp_shootout/zed/main.zed:457-484` and
  `benchmarks/fft_radix2/zed/main.zed:458-462`.
- **Finding:** Both benchmarks declare `main(m: MainArgs)` using `m.args` and `m.stdout <- out;`.
  Running `s1_v25 run` fails immediately with `error: entry function main must take 0 arguments`
  (`rc=1`), even though `s1_v25 check` and `s1_v25 emit-obj` succeed.
- **Formatting Drift:** Both files also fail `s1_v25 fmt --check` (`rc=1`).

### P2. Twiddle-Table Algorithmic Divergence in `fft_radix2` (Non-Bit-Exact ULP Parity)
- **Locations:** `benchmarks/fft_radix2/c/main.c:62-70` vs.
  `benchmarks/fft_radix2/zed/main.zed:115-163`.
- **Finding:** `c/main.c:67-68` builds twiddles via `libm` `cos(ang)` / `sin(ang)` (which `gcc -O3`
  fuses into a single `sincos@plt` call), whereas `zed/main.zed:115-148` uses hand-rolled degree-13/14
  Horner polynomials `sin_oct` / `cos_oct` (`max_err = 2.046e-14` vs. `libm` per `README.md:7`).
  Unlike `fft_dsp_shootout` (where both `c/main.c:52-101` and `zed/main.zed:96-128` share the exact
  same degree-11/12 Taylor `sincos_pair` for 0-ULP parity), `fft_radix2` cannot guarantee bit-exact
  floating-point parity across `libm` versions or rounding edge cases near `mag * 1000.0` half-integers
  (`c/main.c:186`, `zed/main.zed:353`).

### P3. Stale `RC == 1` Documentation vs. Actual `set_f` Implementation in `fft_radix2`
- **Locations:** `benchmarks/fft_radix2/README.md:8,27` vs.
  `benchmarks/fft_radix2/zed/main.zed:109-112`.
- **Finding:** `README.md:8` and `README.md:27` claim `set_f` uses `[]` as its `#outOfBounds`
  fallback to avoid `RC == 2` receiver capture. In reality, `zed/main.zed:110-112` writes:
  ```zed
  local set_f(xs: [f64], idx: int, v: f64) -> [f64] = if idx >= 0 && idx < xs.len {
      xs.set(idx, v)
  } else { xs };
  ```
  The `else { xs }` branch retains a live reference to `xs` across the bounds branch and inverts the
  lowered block order (`bounds -> flat -> rc1`) relative to the `nz -> fl -> uq -> bn` shape expected
  by `zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed:110-149`.

### P4. Minor C11 Reference & Harness Hygiene Issues
- **Dead statement in `fft_dsp_shootout/c/main.c:73-74`:** `int64_t k = (int64_t)theta / 1;` is
  immediately overwritten on line 74 by `k = (int64_t)(theta / HALF_PI);`.
- **PMU harness multiplexing & startup noise (`fft_dsp_shootout/pmu_run.c:32-44, 68-82`):**
  `pmu_run.c` does not read `PERF_FORMAT_TOTAL_TIME_ENABLED` / `PERF_FORMAT_TOTAL_TIME_RUNNING` to
  reject multiplexed counters, and includes `fork()`/`execv()` setup in `CLOCK_MONOTONIC` wall time.
- **53-Iteration Software `trunc_to_int` vs. Hardware `vcvttsd2si`:**
  - **Locations:** `benchmarks/fft_dsp_shootout/zed/main.zed:76-93` and
    `benchmarks/fft_radix2/zed/main.zed:299-316` vs. `c/main.c:74,220-221,268` and `c/main.c:45,203`.
  - **Impact:** Disassembly of `zed$entry$trunc_to_int` (`fft_dsp.o`, `0x4e0..0x5a0`) confirms a
    53-iteration binary long-division loop (`cmp r8, 0x35; jge`) with two XMM-GPR `movq` bounces per
    bit and an unhoisted `0.5` (`0x3fe0000000000000`) `movabs` load per iteration (~1,166 insns/call
    vs. 1 `vcvttsd2si` in C11). At `N = 32,768` in `fft_dsp_shootout`, `trunc_to_int` is invoked
    `131,072` times (`32,768` in `gen_twiddles` + `65,536` in FFT checksum + `32,768` in stencil
    checksum), burning ~152.8M instructions outside the core butterflies.

---

## 3. Inner-Loop IR, Perceus, & Codegen Efficiency Audit (`s1_v25` vs. C11)

### 3.1 Static Disassembly Comparison (`objdump -dr`, x86-64)

| Kernel Function | C11 Insns | C11 AVX (`pd`/`sd`) | Zed Insns | Zed AVX | Zed `s1_arr_get_checked` | Zed `s1_arr_set_checked_rc` | Zed `g_s1_bigint_active` | Zed `s1_int_drop` | Zed `oob_tag_cmp` (`0x322fdf93`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fft_dsp`: `split_radix_stage` | — | — | `2,161` | `0` | `12` | `8` | `18` | `21` | `12` |
| `fft_dsp`: `split_radix_len2` | — | — | `609` | `0` | `4` | `4` | `6` | `7` | `4` |
| `fft_dsp`: `bit_reverse` | — | — | `753` | `0` | `4` | `4` | `11` | `9` | `4` |
| `fft_dsp`: `run_split_radix_fft` (whole FFT in C) | `565` | `250` (`111`/`94`) | `4,588`* | `0` | `22`* | `16`* | `44`* | `40`* | `22`* |
| `fft_dsp`: `stencil_step` / `run_heat_stencil` | `326` | `47` (`15`/`21`) | `901`* | `0` | `6`* | `1`* | `2`* | `0` | `6`* |
| `fft_r2`: `butterfly_block` | — | — | `1,112` | `0` | `6` | `4` | `6` | `6` | `6` |
| `fft_r2`: `bit_reverse_permute` | — | — | `642` | `0` | `4` | `4` | `8` | `6` | `4` |
| `fft_r2`: `scale_inplace` | — | — | `405` | `0` | `2` | `2` | `1` | `0` | `2` |
| `fft_r2`: `fft_radix2_inplace` (whole in C) | `178` | `65` (`5`/`57`) | `2,451`* | `0` | `12`* | `10`* | `23`* | `21`* | `12`* |

*\*Sum across the Zed functions inlined into the single C11 function (`gen_signal` + `gen_twiddles` +
`split_radix_stage` + `split_radix_len2` + `bit_reverse` + `run_split_radix_fft`; `stencil_step` +
`run_heat_stencil`; `bit_reverse_permute` + `butterfly_block` + `scale_inplace` +
`fft_radix2_inplace`).*

### 3.2 Concrete Root Causes & Exact Compiler / Benchmark Lines

#### F1. `split_radix_stage` Fails Loop Versioning — Per-Write Bounds, Uniqueness, and BigInt Guards Remain Hot
- **Benchmark:** `benchmarks/fft_dsp_shootout/zed/main.zed:183-252` (`split_radix_stage`, inner `blk`
  loop at lines `209-242`).
- **Observed Disassembly (`fft_dsp.o`, `0x1f00..0x262a`):** Unlike `stencil_step` and
  `butterfly_block`, `split_radix_stage` is **not** versioned into a branchless raw-pointer fast loop.
  Inside the innermost `i0` butterfly loop:
  - Per-write bounds checks (`cmp rax, r15; jbe 0x2797` at `0x255e`; `cmp r12, r15; jbe 0x27a6` at
    `0x2597`) and per-write `uniq_flag` tests (`test r9, r9; je` at `0x2567`; `test r10, r10; je` at
    `0x25a7`) execute on every 4-point butterfly.
  - `18` `g_s1_bigint_active` guards + `0x5a45444249000000` BigInt sentinel checks (e.g. `0x2531` and
    `0x25d1..0x2602` on `i0' = i0 + id`) and `21` `s1_int_drop` calls remain in the function.
  - `12` dead `#outOfBounds` (`0x322fdf93`) tag checks and `56` `movq` XMM-GPR bounces remain because
    `ir_opt_dead_oob_tag_elim` (`zed/selfhost/stage1_driver/ir_opt_dead_oob_tag_elim.zed:1-12`, Pass
    39) cannot fold unversioned checked loads.
- **Why:**
  1. `i0' = i0 + id` uses a loop-variant non-unit stride (`id' = 4 * id`, line `246`) and four
     strided offsets (`i0, i1, i2, i3`) where the loop header only checks `while i0 < n` (line `213`),
     so `ir_opt_flat_arr_hoist` (`ir_opt_pipeline.zed:405`) cannot prove `i3 < n` in the preheader.
  2. `is_idx`, `id`, `i0..i3`, `n4`, `stride` are unrefined `int`, blocking `ir_opt_bigint_elim`
     (`zed/selfhost/stage1_driver/ir_opt_bigint_elim_param_seed.zed:4` never seeds unbounded `int`).

#### F2. `butterfly_block` Versions Cleanly for Raw Pointers, but 40% of Its Fast Loop Is BigInt Guards
- **Benchmark:** `benchmarks/fft_radix2/zed/main.zed:200-229` (`butterfly_block`) and `244`
  (`fft_radix2_inplace`).
- **Observed Disassembly (`fft_r2.o`, `0x2160..0x2287`, 63 insns):** `ir_opt_flat_arr_hoist` (calling
  `ir_opt_flat_arr_raw_ptr`, `zed/selfhost/stage1_driver/ir_opt_flat_arr_hoist.zed:17`) **successfully**
  hoists `tw_re`, `tw_im`, `re`, `im` flat/RC1/bounds guards and emits raw `[base + idx*8]` `movsd`
  loads/stores with **0** inner-loop bounds checks, **0** RC checks, and **0** `oob_tag_cmp`!
- **Remaining Bottlenecks in the 63-Instruction Fast Loop:**
  1. **25/63 instructions (40%) are BigInt overflow/sentinel checks (`0x216d..0x21e4`):** `u = base + j`,
     `v = u + half`, and `idx = j * stride` each execute `jo slow` + `movabs r11, 0x5a45444249000000;
     xor; shr 0x18; je slow` because `base: int, half: int, stride: int` (`main.zed:201-203`) are
     unbounded and `fft_radix2_inplace` (`main.zed:244`) refines `n: int[1..]` with no upper bound
     (`..=65536`), preventing `ir_opt_bigint_elim_param_seed.zed:4` from seeding `i62` ranges.
  2. **Dead/spilled address `lea` instructions:** `0x2230` (`lea rax, [rsi+rbx*8]; mov [rbp-0xc8], rax`)
     is completely dead, and `0x2203`/`0x221d`/`0x225f` spills `&im[v]` to `[rbp-0xc0]` across 20 insns.
  3. **Unswitched `inv_sign` multiply (`0x2211: mulsd xmm1, xmm7`):** Executed on every butterfly even
     for forward FFT (`inv_sign == 1.0`), vs. C11 `inverse ? -tw_im[idx] : tw_im[idx]` (`c/main.c:110`).
  4. **Zero Stage-0/1 specialization & zero AVX2:** Stages `half = 1` and `half = 2` still execute
     full complex multiplies, and `avx=0` vs. C11's `65` AVX instructions.

#### F3. `stencil_step` Versions 4 of 5 Accesses — `if c >= 1` Traps One Residual Bounds Check & Unhoisted `0.25`
- **Benchmark:** `benchmarks/fft_dsp_shootout/zed/main.zed:354-374` (`stencil_step`).
- **Observed Disassembly (`fft_dsp.o`, `0x69b0..0x6a27`, 28 insns):** `s1_v25` hoists `cur` and `nxt`
  flat+RC1 checks (`0x6749..0x67c2`) and versions the `c` loop into raw-pointer increments for
  `cur[row_u + c]` (`[rdi]`), `cur[row_d + c]` (`[r8]`), `cur[row + c + 1]` (`[r9]`), and
  `nxt[row + c]` (`[r13]`).
- **Four Remaining Inner-Loop Defects in `0x69b0..0x6a27`:**
  1. **Residual bounds check on `cur[row + c - 1]` (`0x69cc..0x69dc`):** Because `loop c` starts at `0`
     with `if c >= 1` (`main.zed:361-364`), `row + c - 1` is only non-negative inside the `if`, so BCE
     cannot fold it in the preheader (`+4` insns + stack reload of `cur.len` from `[rbp-0x70]`).
  2. **Per-iteration `cmp rbx, 1; jl 0x6a0e` (`0x69bd`):** Redundant branch caused by starting `c = 0`
     instead of `initial .c = 1; while c < w - 1;` (likewise `r = 1` at line `354`).
  3. **Unhoisted `0.25` constant (`0x69f1..0x69ff`):** `movabs r10, 0x3fd0000000000000; movq xmm1, r10`
     materializes `0.25` inside the inner loop on every cell (missed by `ir_opt_fp_licm`).
  4. **Scalar-only (`avx=0`):** `c/main.c:254-257` auto-vectorizes across 4 `f64` lanes (`15` `pd` AVX
     insns), while Zed runs 1 scalar `f64`/iter and reloads `w - 1` from `[rbp-0x78]` (`0x69b0`).

#### F4. Four Dedicated DSP/Numeric Compiler Passes Exist in `zedc` but Are Unwired in `ir_opt_pipeline.zed`
Inspecting `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:376-475` and
`zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed:62-66` reveals that four already-built
optimization modules are **not dispatched** in the active `s1_v25` pipeline:
1. `ir_opt_fft_butterfly.zed` (FFT butterfly loop versioning & raw-pointer linearization — note also
   `ir_opt_fft_butterfly_helpers.zed:440-444` rejects loops containing any `IR[#call]`, so it requires
   BigInt elimination and array lowering to run before it).
2. `ir_opt_v11_dense_tensor_bce_licm.zed` (2D stencil/tensor BCE & row-base LICM).
3. `ir_opt_v12_loop_cow_hoist.zed` (loop-carried COW `ensure_unique` hoist, explicitly matching
   `s1_arr_set_checked_rc -> s1_arr_set_checked_rc_unique` at lines `116-117`).
4. `ir_opt_v12_avx2_fma_unroll4.zed` (4-wide AVX2 FMA & 4x unit-stride flat `f64` unrolling).

#### F5. Dynamic Push Construction & Tuple Boxing Overhead
- `fft_dsp_shootout/zed/main.zed:151-180,346-351` (`gen_signal`, `gen_twiddles`, `init_heat_grid`) and
  `fft_radix2/zed/main.zed:151-163,275-296` (`build_twiddles`, `build_signal`) construct `N`-element
  `[f64]` buffers via repeated `.push()` (`s1_arr_push_rc` with geometric reallocs), whereas C11
  allocates exact-sized buffers once (`malloc(n * sizeof(double))`).
- `fft_radix2/zed/main.zed:275,331` (`build_signal`, `run_fft_pipeline`) return 5-tuples, triggering
  `s1_box_alloc` (`1` call each in `fft_r2.o`) when `ir_opt_multival_reg_ret` (`-11`) hits its
  register-return arity cap.

---

## 4. Prioritized Action Plan

1. **Benchmark Parity & Hygiene (`ZedPL/zed-benchmarks`):**
   - Update `main` to v0.9.1 CLI conventions and run `s1_v25 fmt` on both `fft_dsp_shootout/zed/main.zed`
     and `fft_radix2/zed/main.zed`.
   - Replace the 53-iteration `trunc_to_int` loop in both benchmarks with native `int(x)` truncation
     (eliminating ~152.8M wasted instructions at `N = 32,768` in `fft_dsp_shootout`).
   - Add bounded range refinements (`n: int[16..=65536]`, `base/half/stride: int[0..=65536]`,
     `w/h: int[64..=256]`) and start `stencil_step` loops at `r = 1`, `c = 1` to eliminate BigInt
     guards and the residual `cur[row + c - 1]` bounds check.
   - Align `fft_radix2` twiddle generation between `c/main.c` and `zed/main.zed` (shared strict-IEEE
     polynomial or `libm` intrinsic) and fix the stale `set_f` claim in `fft_radix2/README.md:8,27`.
   - Promote representative DFT, 1D/2D convolution, and FIR/biquad benchmarks from
     `zedc/benchmarks/c_vs_zed/` into `ZedPL/zed-benchmarks` to close the signal-processing coverage gap.
2. **Compiler Pushdown (`ZedPL/zedc/zed/selfhost/stage1_driver/`):**
   - Wire `ir_opt_v12_loop_cow_hoist`, `ir_opt_v11_dense_tensor_bce_licm`, `ir_opt_fft_butterfly`,
     and `ir_opt_v12_avx2_fma_unroll4` into `ir_opt_pipeline.zed` behind fail-closed `ir_validate`
     gates after `ir_opt_bigint_elim` (`-7`) and `ir_opt_flat_arr_hoist` (`30`).
   - Extend `ir_opt_fp_licm` to hoist FP literal `movabs`/`movq` materializations (`0.25`, `0.5`) out
     of inner loops, and add dead-`lea` / stack-spill cleanup in x86-64 lowering (`butterfly_block`).
   - Teach `ir_opt_flat_arr_raw_ptr` to version strided power-of-two loops (`i0' = i0 + id`) with
     preheader `i0_max + 3 * n4 < len` guards so `split_radix_stage` matches `butterfly_block`.
