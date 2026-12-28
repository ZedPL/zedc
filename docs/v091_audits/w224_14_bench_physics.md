# Wave 224 Audit (w224_14): SIMD & IEEE-754 `f64` Parity Audit for SPH Fluid, Molecular Dynamics, Finite-Element, and RK4 ODE Benchmarks

- **Task ID**: `w224_14_bench_audit_physics_fluid_md`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **C Baseline Compiler**: `gcc -std=c11 -O3 -march=native -ffp-contract=off`
- **Repository Baselines**: `ZedPL/zedc` `origin/main` (`27b4072`) and `ZedPL/zed-benchmarks` `origin/main` (`c026069`)
- **Method**: Audited all 20 exact-match SPH fluid (5), molecular dynamics (2), finite-element / FEM (12), and RK4 ODE (1) C-vs-Zed benchmarks in `ZedPL/zedc` (`benchmarks/c_vs_zed/`) plus the 4 closest physics/ODE/CG counterparts in `ZedPL/zed-benchmarks` (`nbody`, `sparse_cg_solver`, `physika`, `ml_pushdown_shootout/zed/w3_vmap_grad_scan.zed`). Executed `s1_v25 check` and `s1_v25 emit-obj` on all 24 Zed entry points, compiled all 21 C counterparts with `gcc -std=c11 -O3 -march=native -ffp-contract=off -c`, disassembled every ELF64 object with `objdump -dr`, mapped loop backedges (`hdr..backedge`) to separate hot inner-loop calls and FP instructions from cold/exit paths, and traced every IR/codegen gap to exact file+line locations in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

## Executive Summary

| Gate / Audit Dimension | Result | Concrete Findings |
|---|---|---|
| Corpus Location (`zed-benchmarks` vs `zedc`) | **20 in `zedc`, 4 related in `zed-benchmarks`** | `ZedPL/zed-benchmarks` (`c026069`) has **0** standalone SPH fluid, molecular dynamics, FEM, or RK4 ODE benchmarks (only rigid-body `physika`, symplectic `nbody`, `sparse_cg_solver`, and RK2 midpoint `ml_pushdown_shootout/zed/w3_vmap_grad_scan.zed`). All **20** exact-match SPH/MD/FEM/RK4 C-vs-Zed pairs reside under `ZedPL/zedc/benchmarks/c_vs_zed/`. |
| `s1_v25 check` & `s1_v25 emit-obj` | **24 / 24 PASS** | Zero front-end, typecheck, or Low-ZIR validation failures across all 24 benchmarks. |
| Packed `f64` SIMD / AVX2 Parity vs C | **P1 SYSTEMIC (0 / 24 vectorized)** | Zed `s1_v25` emits **0 packed `f64` SIMD instructions (`*pd`) and 0 `%ymm` register operands** across all 24 benchmarks. GCC `-O3 -march=native -ffp-contract=off` emits **1,129 packed `f64` SIMD instructions (`vaddpd`/`vmulpd`/`vsubpd`/`vdivpd`/`vsqrtpd`)** and **6,690 `%ymm` operands** across the 21 C baselines (up to 162 packed `f64` ops in `sim_fem_cg_precond_poisson_3d` and 111 in `num_rk4_lorenz_batch`). |
| IEEE-754 `f64` Precision & Non-Contraction | **PASS (Semantic Parity)** | All 18 floating-point `c_vs_zed` pairs + 4 `zed-benchmarks` suites use strict IEEE-754 `f64` (`double` in C, `f64` in Zed) with hardware `sqrt` (`sqrtsd`) only, zero `libm` transcendental calls (`sin`/`cos`/`exp`/`log`/`pow`), zero `f32`/`float` drift, and strict `-ffp-contract=off` default (`zed/backend/x64_full/pipeline.zed:124-126`). |
| Hot-Loop Checked Indexing & RC/Boxing | **P1 SYSTEMIC** | 23 of 24 benchmarks retain `s1_arr_get_checked` (up to **182** in `physika`, **146** in `fem_elastic_tet_cg`), `s1_arr_set_checked_rc` (up to **184** in `fem_elastic_tet_cg`), `s1_box_alloc` (up to **63** in `physika`), and `s1_rc_drop` (up to **554** in `physika`) inside loop backedges. **9** IR BCE/hoist/SLP passes in `ir_opt_pipeline.zed` and **8** AVX2 loop-vectorization passes in `zed/backend/x64_full/` have **0** live call sites. |
| Hot-Loop `f64` <-> `int` Runtime Calls | **P1 / P2** | `s1_f64_bits_round_i64` (up to **17** in-loop calls in `sim_molecular_dynamics_lj`) and `s1_int_to_lowfloat` (up to **15** in-loop calls in `fem_poisson` and `sim_fem_2d_elasticity`) survive inside hot loops instead of inline `cvttsd2si` / `cvtsi2sd`. |
| Integer-Only Multicore Micro-Kernels | **P2 (Scope Gap)** | `sim_sph_fluid_par` and `sim_molecular_dynamics_par` use **0 `f64` instructions** in both C and Zed; both are 64-bit integer fixed-point 3-particle micro-kernels rather than `f64` SPH/MD simulations. |

## 1. Full 24-Benchmark SIMD, `f64`, and Hot-Loop Disassembly Matrix

Every Zed metric below counts instructions and `R_X86_64_PLT32`/`R_X86_64_PC32` calls strictly inside loop backedge intervals (`target <= branch_addr`) of the `s1_v25 emit-obj` ELF64 output. C metrics count packed `f64` SIMD ops (`v?addpd`/`subpd`/`mulpd`/`divpd`/`sqrtpd`/`fmadd*pd`), scalar `f64` ops (`*sd`), and `%ymm` operands from `gcc -std=c11 -O3 -march=native -ffp-contract=off -c`.

| # | Benchmark | Family | Zed `pk64` / `ymm` | C `pk64` / `ymm` | Zed Loop `f64` | Loop `get_chk` / `set_chk` | Loop `box` / `rc_drop` | Loop `f64` RT Calls |
|---|---|---|---|---|---|---|---|---|
| 1 | `sim_sph_fluid_2d` | SPH (`zedc`) | `0` / `0` | **30** / **212** | 169 | 46 / 23 | 7 / 63 | 20 (`bits_round:6`, `from_bits:2`) |
| 2 | `sim_sph_fluid_par` | SPH (`zedc`) | `0` / `0` | `0` / 25 | 0 | 66 / 0 | 0 / 54 | 0 (integer fixed-point) |
| 3 | `sim_sph_wcsph_3d` | SPH (`zedc`) | `0` / `0` | **59** / **377** | 304 | 75 / 36 | 11 / 73 | 36 (`bits_round:12`) |
| 4 | `sph_fluid_3d` | SPH (`zedc`) | `0` / `0` | **8** / **30** | 164 | 50 / 21 | 8 / 62 | 31 (`bits_round:16`, `from_bits:2`) |
| 5 | `simulation/sph_fluid` | SPH (`zedc`) | `0` / `0` | **33** / **86** | 174 | 48 / 17 | 7 / 63 | 27 (`bits_round:3`, `f64_ieee_words:4`) |
| 6 | `sim_molecular_dynamics_lj` | MD (`zedc`) | `0` / `0` | **25** / **171** | 473 | 65 / 51 | 6 / 114 | 43 (`bits_round:17`, `i2f:14`) |
| 7 | `sim_molecular_dynamics_par` | MD (`zedc`) | `0` / `0` | `0` / 25 | 0 | 66 / 0 | 0 / 54 | 0 (integer fixed-point) |
| 8 | `algorithms/fem_cg` | FEM (`zedc`) | `0` / `0` | **73** / **591** | 223 | 35 / 8 | 2 / 78 | 12 (`bits_round:2`, `i2f:8`) |
| 9 | `fem_elastic_tet_cg` | FEM (`zedc`) | `0` / `0` | **84** / **513** | 632 | **146** / **184** | 10 / 97 | 16 (`bits_round:6`, `i2f:3`) |
| 10 | `fem_elasticity_2d` | FEM (`zedc`) | `0` / `0` | **72** / **333** | 392 | 81 / 19 | 6 / 71 | 20 (`bits_round:10`, `i2f:7`) |
| 11 | `fem_poisson` | FEM (`zedc`) | `0` / `0` | **137** / **492** | 306 | 35 / 14 | 4 / 43 | 24 (`bits_round:8`, `i2f:15`) |
| 12 | `physics_fem_stiffness` | FEM (`zedc`) | `0` / `0` | **111** / **443** | 317 | 96 / 34 | 7 / 123 | 16 (`bits_round:6`, `i2f:6`) |
| 13 | `sim/fem_elastic_2d` | FEM (`zedc`) | `0` / `0` | **63** / **279** | 327 | 82 / 27 | 7 / 55 | 11 (`bits_round:5`, `i2f:2`) |
| 14 | `sim_fem_2d_elasticity` | FEM (`zedc`) | `0` / `0` | **14** / **284** | 349 | 128 / 61 | 5 / 82 | 22 (`bits_round:6`, `i2f:15`) |
| 15 | `sim_fem_cg_precond_poisson_3d` | FEM (`zedc`) | `0` / `0` | **162** / **444** | 334 | 56 / 21 | 2 / 185 | 16 (`i2f:10`) |
| 16 | `sim_fem_elastic_2d` | FEM (`zedc`) | `0` / `0` | **37** / **137** | 332 | 124 / 65 | 6 / 107 | 17 (`bits_round:5`, `i2f:6`) |
| 17 | `sim_fem_elastic_mesh` | FEM (`zedc`) | `0` / `0` | **38** / **232** | 362 | 87 / 26 | 10 / 84 | 23 (`bits_round:3`, `i2f:7`, `fnv64_f64:7`) |
| 18 | `sim_fem_elastic_truss_cg` | FEM (`zedc`) | `0` / `0` | **34** / **321** | 435 | 131 / 48 | 9 / 105 | 23 (`bits_round:4`, `i2f:5`, `fnv64_f64:6`) |
| 19 | `sim_fem_elasticity_cg_mesh` | FEM (`zedc`) | `0` / `0` | **65** / **428** | 544 | **136** / **80** | 15 / 97 | 27 (`bits_round:14`, `i2f:1`) |
| 20 | `num_rk4_lorenz_batch` | RK4 (`zedc`) | `0` / `0` | **111** / **468** | 205 | 50 / 34 | 0 / 76 | 19 (`bits_round:3`, `f64_ieee_words:12`) |
| 21 | `nbody` | Physics (`zed-benchmarks`) | `0` / `0` | — | 388 | **0** / **0** | 13 / 34 | 4 (`fmt_f64_9:4`) |
| 22 | `sparse_cg_solver` | FEM/CG (`zed-benchmarks`) | `0` / `0` | — | 160 | 85 / 20 | 5 / 129 | 0 |
| 23 | `physika` | Physics (`zed-benchmarks`) | `0` / `0` | — | 800 | **182** / **101** | **63** / **554** | 35 |
| 24 | `ml_pushdown_shootout` (`w3`) | RK2 ODE (`zed-benchmarks`) | `0` / `0` | **20** / **483** | 287 | 3 / 1 | 1 / 20 | 19 (`bits_round:10`, `i2f:7`) |

All 24 benchmarks pass `s1_v25 check` (`rc=0`) and `s1_v25 emit-obj` (`rc=0`). Object sizes range from `27,024 B` (`w3_vmap_grad_scan`) to `418,272 B` (`physika`).

## 2. Systemic Compiler & IR Root Causes

### Finding P1-1: Zero Packed `f64` AVX2 Auto-Vectorization Across All 24 Physics Benchmarks (`0 %ymm` vs `1,129` C Packed `f64` Ops)

- **Severity**: **P1 (Systemic SIMD Parity Gap)**
- **Symptom**: Despite `zed/selfhost/stage1_driver/ir_build.zed:46` enabling `host_features: TIER_V3_PLUS_MASK` (which sets `FEAT[#avx2]` and `FEAT[#fma]`), `s1_v25` emits strictly scalar SSE2 (`addsd`/`subsd`/`mulsd`/`divsd`/`sqrtsd`) and **0** packed `f64` (`*pd`) or `%ymm` instructions on all 24 physics benchmarks.
- **Exact File+Line Root Causes**:
  1. **Single-Block & Fixed-Shape Whole-Function Gates on Wired AVX2 Matchers**:
     - `zed/backend/x64_full/pipeline.zed:114-119` dispatches AVX2 only through `x64_subc_wire_try_fast_unit(f, ap)` and `x64_try_avx2_autovec_unit(f, ap)`.
     - `zed/backend/x64_full/x64_avx2_fma_autovec.zed:413-463` requires `fn.num_blocks == 1` (line `417`), exactly 4 `i64` raw-pointer params (`k = 0..3`, lines `420-427`), and exactly `st_n == 4` contiguous `IR[#store_f64]` instructions computing `out[k] = a[k] * b[k] + c[k]` (lines `435-448, 463`). No multi-block physics loop (`num_blocks >= 3`) can ever match.
     - Its fallback `avext_try_noncontract_bytes` (`zed/backend/x64_full/x64_avx2_fma_autovec.zed:477`, implemented in `zed/backend/x64_full/x64_avx2_autovec_ext.zed:4-6, 42-60`) only recognizes synthetic 1-block 4-wide unrolled `f64` or exact 4-block counted AXPY/scale/3-ptr binop shapes on raw pointer params with zero calls.
     - `zed/backend/x64_full/pipeline_opt_stages.zed:486` wires `x64_v7_opt_unit` (`zed/backend/x64_full/x64_v7_avx2_sib_opt.zed:446-484`), which runs SIB folding, branch fusion, VN, spill promotion, and XMM retargeting, but does **not** invoke its AVX2 loop vectorizer (`x64_v7_avx2_vec_ir` / `x64_v7_avx2_sib_vec.zed`).
  2. **8 Implemented Backend AVX2 Vectorizers Have 0 Live Call Sites**:
     - `zed/backend/x64_full/x64_avx2_f64_loop_vec.zed` (`0` call sites in `x64_full` pipeline/driver)
     - `zed/backend/x64_full/x64_v8_general_avx2_vec.zed` (`0` call sites)
     - `zed/backend/x64_full/x64_v11_avx2_flat_vec.zed` (`0` call sites)
     - `zed/backend/x64_full/x64_avx2_noncontract_vec.zed` (`0` call sites)
     - `zed/backend/x64_full/simd_avx2.zed` (`0` call sites)
     - `zed/backend/x64_full/x64_v7_avx2_sib_vec.zed` (`0` call sites)
     - `zed/backend/x64_full/x64_v11_avx2_fma_unroll.zed` & `x64_v11_avx2_reduction_vec.zed` (imported only in `x64_subc_pipeline_wire.zed:39-42` for whole-function raw-pointer fast-dispatch, which cannot match any loop containing `s1_arr_get_checked` or `s1_arr_set_checked_rc`).
  3. **Fallback `pipeline.zed:326` Uses `TIER_BASELINE_MASK`**:
     - Any IR unit built through `pipeline.zed:326` defaults `host_features: TIER_BASELINE_MASK` (no AVX2).

### Finding P1-2: Unwired IR BCE, Raw-Pointer Hoist, and SLP Passes Block Both Scalar Speed and SIMD Eligibility

- **Severity**: **P1 (Systemic Prerequisite for SIMD)**
- **Symptom**: Even simple counted `0..<N` vector loops (e.g., `algorithms/fem_cg.zed:88-110` `vec_dot`/`vec_axpy`/`vec_xpby`, `sim_fem_cg_precond_poisson_3d.zed:333-347` `dot_prod`/`axpy_add`, `num_rk4_lorenz_batch.zed:218-260` `rk4_stage1..4`) emit `s1_arr_get_checked` and `s1_arr_set_checked_rc` inside every iteration. Any runtime call inside a loop body immediately disqualifies every backend AVX2 pattern matcher (`!ir_is_call`).
- **Exact File+Line Root Causes**:
  - **9 implemented IR passes in `zed/selfhost/stage1_driver/` have `0` call sites in `ir_opt_pipeline*.zed`**:
    1. `ir_opt_iv_nonneg_bce.zed` (0 hits) — non-negative induction-variable bounds-check elimination.
    2. `ir_opt_v11_dense_tensor_bce_licm.zed` (0 hits) — dense array BCE + LICM.
    3. `ir_opt_flat_arr_raw_ptr.zed` (0 hits) — lowers flat `[f64]`/`[int]` loops to raw `IR[#load_f64]`/`IR[#store_f64]` pointers.
    4. `ir_opt_raw_farr_hoist.zed` (0 hits) — hoists flat array base pointers out of loops.
    5. `ir_opt_v12_flat_arr_ptr_hoist.zed` (0 hits) — v12 flat array pointer hoisting.
    6. `ir_opt_slp_f64.zed` (0 hits) — IR-level 4-wide `f64` SLP vectorization.
    7. `ir_opt_v12_avx2_fma_unroll4.zed` (0 hits) — 4-wide unroll/AVX2 preparation.
    8. `ir_opt_nbody_outer_licm.zed` (0 hits) — outer-loop LICM for pairwise physics loops.
    9. `ir_opt_v11_loop_scalarize_licm.zed` (0 hits) — loop record scalarization + LICM.

### Finding P1-3: Hot-Loop `s1_int_to_lowfloat` and `s1_f64_bits_round_i64` Runtime Calls

- **Severity**: **P1 / P2 (Scalar `f64` <-> `int` Bottleneck)**
- **Symptom**: Up to **17 `s1_f64_bits_round_i64`** calls (`sim_molecular_dynamics_lj`) and **15 `s1_int_to_lowfloat`** calls (`fem_poisson`, `sim_fem_2d_elasticity`) execute inside hot physics loops instead of hardware `cvttsd2si` / `cvtsi2sd`.
- **Exact File+Line Root Causes**:
  1. `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:21` imports **only** `optimize_i2f_const_fn` from `ir_opt_i2f_elim.zed`, leaving `optimize_i2f_range_fn` (`ir_opt_i2f_elim.zed:141`) and `optimize_i2f_ws_free_fn` (`ir_opt_i2f_elim.zed:148`) unwired. Consequently, non-constant loop-variable casts `f64(i)` lowered at `zed/selfhost/stage1_driver/lower_num_fast.zed:160` and `lower_float_ieee.zed:337` remain `s1_int_to_lowfloat(v, 0)` calls even when `i` is a bounded `int` loop counter.
  2. `zed/selfhost/stage1_driver/lower_f64_round.zed:232, 267` lowers every `int(f64)` (`floor`/`trunc`/`round`) on finite exponents `exp < 1075` to `emit_rt_call(..., "s1_f64_bits_round_i64", [op_v, w0])` rather than an inline `cvttsd2si` fast-path for `|x| < 2^52`. In SPH and MD spatial-hash grid loops (`cell_x`, `cell_y`, `cell_coord`), this puts a runtime call on every particle coordinate every timestep.

## 3. Family-by-Family C-vs-Zed Parity Findings

### 3.1 SPH Fluid Benchmarks (5 Suites in `zedc/benchmarks/c_vs_zed/`)

1. **`sim_sph_fluid_2d`** (`sim_sph_fluid_2d.zed:1-448` vs `sim_sph_fluid_2d.c:1-322`):
   - **Algorithmic & `f64` Parity**: **PASS**. Exact match on 384 particles (`16x24` dam), `32x16` spatial grid, `DOMAIN_W=2.0`, `DOMAIN_H=1.0`, `H_RAD=0.0625`, `RHO0=1000.0`, `K_GAS=250.0`, `VISC=2.0`, `GRAV_Y=-9.81`, `DT=0.001`, Poly6/Spiky/Viscosity kernels, Kick-Drift-Kick leapfrog, and hardware `sqrt` (`sim_sph_fluid_2d.zed:271`).
   - **IR/SIMD Gap**: C emits **30 packed `f64` ops (`212 %ymm`)** over flat SoA arrays (`sim_sph_fluid_2d.c:47-54`). Zed emits **0 packed `f64`**, **46 `s1_arr_get_checked`**, **23 `s1_arr_set_checked_rc`**, **7 `s1_box_alloc`**, and **63 `s1_rc_drop`** in hot loops. Specifically, `force_particle` (`sim_sph_fluid_2d.zed:234-279`) accesses all 8 particle arrays via `gf`/`gi` wrappers and returns a boxed `(f64, f64)` tuple (`line 245, 311`), while `cell_x`/`cell_y` (`lines 251-252`) call `s1_f64_bits_round_i64` (`6` loop sites).
2. **`sim_sph_wcsph_3d`** (`sim_sph_wcsph_3d.zed:1-834` vs `sim_sph_wcsph_3d.c:1-441`):
   - **IR/SIMD Gap**: C emits **59 packed `f64` ops (`377 %ymm`)**. Zed emits **0 packed `f64`**, **75 `s1_arr_get_checked`**, **36 `s1_arr_set_checked_rc`**, **11 `s1_box_alloc`**, **73 `s1_rc_drop`**, and **12 `s1_f64_bits_round_i64`** in hot loops. `force_cell_chain` (`sim_sph_wcsph_3d.zed:441-476, 555`) passes and returns a heap-boxed `ForceAccum` struct across every 27-neighbor cell chain call.
3. **`sph_fluid_3d`** (`sph_fluid_3d.zed` vs `sph_fluid_3d.c`) & **`simulation/sph_fluid`** (`simulation/sph_fluid.zed` vs `simulation/sph_fluid.c`):
   - **IR/SIMD Gap**: C emits **8** (`30 %ymm`) and **33** (`86 %ymm`) packed `f64` ops respectively. Zed emits **0 packed `f64`**, **50/21** and **48/17** checked array get/set calls, and **16** / **3** `s1_f64_bits_round_i64` calls in loops. `simulation/sph_fluid.zed` also uses a manual `f64_ieee_words` loop (`4` calls) rather than a single-instruction `movq` bitcast.
4. **`sim_sph_fluid_par`** (`sim_sph_fluid_par.zed:1-40+` vs `sim_sph_fluid_par.c:1-35+`):
   - **Parity Finding (P2 — Non-`f64` Micro-Kernel)**: Both C and Zed implement a **pure 64-bit integer fixed-point (`int64_t`/`int`) 3-particle kernel** (`0` scalar or packed `f64` ops in either binary). Zed uses `@foreign("c", "__rt_syscall6")` (`sim_sph_fluid_par.zed:3-16`) for raw Linux `clone` threading vs `pthread_t` in C (`sim_sph_fluid_par.c:1, 12`). It does not test `f64` or SIMD parity.

### 3.2 Molecular Dynamics Benchmarks (2 Suites in `zedc/benchmarks/c_vs_zed/`)

1. **`sim_molecular_dynamics_lj`** (`sim_molecular_dynamics_lj.zed:1-489` vs `sim_molecular_dynamics_lj.c:1-455`):
   - **Algorithmic & `f64` Parity**: **PASS**. Exact match on `6x6x6` FCC lattice (`864` atoms, `BOX_L=11.292432346572342`, `RC2=6.25`, `RLIST2=7.84`, `DT=0.004`), `4x4x4` cell list, CSR Verlet neighbor list, and Velocity-Verlet NVE integration (`sim_molecular_dynamics_lj.zed:4-40` vs `sim_molecular_dynamics_lj.c:80-126`).
   - **IR/SIMD Gap**: C emits **25 packed `f64` ops (`171 %ymm`)**. Zed emits **0 packed `f64`**, **473 scalar `f64` ops**, **65 `s1_arr_get_checked`**, **51 `s1_arr_set_checked_rc`**, **6 `s1_box_alloc`**, **114 `s1_rc_drop`**, **17 `s1_f64_bits_round_i64`** (`cell_coord` at `sim_molecular_dynamics_lj.zed:84-85, 152-154, 206-208`), and **14 `s1_int_to_lowfloat`**.
   - **Layout Note**: Both C and Zed pack positions as AoS stride-3 (`pos[3*i + 0/1/2]`, `sim_molecular_dynamics_lj.zed:152-154`, `sim_molecular_dynamics_lj.c:124-126`), which limits even GCC's AVX2 vectorization to velocity/KE/initialization loops rather than the LJ pair-force loop.
2. **`sim_molecular_dynamics_par`** (`sim_molecular_dynamics_par.zed` vs `sim_molecular_dynamics_par.c`):
   - **Parity Finding (P2 — Non-`f64` Micro-Kernel)**: Identical pattern to `sim_sph_fluid_par`: **0 `f64` ops** in both C and Zed (pure `int64_t`/`int` fixed-point kernel; `66 s1_arr_get_checked` and `54 s1_rc_drop` in Zed).

### 3.3 Finite-Element (FEM) Benchmarks (12 Suites in `zedc/benchmarks/c_vs_zed/` + `sparse_cg_solver` in `zed-benchmarks`)

- **Algorithmic & `f64` Parity**: **PASS** across all 12 FEM benchmarks (`algorithms/fem_cg`, `fem_elastic_tet_cg`, `fem_elasticity_2d`, `fem_poisson`, `physics_fem_stiffness`, `sim/fem_elastic_2d`, `sim_fem_2d_elasticity`, `sim_fem_cg_precond_poisson_3d`, `sim_fem_elastic_2d`, `sim_fem_elastic_mesh`, `sim_fem_elastic_truss_cg`, `sim_fem_elasticity_cg_mesh`). All use strict IEEE-754 `f64` CSR assembly + Jacobi-preconditioned Conjugate Gradient (PCG) with zero transcendental calls.
- **Massive AVX2 Vectorization Gap in CG Vector Primitives (`vec_dot`, `vec_axpy`, `vec_xpby`, `csr_spmv`)**:
  - In C, GCC `-O3 -march=native -ffp-contract=off` aggressively vectorizes the dense CG vector ops (`dot`, `axpy`, `xpby`, Jacobi diagonal scaling) and element stiffness assembly:
    - `sim_fem_cg_precond_poisson_3d.c`: **162 packed `f64` ops (`444 %ymm`)**
    - `fem_poisson.c`: **137 packed `f64` ops (`492 %ymm`)**
    - `physics_fem_stiffness.c`: **111 packed `f64` ops (`443 %ymm`)**
    - `fem_elastic_tet_cg.c`: **84 packed `f64` ops (`513 %ymm`)**
    - `algorithms/fem_cg.c`: **73 packed `f64` ops (`591 %ymm`)**
  - In Zed, every single CG primitive emits **0 packed `f64`** and retains checked array calls:
    - `algorithms/fem_cg.zed:71-110` (`csr_spmv`, `vec_dot`, `vec_axpy`, `vec_xpby`): `35 get_chk`, `8 set_chk`, `78 rc_drop`, `8 s1_int_to_lowfloat`.
    - `fem_poisson.zed:162-226`: `else #outOfBounds -> @sentinel 0.0` swallowers on every `vals[k]`, `col_idx[k]`, `x[c]`, `a[i]`, `b[i]` prevent BCE (`35 get_chk`, `14 set_chk`, `15 s1_int_to_lowfloat`).
    - `fem_elastic_tet_cg.zed:446-634` (`scatter_tet_stiff`, `assemble_neohookean`, `spmv`, `solve_jacobi_cg`): worst-case checked-access density (**146 `s1_arr_get_checked`**, **184 `s1_arr_set_checked_rc`**, **10 `s1_box_alloc`**, **97 `s1_rc_drop`**).
    - `sim_fem_cg_precond_poisson_3d.zed:333-355` (`dot_prod`, `axpy_add`, `jacobi_precond_dot`): `56 get_chk`, `21 set_chk`, `185 rc_drop`, `10 s1_int_to_lowfloat`.
    - `zed-benchmarks/benchmarks/sparse_cg_solver/zed/main.zed:170-209` (`csr_spmv_dot_tco`): 5-way manually unrolled TCO CSR SpMV still emits **85 `s1_arr_get_checked`**, **20 `s1_arr_set_checked_rc`**, **5 `s1_box_alloc`**, and **129 `s1_rc_drop`** in loops.

### 3.4 RK4 ODE Benchmark (`num_rk4_lorenz_batch` in `zedc`) + RK2 ODE & Physics Counterparts in `zed-benchmarks`

1. **`num_rk4_lorenz_batch`** (`num_rk4_lorenz_batch.zed:1-376` vs `num_rk4_lorenz_batch.c:1-292`):
   - **Algorithmic & `f64` Parity**: **PASS**. Exact match on 512 coupled Lorenz-63 oscillators on a periodic ring (`RING_MASK=511`, `N_STEPS=1000`, `SIGMA=10.0`, `RHO=28.0`, `BETA=8.0/3.0`, `KAPPA_X=0.05`, `KAPPA_Y=0.02`, `DT=0.005`, `HALF_DT=0.0025`, `DT_SIXTH=0.005/6.0`, `num_rk4_lorenz_batch.zed:13-48` vs `num_rk4_lorenz_batch.c:19-32`).
   - **3 Concrete SIMD / IR Parity Defects**:
     1. **Monolithic Work-Buffer Aliasing + `@sentinel []` Fallback (`num_rk4_lorenz_batch.zed:218-260`)**: C separates `state`, `tmp_a`, `tmp_b`, and `acc` into 4 non-aliasing `double*` arrays (`num_rk4_lorenz_batch.c:139-183`), enabling GCC to emit **111 packed `f64` AVX2 ops (`468 %ymm`)** vs only **23 scalar `f64` ops** (an **82.8% vectorization ratio**). Zed packs `tmp_a`/`tmp_b`/`acc` into a single `WORK_LEN=4608` array `w` mutated via 6 nested `_z_sf(..., ((w.set(...) else #outOfBounds -> @sentinel []), ...)` calls (`lines 232-233, 260`), forcing **50 `s1_arr_get_checked`**, **34 `s1_arr_set_checked_rc`**, and **76 `s1_rc_drop`** inside the RK4 loops and blocking BCE/SIMD.
     2. **Artificial Loop-Carried Shift-Register Dependency (`num_rk4_lorenz_batch.zed:220-237`)**: Carrying `xl' = x; x' = xr; yl' = y; y' = yr` across iterations introduces a scalar recurrence that inhibits 4-wide SIMD lane packing compared to C's independent `state[(i + RING_MASK) & RING_MASK]` gather/shifted-load (`num_rk4_lorenz_batch.c:141-149`).
     3. **Software IEEE-754 Bit-Extraction Loop (`num_rk4_lorenz_batch.zed:104-130`)**: `f64_ieee_words` uses a `while m >= 2.0 && e < 2046` software normalization loop (`12` call sites) instead of `f64_to_bits` (C uses `memcpy` at `num_rk4_lorenz_batch.c:68-74`, compiling to 1 `movq`).
   - **CLI Driver Parity Note**: `s1_v25 run` rejects `main(args: [Utf8String]) -> int` with `error: entry function main must take 0 arguments`, so `benchmarks/c_vs_zed/*` require `emit-obj` + link rather than `s1_v25 run`.
2. **`zed-benchmarks` Physics / ODE Counterparts**:
   - **`ml_pushdown_shootout/zed/w3_vmap_grad_scan.zed:74-93`** (`run_ode_scan`, RK2 midpoint Duffing oscillator with compile-time erased SI units): Very clean (`3 get_chk`, `1 set_chk`, `1 box_alloc`), but still **0 packed `f64`** vs **20 packed `f64` (`483 %ymm`)** in `ml_pushdown_shootout/c/ml_pushdown_shootout.c`, and retains `10 s1_f64_bits_round_i64` + `7 s1_int_to_lowfloat`.
   - **`nbody/zed/main.zed:194-331`**: Best scalar codegen in the corpus (**0 `s1_arr_get_checked`**, **0 `s1_arr_set_checked_rc`** in `advance_n`, thanks to scalarized 5-body register promotion), though outer blocks retain `13 s1_box_alloc` / `34 s1_rc_drop` and `0` packed `f64` SIMD.
   - **`physika/zed/main.zed`**: Largest physics suite (`418,272 B` object, `800` loop `f64` ops), but carries the heaviest runtime overhead in loops (**182 `s1_arr_get_checked`**, **101 `s1_arr_set_checked_rc`**, **162 `s1_arr_push_rc`**, **63 `s1_box_alloc`**, **554 `s1_rc_drop`**) and **0** AVX2 packed `f64`.

## 4. Prioritized Remediation Roadmap

1. **Wire IR-Level BCE & Flat-Array Raw-Pointer Hoisting (`ir_opt_pipeline.zed`)**: Wire `ir_opt_iv_nonneg_bce.zed`, `ir_opt_flat_arr_raw_ptr.zed`, and `ir_opt_v12_flat_arr_ptr_hoist.zed` into `ir_opt_pipeline.zed` so counted `0..<N` loops over `[f64]`/`[int]` (such as `vec_dot`, `vec_axpy`, `rk4_stage1..4`, and `force_particle`) lower to raw `IR[#load_f64]`/`IR[#store_f64]` with zero `s1_arr_get_checked`/`s1_arr_set_checked_rc` calls.
2. **Wire General Multi-Block AVX2 `f64` Loop Vectorizer (`zed/backend/x64_full/pipeline.zed`)**: Wire `x64_avx2_f64_loop_vec.zed` / `x64_v8_general_avx2_vec.zed` (preserving strict `-ffp-contract=off` by default, emitting `vaddpd`/`vsubpd`/`vmulpd`/`vdivpd`/`vsqrtpd` + scalar tail) so multi-block counted loops (`num_blocks >= 3`) auto-vectorize without requiring synthetic 1-block 4-param shapes.
3. **Wire Range-Based `s1_int_to_lowfloat` Elimination & Inline `cvttsd2si` Fast-Path**: Import and invoke `optimize_i2f_range_fn` (`ir_opt_i2f_elim.zed:141`) in `ir_opt_pipeline.zed:21`, and add an inline `cvttsd2si` fast-path for `|x| < 2^52` ahead of `s1_f64_bits_round_i64` in `lower_f64_round.zed:232, 267`.
4. **Promote Benchmark Parity in `ZedPL/zed-benchmarks` & Clean Benchmark Idioms**:
   - Port canonical `f64` SPH (`sim_sph_fluid_2d`), Lennard-Jones MD (`sim_molecular_dynamics_lj`), 3D PCG FEM (`sim_fem_cg_precond_poisson_3d`), and RK4 ODE (`num_rk4_lorenz_batch`) into `ZedPL/zed-benchmarks` so the public benchmark repo covers all 4 physics families directly.
   - Replace `else #outOfBounds -> @sentinel []` and manual `f64_ieee_words` in `num_rk4_lorenz_batch.zed:104-130, 233` with explicit bounds guards, separate non-aliasing `[f64]` work buffers, and `f64_to_bits`.
