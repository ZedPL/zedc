# REA Performance & Reverse-Engineering Audit — Batch 05: Physics, N-Body, CFD, FEM, Cloth & Geometry

**Scope:** All 38 physics, N-body, CFD, FEM, cloth, rigid-body, raytracing, and computational-geometry benchmarks under `/home/luke/Work/zed-impl/benchmarks/c_vs_zed/` (35 standalone directories + 3 benchmarks under `simulation/`).  
**Targets Audited:** `x86_64-linux` (C99 `gcc -std=c99 -O3 -march=native -ffp-contract=off` vs Zed `/tmp/stage2_latest` + `/tmp/rt_shim_v13.o`), `aarch64-linux` (C99 `clang --target=aarch64-linux-gnu -O3 -ffp-contract=off` vs `zed/backend/arm64_full/`), and `wasm32-wasi` (C99 `clang --target=wasm32-wasip1 -O3 -ffp-contract=off` vs `zedc build --target wasm32-wasi` executed on `wasmtime`).  
**Tooling:** REA `7.2.0` + Ghidra `12.2 PUBLIC` (`list-procedures`, `decompile`, `function`, `inspect-with-objdump`), `perf stat` / `perf record` (`instructions:u`), `llvm-objdump`, `wasm-objdump`.

---

## 1. Executive Summary

- **x86-64 Coverage & Headline Score:**
  - **38 / 38** compiled cleanly for C99 x64 and Zed x64.
  - **33 / 38** ran to completion on Zed x64 with **100% bit-exact stdout parity** against C99 (`33/33` `par=True`).
  - **Geomean x64 retired-instruction ratio (`Zed / C99`):** **`6.12x`** (median **`5.27x`**, min **`2.50x`** on `sim_mhd_plasma_2d`, max **`22.59x`** on `sim_rigid_body_gjk_epa_3d`).
  - **5 / 38 hung in an infinite loop on Zed x64 (`SIGKILL` after 10s timeout):** `physics_rigid_body_impulse`, `rigid2d_impulse`, `rigid_body_2d`, `rigidbody_quat`, and `delaunay_2d` — while C99 completes in 2.85M–61.0M instructions and Zed WASI (`rigid2d_impulse`, `delaunay_2d`) completes with bit-exact parity.
- **P0 Miscompilation Discovered via Ghidra 12.2 (`ev_86837e41d34025bb90886e830d5c5ef131087c423affb32b966327f578effbba`):**
  - `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:400` (`refine_iv_down`) computes `min(sc.lc, if sc.dm <= 1 then 0 else 0 - sc.dm)`, falsely claiming `lo(j) = 0` for any `while j >= 0 ... { j' = j - 1 }` downward loop (`sc.dm == 1`), even though `j == 0` enters the body and jumps back to the header with `j = -1`. `ir_opt_int_range_guards.zed:396-409` (`fold_static_cmps`) then folds `IR_CMP(j, 0, CC[#ge])` to constant `1`, deleting the loop exit condition and hanging all 5 benchmarks!
- **Top Performance Catastrophes Across All Three Targets:**
  1. **x64 #1 (Accounts for 5/6 worst outliers: `22.59x`, `22.04x`, `13.91x`, `13.14x`, `11.69x`):** Struct-carried arrays mutated in loops (`initial .px = st.px; ... st with { px = r.px }`) miss `ir_opt_field_steal.zed:109` and enter with `rc == 2`. On `len > 512`, `rt_shim.c:4936-4948` (`s1_arr_set_checked_rc_slow`) permanently demotes flat arrays to an **8-way persistent trie** (`s1_arr_flat_to_trie`, zero re-flattening), burning **42–62% of total retired instructions** in `s1_arr_get_checked_other` + `s1_arr_set_trie_scalar_fast` + `s1_rc_drop_trie_scalar`. On `len <= 512` (`sim_cloth_pbd_wind`, `11.69x`), `s1_arr_set_cow_flat_scalar` burns **59.94%** in full flat copies.
  2. **x64 #2 (Accounts for `19.69x` `wave_fdtd`, `9.43x` `fluid_stencil`, `4.11x` `fluid_lbm`, `4.37x` `mac_grid_3d`):** Unversioned flat-array loops (`ir_opt_licm_arr_dom.zed:171-225`) emit per-tap `test ok; je cold; cmp len, idx; jae cold` checks inside inner 2D/3D stencils; `ir_opt_licm_arr.zed:280-285` lacks affine stencil BCE (`idx ± 1`, `idx ± nx`, `q*n + idx`); `ir_opt_pipeline.zed:62` caps unrolling at `UNROLL_MAX_BODY_OPS = 24` single-block bodies; and `x64_full/simd_avx2_lower.zed:109-144` matches 0% of physics loops (`0` YMM/VEX instructions in Zed vs `36–332` YMM + `83–286` 3-op VEX scalar instructions in C99).
  3. **x64 #3 (`f64` XMM Spilling & Unmarked Cold Push/BigInt Guards):** `ir_opt_cold_calls.zed:36-59` omits `s1_arr_push_rc`/`s1_arr_push`, forcing `x64_full/regalloc.zed:318-321` to spill live `f64` accumulators (`ay`, `az` in `nbody`!) across entire inner loops; `lower_ops.zed:69` discards `host_features` and emits legacy 2-op SSE2 (`movsd + mulsd`) + non-SIB `leaq (%base,%idx,8)` before every `movsd`; and unproved `[int]` loads leave **18–19 inline `g_s1_bigint_active` guards** inside `eval_atom_pairs` (`sim_molecular_dynamics_lj`) and **7** in `qt_force` (`nbody`).
  4. **ARM64 (`zed/backend/arm64_full/`):** `lower_alu.zed:67-125` routes every integer and `f64` ALU op through hardcoded scratch registers (`x16/x17/x8`, `d29/d30/d31`), emitting **4 instructions per `fadd`/`fsub`/`fmul`/`fdiv`** (`fmov d29, dn; fmov d30, dm; fadd d29, d29, d30; fmov dd, d29`) vs 1 in Clang ARM64; `lower_bigint.zed:183-194` + `regalloc.zed:117` treat every checked-int op as an inline 4-insn `adrp+add+ldr+cbnz` + call barrier; and `neon_sve_swar.zed`, `ccmp_fuse.zed`, `fast_rem_bounds.zed`, `loop_idioms.zed`, and `peephole_neon.zed` are **not imported by `arm64_full/lower.zed:8-48`** (0% NEON `.2d` vs `19–138` `.2d` vector insns in Clang ARM64).
  5. **WASI (`wasm32-wasi`):** **21 / 38** compiled (`17` blocked by stricter pure-zed frontend type refinement checks on `zedc`), **13 / 21** passed on `wasmtime` with 100% parity, and **8 / 21 trapped with `unreachable` in `func[4]` (`$alloc`)**. Disassembly of `nbody_z_wasi.wasm` reveals `zed/selfhost/codegen/s3_core/wasm_wat_core.zed:26-48,133-155` **heap-boxes every single `f64` result** (`call $as64` × 2 + `f64.mul` + `call $f64` → `$scalar` → `$alloc`: ~75 Wasm insns, 7 calls, and **16 bytes permanently leaked per FLOP** in a zero-free bump allocator hitting the 4 GiB ceiling!), represents structs as linear-search key-value arrays (`$field_index`), copies entire arrays/records on `.set()`/`with`, and emits **0 SIMD128** instructions.

---

## 2. Full 38-Benchmark Cross-Target Matrix

Scale `s=8` unless `t(Zed, s=1) >= 0.30s` or `Zed` timed out (`s=1`). `FE_ERR` = `zedc build --target wasm32-wasi` frontend refinement rejection (`#divByZero`, shift-count range, etc.); `TRAP` = `wasmtime` OOM trap in `$alloc` (`func[4]`). `delaunay.c` includes `<time.h>` absent from `/tmp/rea_cross_inc`, so its cross `.o` counts are `0`.

| # | Benchmark | Scale | C99 x64 `insns:u` | Zed x64 `insns:u` | Zed/C99 | x64 Parity | Zed x64 `.o` (B) | C99 ARM64 `.o` (B) | C99 WASI `.o` (B) | Zed WASI `.wasm` (B / Status) |
|---:|---|---:|---:|---:|---:|:---:|---:|---:|---:|---:|
| 1 | `nbody` | 8 | 172,175,478 | 561,411,036 | **3.26x** | PASS | 84,592 | 7,936 | 7,521 | 29,530 (PASS) |
| 2 | `barnes_hut_3d` | 8 | 329,652,702 | 1,852,293,071 | **5.62x** | PASS | 142,376 | 8,568 | 7,786 | — (FE_ERR) |
| 3 | `cloth_xpbd_collision` | 8 | 549,700,171 | 12,112,968,645 | **22.04x** | PASS | 94,560 | 10,296 | 181,028 | 38,021 (TRAP) |
| 4 | `xpbd_cloth` | 8 | 628,200,868 | 3,787,003,174 | **6.03x** | PASS | 60,248 | 9,792 | 5,322 | 34,437 (TRAP) |
| 5 | `fem_elasticity_2d` | 8 | 577,547,448 | 3,932,845,358 | **6.81x** | PASS | 101,080 | 41,888 | 9,489 | — (FE_ERR) |
| 6 | `fem_poisson` | 8 | 426,765,575 | 2,633,778,268 | **6.17x** | PASS | 58,424 | 6,176 | 4,454 | — (FE_ERR) |
| 7 | `fluid_flip_pic_2d` | 8 | 101,595,120 | 395,897,883 | **3.90x** | PASS | 104,904 | 7,824 | 6,504 | 30,447 (PASS) |
| 8 | `fluid_lbm` | 8 | 131,660,053 | 541,674,374 | **4.11x** | PASS | 43,408 | 4,512 | 3,506 | — (FE_ERR) |
| 9 | `mpm_snow_2d_sim` | 8 | 196,901,299 | 767,704,880 | **3.90x** | PASS | 77,712 | 9,104 | 9,018 | 32,451 (TRAP) |
| 10 | `navier_stokes_2d` | 8 | 106,689,884 | 460,945,451 | **4.32x** | PASS | 57,960 | 10,048 | 7,185 | 24,226 (PASS) |
| 11 | `physics_euler_fluid_grid` | 8 | 127,358,454 | 892,553,956 | **7.01x** | PASS | 81,176 | 10,728 | 15,376 | — (FE_ERR) |
| 12 | `physics_fem_stiffness` | 1 | 271,777,372 | 1,824,732,108 | **6.71x** | PASS | 114,296 | 10,096 | 8,921 | — (FE_ERR) |
| 13 | `physics_rigid_body_impulse` | 1 | 60,969,433 | *HANG (10s)* | **P0 BUG** | HANG | 110,016 | 8,848 | 9,686 | 36,556 (TRAP) |
| 14 | `rigid2d_impulse` | 1 | 2,853,094 | *HANG (10s)* | **P0 BUG** | HANG | 79,856 | 8,736 | 8,108 | 40,340 (PASS) |
| 15 | `rigid_body_2d` | 1 | 5,670,240 | *HANG (10s)* | **P0 BUG** | HANG | 94,464 | 5,880 | 6,294 | — (FE_ERR) |
| 16 | `rigidbody_quat` | 1 | 12,106,471 | *HANG (10s)* | **P0 BUG** | HANG | 98,472 | 9,584 | 9,933 | — (FE_ERR) |
| 17 | `sph_fluid_3d` | 8 | 207,206,905 | 881,269,719 | **4.25x** | PASS | 86,544 | 8,144 | 6,455 | 34,063 (PASS) |
| 18 | `vortex_cfd` | 8 | 36,903,441 | 169,238,985 | **4.59x** | PASS | 60,280 | 6,520 | 5,386 | 25,431 (PASS) |
| 19 | `wave_fdtd` | 8 | 19,078,449 | 375,668,037 | **19.69x** | PASS | 35,432 | 4,736 | 3,169 | — (FE_ERR) |
| 20 | `delaunay` | 8 | 49,452,535 | 240,100,833 | **4.86x** | PASS | 85,296 | *(time.h)* | *(time.h)* | 31,379 (PASS) |
| 21 | `delaunay_2d` | 1 | 12,426,683 | *HANG (10s)* | **P0 BUG** | HANG | 139,640 | 10,096 | 6,139 | 31,535 (PASS) |
| 22 | `delaunay_tet_3d` | 8 | 336,434,706 | 1,848,369,824 | **5.49x** | PASS | 223,088 | 8,800 | 8,701 | 31,849 (TRAP) |
| 23 | `mesh_qem_decimate` | 8 | 480,843,674 | 3,526,122,377 | **7.33x** | PASS | 163,464 | 10,952 | 11,419 | — (FE_ERR) |
| 24 | `voronoi_lloyd` | 8 | 91,916,425 | 434,950,898 | **4.73x** | PASS | 59,656 | 4,192 | 3,883 | 25,004 (PASS) |
| 25 | `sim_cloth_pbd_wind` | 8 | 132,591,741 | 1,549,707,876 | **11.69x** | PASS | 99,584 | 5,056 | 7,158 | 38,200 (TRAP) |
| 26 | `sim_euler_fluid_mac_grid_3d` | 8 | 392,320,392 | 1,713,329,629 | **4.37x** | PASS | 118,776 | 10,632 | 12,643 | — (FE_ERR) |
| 27 | `sim_fem_elastic_mesh` | 8 | 759,311,636 | 10,565,278,151 | **13.91x** | PASS | 101,608 | 8,424 | 7,454 | — (FE_ERR) |
| 28 | `sim_mhd_plasma_2d` | 8 | 1,445,728,963 | 3,621,205,910 | **2.50x** | PASS | 95,600 | 9,384 | 10,722 | 33,861 (TRAP) |
| 29 | `sim_molecular_dynamics_lj` | 8 | 616,964,030 | 3,099,145,216 | **5.02x** | PASS | 88,648 | 8,720 | 11,040 | — (FE_ERR) |
| 30 | `sim_nbody_fmm_octree` | 8 | 183,768,438 | 2,415,466,552 | **13.14x** | PASS | 195,960 | 10,312 | 11,141 | — (FE_ERR) |
| 31 | `sim_raytrace_bvh_cornell` | 8 | 488,147,843 | 2,573,896,367 | **5.27x** | PASS | 170,016 | 9,120 | 15,814 | 45,393 (PASS) |
| 32 | `sim_rb_impulse_constraints` | 8 | 98,399,238 | 375,720,553 | **3.82x** | PASS | 144,600 | 16,560 | 14,512 | 50,572 (PASS) |
| 33 | `sim_rigid_body_gjk_epa_3d` | 8 | 831,478,023 | 18,783,893,594 | **22.59x** | PASS | 280,856 | 21,616 | 25,796 | — (FE_ERR) |
| 34 | `sim_shallow_water_2d` | 8 | 429,784,938 | 1,704,160,437 | **3.96x** | PASS | 58,296 | 6,112 | 5,892 | 28,712 (TRAP) |
| 35 | `sim_sph_fluid_2d` | 8 | 159,005,814 | 700,961,838 | **4.41x** | PASS | 72,064 | 4,728 | 4,147 | 29,826 (PASS) |
| 36 | `simulation/fluid_stencil` | 8 | 4,118,160 | 38,835,596 | **9.43x** | PASS | 45,320 | 8,936 | 9,489 | 27,157 (PASS) |
| 37 | `simulation/kalman_ekf` | 8 | 216,797 | 905,711 | **4.18x** | PASS | 81,632 | 20,560 | 19,133 | — (FE_ERR) |
| 38 | `simulation/sph_fluid` | 8 | 66,964,470 | 371,393,472 | **5.55x** | PASS | 88,504 | 8,704 | 5,735 | — (FE_ERR) |

---

## 3. REA + Ghidra 12.2 Evidence Ledger (x64 & ARM64)

Every decompilation, procedure inventory, and symbol/disassembly claim in this report is backed by a verified REA `7.2.0` (`ghidra` 12.2 PUBLIC and `objdump.command`) Evidence ID:

| Artifact & Target | Operation | Procedure / Scope | REA Evidence ID | Key Observation |
|---|---|---|---|---|
| `nbody_z_x64.o` (x64) | `list-procedures` | All 94 procs | `ev_b3ae44021df95654a6f54982642543ab1256e0805cabb0bd12ecfa51dc90df2b` | `qt_insert` 8.3 KB, `total_energy` 5.8 KB, `compute_accel_direct` 3.2 KB |
| `nbody_z_x64.o` (x64) | `decompile` | `qt_force` | `ev_e7ca0aa23cd41d586fa48bae4d9c11181791ede6d257d91e848dc3d1555cd30f` | 187 lines; 8× per-node flat-array checks, 7× `_g_s1_bigint_active`, no 4th-child TCO |
| `nbody_c_x64` (x64) | `decompile` | `qt_force` | `ev_71d1169e80a518e43f5299c3c36235b0841aa5ebf1a2c6dec83a1464aeab4134` | 41 lines; `do { ... node = qt->c3[node]; } while (node > -1)` TCO loop |
| `nbody_c_arm64.o` (ARM64) | `decompile` | `qt_force` | `ev_31a265639a98c314a1987309ed6b9d9d43f2cab7454b4a78ea8452aab92d8cee` | 41 lines; TCO loop, `ldr d0, [x8, x23, lsl #3]`, `ldp`, `fmov d10, #0.25` |
| `nbody_z_x64.o` (x64) | `decompile` | `compute_accel_direct` | `ev_0a8f8a8998d4fd8baa2d666795eb97aa347604fd19e21e013b823ce400c81b5f` | 289 lines; 4× per-iter `ok` flag spills + `ay`/`az` spilled across `s1_arr_push_rc` |
| `nbody_z_x64.o` (x64) | `inspect-with-objdump` | `compute_accel_direct` | `ev_f24ad2e30e6b533b287f420cfec68eb9db279a1c326c67b4eef779684cb7e15f` | Parent `ev_9f075faeb7cfb874bf47a4cff767247857b565c7fa4865e590a1752f420263fd` |
| `nbody_c_arm64.o` (ARM64) | `inspect-with-objdump` | `symbols` | `ev_531fa275d754ed9b6875e4f4ff9623207dde37563f7ce89c4867eeb29886f517` | Compact 7.9 KB object; 32 NEON `.2d` ops, 44 `[xn, xm, lsl #3]` loads |
| `fluid_lbm_z_x64.o` (x64) | `decompile` | `collide_and_stream_cell` | `ev_7308b9fd1cac3d3358f7680990d3cd7738f539db509bf90ade2eb57516dd953f` | 349 lines (1,128 insns); 114 hot `movsd` spills, 81 hot GPR spills, 19 `leaq` |
| `fluid_lbm_c_arm64.o` (ARM64) | `list-procedures` | All 9 procs | `ev_29c7a175c6a458f8bc21aa9aafd7e19d5c9a47ab63f863d6fb236afcd2c4416a` | Entire LBM solver inlined into `main` (4.5 KB, 567 insns, 19 NEON `.2d`) |
| `sim_molecular_dynamics_lj_z_x64.o` | `decompile` | `eval_atom_pairs` | `ev_035edc00c9ab9f6779fe6c0bc9cb64f4c0f8ace6858cef65941f01cb49a3144d` | 414 lines; 18 hot `g_s1_bigint_active`, 52 hot `f64` spills, `s1_box_alloc(7,1)` per atom |
| `sim_molecular_dynamics_lj_c_x64` | `decompile` | `eval_forces.constprop.0` | `ev_9b71a1e29cb7ed399aab91e6f920bad083ab0b9dab25c5ae7da7b810df33ba63` | 145 lines; zero boxing, zero inner guards, 204 YMM AVX2 insns in binary |
| `sim_molecular_dynamics_lj_c_arm64.o` | `list-procedures` | All 12 procs | `ev_f9d4c11dc73aa5078ceb201e48bf3d8d63544e10c106a3c369d100b95aeddcfe` | 1,139 insns total; 111 NEON `.2d` ops |
| `sim_euler_fluid_mac_grid_3d_z_x64.o` | `decompile` | `gs_pressure` | `ev_731d670059844ecbddd35659c7aba7ce5e7991ace4efa87455fce31bdfff4709` | 184 lines (277 hot insns for 7 FLOPs); 65 hot GPR spills, 31 `jcc`, per-tap bounds |
| `sim_euler_fluid_mac_grid_3d_z_x64.o` | `function` | `advect_u` | `ev_608ea80f2e29bf09473c6547eb2a3265f826e91d3a392f1d761c39d0d244a451` | 13.1 KB (2,009 insns for 44 FLOPs); 832 total `movsd` stack ops across 42 cold stubs |
| `sim_euler_fluid_mac_grid_3d_c_arm64.o` | `list-procedures` | All procs | `ev_ea43e1b69f49eaafdb14a5cfee4598cdda2074e5f309de588cbad92a05b30639` | 1,875 insns total; 138 NEON `.2d` ops |
| `cloth_xpbd_collision_z_x64.o` | `decompile` | `scan_bucket` | `ev_61865d552b35625ee072023cd109999224cf3ba87225664c524bf5d3d9eef602` | 627 lines; unfused guarded `div 24` + `mod 24`, per-iter `g_s1_bigint_active` |
| `wave_fdtd_z_x64.o` | `decompile` | `step_row` | `ev_19ea0c5a6d74e54996fa13f765f9ccbfaa491f614060ff63c0c04071e7c43514` | 193 lines (228 hot insns for 10 FLOPs); 7× per-tap bounds + flag checks |
| `sim_rigid_body_gjk_epa_3d_z_x64.o` | `inspect-with-objdump` | `symbols` | `ev_d5b858affa5a45ca92df1cc206f0ee30c1237ab68485cf26239881ffe16d9653` | 280.9 KB `.o`; `perf` shows 57.5% in trie runtime (`s1_arr_get_checked_other` 30.7%) |
| `rigid2d_impulse_z_x64.o` | `decompile` | `sap_sort` | `ev_86837e41d34025bb90886e830d5c5ef131087c423affb32b966327f578effbba` | **P0 BUG:** `while (bVar4)` with `uVar6 >= 0` deleted → infinite decrement loop |

---

## 4. P0 Correctness Finding: Downward-IV Range Miscompilation Hanging 5 Benchmarks

### Observed Evidence
Five benchmarks hang indefinitely on Zed x64 (`physics_rigid_body_impulse`, `rigid2d_impulse`, `rigid_body_2d`, `rigidbody_quat`, `delaunay_2d`), while `rigid2d_impulse` and `delaunay_2d` complete cleanly with exact output in `wasmtime`:
- `perf record` (1.5s sample) catches every hung binary spinning in its downward `while j >= 0` loop:
  - `physics_rigid_body_impulse`: `75.63% sort_sap` + `24.36% s1_arr_get_checked{,_slow}`
  - `rigidbody_quat`: `53.92% sap_sort` + `34.85% s1_arr_{set,get}_checked*_slow`
  - `delaunay_2d`: `88.22% convex_hull` (`delaunay_2d.zed:215`: `initial .i = n - 2; while i >= 0; ... i' = i - 1;`) + `11.77% s1_arr_get_checked{,_slow}`
- Ghidra 12.2 decompilation of `rigid2d_impulse` `sap_sort` (`ev_86837e41d34025bb90886e830d5c5ef131087c423affb32b966327f578effbba`) and `llvm-objdump` at `0x40f880` prove that `while j >= 0 && go` was compiled into `while (bVar4)` with **zero check on `j >= 0`**:
  ```asm
  40f861: movq $0x1, %rdi         ; go = true
  40f86c: subq $0x1, %rsi         ; j = idx - 1
  40f880: testq %rdi, %rdi        ; ONLY tests `go` — `testq %rsi, %rsi; js exit` was DELETED!
  40f883: je 0x40f931
  ...
  40f922: leaq -0x1(%rsi), %rsi   ; j' = -1, -2, -3, ... -> loops 2^63 times!
  40f92c: jmp 0x40f880
  ```

### Exact Compiler Root Cause (`file:line`)
1. **`zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:399-401` (`refine_iv_down`)**:
   ```zed
   if sc.ok && sc.ins > 0 && sc.bks > 0 {
       set_fr(st, phi, 1, min(sc.lc, if sc.dm <= 1 then 0 else 0 - sc.dm), sc.hc, 0, 0, 1)
   }
   ```
   When `phi` has guard `phi >= 0` (`gk == 2`, `lv = 0`, `llo_ok == true`) and backedge `phi' = phi - 1` (`sc.dm == 1`), `if sc.dm <= 1 then 0` assigns **`lo(phi) = 0`** instead of **`lo(phi) = lv_lo - sc.dm` (`-1`)**. Because `phi == 0` satisfies `phi >= 0`, the loop body executes `0 - 1 = -1` and feeds `-1` back to the header `block_param`!
2. **`zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed:396-409` (`fold_static_cmps` → `eval_static_scmp`)**:
   Consumes the unsound `fr0.lo[phi] = 0` at the header `IR_CMP(phi, 0, CC[#ge])`, sees `la (0) >= hb (0)`, and folds the header exit test to **`IR_CONST_I64(1)`**. Downstream `ir_opt_sccp` / `ir_opt_cfg_simplify` deletes the branch.

### Concrete Fix
In `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:399-401`, distinguish `CC[#g]` (`j > 0`, where `j >= 1` enters the body so `j - 1 >= 0`) from `CC[#ge]` (`j >= 0`, where `j == 0` enters the body so `j - 1 >= -1`), and set `lo = min(sc.lc, lv_lo + (if is_strict_gt then 1 else 0) - sc.dm)` (clamped to `0` only for pure non-negative `sar`/`shr`/`div` backedges with `sc.dm == 0`).

---

## 5. Deep Hotspot Disassembly & Reverse-Projection (x64)

### 5.1 Hot-Path vs Cold-Block Instruction Anatomy (Zed x64)

Separating hot loop bodies from out-of-line cold fallback stubs across our 6 deepest x64 hotspots:

| Benchmark | Hot Function (`perf` share) | Total Insns | Hot Insns | Hot FLOPs | Hot `movsd` Spills | Hot GPR Spills | Hot `g_s1_bigint` | Hot `leaq (,,8)` | Hot `jcc` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `nbody` (3.26x) | `compute_accel_direct` (j-loop, 7.3%) | 620 | 63 | 20 | 6 | 6 | 0 | 4 | 6 |
| `nbody` (3.26x) | `qt_force` (**66.8%**) | 475 | 263 | 20 | 12 | 11 | **7** | 4 | 42 |
| `fluid_lbm` (4.11x) | `collide_and_stream_cell` (**94.7%**) | 1,128 | 705 | 127 | **114** | **81** | 0 | **19** | 77 |
| `sim_euler_fluid_mac_grid_3d` (4.37x) | `gs_pressure` (**62.2%**) | 439 | 277 | **7** | 0 | **65** | 0 | 8 | 31 |
| `sim_molecular_dynamics_lj` (5.02x) | `eval_atom_pairs` (**59.5%**) | 1,440 | 539 | 38 | **52** | **111** | **18** | 12 | 70 |
| `wave_fdtd` (19.69x) | `step_row` (**99.8%**) | 481 | 228 | **10** | 0 | **70** | 0 | 8 | 26 |

Contrast C99 x64 (`gcc -O3 -march=native -ffp-contract=off`):
- `nbody`: **87 YMM** insns (`62` packed `v*pd`, `233` 3-op `v*sd`), `qt_force` is **107 insns** (vs Zed's 481).
- `wave_fdtd`: **17 insns per 4 cells (`4.25 insns/cell`)** using `vmovupd`/`vaddpd`/`vmulpd`/`vsubpd` (`0x401330..0x401381`) vs Zed's **~83 scalar insns/cell** (`19.69x` exact match!).
- `fluid_lbm`: **36 YMM** + **286 VEX scalar**, entire solver inlined into `main` (`3.8 KB`) vs Zed's `collide_and_stream_cell` (`6.3 KB`, 114 hot `movsd` spills!).
- `sim_euler_fluid_mac_grid_3d`: **222 YMM** (`91` `v*pd`) + **204 VEX scalar** vs Zed's **0 YMM / 0 VEX** and `277` hot insns for `7` FLOPs in `gs_pressure`.

### 5.2 Waste Pattern A — The `rc == 2` Field-Steal Miss & Permanent Flat-to-Trie Demotion (**5/6 Worst Outliers**)

`perf record` proves that the single largest source of waste in Batch 05 is NOT FP arithmetic at all — it is **unexpected persistent-trie fallback and flat CoW cloning** on struct-owned arrays:
- `sim_rigid_body_gjk_epa_3d` (**22.59x**): `30.74% s1_arr_get_checked_other` + `18.50% s1_arr_set_trie_scalar_fast` + `4.23% s1_rc_drop_trie_scalar` + `4.04% s1_arr_get_checked` + `4.00% s1_arr_set_checked_rc*` = **61.5% in trie/CoW runtime**.
- `cloth_xpbd_collision` (**22.04x**): `26.83% s1_arr_get_checked_other` + `22.10% s1_arr_set_trie_scalar_fast` + `7.86% s1_rc_drop_trie_scalar` + `3.90% s1_arr_{get,set}_checked*` = **60.7% in trie/CoW runtime**.
- `sim_fem_elastic_mesh` (**13.91x**): `48.35% s1_arr_get_checked_other` + `2.77% s1_arr_get_checked` + `0.50% s1_arr_set_trie*` = **51.6% in trie runtime** (inside `csr_spmv`!).
- `sim_nbody_fmm_octree` (**13.14x**): `37.04% s1_arr_get_checked_other` + `2.48% s1_arr_set_trie_scalar_fast` + `2.40% s1_arr_get_checked` = **41.9% in trie runtime**.
- `sim_cloth_pbd_wind` (**11.69x**): **`59.94% s1_arr_set_cow_flat_scalar`** (grid size `<= 512`, so it stays flat but full-copies the array on every `.set()`!).

**Exact Reverse-Projection:**
1. **`zed/selfhost/stage1_driver/ir_opt_field_steal.zed:109` (`optimize_field_steal_fn`)** and **`ir_opt_field_steal.zed:164-199` (`steal_inline_with_summary`)**: Only steal a field via `s1_box_take_field` (nulling `box[fpos]` when `box.rc == 1`) if `box` is dead right after the field read. In physics engines (`cloth_xpbd_collision.zed:174-209`, `sim_fem_elastic_mesh.zed`, `sim_rigid_body_gjk_epa_3d.zed`), the idiomatic pattern is:
   ```zed
   r = loop i { initial .px = st.px; ... px' = sf(px, i, ...); };
   st with { px = r.px, ... }
   ```
   Here `st` remains live across the loop solely because the trailing `st with { px = r.px, ... }` overwrites `st.px` (and reads sibling read-only fields like `st.x`). Because `st.px` is never read again after `initial .px = st.px` before being overwritten by `st with { px = r.px }`, `st` could legally null `st[px]` before entering the loop (`rc == 1`!), **but `ir_opt_field_steal` misses it**, leaving `px.rc == 2`!
2. **`zed/selfhost/stage1_driver/rt_shim.c:4936-4948` (`s1_arr_set_checked_rc_slow`) & `rt_shim.c:5071-5073` (`s1_arr_set_cow_flat_scalar`)**:
   ```c
   if (len > 512 && (aux & S1_ARR_AUX_SHARED_COW) != 0u) {
       S1Arr *tr = s1_arr_flat_to_trie(a, elem_rc);
   ```
   On the **first** `rc == 2` write to any array with `len > 512` (`NUM_P = 576` in `cloth_xpbd_collision`, `bf[1056]`/`cf[11776]` in `gjk_epa_3d`, `vals[8800]`/`p[672]` in `fem_elastic_mesh`), `rt_shim.c:4947` sets `S1_ARR_AUX_SHARED_COW`. On the **second** `rc == 2` write (next timestep!), `rt_shim.c:4937` calls `s1_arr_flat_to_trie` (`rt_shim.c:3682`), **permanently clearing `S1_ARR_META_FLAT` (`0x4000`)**. Every future read/write for the rest of the simulation misses the inline flat fast path and traps into 8-way trie traversal — with **zero re-flattening** when `rc` returns to `1`!

### 5.3 Waste Pattern B — Unversioned Flat-Array Guards, Missing 2D/3D Stencil BCE & Zero AVX2 Vectorization

In `nbody` (`compute_accel_direct`, `0x40cdc0..0x40cefc`, `ev_0a8f8a89...`), `wave_fdtd` (`step_row`, `ev_19ea0c5a...`), and `sim_euler_fluid_mac_grid_3d` (`gs_pressure`, `ev_731d6700...`):
- **`zed/selfhost/stage1_driver/ir_opt_licm_arr_dom.zed:171-225` (`hoist_flat_chains_lp`)**: Hoists `arr != 0`, `meta & 0x4000`, `len`, and `data_ptr` into a preheader diamond that produces a boolean `ok` vreg — **and still emits `br_if(ok, fast, slow)` inside the inner loop for every array access!** In `nbody` `compute_accel_direct`, the 4 boolean flags (`px_ok`, `py_ok`, `pz_ok`, `mass_ok`) spill to `-0xe8(%rbp)`, `-0xf0(%rbp)`, `-0xb8(%rbp)`, `-0xb0(%rbp)`, costing **12 wasted instructions + 4 branches every inner `j`-iteration**.
- **`zed/selfhost/stage1_driver/ir_opt_licm_arr.zed:280-285` (`opt_guarded`)**: Affine BCE only matches `idx == iv` or `idx == iv + inv`. It fails on `idx - 1`, `idx + 1`, `idx - nx`, `idx + nx` (`wave_fdtd`), `q * n + idx` (`fluid_lbm`), and `(k * 20 + j) * 20 + i ± 1` (`gs_pressure`). In `wave_fdtd` `step_row`, all 7 stencil taps execute `testq %rsi, %rsi; je cold; cmpq %rax, %r8; jbe cold; leaq (%r9,%rax,8), %r15; movsd (%r15), %xmm` — **~56 guard/addressing insns for 10 FLOPs!**
- **`zed/selfhost/stage1_driver/ir_opt_licm_arr.zed:107-112` (`arr_ro`)**: Rejects arrays loaded from struct fields inside a loop (`sys.px`, `qt.mass`, `mesh.inv_m`), leaving the full 18-instruction flat-array chain unhoisted in `compute_accel_direct` outer loop (`0x40ca51..0x40cb3f`) and `qt_force` (`0x41640d..0x41648c`).
- **`zed/selfhost/stage1_driver/ir_opt_pipeline.zed:62`** (`UNROLL_MAX_BODY_OPS = 24`) & **`ir_opt_loop_unroll.zed:95-100`**: Requires single-block bodies `<= 24` IR ops, disqualifying 100% of physics loops.
- **`zed/backend/x64_full/simd_avx2_lower.zed:109-144`**: Auto-dispatch only matches 12 whole-function micro-kernels (`dotF64`, `axpyF64`, etc.); it never vectorizes inner loops or mixed-op physics stencils (0% AVX2 vs 36–332 YMM instructions in C99).

### 5.4 Waste Pattern C — `f64` XMM Spilling (`s1_arr_push_rc` Cold-Call Omission + Zero Call-Boundary Splitting)

- **`zed/selfhost/stage1_driver/ir_opt_cold_calls.zed:36-59` (`is_cold_fallback_sym`)**: Lists `s1_arr_get_checked`, `s1_arr_set_checked_rc`, etc., **but omits `"s1_arr_push_rc"` and `"s1_arr_push"`!**
  - In `nbody` `compute_accel_direct`, `ax_out.push(ax)` lowers to an inline fast path + a cold fallback `callq s1_arr_push_rc` (`0x40d4ee`). Because `s1_arr_push_rc` is not marked `IR_COLD_CALL = 5`, `x64_full/liveness.zed:346` marks `ay` and `az` as `crosses_call = 1`.
  - `x64_full/regalloc.zed:318-321` (`if is_xmm { if cc == 0 ... else -1 }`) then **unconditionally spills `ay` (`-0x100(%rbp)`) and `az` (`-0x108(%rbp)`) to stack for their entire lifetime — including every iteration of the $O(N^2)$ inner `j`-loop** — even though `%xmm11..%xmm13` sit completely idle!
- **`zed/backend/x64_full/regalloc.zed:28,318-321`** & **`x64_abi_consts.zed:13,29-32`**: Only 9 GPRs (`rbx, r12..r15, rdi, rsi, r8, r9`) and 13 XMMs (`xmm0..xmm12`, reserving `xmm13..xmm15` as scratch!) are allocatable, with zero live-range splitting around calls. In `fluid_lbm` `collide_and_stream_cell` (`ev_7308b9fd...`), 9 live D2Q9 distributions + `rho/ux/uy/u2/omega/om_omega` + 9 `fp0..fp8` overflow the 13-XMM pool and trigger **114 hot-path `movsd` spills** and **81 hot GPR spills**!
- **`zed/backend/x64_full/lower_ops.zed:67-70,94-106`** & **`x64_fp_lower.zed:408-498`**:
  - `lower_f64_op` literally discards `_ = host_features;` (`lower_ops.zed:69`) and emits legacy 2-operand SSE2 (`movsd %xmm6, %xmm9; mulsd %xmm6, %xmm9`) instead of 3-operand VEX (`vmulsd %xmm6, %xmm6, %xmm9`), adding 4–12 extra `movsd` copies per inner loop.
  - `IR_LOAD_F64`/`IR_STORE_F64` (`lower_ops.zed:94-106`) never fold `[base + idx*8]` SIB addressing, emitting an extra `leaq (%r9,%rax,8), %r15` before every single `movsd` (`19` hot `leaq` in `collide_and_stream_cell`, `12` in `eval_atom_pairs`, `8` in `step_row` and `gs_pressure`).
  - `fast_lower_fcmp` (`x64_fp_lower.zed:408-433`) never fuses `fcmp` (`==`/`!=`) with `br_if`, emitting 6 instructions (`ucomisd + setnp + sete + andq + movzbq + testq + jne`) for `mass == 0.0` in `qt_force` (`0x416447..0x41645c`).

### 5.5 Waste Pattern D — Remaining `g_s1_bigint_active` Guards, Un-Inlined Helpers & Heap-Boxed Multi-Returns

- **`sim_molecular_dynamics_lj` `eval_atom_pairs` (`59.5%`, `ev_035edc00...`)**: Contains **18 hot `g_s1_bigint_active` guards** (including in the inner `while k < end` header!) because `start`/`end`/`j` are loaded from `[int]` arrays (`nb_off`, `nb_idx`) whose element non-BigInt invariant isn't proved across `build_verlet` → `eval_forces` → `eval_atom_pairs` in `ir_opt_bigint_elim.zed:82-138`. Additionally, `eval_atom_pairs` (1,440 insns) exceeds `hot_max_ops: 240` (`ir_opt_pipeline.zed:364`), preventing inlining into `eval_forces` and forcing a **heap-allocated 7-word `s1_box_alloc(7, 1)` return struct on every single atom `i`**!
- **`nbody` `qt_force` (`66.8%`, `ev_e7ca0aa2...`)**: Contains **7 hot `g_s1_bigint_active` guards** (`qt.body` `[int]` loads), returns `(f64, f64)` as an `S1Word` GPR pair (`movq xmm→gpr` on every return and `gpr→xmm` on every call), and cannot tail-call-eliminate the 4th quadrant (`qt.c3`) because it adds `(fx, fy)` after the recursive call instead of threading accumulators.
- **`cloth_xpbd_collision` `scan_bucket` (`13.6%`, `ev_61865d55...`)**: Emits two separate 32-bit guarded reciprocal-div + floor-correction sequences for `j div 24` and `j mod 24` because `ir_opt_gvn` / `x64_full/fast_rem_bounds.zed` fails to fuse `div`/`mod` with the same constant divisor and misses `j >= 0` non-negativity.

---

## 6. ARM64 (`aarch64-linux`) Audit: Clang NEON vs `zed/backend/arm64_full/`

Cross-compiling with `zedc build --target aarch64-linux` currently emits a 984-byte replay stub for standalone executables (and rejects `.args`), while `--backend pure-zed --emit-obj` invokes `zed/backend/arm64_full/`. Comparing Clang ARM64 (`--target=aarch64-linux-gnu -O3 -ffp-contract=off`) across all 37 cross-compiled benchmarks against `zed/backend/arm64_full/` reveals **four severe ARM64 codegen deficits**:

| Benchmark | Clang ARM64 Total Insns | Clang NEON `.2d` Insns | Clang `[base, idx, lsl #3]` | Zed `arm64_full` Projection on Same Hot Loop |
|---|---:|---:|---:|---|
| `nbody` (`ev_31a26563...`, `ev_531fa275...`) | 971 | **32** | **44** | **0** NEON `.2d`, **0** `f64` indexed loads, **4×** `fmov` scratch bounce |
| `fluid_lbm` (`ev_29c7a175...`) | 567 | **19** | 9 | **0** NEON `.2d`, **4×** `fmov d29/d30` on all 127 D2Q9 FLOPs (~508 insns!) |
| `sim_molecular_dynamics_lj` (`ev_f9d4c11d...`) | 1,139 | **111** | 18 | **0** NEON `.2d`, **18×** inline 4-word `adrp+add+ldr+cbnz` BigInt guards + call barrier |
| `sim_euler_fluid_mac_grid_3d` (`ev_ea43e1b6...`) | 1,875 | **138** | 5 | **0** NEON `.2d`, 4-word `.rodata` loads per FP constant vs `fmov d, #imm8` |
| `wave_fdtd` | 552 | **50** | 1 | **0** NEON `.2d` (`v26.2d`/`v27.2d` 2-wide stencil in Clang vs scalar + guards) |
| `cloth_xpbd_collision` | 1,416 | **48** | **98** | **0** NEON `.2d` + same trie demotion + 4× scratch bounce |

**Exact ARM64 Reverse-Projections (`file:line`):**
1. **Hardcoded Scratch-Register Bounce (`3–4×` instruction multiplier on EVERY ALU/FP op):** `zed/backend/arm64_full/lower_alu.zed:67-125` (`emit_int_alu_body`, `emit_fp_op_body`) hardcodes `A64_REG[#x16]`, `A64_REG[#x17]`, `A64_REG[#x8]` and `A64_REG[#fp_scratch0..2]` (`d29..d31`), while `lower_ops.zed:82-112` copies operands into scratch and copies results back out. Even with zero spills, a single `fadd d_dst, d_a, d_b` (1 insn in Clang ARM64 `qt_force` at `0xe68`) emits **4 insns** (`fmov d29, d_a; fmov d30, d_b; fadd d29, d29, d30; fmov d_dst, d29`) — verified directly in emitted `nbody_z_arm64_fixed.o` (`mov x16, x9; mov x17, x11; mul x16, x16, x17; mov x13, x16` at `0xa8..0xb4`).
2. **Inline BigInt Guards Acting as Register-Allocator Call Barriers:** `zed/backend/arm64_full/lower_bigint.zed:183-194` (`emit_check_bi_active`) emits 4 inline words (`adrp x8; add x8, #lo12; ldr x8, [x8]; cbnz x8, slow`) + inline `BL` slow path (no out-of-line cold stubs), AND **`zed/backend/arm64_full/regalloc.zed:117`** (`c_now = calls + (if ir_op_is_call(op) || is_bi then 1 else 0)`) treats **every checked-int op as a full AAPCS64 call**, disqualifying all 13 caller-saved `d16..d28` and 7 caller-saved `x9..x15` across it!
3. **4-Instruction `.rodata` FP Constants & Missing `[xn, xm, lsl #3]` FP Addressing:** `zed/backend/arm64_full/lower_step.zed:63-88` emits `adrp + add + ldr d29 + fmov` for constants like `0.25`, `0.5`, `1.0`, `-4.0` where Clang emits single-instruction `fmov d10, #0.25` (`0xe08`). `lower_ops.zed` has no `[base, idx, lsl #3]` scaled `LDR D` / `STR D` or `LDP`/`STP` pair fusion.
4. **Disconnected Optimization Modules:** `zed/backend/arm64_full/lower.zed:8-48` does **not** import `neon_sve_swar.zed`, `ccmp_fuse.zed`, `fast_rem_bounds.zed`, `loop_idioms.zed`, or `peephole_neon.zed` — all five exist as standalone tested units not wired into the lowering pipeline.

---

## 7. WASI (`wasm32-wasi`) Audit: Heap-Boxed `f64` Per FLOP & Bump-Allocator OOM Traps

| Benchmark | C99 WASI Insns (`calls` / `locals`) | Zed WASI Insns (`calls` / `locals`) | SIMD128 (C / Z) | `wasmtime` Status |
|---|---:|---:|:---:|:---|
| `nbody` | 2,836 (67 / 270) | **14,017** (**1,037** / 2,278) | 0 / 0 | PASS (exact parity) |
| `fluid_flip_pic_2d` | 2,414 (26 / 31) | **14,617** (**962** / 1,893) | 0 / 0 | PASS (exact parity) |
| `navier_stokes_2d` | 2,642 (12 / 24) | **11,869** (**786** / 1,513) | 0 / 0 | PASS (exact parity) |
| `simulation/fluid_stencil` | 2,962 (7 / 12) | **12,935** (**642** / 1,331) | 0 / 0 | PASS (exact parity) |
| `cloth_xpbd_collision` | 3,117 (1 / 88) | **17,375** (**1,102** / 2,229) | 0 / 0 | **TRAP (`func[4]` OOM)** |
| `sim_sph_fluid_2d` | 1,479 (4 / 77) | **13,723** (**1,014** / 1,957) | 0 / 0 | PASS (exact parity) |
| `rigid2d_impulse` | 2,942 (4 / 158) | **18,428** (**1,036** / 2,083) | 0 / 0 | PASS (proves x64 hang is x64-pipeline-only) |

**Disassembly of `nbody_z_wasi.wasm` (`func[112]` at `0x6a59`, `func[4]` at `0x22b`, `func[9]` at `0x2dd`, `func[26]` at `0x642`, `func[28]` at `0x687`):**
```wasm
006a5c: local.get 1
006a5e: call 26        ; $as64: call $tag -> i32.const 10 -> call $ptr -> f64.load (~15 insns)
006a60: local.get 1
006a62: call 26        ; $as64 (~15 insns)
006a64: f64.mul        ; 1 actual FLOP!
006a65: call 28        ; $f64: NaN canon -> i64.reinterpret -> call $scalar -> call $alloc (16 B LEAKED!)
006a67: local.set 2
```

**Exact WASI Reverse-Projections (`file:line`):**
1. **Per-FLOP Heap Boxing (`~75` insns + `7` calls + `16 B` permanent leak per `f64` op):** `zed/selfhost/codegen/s3_core/wasm_wat_core.zed:46-48,148-156` (`$scalar`, `$as64`, `$f64`, mirroring `crates/zed-codegen/src/wasm/runtime.wat`) stores every `f64` as a heap-allocated tagged `i64` handle instead of a native unboxed Wasm `f64` local/stack value.
2. **Zero-Free Linear Bump Allocator Causing 8 / 21 OOM Crashes:** `wasm_wat_core.zed:26-39` (`$alloc`, compiled as `func[4]` at `0x22b`) monotonically advances `global $heap` and executes `if (end > 4294967280) unreachable` with zero reclamation. At 16 B leaked per FLOP (plus full-array `memory.copy` on `.set()` and `$record_with` via `$slice` at `wasm_wat_core.zed:133-147`), `cloth_xpbd_collision`, `xpbd_cloth`, `mpm_snow_2d_sim`, `physics_rigid_body_impulse`, `delaunay_tet_3d`, `sim_cloth_pbd_wind`, `sim_mhd_plasma_2d`, and `sim_shallow_water_2d` all hit `0x234: unreachable` in `func[4]` even at `scale = 1`!
3. **Unwired Unboxed `wasm_full` Backend & Expensive Checked `i64.mul`:** `zed/backend/wasm_full/` already defines unboxed `f64` locals, `f64.sqrt`, and `simd128_lower.zed` (`f64x2`), but `zedc build --target wasm32-wasi` still emits the legacy boxed WAT runtime! Even inside `wasm_full/lower_bigint.zed:168-192`, checked `i64.mul` executes an expensive `i64.div_s` (`(a * b) / a != b`) + 3 nested `if` blocks + `global.get g_s1_bigint_active`, and `simd128_lower.zed` is not wired into `wasm_full/lower.zed`.

---

## 8. Prioritized Top-5 Fix Roadmap & Estimated Savings

| Priority | Root Cause & Exact `file:line` | Concrete Fix Mechanism | Target(s) | Estimated Impact |
|---|---|---|---|---|
| **P0 (Correctness)** | `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:400` (`refine_iv_down`) + `ir_opt_int_range_guards.zed:400` (`fold_static_cmps`) | Track strict `>` vs `>=` in `find_loop_guard`; set `lo = min(sc.lc, lv_lo + (is_gt ? 1 : 0) - sc.dm)` so `while j >= 0 { j' = j - 1 }` gets `lo = -1`, never `0`. | x64 (IR) | **Fixes 5 / 38 infinite-loop hangs** (`physics_rigid_body_impulse`, `rigid2d_impulse`, `rigid_body_2d`, `rigidbody_quat`, `delaunay_2d`). |
| **P1 (Biggest x64 Speedup)** | `zed/selfhost/stage1_driver/ir_opt_field_steal.zed:109,164` (`optimize_field_steal_fn`) + `rt_shim.c:4936-4948,5071-5073` (`s1_arr_set_checked_rc_slow`, `s1_arr_flat_to_trie`) | (1) Extend `ir_opt_field_steal` to steal struct fields overwritten in a post-dominating `st with { f = r.f }` even when `st` stays live for sibling read-only fields (nulling `st[f]` before the loop so `rc == 1`). (2) Raise `S1_ARR_AUX_SHARED_COW` trie-demotion threshold (e.g., require `>= 4` sustained CoWs on `len > 4096`) and re-flatten wide tries when `rc == 1` on repeated writes. | x64, ARM64 | **-50% to -70% instructions** on top 5 worst outliers (`sim_rigid_body_gjk_epa_3d` 22.6x→~6x, `cloth_xpbd_collision` 22.0x→~6x, `sim_fem_elastic_mesh` 13.9x→~5x, `sim_nbody_fmm_octree` 13.1x→~5x, `sim_cloth_pbd_wind` 11.7x→~4x); **batch geomean 6.12x → ~3.9x**. |
| **P2 (Stencil / Loop Versioning + AVX2)** | `zed/selfhost/stage1_driver/ir_opt_licm_arr_dom.zed:171-225`, `ir_opt_licm_arr.zed:107-112,280-285`, `ir_opt_pipeline.zed:62`, `zed/backend/x64_full/simd_avx2_lower.zed:109-144` | (1) Replace per-access in-loop `br_if(ok_k)` with single preheader **loop versioning** (`if ok_all && max_idx < len { zero-guard fast loop }`). (2) Extend affine BCE to `base + i + c` (`c ∈ [-nx..+nx]`) and hoist invariant struct-field array loads (`sys.px`, `mesh.inv_m`). (3) Raise unroll cap (`24 → 64`) on versioned single-block stencil loops and emit 4-wide AVX2 (`vmovupd`/`vaddpd`/`vmulpd`/`vsubpd`) on contiguous `f64` loops. | x64 (IR + AVX2) | **-65% to -80% instructions** on stencils (`wave_fdtd` 19.7x→~2.5x, `fluid_stencil` 9.4x→~2.5x, `gs_pressure` / `fluid_lbm` / `nbody` -40–60%); **batch geomean ~3.9x → ~1.9x**. |
| **P3 (x64 FP/Regalloc + BigInt Cleanup)** | `ir_opt_cold_calls.zed:36-59`, `x64_full/lower_ops.zed:69,94-106`, `x64_full/x64_fp_lower.zed:408-498`, `x64_full/regalloc.zed:318-321`, `ir_opt_bigint_elim.zed:82-138`, `ir_opt_pipeline.zed:364` | (1) Add `s1_arr_push_rc`/`s1_arr_push` to `is_cold_fallback_sym` (instantly un-spilling `ay`/`az` in `nbody`). (2) Emit 3-operand VEX scalar `v{add,sub,mul,div,sqrt}sd` when `FEAT[#avx]` is set, fold `[base+idx*8]` SIB into `movsd`, and fuse `fcmp ==/!=` into `ucomisd + jp/je`. (3) Propagate `non_bi` across `[int]` arrays (`nb_idx`, `qt.body`) and inline single-call return-box helpers (`eval_atom_pairs` → eliminates `s1_box_alloc(7,1)` + 18 `g_s1_bigint_active` guards). | x64 | **-25% to -45% instructions** across `nbody` (3.26x→~1.6x), `fluid_lbm` (4.11x→~2.0x), `sim_molecular_dynamics_lj` (5.02x→~2.0x), `sim_euler_fluid_mac_grid_3d` (4.37x→~1.9x); **batch geomean → ~1.3–1.6x**. |
| **P4 (ARM64 Direct 3-Reg & WASI Unboxed `f64` + Free List)** | `zed/backend/arm64_full/{lower_alu.zed:67-125, lower.zed:8-48, regalloc.zed:117, lower_bigint.zed:183-194}`; `zed/selfhost/codegen/s3_core/wasm_wat_core.zed:26-48,133-155` & `zed/backend/wasm_full/lower.zed` | **ARM64:** Lower ALU/FP directly to allocated `(rd, rn, rm)` without `x16/x17/d29/d30` bounce, outline checked-int slow paths out of `regalloc` call barriers, add `[xn, xm, lsl #3]` `LDR D` + `FMOV #imm8`, and wire `neon_sve_swar`/`ccmp_fuse`/`fast_rem_bounds` into `arm64_full/lower.zed`. **WASI:** Route `zedc build --target wasm32-wasi` through unboxed `zed/backend/wasm_full/` (`f64` locals, zero per-FLOP heap boxing, Perceus RC slab free-list instead of bump-only `$alloc`, SIMD128 `f64x2`). | ARM64, WASI | **ARM64:** **3.5–5× fewer instructions** on all FP loops. **WASI:** **~20–50× fewer dynamic Wasm instructions**, **fixes all 8 / 21 OOM `unreachable` traps**, unlocks SIMD128 `f64x2`. |
