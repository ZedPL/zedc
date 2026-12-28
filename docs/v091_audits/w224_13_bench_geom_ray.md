# Wave 224 Audit (w224_13): Struct Unboxing, Low-ZIR & C Parity Audit for Raytracing, BVH, Convex Hull, Voronoi, and Delaunay Benchmarks

- **Task ID**: `w224_13_bench_audit_raytrace_bvh_geom`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Repository Baselines**:
  - `ZedPL/zedc`: `origin/main` (`27b40723`)
  - `ZedPL/zed-benchmarks`: `origin/main` (`c026069`)
- **Corpus Audited**: **30** raytracing, BVH, convex hull, Voronoi, Delaunay, spatial geometry, and record-SROA benchmarks:
  - **4** in `ZedPL/zed-benchmarks` (`benchmarks/bvh_raytrace/`, `benchmarks/physika/`, `benchmarks/ump_record_sroa_pipeline/`, `benchmarks/ump_interproc_sroa_records/`). Note: `benchmarks/bvh_raytrace/` is currently the **only** raytracing/BVH benchmark in `ZedPL/zed-benchmarks`; standalone convex hull, Voronoi, and Delaunay benchmarks do not yet exist in `ZedPL/zed-benchmarks` and reside in `ZedPL/zedc/benchmarks/c_vs_zed/`.
  - **26** C-vs-Zed benchmarks in `ZedPL/zedc/benchmarks/c_vs_zed/` covering Convex Hull (`geo_convex_hull_andrew`), Voronoi (`voronoi_lloyd`), Delaunay (`delaunay`, `delaunay_2d`, `delaunay_tet_3d`, `geom/delaunay_bowyer_watson`, `geom_bowyer_watson_2d`), BVH & Raytracing (`bvh_1248`, `bvh_raycast`, `graphics_bvh_ray_isect`, `graphics/bvh_collide`, `w96_bvh_ray_slab`, `raytracer`, `raytrace_1248`, `raytrace_whitted_pbr`, `raytrace_bvh_sah_simd`, `raytrace_bvh4_ggx_pathtrace`, `render_bvh_sah_ray_tri`, `render_bvh_sah_raytrace`, `render_bvh_sah_packet_trace`, `sim_raytrace_bvh_cornell`, `pbr_path_bvh`, `render/ray_bvh_instanced`), and related 3D/spatial geometry (`geom_qem_mesh_simplify`, `sim_rigid_body_gjk_epa`, `rtree_gis`).
- **Method**:
  1. Ran `s1_v25 check` and `s1_v25 emit-obj` on all 30 benchmarks and disassembled every emitted ELF64 `.o` with `objdump -dr`, mapping backward branch spans (`hdr..backedge`) to count hot-loop `s1_box_alloc`, `s1_heap_alloc`, `s1_rc_drop`, `s1_arr_get_checked`, `s1_arr_set_checked_rc`, and `s1_arr_empty` calls.
  2. Built the pure-Zed zero-C-shim static runtime (`libzed_rt_pure_full.a + z20a_start.o`) via `scripts/pure_zed_rt_link_helper.py build-rt`, linked 14 core C-vs-Zed benchmarks via `ld.lld -static -nostdlib`, compiled C11 counterparts with `gcc -O3 -march=native -ffp-contract=off -lm`, verified bit-exact stdout/checksum parity and `ZED_S1_VERIFY_LIVE_ZERO=1` leak-freedom, and timed 3-run medians on the same host.
  3. Cross-referenced every hotspot against exact source lines in the benchmarks and compiler passes in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

## Executive Summary

| Gate / Category | Result | Key Findings |
|---|---|---|
| `s1_v25 check` & `emit-obj` | **30 / 30 PASS** | Zero front-end or Low-ZIR validation failures across all 30 audited benchmarks. |
| Live C11 vs Pure-Zed Parity | **14 / 14 EXACT** | Bit-identical hit counts, topology metrics, and FNV-64 checksums across all 14 linked benchmarks; **14 / 14 PASS** under `ZED_S1_VERIFY_LIVE_ZERO=1` (0 leaks). |
| **P0**: Boxed-Struct `RC == 2` CoW Storm | **237.38x & 104.87x slower** | `delaunay_tet_3d` (`1234.40 ms` vs `5.20 ms`) and `geom_bowyer_watson_2d` (`1065.71 ms` vs `10.16 ms`) trigger full-array CoW clones on every mutation because `0` `s1_box_take_field` calls are emitted in `bw_insert_point` and `insert_point_bw`; `ir_opt_v11_unique_field_arr_steal.zed` is **unwired** and `ir_opt_v12_sroa_record_unbox.zed:21` caps `#max_fields -> 16`. |
| **P1**: Nested Value-Struct Boxing (`Vec3`/`Aabb`/`Ray`) | **8.72x–11.99x slower** | `raytrace_bvh_sah_simd` (`96 s1_box_alloc`, `257 s1_rc_drop` in hot loops) and `render_bvh_sah_raytrace` (`84 s1_box_alloc`, `167 s1_rc_drop`) heap-box every nested `Vec3`/`Aabb`/`Ray`. `ir_opt_v11_sroa_fip_unbox.zed`, `ir_opt_sroa_stack_agg.zed`, and `ir_opt_v11_loop_scalarize_licm_sroa.zed` are **unwired**. |
| **P1**: `RecordWith` vs Fresh-Struct SROA Split | **6.76x vs 0.46x** | `zb/ump_interproc_sroa_records` (fresh `Body(...)`) unboxes to `0 s1_box_alloc` in `run_bench` and beats C (`0.46x`), whereas `zb/ump_record_sroa_pipeline` (`r with { ... }`) retains `2 s1_box_alloc`, `4 s1_box_set`, `6 s1_rc_drop` in `run_pipeline` (`6.76x`). |
| **P1**: `zb/bvh_raytrace` Leaf Inlining & `minsd`/`maxsd` | **2.38x slower (`N=65536`)** | `aabb_slab_tmin` (381 insns) and `moller_trumbore` (687 insns) fail to inline into `trace_ray`; `zed/backend/x64_full/inst.zed` lacks `minsd`/`maxsd`, lowering every `fmin2`/`fmax2` to a 9-insn XMM↔GPR `ucomisd+movq+cmovne` round-trip. |
| **P1/P2**: Unwired BCE & `else #outOfBounds -> []` | **Systemic** | `ir_opt_iv_nonneg_bce.zed`, `ir_opt_v11_dense_tensor_bce_licm.zed`, `ir_opt_v12_flat_arr_ptr_hoist.zed`, and `ir_opt_v12_loop_cow_hoist.zed` have **0** call sites in `ir_opt_pipeline.zed`. `else #outOfBounds -> @sentinel []` emits `s1_arr_empty` + `s1_rc_drop_tagged` on every `.set` (`20/20/20` in `geo_convex_hull_andrew::radix_pass`, `26/26/26` in `w96_bvh_ray_slab::build_bvh`). |

## 1. Live C11 vs Pure-Zed Parity & Timing Matrix (14 Core Benchmarks)

All C11 binaries were compiled with `gcc -O3 -march=native -ffp-contract=off <src.c> -lm`; all Zed binaries were emitted by `s1_v25 emit-obj` and linked statically with `libzed_rt_pure_full.a + z20a_start.o` (`ld.lld -static -nostdlib`). Timings are 3-run wall-clock medians.

| # | Benchmark | Category | C11 (ms) | Pure-Zed (ms) | Zed / C | Output Parity | `LIVE_ZERO=1` | Primary Bottleneck |
|---|---|---|---:|---:|---:|---|---|---|
| 1 | `zb/bvh_raytrace` (`N=8192`) | BVH / Raytrace | 10.10 | 23.53 | **2.33x** | EXACT | PASS | Non-inlined `aabb_slab_tmin`/`moller_trumbore`, no `minsd`/`maxsd`, checked arr |
| 1b | `zb/bvh_raytrace` (`N=65536`) | BVH / Raytrace | 66.04 | 157.19 | **2.38x** | EXACT | PASS | `hits=42680 dist_sum=695021.983918 chk=95dca19b3dbbfb78` |
| 2 | `zb/ump_interproc_sroa_records` | Struct SROA | 1.98 | 0.91 | **0.46x** | EXACT | PASS | **CLEAN**: `0 s1_box_alloc` in `run_bench` hot loop (2.18x faster than C) |
| 3 | `zb/ump_record_sroa_pipeline` | RecordWith SROA | 3.13 | 21.13 | **6.76x** | EXACT | PASS | **P1**: `2 s1_box_alloc`, `4 s1_box_set`, `6 s1_rc_drop` in `run_pipeline` |
| 4 | `zedc/geo_convex_hull_andrew` | Convex Hull | 11.80 | 23.83 | **2.02x** | EXACT | PASS | `68 get_checked`, `36 set_checked_rc` + `37 arr_empty` (`else -> []`) |
| 5 | `zedc/voronoi_lloyd` | Voronoi | 2.30 | 5.74 | **2.50x** | EXACT | PASS | `24 get_checked`, `35 set_checked_rc`, `6 box_alloc` (`ClipOut`/`CellOut`) |
| 6 | `zedc/delaunay` | Delaunay + A* | 1.49 | 5.18 | **3.48x** | EXACT | PASS | `105 get_checked`, `43 push_rc`, `12 box_alloc` in `register_edge`/`insert_point` |
| 7 | `zedc/delaunay_2d` | Delaunay 2D | 2.67 | 4.57 | **1.71x** | EXACT | PASS | `216 get_checked`, `70 set_checked_rc` (clean `RC==1` flat buffers) |
| 8 | `zedc/delaunay_tet_3d` | Delaunay 3D | 5.20 | 1234.40 | **237.38x** | EXACT | PASS | **P0**: `BwRes` `RC==2` CoW storm in `bw_insert_point` (`0 box_take_field`) |
| 9 | `zedc/geom_bowyer_watson_2d` | Delaunay 2D | 10.16 | 1065.71 | **104.87x** | EXACT | PASS | **P0**: 24-field `Mesh` `RC==2` CoW storm in `insert_point_bw` (`0 box_take_field`) |
| 10 | `zedc/bvh_raycast` | BVH / Raytrace | 1.45 | 4.98 | **3.44x** | EXACT | PASS | `142 get_checked`, `65 set_checked_rc`, `64 arr_empty` (`else -> []`) |
| 11 | `zedc/raytracer` | Raytrace | 1.55 | 5.32 | **3.43x** | EXACT | PASS | `21 box_alloc`, `66 rc_drop` (`Vec3` boxed in `trace_ray`/`surface_props`) |
| 12 | `zedc/raytrace_bvh_sah_simd` | BVH / Raytrace | 2.85 | 24.80 | **8.72x** | EXACT | PASS | **P1**: `96 box_alloc`, `257 rc_drop` (`44 box_alloc` in `eval_sah` alone) |
| 13 | `zedc/render_bvh_sah_raytrace` | BVH / Raytrace | 7.92 | 94.97 | **11.99x** | EXACT | PASS | **P1**: `84 box_alloc`, `167 rc_drop` (`Vec3`/`Aabb`/`Ray` nested boxing) |
| 14 | `zedc/w96_bvh_ray_slab` | BVH / Raytrace | 8.09 | 42.30 | **5.23x** | EXACT | PASS | `59 get_checked`, `60 set_checked_rc`, `59 arr_empty`, no `minsd`/`maxsd` |

## 2. Full 30-Benchmark Static `s1_v25` Emit & Hot-Loop Call Matrix

Counts reflect `s1_*` call relocations strictly inside backward-branch loop spans (`hdr..backedge`) from `objdump -dr`.

| # | Benchmark | Source Path | `check` / `emit-obj` | `.o` Size (B) | `box_alloc` | `heap_alloc` | `rc_drop` | `get_chk` | `set_chk` | `arr_empty` |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `zb/bvh_raytrace` | `zed-benchmarks/benchmarks/bvh_raytrace/zed/main.zed` | PASS / PASS | 96,768 | 4 | 13 | 137 | 66 | 37 | 0 |
| 2 | `zb/physika` | `zed-benchmarks/benchmarks/physika/zed/main.zed` | PASS / PASS | 418,272 | 63 | 2 | 554 | 182 | 101 | 131 |
| 3 | `zb/ump_record_sroa_pipeline` | `zed-benchmarks/benchmarks/ump_record_sroa_pipeline/zed/main.zed` | PASS / PASS | 18,656 | 4 | 0 | 40 | 0 | 0 | 0 |
| 4 | `zb/ump_interproc_sroa_records` | `zed-benchmarks/benchmarks/ump_interproc_sroa_records/zed/main.zed` | PASS / PASS | 20,720 | 10 | 0 | 30 | 0 | 0 | 0 |
| 5 | `zedc/geo_convex_hull_andrew` | `zedc/benchmarks/c_vs_zed/geo_convex_hull_andrew/geo_convex_hull_andrew.zed` | PASS / PASS | 90,720 | 6 | 6 | 115 | 68 | 36 | 37 |
| 6 | `zedc/voronoi_lloyd` | `zedc/benchmarks/c_vs_zed/voronoi_lloyd/voronoi_lloyd.zed` | PASS / PASS | 79,368 | 6 | 2 | 59 | 24 | 35 | 0 |
| 7 | `zedc/delaunay` | `zedc/benchmarks/c_vs_zed/delaunay/delaunay.zed` | PASS / PASS | 95,384 | 12 | 7 | 114 | 105 | 33 | 16 |
| 8 | `zedc/delaunay_2d` | `zedc/benchmarks/c_vs_zed/delaunay_2d/delaunay_2d.zed` | PASS / PASS | 171,488 | 4 | 26 | 99 | 216 | 70 | 0 |
| 9 | `zedc/delaunay_tet_3d` | `zedc/benchmarks/c_vs_zed/delaunay_tet_3d/delaunay_tet_3d.zed` | PASS / PASS | 211,480 | 13 | 24 | 135 | 164 | 146 | 0 |
| 10 | `zedc/geom/delaunay_bowyer_watson` | `zedc/benchmarks/c_vs_zed/geom/delaunay_bowyer_watson.zed` | PASS / PASS | 93,216 | 4 | 7 | 69 | 63 | 31 | 3 |
| 11 | `zedc/geom_bowyer_watson_2d` | `zedc/benchmarks/c_vs_zed/geom_bowyer_watson_2d/geom_bowyer_watson_2d.zed` | PASS / PASS | 211,768 | 31 | 16 | 130 | 171 | 105 | 1 |
| 12 | `zedc/bvh_1248` | `zedc/benchmarks/c_vs_zed/bvh_1248/bvh_1248.zed` | PASS / PASS | 43,360 | 0 | 0 | 50 | 26 | 0 | 8 |
| 13 | `zedc/bvh_raycast` | `zedc/benchmarks/c_vs_zed/bvh_raycast/bvh_raycast.zed` | PASS / PASS | 114,112 | 3 | 9 | 159 | 142 | 65 | 64 |
| 14 | `zedc/graphics_bvh_ray_isect` | `zedc/benchmarks/c_vs_zed/graphics_bvh_ray_isect/graphics_bvh_ray_isect.zed` | PASS / PASS | 127,616 | 5 | 7 | 74 | 79 | 48 | 50 |
| 15 | `zedc/graphics/bvh_collide` | `zedc/benchmarks/c_vs_zed/graphics/bvh_collide.zed` | PASS / PASS | 80,280 | 7 | 1 | 49 | 49 | 32 | 0 |
| 16 | `zedc/w96_bvh_ray_slab` | `zedc/benchmarks/c_vs_zed/w96_bvh_ray_slab/bench.zed` | PASS / PASS | 115,752 | 4 | 7 | 100 | 59 | 60 | 59 |
| 17 | `zedc/raytracer` | `zedc/benchmarks/c_vs_zed/raytracer/raytracer.zed` | PASS / PASS | 40,912 | 21 | 0 | 66 | 3 | 0 | 0 |
| 18 | `zedc/raytrace_1248` | `zedc/benchmarks/c_vs_zed/raytrace_1248/raytrace_1248.zed` | PASS / PASS | 35,864 | 0 | 0 | 50 | 26 | 0 | 8 |
| 19 | `zedc/raytrace_whitted_pbr` | `zedc/benchmarks/c_vs_zed/raytrace_whitted_pbr/raytrace_whitted_pbr.zed` | PASS / PASS | 105,960 | 33 | 6 | 125 | 55 | 17 | 0 |
| 20 | `zedc/raytrace_bvh_sah_simd` | `zedc/benchmarks/c_vs_zed/raytrace_bvh_sah_simd/raytrace_bvh_sah_simd.zed` | PASS / PASS | 172,912 | 96 | 21 | 257 | 102 | 51 | 5 |
| 21 | `zedc/raytrace_bvh4_ggx_pathtrace` | `zedc/benchmarks/c_vs_zed/raytrace_bvh4_ggx_pathtrace/raytrace_bvh4_ggx_pathtrace.zed` | PASS / PASS | 285,520 | 72 | 9 | 285 | 110 | 38 | 12 |
| 22 | `zedc/render_bvh_sah_ray_tri` | `zedc/benchmarks/c_vs_zed/render_bvh_sah_ray_tri/render_bvh_sah_ray_tri.zed` | PASS / PASS | 103,408 | 5 | 28 | 119 | 104 | 80 | 81 |
| 23 | `zedc/render_bvh_sah_raytrace` | `zedc/benchmarks/c_vs_zed/render_bvh_sah_raytrace/render_bvh_sah_raytrace.zed` | PASS / PASS | 180,040 | 84 | 5 | 167 | 78 | 70 | 3 |
| 24 | `zedc/render_bvh_sah_packet_trace` | `zedc/benchmarks/c_vs_zed/render_bvh_sah_packet_trace/render_bvh_sah_packet_trace.zed` | PASS / PASS | 221,328 | 95 | 15 | 184 | 98 | 53 | 1 |
| 25 | `zedc/sim_raytrace_bvh_cornell` | `zedc/benchmarks/c_vs_zed/sim_raytrace_bvh_cornell/sim_raytrace_bvh_cornell.zed` | PASS / PASS | 149,864 | 35 | 6 | 114 | 60 | 44 | 7 |
| 26 | `zedc/pbr_path_bvh` | `zedc/benchmarks/c_vs_zed/pbr_path_bvh/pbr_path_bvh.zed` | PASS / PASS | 161,216 | 68 | 8 | 160 | 48 | 18 | 1 |
| 27 | `zedc/render/ray_bvh_instanced` | `zedc/benchmarks/c_vs_zed/render/ray_bvh_instanced.zed` | PASS / PASS | 255,592 | 103 | 18 | 188 | 118 | 127 | 3 |
| 28 | `zedc/geom_qem_mesh_simplify` | `zedc/benchmarks/c_vs_zed/geom_qem_mesh_simplify/geom_qem_mesh_simplify.zed` | PASS / PASS | 179,000 | 8 | 19 | 109 | 177 | 114 | 10 |
| 29 | `zedc/sim_rigid_body_gjk_epa` | `zedc/benchmarks/c_vs_zed/sim_rigid_body_gjk_epa/sim_rigid_body_gjk_epa.zed` | PASS / PASS | 265,840 | 22 | 16 | 123 | 315 | 128 | 128 |
| 30 | `zedc/rtree_gis` | `zedc/benchmarks/c_vs_zed/rtree_gis/rtree_gis.zed` | PASS / PASS | 131,192 | 31 | 9 | 151 | 42 | 101 | 5 |

## 3. Detailed Engineering Findings

### Finding P0-1: Boxed-Struct Field Aliasing Causes 105x–237x CoW Storms in 2D/3D Delaunay (`delaunay_tet_3d`, `geom_bowyer_watson_2d`)

- **Severity**: **P0 (Catastrophic Algorithmic Complexity Regression: `O(N)` -> `O(N * CAP)`)**
- **Affected Benchmarks & Measured Impact**:
  - `zedc/benchmarks/c_vs_zed/delaunay_tet_3d/delaunay_tet_3d.zed`: **`1,234.40 ms`** vs C11 **`5.20 ms`** (**237.38x slower**; exact parity `tets=2548 bw_flips=11815 q_flips=5 vol6=3537663 fnv64=c0afd03d287613cd`).
  - `zedc/benchmarks/c_vs_zed/geom_bowyer_watson_2d/geom_bowyer_watson_2d.zed`: **`1,065.71 ms`** vs C11 **`10.16 ms`** (**104.87x slower**; exact parity `tris=24262 hull_edges=290 int_edges=36248 fnv64=e10ca71e380a2c37`).
  - Contrast with `zedc/benchmarks/c_vs_zed/delaunay_2d/delaunay_2d.zed`: **`4.57 ms`** vs C11 **`2.67 ms`** (**1.71x**), because `delaunay_2d` threads raw `[int]` buffers directly without keeping an enclosing boxed state struct live across mutations.
- **Disassembly & Source Evidence**:
  - **`delaunay_tet_3d.zed:216-252` (`bw_insert_point`)**:
    - `BwRes` (`:35`) holds `tets: [int]`, `faces: [int]`, `ntet: int`, `bw_flips: int`.
    - At `:218-220`, `cav = loop { initial .tets = st.tets; initial .ntet = st.ntet; initial .cr = CavRes(faces: st.faces, ...); }` extracts `st.tets` and `st.faces`, while `st` remains live until `:251` (`st.bw_flips + cav.cr.shared`).
    - In `objdump -dr`, `zed$entry$bw_insert_point` (2,630 insns) emits **`0` `s1_box_take_field` calls**, **`4` `s1_box_alloc`**, **`16` `s1_arr_set_checked_rc`**, and **`8` `s1_rc_drop`**. Because `st` is still live, both `st.tets` and `st.faces` enter the cavity loop with **`RC == 2`**.
    - Even though `zed$entry$si` (`0x180..0x240`) emits an inline `cmp $0x1, -0x10(%rdi)` unique fast-path, `RC == 2` branches to `0x1d7` -> `s1_arr_set_checked_rc`, forcing a full-array CoW clone of the `16,384`-element (`128 KiB`) `tets` and `faces` buffers on every tetrahedron/face write (`bw_add_face` at `:197-214` steals `c.faces` once via `s1_box_take_field` at `0xbca2`, but receives an already-shared `RC == 2` `st.faces` from `bw_insert_point`).
  - **`geom_bowyer_watson_2d.zed:28-57,425-464` (`insert_point_bw`)**:
    - `struct Mesh` (`:28-57`) contains **24 fields** (14 `[int]`/`[f64]` arrays + 10 `int` counters).
    - `insert_point_bw(m0: Mesh, pid: int)` (`:425`) passes `m0.in_bad`, `m0.bad_list`, `m0.bnd_u`, `m0.bnd_v`, `m0.bnd_opp`, `m0.bnd_oe`, `m0.alive`, `m0.free_stk`, `m0.tv`, `m0.adj` into 5 sequential phases while `m0` remains live for scalar counters at the return site.
    - In `objdump -dr`, `zed$entry$insert_point_bw` (3,986 insns) emits **`0` `s1_box_take_field` calls** and **`18` `s1_arr_set_checked_rc` calls** inside loops, forcing CoW copies of all 10 mutable mesh arrays across `12 * 1024 = 12,288` insertions.
- **Exact Compiler Root Causes (`ZedPL/zedc`)**:
  1. `zed/selfhost/stage1_driver/ir_opt_v11_unique_field_arr_steal.zed` — specifically designed to steal array fields out of unique boxed structs — has **`0` call sites in `ir_opt_pipeline.zed`** (only self-referenced by `ir_opt_v11_unique_field_arr_steal_ext.zed`).
  2. `zed/selfhost/stage1_driver/ir_opt_v12_sroa_record_unbox.zed:21` hard-caps `#max_fields -> 16`, immediately rejecting 24-field `Mesh`, and only unboxes non-escaping local allocations (never function-parameter structs).
  3. `zed/selfhost/stage1_driver/ir_opt_field_steal.zed:62` (`optimize_field_steal_fn`, wired at `ir_opt_pipeline.zed:385`) fails to steal `st.tets`/`st.faces` when scalar fields (`st.bw_flips`, `m0.walk_steps`) are read after the array mutation, even though reading an unboxed `int` field does not require retaining the array slots in the box.

### Finding P1-1: Nested Value-Struct Boxing (`Vec3` / `Aabb` / `Ray`) Causes 8.7x–12.0x Slowdown in Raytracing & BVH

- **Severity**: **P1 (Severe Hot-Loop Heap Allocation & RC Churn)**
- **Affected Benchmarks & Measured Impact**:
  - `zedc/benchmarks/c_vs_zed/raytrace_bvh_sah_simd/raytrace_bvh_sah_simd.zed`: **`24.80 ms`** vs C11 **`2.85 ms`** (**8.72x slower**); **`96 s1_box_alloc`** and **`257 s1_rc_drop`** inside hot loops (`eval_sah` alone has **`44 s1_box_alloc`**, **`12 s1_box_take_field`**, **`46 s1_rc_drop`**; `build_bvh` has **`26 s1_box_alloc`**, **`31 s1_rc_drop`**).
  - `zedc/benchmarks/c_vs_zed/render_bvh_sah_raytrace/render_bvh_sah_raytrace.zed`: **`94.97 ms`** vs C11 **`7.92 ms`** (**11.99x slower**); **`84 s1_box_alloc`** and **`167 s1_rc_drop`** inside hot loops (`shade_pixel`: **`16 s1_box_alloc`**, `20 s1_rc_drop`; `eval_sah_axis`: **`14 s1_box_alloc`**, `19 s1_rc_drop`; `build_bvh`: **`13 s1_box_alloc`**, `25 s1_rc_drop`).
  - Also affects `render/ray_bvh_instanced` (**103 `s1_box_alloc`**, 188 `s1_rc_drop`), `render_bvh_sah_packet_trace` (**95**, 184), `raytrace_bvh4_ggx_pathtrace` (**72**, 285), `pbr_path_bvh` (**68**, 160), `zb/physika` (**63**, 554), `sim_raytrace_bvh_cornell` (**35**, 114), `raytrace_whitted_pbr` (**33**, 125), `raytracer` (**21**, 66; **3.43x** slower than C).
- **Source & C-Parity Evidence**:
  - In `raytrace_bvh_sah_simd.zed:4-6`, `struct Vec3 { x: f64, y: f64, z: f64 }` and `struct Aabb { mn: Vec3, mx: Vec3 }` are nested structs. In `build_bvh` (`:204-212`), every primitive iteration calls `pgv(...)` (allocating a boxed `Vec3`) and `abu(nb, Aabb(mn: ..., mx: ...))` (allocating **3 separate heap boxes** per `Aabb`: `mn`, `mx`, and the outer `Aabb`).
  - In `render_bvh_sah_raytrace.zed:37-49`, `struct Ray { o: Vec3, d: Vec3, inv: Vec3 }` allocates **4 separate heap boxes** per primary/shadow/reflection ray, and `tri_aabb` (`:365-370`) / `bin_aabb` (`:374-380`) allocate 3 boxes per triangle/bin query.
  - In C11 (`raytrace_bvh_sah_simd.c`, `render_bvh_sah_raytrace.c`), `Vec3`, `Aabb`, and `Ray` are flat by-value aggregates (`24 B`, `48 B`, `72 B`) that live 100% in XMM registers or stack slots with zero `malloc`/`free` calls.
- **Exact Compiler Root Causes (`ZedPL/zedc`)**:
  1. `zed/selfhost/stage1_driver/ir_opt_v11_sroa_fip_unbox.zed`, `zed/selfhost/stage1_driver/ir_opt_sroa_stack_agg.zed`, and `zed/selfhost/stage1_driver/ir_opt_v11_loop_scalarize_licm_sroa.zed` all have **`0` call sites in `ir_opt_pipeline.zed`**.
  2. `zed/selfhost/stage1_driver/ir_opt_v12_sroa_record_unbox.zed` (invoked via `ir_opt_escape_sroa.zed` at `ir_opt_pipeline.zed:382`) only scalarizes single-level non-escaping boxes and fails closed whenever (a) a box stores a nested box pointer (`Aabb.mn: Vec3`), (b) a box crosses a loop-carried phi (`nb' = abu(nb, ...)`), or (c) a box is returned from a non-inlined helper (`pgv`, `tri_aabb`, `bin_aabb`, `surface_props`).

### Finding P1-2: `RecordWith` (`s1_box_set`) Breaks SROA vs Fresh Struct Construction (`zb/ump_record_sroa_pipeline` 6.76x vs `zb/ump_interproc_sroa_records` 0.46x)

- **Severity**: **P1 (Controlled SROA Regression on `with` Record Updates)**
- **Controlled Comparison in `ZedPL/zed-benchmarks`**:
  - **`benchmarks/ump_interproc_sroa_records/zed/main.zed:62-69`**: 4-field `struct Body { x, y, vx, vy }` updated via fresh constructor `Body(x: b.x, y: b.y, vx: ..., vy: ...)`. In `objdump -dr`, `zed$entry$run_bench` has **`0 s1_box_alloc`** and **`0 s1_rc_drop`** inside its `N=100,000` hot loop (`0.91 ms` vs C11 `1.98 ms` = **0.46x**, **2.18x faster than C**).
  - **`benchmarks/ump_record_sroa_pipeline/zed/main.zed:53-80`**: 5-field structural record `ScoreRec = { id, score, penalty, bonus, tag }` updated via `r with { score = ..., bonus = ... }` (`apply_bonus` at `:65`) and `r with { score = net, tag = r.tag + 1 }` (`apply_penalty` at `:71-74`). Even after all 4 helpers inline into `zed$entry$run_pipeline` (707 insns), `run_pipeline` retains **`2 s1_box_alloc`**, **`4 s1_box_set`**, and **`6 s1_rc_drop`** inside its `N=100,000` loop (`21.13 ms` vs C11 `3.13 ms` = **6.76x slower**).
- **Exact Compiler Root Cause (`ZedPL/zedc`)**:
  - `ir_opt_pipeline.zed:381` runs `optimize_with_fuse_fn` immediately before `optimize_escape_sroa_fn` (`:382`). `ir_opt_with_fuse` lowers `RecordWith` into in-place `s1_box_set` calls; when `apply_penalty` (`:72`) introduces a conditional diamond (`if r.score > r.penalty`) feeding `s1_box_set`, `ir_opt_escape_sroa` / `ir_opt_v12_sroa_record_unbox` fails to scalarize the mutated box chain across the diamond, leaving the allocation and 6 RC drops live per iteration.

### Finding P1-3: `zb/bvh_raytrace` Hot-Leaf Inlining Miss & Missing x64 `minsd`/`maxsd` Lowering (2.38x at `N=65536`)

- **Severity**: **P1 (Core Ray-BVH Inner-Loop Codegen Gap)**
- **Affected Benchmark & Measured Impact**:
  - `zed-benchmarks/benchmarks/bvh_raytrace/zed/main.zed` (`N=65,536` rays): **`157.19 ms`** vs C11 **`66.04 ms`** (**2.38x slower**; bit-exact parity `rays=65536 tris=2048 nodes=1399 hits=42680 dist_sum=695021.983918 chk=95dca19b3dbbfb78`, `ZED_S1_VERIFY_LIVE_ZERO=1` PASS).
  - Note: `zb/bvh_raytrace` avoids P0-1 and P1-1 by manually using flat SoA `[f64]`/`[int]` arrays (`bvh_build.zed:28-56`) and a preallocated `RC == 1` 64-entry traversal stack (`main.zed:144-193`), achieving **0 `s1_box_alloc`** inside `trace_ray`. Its remaining 2.38x gap vs C11 `-O3 -march=native` comes from three concrete compiler gaps:
    1. **Hot-Leaf Inlining Failure**: In `zb/bvh_raytrace/c/main.c:239,260`, `aabb_slab_tmin` and `moller_trumbore` are `static inline` and fully inlined into `trace_ray`. In `zb/bvh_raytrace/zed/main.zed:76-141`, `zed$entry$trace_ray` (1,234 insns) emits **3 non-inlined calls to `zed$entry$aabb_slab_tmin`** (381 insns, 9 args, `6 s1_arr_get_checked`) and **1 non-inlined call to `zed$entry$moller_trumbore`** (687 insns, 9 args, `9 s1_arr_get_checked`) per BVH node/triangle. Root cause: `ir_opt_pipeline.zed:335-344` sets `cfg0.hot_max_ops: 280` and `cfg1.hot_max_ops: 140`, which rejects checked-array-expanded geometry kernels; meanwhile `zed/selfhost/stage1_driver/ir_opt_v11_hot_leaf_inline.zed` and `ir_opt_v13_leaf_inline_budget.zed` have **0 call sites**.
    2. **Missing x64 `minsd`/`maxsd` Instructions**: `zed/backend/x64_full/inst.zed:91` and `zed/backend/x64_full/mop_verify_types.zed:45` define `addsd, subsd, mulsd, divsd, sqrtsd, ucomisd` but **omit `minsd` and `maxsd` completely**. Consequently, every `fmin2`/`fmax2` (`zb/bvh_raytrace/zed/main.zed:89-98`, **12 calls per `aabb_slab_tmin`**) lowers to a 9-instruction XMM↔GPR sequence:
       ```asm
       ucomisd %xmm0,%xmm1
       movq    %xmm0,%rsi
       seta    %dil
       movzbq  %dil,%rdi
       movq    %xmm1,%r8
       test    %rdi,%rdi
       cmovne  %rsi,%r8
       movq    %r8,%xmm0
       ```
       That is **108 instructions + 36 XMM↔GPR domain crossings** per slab test where C11 `-O3 -march=native` emits **12 `vminsd`/`vmaxsd` instructions**!
    3. **Checked Array Accesses Inside Traversal**: `trace_ray` retains `6 s1_arr_get_checked` + `7 s1_arr_set_checked_rc`; `aabb_slab_tmin` retains `6 s1_arr_get_checked`; `moller_trumbore` retains `9 s1_arr_get_checked` (`15` checked array calls per node+triangle step).

### Finding P1-4: Systemic Unwired BCE, Flat-Array Pointer Hoist, and Loop-CoW Passes Across All 30 Benchmarks

- **Severity**: **P1 (Systemic 1.7x–5.2x Overhead Across Convex Hull, Voronoi, Delaunay, and BVH)**
- **Evidence**:
  - Even in clean flat-array benchmarks with zero hot-loop struct boxing (`delaunay_2d` 1.71x, `geo_convex_hull_andrew` 2.02x, `voronoi_lloyd` 2.50x, `bvh_raycast` 3.44x, `w96_bvh_ray_slab` 5.23x), hot inner loops execute **24–315 `s1_arr_get_checked`** and **17–146 `s1_arr_set_checked_rc`** calls (`delaunay_2d::rotating_calipers_diam2`: `64 get_checked`; `delaunay_2d::bw_insert_point`: `44 get_checked`, `30 set_checked_rc`; `bvh_raycast::run_rays`: `44 get_checked`; `w96_bvh_ray_slab::trace_rays`: `36 get_checked`, `14 set_checked_rc`; `voronoi_lloyd::clip_halfplane`: `12 set_checked_rc`, `4 get_checked`).
- **Complete Inventory of Implemented-but-Unwired Optimization Passes in `zed/selfhost/stage1_driver/`**:

| Pass File (`zed/selfhost/stage1_driver/`) | Wired in `ir_opt_pipeline.zed`? | Primary Impact on Audited Corpus |
|---|---|---|
| `ir_opt_v11_unique_field_arr_steal.zed` | **NO (`0` sites)** | Fixes **P0-1** (`delaunay_tet_3d` 237x, `geom_bowyer_watson_2d` 105x CoW storms) |
| `ir_opt_v11_sroa_fip_unbox.zed` | **NO (`0` sites)** | Fixes **P1-1** (nested `Vec3`/`Aabb`/`Ray` boxing in BVH/raytracers) |
| `ir_opt_sroa_stack_agg.zed` | **NO (`0` sites)** | Fixes **P1-1** (stack-allocated aggregate structs instead of `s1_box_alloc`) |
| `ir_opt_v11_loop_scalarize_licm_sroa.zed` | **NO (`0` sites)** | Fixes **P1-1** (loop-carried `Aabb`/`Vec3` accumulator scalarization) |
| `ir_opt_v11_hot_leaf_inline.zed` | **NO (`0` sites)** | Fixes **P1-3** (`aabb_slab_tmin`, `moller_trumbore`, `slab1`, `orient3d` inlining) |
| `ir_opt_v13_leaf_inline_budget.zed` | **NO (`0` sites)** | Fixes **P1-3** (leaf inline budget for checked-array geometry kernels) |
| `ir_opt_iv_nonneg_bce.zed` | **NO (`0` sites)** | Fixes **P1-4** (eliminates `s1_arr_get_checked` on induction variables `0..<n`) |
| `ir_opt_v11_dense_tensor_bce_licm.zed` | **NO (`0` sites)** | Fixes **P1-4** (BCE + LICM for strided `idx * 3 + k` / `nid * 6 + k` indexing) |
| `ir_opt_v12_flat_arr_ptr_hoist.zed` | **NO (`0` sites)** | Fixes **P1-4** (hoists `arr->data` base pointer out of inner geometry loops) |
| `ir_opt_v12_loop_cow_hoist.zed` | **NO (`0` sites)** | Fixes **P0-1 / P1-4** (hoists `RC == 1` uniqueness checks out of inner loops) |
| `ir_opt_rc_borrow_param.zed` | **NO (`0` sites)** | Reduces `s1_rc_drop`/`s1_rc_dup` on read-only `Mesh`/`Bvh`/`pts` params |
| `ir_opt_dead_store_farr.zed` | **NO (`0` sites)** | Eliminates redundant flat-array writes in SAH bin & cavity resets |

### Finding P2-1: `else #outOfBounds -> @sentinel []` Emits Unnecessary `s1_arr_empty` + `s1_rc_drop_tagged` on Every `.set`

- **Severity**: **P2 (Avoidable Cold-Path Bloat & Register Pressure in Hot Loops)**
- **Evidence**:
  - Benchmarks writing `((a.set(i, v)) else #outOfBounds -> @sentinel [])` (`geo_convex_hull_andrew.zed:91,103,111,117,124`, `w96_bvh_ray_slab/bench.zed`, `bvh_raycast.zed`, `render_bvh_sah_ray_tri.zed`) emit a 1-to-1 triad of `s1_arr_set_checked_rc` + `s1_rc_drop_tagged` + `s1_arr_empty` at every mutation site:
    - `geo_convex_hull_andrew::radix_pass`: **20 `s1_arr_set_checked_rc` / 20 `s1_rc_drop_tagged` / 20 `s1_arr_empty`**.
    - `w96_bvh_ray_slab::build_bvh`: **26 / 26 / 26**; `w96_bvh_ray_slab::trace_rays`: **14 / 14 / 14**.
    - `bvh_raycast::eval_sah_axis`: **11 / 11 / 11**; `bvh_raycast::build_bvh`: **15 / 15 / 15**.
  - By contrast, `if i >= 0 && i < a.len { a.set(i, v) } else { a }` (`zb/bvh_raytrace/zed/bvh_build.zed:84,87`, `delaunay_2d.zed`) lowers to the compact inline `cmp $0x1, -0x10(%rdi); mov %r8, (%r9,%rsi,8)` fast path with **0 `s1_arr_empty`** and **0 `s1_rc_drop_tagged`**.

## 4. Recommended Remediation Roadmap

1. **P0 (Immediate — Eliminates 105x–237x Regressions)**:
   - Wire `ir_opt_v11_unique_field_arr_steal.zed` into `ir_opt_pipeline.zed` and relax `ir_opt_field_steal.zed` so reading scalar fields (`int`/`f64`/`bool`) after an array-field extraction does not block `s1_box_take_field` on unique container parameters (`BwRes`, `Mesh`).
   - Raise `#max_fields` in `ir_opt_v12_sroa_record_unbox.zed:21` from `16` to `32` (or support partial field-stealing on structs with `> 16` fields).
2. **P1 (High Impact — Closes 8.7x–12.0x Raytracer Gap & 2.38x `bvh_raytrace` Gap)**:
   - Wire `ir_opt_v11_sroa_fip_unbox.zed` and `ir_opt_sroa_stack_agg.zed` to recursively unbox nested value structs (`Vec3`, `Aabb`, `Ray`) and fix `ir_opt_with_fuse` -> `ir_opt_escape_sroa` diamond-CFG handling so `zb/ump_record_sroa_pipeline` matches `zb/ump_interproc_sroa_records` (`0 s1_box_alloc`).
   - Add `OP[#minsd]` and `OP[#maxsd]` to `zed/backend/x64_full/{inst,encode_simd,decode_simd,lower_ops_direct,mop_lower,mop_verify_types}.zed` and pattern-match `f64` min/max selects directly to `minsd`/`maxsd` (eliminating 9-insn XMM↔GPR round-trips in every ray-AABB slab test).
   - Wire `ir_opt_v11_hot_leaf_inline.zed` / `ir_opt_v13_leaf_inline_budget.zed` so `aabb_slab_tmin` and `moller_trumbore` inline into `trace_ray`, and wire `ir_opt_iv_nonneg_bce.zed` + `ir_opt_v12_flat_arr_ptr_hoist.zed` to eliminate checked array indexing inside tight geometry loops.
3. **P2 (Benchmark Suite Parity in `ZedPL/zed-benchmarks`)**:
   - Port `geo_convex_hull_andrew`, `voronoi_lloyd`, `delaunay_2d`, and `delaunay_tet_3d` from `ZedPL/zedc/benchmarks/c_vs_zed/` into `ZedPL/zed-benchmarks/benchmarks/` so all five geometry/raytracing families are tracked in the public C-vs-Zed benchmark dashboard.
   - Update `zed-benchmarks/benchmarks/bvh_raytrace/README.md` with the verified pure-Zed `s1_v25` `N=65,536` baseline (`157.19 ms` vs C11 `66.04 ms`, `2.38x`, bit-exact parity, `0` leaks).
   - Replace `else #outOfBounds -> @sentinel []` with `if i >= 0 && i < a.len { a.set(i, v) } else { a }` in `geo_convex_hull_andrew`, `w96_bvh_ray_slab`, and `bvh_raycast` (or teach `lower_arr_fast.zed` to emit the inline `RC==1` fast path for `#outOfBounds -> @sentinel []`).
