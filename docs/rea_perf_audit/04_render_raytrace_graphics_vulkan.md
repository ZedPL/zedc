# REA Reverse-Engineering Performance Audit — Batch 04: Rendering, Raytracing, Mandelbrot & Software Vulkan

**Scope:** All **32** graphics, raytracing, path-tracing, SDF/volumetric rendering, Mandelbrot, and software-Vulkan benchmarks under `/home/luke/Work/zed-impl/benchmarks/c_vs_zed/` (28 standalone directories + 4 under `graphics/`).  
**Targets Analyzed:** `x86_64-linux` (GCC 16 `-O3 -march=native -ffp-contract=off` vs Pure-Zed `/tmp/stage2_latest` + `/tmp/rt_shim_v13.o`), `aarch64-linux` (Clang `-O3 -ffp-contract=off` vs `zed/backend/arm64_full/` + pure-Zed `--emit-obj`), and `wasm32-wasi` (Clang `-O3 -ffp-contract=off` vs `zedc build --target wasm32-wasi` + `zed/backend/wasm_full/`).  
**Tooling:** REA CLI (`rea-agents@7.2.0`) + **Ghidra 12.2** headless decompiler, `rea inspect-with-objdump`, `llvm-objdump`, `wasm-objdump`, `wasm2wat`, `wasmtime`, and Linux hardware PMU (`perf stat -e instructions:u`, `perf record`, `perf annotate`).

---

## 1. Executive Summary

Across all **32** benchmarks at scale 8x (`16000` for `graphics/bvh_collide`, `48` for `graphics/marching_cubes`):
- **Aggregate x64 hardware-PMU retired instructions:** **60.64B** (Zed) vs **16.85B** (C99) — **4.38x geometric mean** (`4.69x` median, `1.55x` min in `sdf_raymarcher`, **`14.20x` max** in `vulkan_sw_rast`).
- **Static x64 code bloat & missing ISA utilization across all 32 binaries:**
  - C99 x64: `79,694` static instructions, **`36,005` VEX/AVX instructions (`45.2%`)**, **`1,786` branchless `minsd`/`maxsd`/`vminpd`/`vmaxpd`**.
  - Zed x64: **`587,709` static instructions (`7.37x` C99)**, **`0` VEX/AVX instructions (`0.0%`)**, **`0` `minsd`/`maxsd`/`vminpd`/`vmaxpd` (`0.0%`)**, **`6,934` `g_s1_bigint_active` guards**, **`8,413` `s1_int_drop`**, **`4,719` `s1_rc_drop`**, **`2,549` `s1_arr_get_checked`**, **`1,828` `s1_box_alloc`**, **`1,640` `s1_f64_from_bits`**, and **`1,005` `s1_arr_set_checked_rc`** relocations.
- **Correctness/Parity Bonus Finding:** **30/32** benchmarks are bit-identical on x64; **`render_bvh_path_tracer`** (`7.52x`, `rr_kills=5863` vs `3580`, `rays=21254` vs `19810`) and **`pbr_path_bvh`** (`6.72x`, `rr_terms=2391` vs `2185`, `rays=19194` vs `16898`) diverge from C99 under `stage2_latest` (both share multi-bounce `trace_path` Russian-roulette loops).
- **WASI (`wasm32-wasi`) Crisis:** Only **8/32** benchmarks pass `zedc`'s stricter refinement checker for WASI (the other 24 fail frontend checks on `shr` shift-amount refinement `int[-4..=28]` or unhandled `#outOfBounds` on `.set()`). Of the 8 that compile, **`vulkan_tile_barycentric_rast` traps at runtime with `wasm unreachable`** (4 GiB linear memory OOM) because `zedc --target wasm32-wasi` still uses the legacy bump-arena WAT runtime (`zed/selfhost/codegen/s3_core/wasm_wat_core.zed`), NOT `zed/backend/wasm_full/` — unconditionally doing **O(N) full-array copies on every `.set()`** (`21.74 GiB` for a single framebuffer clear!) and **heap-allocating 16 bytes on every single `f64` operation** (`144 B/iter` in `mandelbrot_avx` -> `730 MiB` leaked at scale 1!).
- **ARM64 (`aarch64-linux`) Crisis:** `stage1_driver/main.zed:143` does not yet wire `stage1_driver` IR into `arm64_full` (`zedc --backend pure-zed --target aarch64-linux --emit-obj` emits the 10-function probe suite `zed_fn0..9`). Direct inspection of both `arm64_full`'s emitted ELF64 object and source (`lower_alu.zed:56-109`) reveals a **4.0x per-instruction scratch-register shuffle penalty** (`x16`/`x17`/`d29`/`d30` on every op), **7-instruction compare-branch sequences**, zero `fcsel`/`fminnm`/`fmaxnm`/`frint*`, and zero register-resident NEON `.2d` vectorization (whereas Clang ARM64 emits `33–114` `fcsel`s and `37–185` NEON `.2d` vector ops per benchmark).

---

## 2. Full 32-Benchmark Multi-Target Matrix & Hot-Function Profiles

| Benchmark | Scale | C99 x64 `instructions:u` | Zed x64 `instructions:u` | Ratio (Z/C) | x64 Parity | Build (`C64/Z64/CA64/CW/ZW`) | Top Zed x64 Hot Functions (`perf record`) |
|---|---:|---:|---:|---:|:---:|---|---|
| `vulkan_sw_rast` | 8 | 36,576,002 | 519,237,440 | **14.20x** | YES | OK/OK/OK/OK/FAIL | `s1_arr_get_checked_other` **28.42%**, `rast_tile_tri` 23.22%, `s1_arr_set_trie_scalar_fast` **18.98%**, `clear_and_hash` 10.89%, `s1_f64_bits_round_i64` **5.88%** |
| `vulkan_spirv_opt` | 8 | 99,093,858 | 999,927,774 | **10.09x** | YES | OK/OK/OK/OK/FAIL | `s1_arr_get_checked_other` **29.91%**, `decode_spv` 9.85%, `encode_and_hash` 7.30%, `pass_copy_prop` 7.05% |
| `render_raster_pbr_shadow` | 8 | 133,839,973 | 1,208,378,444 | **9.03x** | YES | OK/OK/OK/OK/FAIL | `s1_arr_get_checked_other` **30.43%**, `s1_arr_set_trie_scalar_fast` **15.90%**, `rast_tile_tri` 11.47%, `submit_shadow_mesh` 10.31% |
| `render_deferred_pbr_gbuffer` | 8 | 238,326,180 | 1,964,342,627 | **8.24x** | YES | OK/OK/OK/OK/FAIL | `s1_arr_get_checked_other` **41.18%**, `s1_arr_set_trie_scalar_fast` **16.93%**, `compute_ssao` 10.29%, `shade_tile` 9.55% |
| `render_bvh_path_tracer` | 8 | 171,876,130 | 1,292,126,218 | **7.52x** | **NO** | OK/OK/OK/OK/FAIL | `trace_bvh` **50.33%**, `s1_arr_get_checked` **11.92%**, `hit_prim` 9.33%, `sample_cosine_hemi` 6.16% |
| `bvh_raycast` | 8 | 24,289,279 | 180,171,297 | **7.42x** | YES | OK/OK/OK/OK/FAIL | `trace_ray` **54.32%**, `hit_tri` 8.36%, `zed_main` 5.85%, `s1_arr_from_words_rc` 5.57% |
| `vulkan_spirv_frag_shader_tile` | 8 | 987,790,399 | 7,129,681,790 | **7.22x** | YES | OK/OK/OK/OK/FAIL | `exec_quad_vm` **65.35%**, `exec_alu` 20.29%, `sample_mip` 8.96% |
| `graphics_kd_tree` | 8 | 20,152,892 | 145,104,006 | **7.20x** | YES | OK/OK/OK/OK/OK (`run:OK`) | `query_knn` **60.69%**, `quickselect` 15.86%, `heap_replace_root` 10.34% |
| `raytrace_bvh_sah_simd` | 8 | 75,916,760 | 518,602,160 | **6.83x** | YES | OK/OK/OK/OK/FAIL | `slab4` **27.29%**, `trace_sh` 23.63%, `isect1` 13.02%, `trace_pkt4` 6.08% |
| `render_pbr_pathtrace_mis` | 8 | 351,538,091 | 2,381,618,321 | **6.78x** | YES | OK/OK/OK/OK/FAIL | `bvh_trace` **50.59%**, `s1_arr_get_checked` 9.32%, `hit_prim` 8.76%, `s1_rc_drop_zero_nonscalar` 6.55%, `s1_box_alloc` 5.21% |
| `pbr_path_bvh` | 8 | 210,336,094 | 1,412,623,028 | **6.72x** | **NO** | OK/OK/OK/OK/FAIL | `trace_ray` **41.57%**, `s1_arr_get_checked_other` **12.64%**, `s1_arr_get_checked` 9.67% |
| `vulkan_compute_prefix_scan_radix_sort` | 8 | 776,168,198 | 4,889,614,414 | **6.30x** | YES | OK/OK/OK/OK/FAIL | `radix_scatter` **48.39%**, `radix_histogram` 22.03%, `fill_batch` 5.65% |
| `vulkan_pbr_deferred_tile_icd` | 8 | 747,912,509 | 4,485,702,085 | **6.00x** | YES | OK/OK/OK/OK/FAIL | `s1_arr_get_checked_other` **24.36%**, `shade_px` 18.55%, `s1_arr_set_trie_scalar_fast` **13.95%**, `rast_tri` 13.33% |
| `pathtrace_brdf` | 8 | 416,428,127 | 2,144,888,326 | **5.15x** | YES | OK/OK/OK/OK/FAIL | `intersect_bvh` **72.53%**, `scatter_hit` 8.30%, `trace_path` 8.16% |
| `graphics_bvh_collide` | 16000 | 61,075,141 | 293,642,670 | **4.81x** | YES | OK/OK/OK/OK/OK (`run:OK`) | `query_ray` **64.40%**, `query_sphere` 23.68%, `run_queries` 10.22% |
| `soft_raster` | 8 | 17,414,745 | 81,667,998 | **4.69x** | YES | OK/OK/OK/OK/FAIL | — |
| `raytrace_whitted_pbr` | 8 | 604,126,773 | 2,817,587,547 | **4.66x** | YES | OK/OK/OK/OK/FAIL | `traverse_bvh` **63.22%**, `hit_prim` 19.64%, `shade_direct` 8.05% |
| `vulkan_cmd_renderpass` | 8 | 74,124,826 | 343,390,101 | **4.63x** | YES | OK/OK/OK/OK/FAIL | — |
| `pbr_mis_nee` | 8 | 671,385,944 | 2,671,127,625 | **3.98x** | YES | OK/OK/OK/OK/FAIL | — |
| `raytracer` | 8 | 51,204,981 | 197,755,015 | **3.86x** | YES | OK/OK/OK/OK/OK (`run:OK`) | — |
| `vulkan_tile_barycentric_rast` | 8 | 145,738,601 | 561,860,796 | **3.85x** | YES | OK/OK/OK/OK/OK (**`run:TRAP`**) | `rast_tri_tile` **67.59%**, `zed_main` 17.81%, `setup_tris` 4.63% |
| `graphics_marching_cubes` | 48 | 44,930,604 | 137,958,094 | **3.07x** | YES | OK/OK/OK/OK/FAIL | — |
| `render_radiosity_hemicube` | 8 | 220,055,179 | 665,567,650 | **3.02x** | YES | OK/OK/OK/OK/FAIL | — |
| `pathtracer` | 8 | 310,933,128 | 874,045,351 | **2.81x** | YES | OK/OK/OK/OK/OK (`run:OK`) | — |
| `vulkan_meshlet_cull_transform` | 8 | 1,018,186,687 | 2,358,207,937 | **2.32x** | YES | OK/OK/OK/OK/OK (`run:OK`) | — |
| `vulkan_depth_hiz_occlusion` | 8 | 898,295,597 | 2,033,144,542 | **2.26x** | YES | OK/OK/OK/OK/FAIL | — |
| `render_volumetric_clouds` | 8 | 6,676,855,765 | 14,914,309,228 | **2.23x** | YES | OK/OK/OK/OK/FAIL | `worley3` **86.80%**, `cloud_density` 12.02%, `trace_cloud_ray` 0.70% |
| `render_sdf_marching_cubes` | 8 | 338,372,665 | 740,658,641 | **2.19x** | YES | OK/OK/OK/OK/FAIL | — |
| `raymarch_csg_gi` | 8 | 612,956,455 | 1,268,337,169 | **2.07x** | YES | OK/OK/OK/OK/FAIL | — |
| `mandelbrot_avx` | 8 | 551,048,770 | 989,295,328 | **1.79x** | YES | OK/OK/OK/OK/OK (`run:OK`) | `render_row` **100.00%** |
| `graphics_sdf_raymarch` | 8 | 167,627,511 | 269,238,763 | **1.61x** | YES | OK/OK/OK/OK/OK (`run:OK`) | — |
| `sdf_raymarcher` | 8 | 95,871,756 | 148,264,465 | **1.55x** | YES | OK/OK/OK/OK/FAIL | `soft_shadow` **46.96%**, `shade_pixel` **40.88%**, `calc_normal` 6.76% |

---

## 3. REA + Ghidra 12.2 Evidence Ledger

All disassemblies and decompilations below are backed by verified REA `evidence_id` records:

| Target Artifact | Arch | Tool / Provider | Procedure | Evidence ID (`ev_...`) |
|---|---|---|---|---|
| `mandelbrot_avx_z_x64` | x64 | REA `inspect-with-objdump` (symbols) | all | `ev_45e02c0970598439931802a5232104c1a367d7dd19ecf7c3690482d4221364a5` |
| `mandelbrot_avx_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `render_row` | `ev_f25ba5eac8669702725f51459fe8fb0a7b17a916bfffaa416a6844ee74ba7f1b` |
| `mandelbrot_avx_z_x64` | x64 | REA **Ghidra 12.2** (`list-procedures`) | all | `ev_e71a44c9d28d6b06b62e0e841edc733fa6ba2d77886ec87bdfedeb4f45d40126` |
| `mandelbrot_avx_z_x64` | x64 | REA **Ghidra 12.2** (`decompile`) | `render_row` | `ev_d46f982095d9fa46e6f54fca35f52fda59a93eaa5c17c95d8b7f5473c5ea595a` |
| `mandelbrot_avx_z_x64` | x64 | REA **Ghidra 12.2** (`function`) | `render_row` | `ev_26176a808a3f1af5061bb635e7b504397b8ca8ed8d93af8d2d9872e14fe88727` |
| `render_bvh_path_tracer_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `trace_bvh` | `ev_fbb5d0d93a13ad09c789d48406fc8599b53fb93256e373ff9b8e6d953db05cf3` |
| `render_bvh_path_tracer_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `hit_prim` | `ev_41a298ab0e5cfd1ebf8fe9659f971a46693a1e429d0e858589d0a6c6aa03b479` |
| `render_bvh_path_tracer_z_x64` | x64 | REA **Ghidra 12.2** (`list-procedures`) | all | `ev_223423c4cd61745889135583291dcd6cdf3c065d2a4a3928e6187da845d3b5f3` |
| `render_bvh_path_tracer_z_x64` | x64 | REA **Ghidra 12.2** (`decompile`) | `trace_bvh` | `ev_b3b6aba6ce3dc0f8834bd0a60387871c0cf3a675cc34575471cc0c671163aa5d` |
| `render_bvh_path_tracer_z_x64` | x64 | REA **Ghidra 12.2** (`decompile`) | `hit_prim` | `ev_620299f94f658bda0a04f8c661b8e2a778dcc89a846d74394380606e977ebe60` |
| `render_bvh_path_tracer_z_x64` | x64 | REA **Ghidra 12.2** (`function`) | `trace_bvh` | `ev_3d781130dfba773306187b1695fbcd76a88223524c911721d4a4a74447389ab3` |
| `vulkan_sw_rast_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `rast_tile_tri` | `ev_1a286389e32930f10edcc07076a1fb23742bb5ed5602cfb736ce34a3c277520d` |
| `vulkan_sw_rast_z_x64` | x64 | REA **Ghidra 12.2** (`decompile`) | `rast_tile_tri` | `ev_73e2edd1d92cf4b2cd4c84f02bbf5c6280c3be68f62945d311a58d9aa641e78d` |
| `vulkan_tile_barycentric_rast_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `rast_tri_tile` | `ev_bc12ab603ff512f90b32d79b8ebac3ab9d441f1451ca98117c849c86ec1f4aab` |
| `vulkan_tile_barycentric_rast_z_x64` | x64 | REA **Ghidra 12.2** (`decompile`) | `rast_tri_tile` | `ev_5c6418e948302c8cecdf3cd691352ad90497d819224f3e75bda9b39e1f35d715` |
| `sdf_raymarcher_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `soft_shadow` | `ev_6adf148a8dc6be4b2b7c7d671a3b2a84d981c5edac36d0907b9434e0982b042c` |
| `vulkan_spirv_frag_shader_tile_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `exec_quad_vm` | `ev_b360aa38914690039d1202551eec090fb9fd4b4feb0f775fe7b6e624b8866e0a` |
| `raytrace_bvh_sah_simd_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `slab4` | `ev_9675b23af6cdae8f09c1194c4637fca1dd26c8be43b4196d13ddb18527c147ea` |
| `vulkan_compute_prefix_scan_radix_sort_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `radix_scatter` | `ev_a1da3c5c4641e78e391a99deefabe6bd6d881bb81bebc63e978c1f1709a603d4` |
| `render_deferred_pbr_gbuffer_z_x64` | x64 | REA `inspect-with-objdump` (disasm) | `compute_ssao` | `ev_915adc45e223739b0da8d9073c3285cc5fd8a6f60a23ed781300725a40c2870c` |
| `render_bvh_path_tracer_c_arm64.o` | ARM64 | REA **Ghidra 12.2** (`decompile`) | `main` | `ev_96246e39e9df9db35ff748255907440cbc1bec92f7e5ebe688f052405a35b002` |
| `m_arm64_pz.o` (`arm64_full` ELF64) | ARM64 | REA **Ghidra 12.2** (`decompile`) | `zed_fn1` | `ev_dea3a05811cac45d133b3459e32bb53d8fa3c13a8428267258d91e6c5a2cc897` |

---

## 4. Deep-Dive Disassembly & Decompilation Findings (Reverse-Projected to Exact Compiler `file:line`)

### Finding 1 (CRITICAL — Up to **14.20x** Blowup): Failed Multi-Field Struct Stealing Triggers Irreversible Flat-to-Trie Demotion (`s1_arr_flat_to_trie`)

**Affected benchmarks:** `vulkan_sw_rast` (**14.20x**, 47.40% in trie get/set), `vulkan_spirv_opt` (**10.09x**, 29.91% in trie get), `render_raster_pbr_shadow` (**9.03x**, 46.33% in trie get/set), `render_deferred_pbr_gbuffer` (**8.24x**, **58.11%** in trie get/set!), `pbr_path_bvh` (**6.72x**, 12.64% in trie get), `vulkan_pbr_deferred_tile_icd` (**6.00x**, 38.31% in trie get/set).

**Observed Binary Evidence (`vulkan_sw_rast::rast_tile_tri`, `ev_1a286389...`, `ev_73e2edd1...`):**
- In `vulkan_sw_rast.zed:346-389`, `struct RState { fb: [int], zb: [f64], tb: [f64], bi: [int] }` packs four large arrays (`len = 16384, 16384, 11264, 65799`). Inside `rast_tile_tri(st: RState, ...)`, `loop p` mutates `fb` and `zb`, while `st.tb` and `st.bi` are read AFTER the loop (`RState(fb: res.fb, zb: res.zb, tb: st.tb, bi: st.bi.set(...))`).
- Because `st` remains alive across `loop p` to supply `st.tb` and `st.bi`, `fb` and `zb` enter `loop p` with `rc == 2` (one ref in `st`, one in the loop phi).
- Contrast with `vulkan_tile_barycentric_rast.zed:366` (`3.85x` vs `14.20x`!), which unpacks `fb0`, `zb0` as separate parameters so `rc == 1`, keeping all buffers flat (`S1_ARR_META_FLAT`) and running **3.7x faster** despite rendering larger `192×192` frames (`36,864` pixels vs `16,384`)!

**Exact Compiler & Runtime Root Causes:**
1. **`zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed:208-250` (`fs_can_steal_dup`) & `ir_opt_field_steal.zed:143-199` (`steal_inline_with_summary`):**
   - `scan_steal_dup_rng` (`ir_opt_field_steal_helpers.zed:164-205`) checks whether the container `ba` (`st: RState`) is dropped with no further uses of `off` (`st.fb`). When `st` has other fields (`tb`, `bi`) used after an inner loop, `s1_rc_drop(st)` occurs after the loop rather than before `loop p`, and `fs_can_steal_dup` fails to null-out & steal `st.fb`/`st.zb` early (`st[0] = 0; clear ptr_mask bit 0`) at `initial .fb = st.fb`!
2. **`zed/selfhost/stage1_driver/rt_shim.c:4197-4215` (`s1_arr_set_checked_rc_slow`), `rt_shim.c:3515-3522` (`s1_arr_push_rc_slow`), `rt_shim.c:4653-4658` (`s1_arr_pop`):**
   - On the **1st** shared `.set()` (`rc > 1`, `len > 512`), `rt_shim.c:4206-4211` allocates a flat copy AND stamps `S1_ARR_AUX_SHARED_COW` (`0x400u`, `rt_shim.c:29`) onto **BOTH** the old array `a` and the new array `na`.
   - On the **2nd** shared `.set()` (next triangle call!), `rt_shim.c:4199` triggers `if (len > 512 && (aux & S1_ARR_AUX_SHARED_COW) != 0u) s1_arr_flat_to_trie(a, elem_rc)` — **irreversibly converting a 65,799-element contiguous buffer into a 6-level pointer-chasing 8-way radix trie (`S1_KIND_ARR_INNER`/`LEAF`) forever**, with zero hysteresis and zero trie-to-flat promotion once `rc == 1` resumes!
   - Every subsequent read misses `s1_arr_get_checked`'s flat fast path (`rt_shim.c:4130`) and pays a `noinline` call to `s1_arr_get_checked_other` (`rt_shim.c:4092`); every `.set()` pays `noinline s1_arr_set_trie_scalar_fast` (`rt_shim.c:4403-4535`).

**Concrete Fix & Estimated Savings:**
- **(a) Compiler (`ir_opt_field_steal_helpers.zed:208-250`):** Allow **eager per-field stealing** before loops even when *other* fields of `ba` remain live post-loop: if field `off` is never read from `ba` again (even though `ba` itself stays live for other offsets), emit the inline `rc(ba) == 1` steal (`ba[fp] = 0; clear ptr_mask bit fp`) immediately at the `dup` site! (This mirrors what `mandelbrot_avx::render_row` already does when `RowAcc` dies immediately before the loop — verified in Ghidra `ev_d46f9820...`: `param_4[5] = 0; param_4[-1] ^= 0x200000`.)
- **(b) Runtime (`rt_shim.c:4197-4211`):** Require consecutive shared-CoW bursts (a 2-bit counter instead of sticky 1-bit `S1_ARR_AUX_SHARED_COW` copied onto the unique child `na`!) — specifically **do NOT propagate `S1_ARR_AUX_SHARED_COW` onto the freshly-allocated unique copy `na`** (`extra = 0u`), and promote a unique (`rc == 1`) trie back to flat after `N` sequential mutations.
- **Estimated Savings:** **-45% to -60% retired instructions** on `vulkan_sw_rast` (`14.20x -> ~4.5x`), `render_deferred_pbr_gbuffer` (`8.24x -> ~3.3x`), `render_raster_pbr_shadow` (`9.03x -> ~4.2x`), `vulkan_pbr_deferred_tile_icd` (`6.00x -> ~3.5x`), and `vulkan_spirv_opt` (`10.09x -> ~6.5x`).

---

### Finding 2 (CRITICAL — **3.8x–7.5x** Blowup): Failed Loop-Carried Tuple PHI-SROA, Boxed `[Vec3]` Arrays, Un-Hoisted Struct-Field Array Reads & Branchy BVH Slab `min`/`max`

**Affected benchmarks:** `render_bvh_path_tracer` (**7.52x**), `bvh_raycast` (**7.42x**), `graphics_kd_tree` (**7.20x**), `raytrace_bvh_sah_simd` (**6.83x**), `render_pbr_pathtrace_mis` (**6.78x**), `pbr_path_bvh` (**6.72x**), `pathtrace_brdf` (**5.15x**), `graphics_bvh_collide` (**4.81x**), `raytrace_whitted_pbr` (**4.66x**), `pbr_mis_nee` (**3.98x**), `raytracer` (**3.86x**).

**Observed Ghidra Decompilation Evidence (`render_bvh_path_tracer::trace_bvh`, `ev_b3b6aba6...`, 50.33% of runtime; `hit_prim`, `ev_620299f9...`, 9.33% of runtime):**
```c
// Ghidra 12.2 decompilation of Zed x64 trace_bvh (ev_b3b6aba6ce3dc0f8834bd0a60387871c0cf3a675cc34575471cc0c671163aa5d)
local_d0 = (long *)s1_box_alloc(4);   // HEAP-ALLOCATES 4-word tuple `st = (-1, 1e30, 0, 0)`!
*local_d0 = -1; local_d0[1] = 0x46293e5939a08cea; local_d0[2] = 0; local_d0[3] = 0;
LAB_00420560:                          // EVERY BVH NODE VISIT:
  if (g_s1_bigint_active == 0) { if (param_2[3] <= (long)local_c8) goto exit; }
  lVar4 = *local_d0; local_e0 = (double)local_d0[1]; local_e8 = local_d0[2]; local_f0 = local_d0[3];
  if (local_d0[-2] < 2) s1_rc_drop(local_d0); // DROPS tuple box every iteration, allocates new one at latch!
  lVar5 = *param_2;                    // RELOADS `bvh.bb` from struct field inside loop!
  *(long *)(lVar5 + -0x10) += 1;       // RC-DUPS `bvh.bb` EVERY NODE!
  auVar22 = s1_arr_get_checked(lVar5, local_c8 * 2, 0x322fdf93); // CALLS runtime + RC-dups boxed `Vec3*`!
```
And the BVH slab test (`trace_bvh` `0x4205c4..0x420660`, `ev_fbb5d0d9...`) emits **10 data-dependent conditional branches (`ucomisd` + `jbe`/`ja` + `movsd` + `jmp` = 36 instructions)** plus stack reloads of `t2.{x,y,z}` via `%xmm14` (`-0x180/-0x188/-0x190(%rbp)`), whereas:
- **C99 x64** compiles the entire BVH slab test to **10 branchless `vminsd`/`vmaxsd`** (`1,786` across batch; `0` in Zed!).
- **C99 ARM64** (`ev_96246e39...`, `render_bvh_path_tracer_c_arm64.o`) compiles it to **branchless `fcsel`** (`33` in `render_bvh_path_tracer`, `114` in `render_deferred_pbr_gbuffer`) + **2-wide NEON `.2d`** (`ldp q20, q6; fcmgt v22.2d; bif v5.16b` — `37` NEON vector ops in `render_bvh_path_tracer`)!

**Exact Compiler Root Causes (`file:line`):**
1. **Phase-ordering & PHI-SROA failure (`zed/selfhost/stage1_driver/ir_opt_pipeline.zed:431-443`, `ir_opt_sroa_fip_v2_ext.zed:412-450`, `ir_opt_sroa_phi_analyze.zed:81-91, 171`):**
   - `optimize_escape_sroa_workspace` runs at `ir_opt_pipeline.zed:431` **BEFORE** `optimize_bigint_elim_workspace` (`ir_opt_pipeline.zed:443`)! Consequently, loop-carried tuples containing `int` fields (`st = (hp, ht, bt, pt)` in `trace_bvh`) still carry `s1_int_dup`/`s1_int_drop` calls, causing `sroa_slot_is_im` (`ir_opt_sroa_phi_analyze.zed:81-91`) to set `any_im = true`, disabling `pure_loc`, and `verify_one_phi_own` (`ir_opt_sroa_fip_v2_ext.zed:449`) rejects multi-branch loop updates -> `8` `s1_box_alloc` + `11` `s1_rc_drop` inside `trace_bvh`!
2. **Struct-field read-only array LICM blindness (`zed/selfhost/stage1_driver/ir_opt_licm_arr.zed:104-110, 211-225`):**
   - `arr_ro` requires `inv(dom, db, lp, arr)` and `opt_direct` (`ir_opt_licm_arr.zed:213-220`) ONLY recognizes arrays directly returned by `s1_arr_from_words_rc`/`s1_arr_empty`/`s1_arr_repeat_rc` or `const_cache` — **never** an array loaded from an invariant struct field (`bvh.bb = load_i64(bvh, 0)`, `bvh.tr = load_i64(bvh, 8)`, `sc.geo = load_i64(sc, 0)`)! Thus `bvh.bb` is reloaded, RC-duped, passed to `s1_arr_get_checked`, and RC-dropped on **every single BVH node**.
3. **Boxed `[Vec3]` array representation (`zed/selfhost/stage1_driver/lower_agg.zed` / `rt_shim.c`):**
   - `[Vec3]` stores pointers to individually heap-allocated 3-word `S1_KIND_BOX` objects, forcing an RC dup+drop on every `bvh.bb[nid*2]` read (`cmpq $1, %r10` accounts for `6.39%` of `trace_bvh` alone!).
4. **Hard-coded `TY[#i64]`-only if-conversion (`zed/backend/x64_full/if_convert.zed:94-119`, `zed/backend/x64_full/inst.zed:80-115`):**
   - `x64_if_op_is_pure_trap_free` and `x64_if_arm_is_pure_trap_free` (`if_convert.zed:94-119`) reject all `TY[#f64]` ops, and `inst.zed` doesn't even define `OP[#minsd]`/`OP[#maxsd]`/`OP[#vminsd]`/`OP[#vmaxsd]`/`OP[#andpd]`!
5. **`hit_prim` 10-`f64` argument spill + no inlining (`ir_opt_pipeline.zed:366-374`, Ghidra `ev_620299f9...`):**
   - Unpacking `ro, rd, iv` (`Vec3`×3) + `best_t` produces 10 `double` arguments, overflowing SysV's 8 XMM arg registers onto the stack on every primitive test because `hit_prim` (`424` insns) exceeds `hot_max_ops: 240`.

**Concrete Fix & Estimated Savings:**
- Run a **second `optimize_escape_sroa_workspace` pass AFTER `optimize_bigint_elim_workspace`** in `ir_opt_pipeline.zed:444` (eliminating `s1_box_alloc`/`s1_rc_drop` on loop-carried tuples `st` and `cnts`).
- Extend `ir_opt_licm_arr.zed:104-110, 211-225` to hoist read-only struct-field loads (`load_i64(inv_struct, off)`) into the loop preheader, check `S1_ARR_META_FLAT` once in the preheader, and emit borrowed inline flat indexing (`mov (%data,%idx,8)`) with zero `s1_rc_dup`/`s1_arr_get_checked`!
- Add `OP[#minsd]`/`OP[#maxsd]`/`OP[#vminsd]`/`OP[#vmaxsd]`/`OP[#andpd]` to `x64_full/inst.zed` + `encode.zed`, and extend `x64_full/if_convert.zed:94-119` to recognize `if a < b { a } else { b }` -> `vminsd` (IEEE-754 NaN-safe operand order: `vminsd a, b, dst` returns `b` when `a` is NaN, matching `if a < b { a } else { b }` bit-identically!), `if a > b { a } else { b }` -> `vmaxsd`, and `if x < 0.0 { -x } else { x }` -> `vandpd abs_mask`!
- **Estimated Savings:** **-50% to -65% retired instructions** across all 10 BVH/raytracing/path-tracing benchmarks (`render_bvh_path_tracer` `7.52x -> ~2.5x`, `bvh_raycast` `7.42x -> ~2.6x`, `pathtrace_brdf` `5.15x -> ~2.0x`).

---

### Finding 3 (HIGH — **1.79x** in `mandelbrot_avx`, **3.85x** in `vulkan_tile_barycentric_rast`, **40–45%** Spills Everywhere): Legacy 2-Operand SSE2, Ignored Backedge PHI Coalescing, `crosses_call` XMM Spill Cascade & Missing Loop Rotation

**Affected benchmarks:** **ALL 32 benchmarks** — most visibly `mandelbrot_avx` (`1.79x`, 100% in `render_row`), `vulkan_tile_barycentric_rast` (`3.85x`, 67.59% in `rast_tri_tile` with **40.3% stack spills**), `render_deferred_pbr_gbuffer::compute_ssao` (**45.3% spills**), `raytrace_bvh_sah_simd::slab4` (**44.4% spills**), `sdf_raymarcher::soft_shadow` (**28.7% `%xmm14` constant reloads**), `render_volumetric_clouds::worley3` (`2.23x`, 14.91B insns).

**Instruction-by-Instruction Proof (`mandelbrot_avx` inner loop — 40,547,686 iterations at scale 8, `ev_f25ba5ea...`):**

| C99 x64 (`gcc -O3 -march=native`, `0x401280..0x4012b0`): **13 insns/iter** | Zed x64 (`render_row`, `0x40df80..0x40dfd9`, `ev_f25ba5ea...`): **22 insns/iter** | Waste Source |
|---|---|---|
| `vaddsd %xmm0, %xmm0, %xmm0` | `cmpq %r15, %r9; jle exit` | Top-tested loop (extra `jmp` at bottom) |
| `vmulsd %xmm2, %xmm0, %xmm2` | **`movsd %xmm0, %xmm7`**; `addsd %xmm6, %xmm7` | **Copy #1** (2-op SSE2, no VEX `vaddsd`) |
| `vsubsd %xmm14, %xmm15, %xmm0` | `ucomisd %xmm7, %xmm10; jb exit` | *(9.40% + 12.05% samples)* |
| `vaddsd %xmm1, %xmm2, %xmm2` | **`movsd %xmm9, %xmm7`**; `addsd %xmm9, %xmm7` | **Copy #2** (19.92% samples! no VEX) |
| `vaddsd %xmm6, %xmm0, %xmm0` | **`movsd %xmm0, %xmm9`**; `subsd %xmm6, %xmm9` | **Copy #3** (2-op SSE2, no VEX `vsubsd`) |
| `vmulsd %xmm2, %xmm2, %xmm14` | `mulsd %xmm12, %xmm7`; `leaq 1(%r15), %r15` | *(17.09% samples on `leaq`)* |
| `vmulsd %xmm0, %xmm0, %xmm15` | `addsd %xmm11, %xmm9`; `addsd %xmm4, %xmm7` | — |
| `vaddsd %xmm14, %xmm15, %xmm3` | **`movsd %xmm9, %xmm1`**; `mulsd %xmm9, %xmm1` | **Copy #4** (5.14%! no VEX `vmulsd`) |
| `vcomisd %xmm3, %xmm7; jb exit` | **`movsd %xmm7, %xmm2`**; `mulsd %xmm7, %xmm2` | **Copy #5** (no VEX `vmulsd`) |
| `incl %edx; cmpl $256, %edx; jne 401280` | **`movsd %xmm7, %xmm12; movsd %xmm1, %xmm0; movsd %xmm2, %xmm6; jmp 40df80`** | **Copies #6–#8 (24.0%!) + extra `jmp`!** |

**`9` wasted instructions/iter × `40,547,686` iters = `364.9M` wasted instructions** — **83.3% of the entire `438.2M` gap** (`989.3M` vs `551.0M`) in `mandelbrot_avx`!

And in **`vulkan_tile_barycentric_rast::rast_tri_tile`** (`4,801` insns, `1,934` stack spills = **40.3%**, `944` `movsd`, `ev_bc12ab60...`, `ev_5c6418e9...`):
- On **every rejected pixel** (`e0 < 0`, `e1 < 0`, `e2 < 0` — ~70% of all pixels in an 8×8 tile!), Zed executes (`0x41ddd7..0x41de09`):
  - `movq g_s1_bigint_active(%rip), %r11; testq %r11, %r11; jne cold`
  - **4 GPR spills to `%rbp`** (`%rbx -> -0x160(%rbp)`, `%r13 -> -0x148(%rbp)`, `%r14 -> -0x138(%rbp)`, `%r12 -> -0x158(%rbp)`) just to merge into the loop latch (`0x41e3d0`), which immediately reloads them!
- Every single triangle vertex coordinate (`x0..z2`, `r0..b2`) and constant `0.0` (`-0x1f8(%rbp)`) is spilled to `%rbp` and reloaded into `%xmm14` **three times per pixel** (`41dc39` 3.69%, `41dc52` 4.22%, `41dcb8` 1.19%)!
- Even flat-array `zb[pidx]` indexing (`0x41dd5b`) emits `leaq (%r10,%r15,8), %rsi; movsd (%rsi), %xmm10` (missing SIB-indexed `movsd`)!

**Exact Compiler Root Causes (`file:line`):**
1. **Legacy 2-operand SSE2 hardcoded despite `TIER_V3_PLUS_MASK` (`zed/backend/x64_full/x64_fp_lower.zed:471-497`, `zed/backend/x64_full/inst.zed:80-115`, `zed/selfhost/stage1_driver/ir_build.zed:91`):**
   - `ir_build.zed:91` already enables `host_features = TIER_V3_PLUS_MASK` (AVX+AVX2+FMA!), yet `inst.zed` defines ONLY 2-operand SSE2 `OP[#addsd/#subsd/#mulsd/#divsd]` (no VEX `vaddsd`/`vsubsd`/`vmulsd`/`vdivsd`), forcing `x64_fp_lower.zed:485` to emit `movsd` whenever `rd != r0`!
2. **Backedge PHI-coalescing hints computed in `copy_coalesce.zed` but NEVER called by `regalloc.zed` (`zed/backend/x64_full/regalloc.zed:300-315, 381` vs `copy_coalesce.zed:408-459`):**
   - `regalloc_fn` (`regalloc.zed:381`) calls ONLY `compute_fwd_phi_hints` (`copy_coalesce.zed:435`, which filters `gi(fn.a0, j, -1) > gi(vblk, j, -1)` = forward jumps only!) and **ignores** `compute_phi_coalesce_hints` (`copy_coalesce.zed:408-432`, whose `pass == 0` specifically computes loop-backedge coalescing hints!). In `mandelbrot_avx`, `%xmm0` (`zx2`), `%xmm6` (`zy2`), and `%xmm12` (`zy`) are ALREADY DEAD before `nzx2`, `nzy2`, and `nzy` are defined, yet `xmm_hint_slot` allocates `%xmm1`, `%xmm2`, `%xmm7` and emits 3 backedge `movsd` copies every iteration!
3. **Flat-range `crosses_call` unconditionally spills EVERY `f64` live across a loop with any rare-branch call (`zed/backend/x64_full/liveness.zed:366-399`, `regalloc.zed:327-331`):**
   - `liveness.zed:393-398` checks `has_call_in_range(pass1.calls, i, best_end)` on the flat linear range `[i, loop_ext]`. Any rare-branch `s1_arr_set_checked_rc` / `s1_arr_get_checked` / `s1_f64_bits_round_i64` / checked `div`/`mod` inside a loop sets `crosses_call[v] = 1` for EVERY loop-invariant `f64` (`x0..z2`, `0.0`, `0.5`, `x_min`, etc.), and `regalloc.zed:328-331` unconditionally assigns `sl = -1` (spill!).
   - Worse, `regalloc.zed:386` sets `const_f64(0.0)` priority to `1`, evicting `0.0` to stack where `x64_fp_lower.zed:37` reloads `-0x1f8(%rbp)` instead of rematerializing 3-byte `vxorpd %xmm14, %xmm14, %xmm14`!
4. **No Loop Rotation Pass (`zed/selfhost/stage1_driver/ir_opt_pipeline.zed`, `zed/backend/x64_full/pipeline.zed:94-114`):**
   - Every `while` loop stays top-tested with an unconditional `jmp header` at the latch (`40dfd9: jmp 40df80`).
5. **No SIB-indexed `movsd` (`zed/backend/x64_full/inst.zed:89-93`):**
   - `OP[#load_sib]` exists for integer loads, not `f64` loads (`OP[#movsd_load]` only takes `[base + disp]`).

**Concrete Fix & Estimated Savings:**
- Wire `compute_phi_coalesce_hints` (`copy_coalesce.zed:408`) into `regalloc.zed:381` + `xmm_hint_slot` (`regalloc.zed:300`).
- Add 3-operand VEX scalar FP ops (`vaddsd`, `vsubsd`, `vmulsd`, `vdivsd`, `vsqrtsd`, plus `[base+disp]` memory-source folding and `vxorpd` zero rematerialization) to `x64_full/inst.zed` + `x64_fp_lower.zed:457-498`.
- Add CFG-aware cold-branch XMM caller-save shrinking in `liveness.zed:366-399` + `regalloc.zed:328`: keep hot loop-invariant `f64`s in `xmm0..xmm12` and save/restore ONLY around the rare in-branch call (using the existing `collect_cold_save_regs` mechanism in `liveness.zed:405`!).
- Add a bottom-tested loop-rotation pass in `ir_opt_pipeline.zed`.
- **Estimated Savings:** `mandelbrot_avx` drops from `22 -> 12 insns/iter` (**-45% retired insns**, beating or matching C99's `13 insns/iter` at **`~1.00x`**!); `vulkan_tile_barycentric_rast` drops **-40% to -50%** (`3.85x -> ~2.0x`); `sdf_raymarcher` drops **-35%** (`1.55x -> ~1.05x`, eliminating 156 `%xmm14` reloads + 26 `ucomisd` branches!).

---

### Finding 4 (HIGH — **6,934** BigInt Guards + **5.88%** `floor` Runtime Calls + **1,640** `s1_f64_from_bits` Calls): Surviving BigInt Checks, Un-Inlined `roundsd`, and Un-Fused `s1_f64_from_bits`

**Affected benchmarks:** `vulkan_spirv_frag_shader_tile` (**7.22x**, **113 `g_s1_bigint_active` checks** + **51 `jo` branches** inside `exec_quad_vm` alone, `ev_b360aa38...`), `vulkan_compute_prefix_scan_radix_sort` (**6.30x**, 48.39% in `radix_scatter`, `ev_a1da3c5c...`), `vulkan_sw_rast` (**5.88%** of whole program in `s1_f64_bits_round_i64`), `render_bvh_path_tracer::trace_bvh` (**8.5%+** of `trace_bvh` in `g_s1_bigint_active` loads!), `render_deferred_pbr_gbuffer::compute_ssao` (`21` bigint checks).

**Exact Compiler Root Causes (`file:line`):**
1. **`floor`/`ceil`/`trunc`/`round` lower to C runtime calls (`zed/selfhost/stage1_driver/lower_builtins_rt.zed:200-215` -> `rt_shim.c:9486`):**
   - Every `floor(v * 255.0 + 0.5)` in `vulkan_sw_rast` (`q8`, `submit_tri`) emits `call s1_f64_bits_round_i64(0, bits)` — which (a) incurs a full function call + `xmm->gpr->xmm->floor->cvttsd2si` round-trip (`5.88%` of total instructions!), AND (b) acts as a call-clobber barrier in `liveness.zed:366` forcing every live `f64` to spill!
   - Fix: Add `IR[#fround]` (`roundsd $imm, %xmm, %xmm` on x64 SSE4.1 / `frintm`/`frintp`/`frintz`/`frinta` on ARM64 / `f64.floor`/`ceil`/`trunc`/`nearest` on Wasm) + `IR[#f2i]` (`cvttsd2si` / `fcvtzs` / `i64.trunc_f64_s`).
2. **Whole-program BigInt elimination aborts on indirect/untracked flows (`zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed:78-145`):**
   - `collect_reach_elig` (`ir_opt_bigint_elim.zed:124-136`) disables whole-program `ws_bigint_free` whenever any reachable function uses `s1_box_pair` with `s1_arr_unbox_tagged_rc` or reads a struct-param `i64` field (`load_i64(param)`), leaving **6,934** `mov g_s1_bigint_active(%rip), %r11; test %r11, %r11; jne` + `jo` checks across the 32 benchmarks — including inside masked 32-bit FNV-1a (`bitAnd(x, 255) * 435` in `mandelbrot_avx`!) and bounded pixel coordinates (`px + 1`, `py * 128 + px` in `rast_tri_tile`/`rast_tile_tri`)!
   - Fix: Strengthen local `bitAnd(x, mask)` range-narrowing in `ir_opt_int_range` (any `bitAnd(x, 0xFFFFFFFF)` is guaranteed `[0, 2^32 - 1]`, so `* 435` and `+ carry` provably fit in `i62` regardless of `ws_bigint_free`!) and hoist `g_s1_bigint_active == 0` to a single function-entry versioned fast-path check instead of repeating it 113 times inside `exec_quad_vm`!
3. **1,640 surviving `call s1_f64_from_bits` (`zed/selfhost/stage1_driver/lower_arr_fast.zed:143`, `ir_opt_f64_mem.zed:198`):**
   - `lower_arr_fast.zed:143` emits `call s1_f64_from_bits` on `[f64]` checked-get fallback paths; `ir_opt_f64_mem.zed:198` only folds it into `IR[#f64_from_bits]` (`movq %rax, %xmm0`) when `is_r` holds. Since `s1_arr_get_checked` on `[f64]` ALWAYS returns raw IEEE-754 bits in `rdx`, emit `IR[#f64_from_bits]` directly in `lower_arr_fast.zed:143`!

---

### Finding 5 (CRITICAL — Missing Vectorization Across ALL 3 Architectures): `AVX2` Auto-Dispatch Misses 32/32 Benchmarks; `ARM64` 4x Scratch-Shuffle Bloat; `WASI` Legacy Tagged-Arena Catastrophe

#### 5A. x64 AVX2/SLP Gap (`zed/backend/x64_full/simd_avx2_lower.zed:113-163`, `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed:86-119`)
- `try_avx2_auto_dispatch` (`pipeline.zed:121-130` -> `simd_avx2_lower.zed:113-163`) ONLY matches 12 flat, branch-free, call-free whole-function BLAS templates (`dot`, `axpy`, `scale`, `mapAdd`, ...). **0 of 32** graphics/rendering/Vulkan benchmarks match (`0` VEX/AVX instructions emitted across `587,709` total Zed instructions vs `36,005` in C99!).
- `ir_opt_slp_f64.zed:86-119` (`collect_cands`) ONLY packs memory-to-memory `load_f64 -> op -> store_f64` trees and only supports `fadd/fsub/fmul/fdiv/fsqrt` (no `fmin`/`fmax`/`fcmp`/blend, no register-resident `Vec3` or 4-ray `slab4` packing!).
- Fix: Add register-level 2-wide/4-wide SLP for `Vec3` (`x,y` in `xmm` + `z` scalar) and 4-wide packet loops (`slab4`, `rast_tri_tile` 4-pixel edge stepping, 4-pixel `mandelbrot_avx` masked `ymm` loop using `vcmppd` + `vmovmskpd`).

#### 5B. ARM64 (`zed/backend/arm64_full/`) Audit vs Clang ARM64 (`-O3`)
- **Clang ARM64 (`-O3 -ffp-contract=off`)** achieves massive density via 3-operand `d0..d31`, branchless `fcsel`, `frintm`/`fcvtzs`, `ldp`/`stp`, and 2-wide NEON `.2d`:
  - `render_bvh_path_tracer_c_arm64.o` (`ev_96246e39...`): `1,156` insns, `37` NEON `.2d`, `33` `fcsel`, `68` `ldp`/`stp`.
  - `vulkan_tile_barycentric_rast_c_arm64.o`: `2,749` insns, `182` NEON `.2d`, `47` `fcsel`, `30` `fcvtzs`.
  - `render_deferred_pbr_gbuffer_c_arm64.o`: `3,181` insns, `185` NEON `.2d`, `114` `fcsel`.
  - `vulkan_sw_rast_c_arm64.o`: `3,175` insns, `145` NEON `.2d`, `23` `fcsel`, `3` `frintm`, `263` `ldp`/`stp`.
- **Pure-Zed `arm64_full` (`m_arm64_pz.o`, `ev_dea3a058...`, and source audit):**
  1. **Unwired CLI (`stage1_driver/main.zed:143`):** `stage1 build` rejects `aarch64-linux`; `zedc --backend pure-zed --target aarch64-linux --emit-obj` emits the hardcoded 10-function `programs.zed` demo suite (`zed_fn0..9`), not user IR!
  2. **4.0x Scratch-Register Shuffle on EVERY ALU & FP Op (`arm64_full/lower_alu.zed:56-109`, `lower_ops.zed:78-102`):** Every op hardcodes `x16`/`x17`/`x8` and `d29`/`d30`/`d31` (`fp_scratch0..2`)! Verified in `m_arm64_pz.o` `zed_fn1` (`0x84..0xcc`, `ev_dea3a058...`): `mov x16, x9; mov x17, x11; mul x16, x16, x17; mov x13, x16` (4 insns for 1 `mul`!) and `cmp x16, x17; cset x16, gt; mov x12, x16; mov x16, x12; cbz x16, +8; b +8; b exit` (**7 insns** instead of `cmp x11, x10; b.le exit` = **2 insns**!). For `fadd`/`fmul` in `mandelbrot_avx`, this turns a 13-insn ARM64 loop into ~52 insns!
  3. **Zero `fcsel`/`fminnm`/`fmaxnm`/`frint*` (`arm64_full/if_convert.zed:96-119`, `lower_alu.zed:78-115`):** `arm64_if_arm_is_pure_trap_free` hard-rejects `VTY[#f64]`, and `consts.zed`/`encode.zed` lack `fcsel`, `fminnm`, `fmaxnm`, `frintm`/`p`/`z`/`a`.
  4. **Checked-int call-barrier FP spill (`arm64_full/regalloc.zed:117-118`):** Marks every checked-int op as a call barrier (`ir_op_is_call(op) || is_bi`), evicting `f64` values out of `d16..d28` into only 8 callee-saved `d8..d15`!

#### 5C. WASI (`wasm32-wasi`) Audit: Legacy Tagged-Arena Runtime vs `wasm_full` vs Clang WASI

| Benchmark (8 built on WASI) | C99 WASI insns (`f64.*` / `call`) | Zed WASI insns (`f64.*` / `call`) | Zed WASI `wasmtime` 1x | Root Cause |
|---|---:|---:|---|---|
| `mandelbrot_avx` | 834 (`151` / `4`) | **7,684** (`45` / **`1,227`**) | `1.89s` (OK; ~135x C) | **9 heap allocs (`144 B`) + 18 `$as64` + 10 int-tag calls PER ITER** (`func 90` lines 4873–4977)! |
| `vulkan_tile_barycentric_rast` | 7,701 (`1,674` / `14`) | **21,362** (`339` / **`4,475`**) | **TRAP (`unreachable`)** at `3.80s` | **`func 41` (`$set`) calls `func 21` (`$slice(0,len)`) = O(N) full-array copy on EVERY `.set()` -> `21.74 GiB` -> 4 GiB OOM trap in `func 4` (`$alloc`)!** |
| `pathtracer` | 1,999 (`454` / `4`) | **12,387** (`285` / **`2,540`**) | `4.49s` (OK) | Heap-boxed `f64` + linear-scan `$field_index` (`O(fields)` loop per `v.x`/`v.y`/`v.z`!) |
| `raytracer` | 2,340 (`643` / `9`) | **12,695** (`259` / **`2,532`**) | `0.47s` (OK) | Heap-boxed `f64` + linear-scan `$field_index` |
| `vulkan_meshlet_cull_transform` | 5,798 (`1,560` / `12`) | **19,104** (`501` / **`4,255`**) | `4.20s` (OK) | Heap-boxed `f64` + O(N) `$set` |
| `graphics_bvh_collide` | 2,694 (`746` / `5`) | **15,253** (`169` / **`2,687`**) | `0.64s` (OK) | Heap-boxed `f64` + O(fields) struct access |
| `graphics_kd_tree` | 2,740 (`312` / `25`) | **14,388** (`50` / **`2,356`**) | `0.39s` (OK) | Tagged-int calls + O(N) `$set` |
| `graphics_sdf_raymarch` | 4,885 (`2,352` / `4`) | **14,747** (`445` / **`3,253`**) | `4.63s` (OK) | Heap-boxed `f64` (`0` native `f64` locals across entire module!) |

**Exact WASI Root Causes (`file:line`):**
1. **`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:24-40, 115-120, 150-156` (matching `crates/zed-codegen/src/wasm/runtime.wat`):**
   - `zedc build --target wasm32-wasi` still emits the dynamic tagged-handle WAT runtime (`$alloc` non-freeing bump arena, `$f64` heap-allocating every `f64` via `$scalar`, `$field_index` doing `O(fields)` linear scans, `$set` unconditionally O(N)-cloning via `$slice(0, len)`), NOT the typed-local Low-ZIR backend in `zed/backend/wasm_full/`!
2. **`zed/backend/wasm_full/lower_ir.zed:212-224` & `simd128_lower.zed:124-126`:**
   - Even once wired up, `wasm_full/lower_ir.zed` lacks `f64.min`, `f64.max`, `f64.abs`, `f64.neg`, `f64.floor`, `f64.ceil`, `f64.trunc`, `f64.nearest`, and `simd128_lower.zed` only implements 7 SIMD128 opcodes (missing `f64x2.sub/min/max/sqrt/splat/gt` and `v128.bitselect`).

---

## 5. Prioritized Top-5 Engineering Fix Roadmap

| Priority | Fix | Exact Files & Functions | Estimated Impact |
|---:|---|---|---|
| **1** | **Eager per-field stealing across multi-field structs + fix sticky `S1_ARR_AUX_SHARED_COW` trie demotion** | `zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed:208-250` (`fs_can_steal_dup`), `ir_opt_field_steal.zed:143-199`, `rt_shim.c:4197-4215` (`s1_arr_set_checked_rc_slow`) | **-45% to -60% insns** on 6 worst benchmarks (`vulkan_sw_rast` `14.20x -> ~4.5x`, `render_deferred_pbr_gbuffer` `8.24x -> ~3.3x`, `render_raster_pbr_shadow` `9.03x -> ~4.2x`) |
| **2** | **3-operand VEX scalar AVX (`vaddsd`/`vsubsd`/`vmulsd`/`vdivsd`), wire `compute_phi_coalesce_hints` into `regalloc`, cold-branch XMM caller-save shrinking, `vxorpd` remat & loop rotation** | `zed/backend/x64_full/{inst.zed:80-115, x64_fp_lower.zed:457-498, regalloc.zed:300-331,381, liveness.zed:366-399}`, `stage1_driver/ir_opt_pipeline.zed` | **-35% to -48% insns** across ALL 32 benchmarks (`mandelbrot_avx` `1.79x -> ~1.00x`, `vulkan_tile_barycentric_rast` `3.85x -> ~2.0x`, `sdf_raymarcher` `1.55x -> ~1.05x`) |
| **3** | **Branchless FP `min`/`max`/`abs` (`vminsd`/`vmaxsd`/`vandpd` on x64, `fcsel`/`fminnm`/`fmaxnm` on ARM64, `f64.min`/`max`/`abs` on Wasm) + inline `roundsd`/`frint*` for `floor`/`ceil`/`trunc`/`round`** | `x64_full/{inst.zed, if_convert.zed:94-119}`, `arm64_full/{if_convert.zed:96-119, lower_alu.zed:78-115}`, `wasm_full/lower_ir.zed:212-224`, `stage1_driver/lower_builtins_rt.zed:200-215` | **-25% to -40% insns** on BVH slab/SDF/raster loops (eliminates 10 branches/node in `trace_bvh`, 26 branches in `soft_shadow`, and `5.88%` `s1_f64_bits_round_i64` in `vulkan_sw_rast`) |
| **4** | **Post-BigInt-elim PHI-SROA re-run + invariant struct-field read-only array LICM + inline `IR[#f64_from_bits]` + local `bitAnd`-masked BigInt stripping** | `stage1_driver/{ir_opt_pipeline.zed:431-445, ir_opt_sroa_fip_v2_ext.zed:412-450, ir_opt_licm_arr.zed:104-110,211-225, ir_opt_bigint_elim.zed:78-145, lower_arr_fast.zed:143}` | **-40% to -55% insns** on raytracing/BVH/SPIR-V (`render_bvh_path_tracer` `7.52x -> ~2.5x`, `vulkan_spirv_frag_shader_tile` `7.22x -> ~3.0x`); removes `1,640` `s1_f64_from_bits` & `6,934` `g_s1_bigint_active` guards |
| **5** | **Cross-target backend parity: direct-register 3-op lowering + fused compare-branch in `arm64_full` AND replace legacy `s3_core/wasm_wat_core.zed` with typed-local `wasm_full` + Perceus in-place `.set()`** | `arm64_full/{lower_alu.zed:56-109, lower_ops.zed:78-102, regalloc.zed:117-118}`, `stage1_driver/main.zed:143`, `s3_core/wasm_wat_core.zed:24-40,150-156`, `wasm_full/{lower_ir.zed, simd128_lower.zed}` | **~4x speedup** on ARM64 (eliminates scratch-register shuffling & 7-insn branches); **~50x–135x speedup + OOM crash fix** on WASI (`mandelbrot_avx` `1.89s -> ~0.02s`, fixes `vulkan_tile_barycentric_rast` 21.7 GiB OOM trap) |

*Bonus Investigation Recommended:* Investigate the `stage2_latest` parity mismatch on `render_bvh_path_tracer` (`rr_kills=5863` vs `3580`) and `pbr_path_bvh` (`rr_terms=2391` vs `2185`), both occurring in multi-bounce `trace_path` Russian-roulette loops.
