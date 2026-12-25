# Batch 11 Performance Reverse-Engineering Audit: Graphs, VROOM/VRP, Optimization, Robotics, Finance & Linear Algebra

**Scope:** 20 primary benchmarks under `benchmarks/c_vs_zed/` + 5 graph/linalg benchmarks under `benchmarks/c_vs_zed/algorithms/` compiled across **x86-64 (`x86_64-linux`)**, **ARM64 (`aarch64-linux`)**, and **WASI (`wasm32-wasi`)**.  
**Tooling:** REA CLI (`rea inspect-with-objdump`, `rea list-procedures --provider ghidra`, `rea decompile --provider ghidra` with Ghidra 12.2 PUBLIC), `perf stat`/`perf record -e instructions:u`, `llvm-objdump`, `wasm-objdump`, `wasmtime`.  
**Compilers Audited:**
- C99 x64: `gcc -std=c99 -O3 -march=native -ffp-contract=off -g`
- Zed x64: `/tmp/stage2_latest` (`stage2_v19`, pure-Zed `stage1_driver` + `zed/backend/x64_full`) linked with `/tmp/rt_shim_v13.o` + `/tmp/main_shim_p6.o`
- C99 ARM64 / WASI: `clang --target=aarch64-linux-gnu -O3` / `clang --target=wasm32-wasip1 -O3`
- Zed ARM64 / WASI: `zedc build --target aarch64-linux` (and `--backend pure-zed --emit-obj`), `zedc build --target wasm32-wasi` (`s3_core/wasm_wat_core.zed`), plus full source audit of `zed/backend/arm64_full/` and `zed/backend/wasm_full/`.

---

## 1. Executive Summary & Cross-Benchmark Quantitative Matrix

All 20 primary benchmarks compiled cleanly on C99 x64, Zed x64, C99 ARM64, and C99 WASI, with **20/20 bit-exact stdout/FNV64 parity (`MATCH`)** at `scale=8`. Across the 20 primary benchmarks on x64, Zed retires **1.89× to 46.22×** more user instructions than GCC `-O3` (geometric mean **9.56×**, median **9.84×**).

| Benchmark | Scale | C99 x64 Insns | Zed x64 Insns | x64 Ratio | Zed `.o` `bi_active` | Zed `.o` `int_slow_rc` | C ARM64 | C WASI | Zed WASI Build | `wasmtime` (`scale=1`) | Dominant Waste Class |
|---|---:|---:|---:|---:|---:|---:|:---:|:---:|:---:|:---:|---|
| `opt_interior_point_qp` | 8 | 527,758,012 | 24,394,904,691 | **46.22×** | 66 | 239 | OK | OK | OK (42.8 KB) | **TRAP (OOM)** | Loop stmt-order `dup`-before-`set` -> irreversible 8-way trie (60.4% in `rt_shim`) |
| `tarjan_dijkstra` | 8 | 108,459,312 | 3,535,739,476 | **32.60×** | 236 | 536 | OK | OK | OK (28.9 KB) | **TRAP (OOM)** | `rc_borrow_analyze` borrows `MinHeap` -> `rc=2` heap trie thrash (72.9% in `rt_shim`) |
| `simplex_lp` | 8 | 5,545,531 | 109,296,476 | **19.71×** | 3 | 1 | OK | OK | OK (33.7 KB) | OK (`872×` @s1; **TRAP @s8**) | `else #outOfBounds -> []` breaks BOTH `arr_uniq` & `cold_calls` -> XMM spills + no AVX2 |
| `graph_astar_contraction` | 8 | 269,167,761 | 4,510,017,570 | **16.76×** | 329 | 1,014 | OK | OK | OK (42.4 KB) | **TRAP (OOM)** | Borrowed heap/graph -> 8-way trie (60.3% `rt_shim`) + BigInt guards |
| `graph_maxflow_dinic_push` | 8 | 202,365,098 | 3,356,292,170 | **16.59×** | 262 | 670 | OK | OK | OK (31.7 KB) | **TRAP (OOM)** | Nested `si(si(cap,...),...,gi(cap,...))` -> `rc=2` trie (59.2% `rt_shim`) + BigInt |
| `graph_dinic_maxflow` | 8 | 30,514,239 | 443,522,849 | **14.53×** | 190 | 1,005 | OK | OK | FAIL (`#divByZero`) | - | 8-way trie (41.3% `rt_shim`) + 190 BigInt guards |
| `pagerank_csr` | 8 | 73,190,880 | 1,050,520,899 | **14.35×** | 164 | 332 | OK | OK | FAIL (`#divByZero`) | - | 8-way trie (48.4% `rt_shim`) + 3× `g_s1_bigint_active` inside 1-FMA CSR SpMV loop |
| `finance_heston_pde_adi` | 8 | 172,336,145 | 2,082,072,136 | **12.08×** | 40 | 94 | OK | OK | OK (36.9 KB) | **TRAP (OOM)** | Unhoisted struct-field arrays (`arr_licm` before `licm_scalar`), no BCE/SIB/AVX2, 634 spills |
| `graph_pagerank_louvain` | 8 | 361,992,492 | 3,784,842,865 | **10.46×** | 319 | 532 | OK | OK | FAIL (`#divByZero`) | - | 319 BigInt guards in CSR inner loop + 427 spills + 9.4% trie |
| `theta_star` | 8 | 168,337,577 | 1,681,924,384 | **9.99×** | 194 | 481 | OK | OK | OK (29.1 KB) | **TRAP (OOM)** | Borrowed heap -> 8-way trie (58.9% `rt_shim`) + BigInt guards |
| `orderbook_lob` | 8 | 25,971,074 | 251,425,015 | **9.68×** | 173 | 735 | OK | OK | FAIL (`#divByZero`) | - | Nested `si(si(lvl,...),...,gi(lvl,...))` -> 8-way trie (46.3% `rt_shim`) + `s1_box_set_slow` |
| `eigen_svd` | 8 | 80,021,232 | 675,827,399 | **8.45×** | 3 | 1 | OK | OK | OK (37.6 KB) | **TRAP (OOM)** | `else #outOfBounds -> []` breaks `arr_uniq` + `cold_calls` -> ALL `f64` spilled + `shl %cl` |
| `vroom_vrp_alns_2opt` | 8 | 547,990,748 | 4,517,664,350 | **8.24×** | 340 | 958 | OK | OK | FAIL (`#divByZero`) | - | `eval_v` 1,767 insns / 746 spills / 5× unhoisted `ins.p` + `si(si(a,...))` trie (16.5%) |
| `opt_branch_bound_tsp` | 8 | 475,784,499 | 3,833,164,322 | **8.06×** | 344 | 783 | OK | OK | FAIL (`#divByZero`) | - | 344 BigInt guards + unhoisted struct-array reads + spills in `lb_row_col_reduce` (58.4%) |
| `mpc_quadrotor_qp` | 8 | 85,277,040 | 465,423,157 | **5.46×** | 88 | 306 | OK | OK | OK (35.9 KB) | **TRAP (OOM)** | Flat-array `admm_iter` (78.5%): XMM spills + no BCE/SIB/AVX2 |
| `robotics_rrt_star_ik` | 8 | 167,258,183 | 868,592,614 | **5.19×** | 162 | 234 | OK | OK | FAIL (`#divByZero`) | - | `collides` (40.5%) + `fk_chain` (31.4%): struct-array reloads + 162 BigInt guards |
| `astar_grid` | 8 | 223,556,038 | 977,417,870 | **4.37×** | 129 | 433 | OK | OK | OK (25.4 KB) | **TRAP (OOM)** | `relax_neighbors` (54.6%) + `heap_pop_sift` (28.3%): BigInt guards + spills |
| `matrix_chain_tensor_dp` | 8 | 599,566,188 | 2,555,608,865 | **4.26×** | 238 | 425 | OK | OK | FAIL (`#divByZero`) | - | `gemm_into` (65.0%): scalar SSE2 `movsd` + `lea` + BCE vs C99 AVX2 `vfmadd231pd` |
| `vrp_vroom_local_search` | 8 | 163,944,562 | 473,430,768 | **2.89×** | 358 | 1,191 | OK | OK | OK (49.3 KB) | **TRAP (OOM)** | `shell_sort_desc` (32.7%) + `gen_inst` (28.6%): 358 BigInt guards |
| `mc_options` | 8 | 127,236,570 | 241,065,245 | **1.89×** | 173 | 350 | OK | OK | FAIL (`#divByZero`) | - | Pure FP `run_mc` (99.0%): scalar SSE2 vs C99 AVX2/FMA |

**`algorithms/` Subdirectory Supplement (`scale=8` x64; `scale=1` WASI):**
- `alg_astar_jps`: C99 `19,382,798` vs Zed `100,128,843` (**5.17×**); C99 cross-compile needs `<time.h>`.
- `alg_cholesky_qr`: C99 `16,252,937` vs Zed `151,400,471` (**9.32×**); WASI `wasmtime` (`scale=1`): `1,692,922,253` vs C99 x64 `2,655,120` (**638×**).
- `alg_fem_cg`: C99 `264,747,417` vs Zed `2,185,735,735` (**8.26×**); WASI traps (`unreachable` in `$alloc`).
- `alg_graph_bench`: C99 `4,661,183` vs Zed `44,754,836` (**9.60×**); WASI `wasmtime` (`scale=1`): `439,191,806` vs C99 x64 `1,763,359` (**249×**).
- `alg_spmm_pagerank`: C99 `42,998,866` vs Zed `288,945,709` (**6.72×**, `MATCH`).

---

## 2. REA + Ghidra 12.2 Evidence Ledger

All disassembly and decompilation findings below are anchored to recorded REA Evidence IDs:

| Target Binary | Operation / Provider | Procedure | REA Evidence ID | Static Metrics |
|---|---|---|---|---|
| `vroom_vrp_alns_2opt_z_x64` | `list-procedures` (Ghidra 12.2) | all | `ev_7c2245bbd7b7fab9c8a0dec482e4fa640a798a1ae566c5acd47590cf20aec797` | — |
| `vroom_vrp_alns_2opt_z_x64` | `decompile` (Ghidra 12.2) | `eval_v` | `ev_af27864bc1299a767151c35dd1e796ebea6c683a2cb95b6563af0e23a4cb44a0` | 23.7 KB pseudocode |
| `vroom_vrp_alns_2opt_z_x64` | `decompile` (Ghidra 12.2) | `pick_destroy` | `ev_3a87f269ea93c5c6d9a40666412c5a38afcf05ad499e0a3ad3d10a985880fbaa` | 24.0 KB pseudocode |
| `vroom_vrp_alns_2opt_z_x64` | `inspect-with-objdump` | `eval_v` / `ls_2opt` | `ev_c190d9d46de80ac45...` / `ev_a108bafb1d1043b09...` | 1,767 insns, **746 `(%rbp)` spills**, 112 calls |
| `vroom_vrp_alns_2opt_c_x64` | `inspect-with-objdump` | `local_search` | `ev_bc731fc53441b8c22...` | 1,115 insns, **1 spill**, 3 calls |
| `vroom_vrp_alns_2opt_c_arm64.o` | `inspect-with-objdump` | `local_search` | `ev_110c0b2ae0aa07bb6dc9cf1f2fdcbf4fe09f1e466f512026fa9981dfc4100580` | 833 ARM64 insns |
| `eigen_svd_z_x64` | `list-procedures` (Ghidra 12.2) | all | `ev_0e669f49774f5fdfeca3f33221adce49a57b5a99d24bf7b80bb9cd9d7399f72b` | — |
| `eigen_svd_z_x64` | `decompile` (Ghidra 12.2) | `jacobi_sweep` | `ev_f7150765243afb309845fa14501953a9d74dbb17a2b5379d79903749830c9002` | 12.4 KB pseudocode |
| `eigen_svd_z_x64` | `decompile` (Ghidra 12.2) | `rot_s_upper` | `ev_8b41656272a4a410a5f1310a5aceb38f5a6800d5c8f0997c236c11d844b6d12c` | 7.3 KB pseudocode |
| `eigen_svd_z_x64` | `inspect-with-objdump` | `rot_s_upper` / `jacobi_sweep` | `ev_4de8f2756960efc73d02ab0b9988ffa69d5dbe616d8235854afbbdf25b9f1707` / `ev_87b5ee687ce0f0918...` | 219 / 641 insns; **36 / 174 spills** |
| `eigen_svd_c_arm64.o` | `list-procedures` + `decompile` (Ghidra 12.2) | `main` | `ev_34bf9da32a585dc1fcee884034ae79b841b69bec0df7ac9d19c4e699709d60ea` / `ev_e6336d1d42cf679af0459f0e42932cbda887cb047a1a9c1f40dfd8ea44b8699b` | 2,763 ARM64 insns (NEON vectorized) |
| `eigen_svd_z_arm64.o` | `inspect-with-objdump` | `zed_fn1` (arm64_full stub) | `ev_b76c08a1a86983a39a0cd0812b5277187654f7c5144d6144bb637e0262eff661` | 19-insn loop vs 3-insn ideal (6.3×) |
| `graph_maxflow_dinic_push_z_x64` | `list-procedures` (Ghidra 12.2) | all | `ev_c236bd6ce04168fdf006f3bc1bc60e4d3f9b911c72c190c169e661beddb6a3b7` | — |
| `graph_maxflow_dinic_push_z_x64` | `decompile` (Ghidra 12.2) | `dinic_bfs` | `ev_4e31e253e9901e41ad3a981663246c66c1f5d267a7524e68322601eddae637db` | 26.9 KB pseudocode |
| `graph_maxflow_dinic_push_z_x64` | `decompile` (Ghidra 12.2) | `find_admissible` | `ev_b75326ceed12f4e34eb028e55dafc60ce4bc425ae72dc50c6793d7266e7c9c77` | 9.3 KB pseudocode |
| `graph_maxflow_dinic_push_z_x64` | `inspect-with-objdump` | `dinic_bfs` / `dinic_blocking_flow` | `ev_2a92df47a88d3492e...` / `ev_726aad6dbdd006e87...` | 1,529 / 2,806 insns; 487 / **903 spills** |
| `graph_maxflow_dinic_push_c_x64` | `inspect-with-objdump` | `solve_dinic.constprop.0` | `ev_8563264c9d9da7685...` | 197 insns, **2 spills**, 0 calls |
| `graph_maxflow_dinic_push_c_arm64.o` | `inspect-with-objdump` | `solve_dinic` | `ev_0ea546eabdbf4a40ecae6b151140dde34c5fce78e34689a6bf5b5ee4837253fb` | 158 ARM64 insns (15-insn BFS edge loop) |
| `opt_interior_point_qp_z_x64` | `list-procedures` (Ghidra 12.2) | all | `ev_79dcb1218141ce623a45ab090f985ab0c13ff77dcc34212422fe4c529dbf7fc3` | — |
| `opt_interior_point_qp_z_x64` | `decompile` (Ghidra 12.2) | `factor_normal_eq` | `ev_89d2b4d3313742c7194bb7338fc897208f516a21d98f47630cf2baecf1ff9e83` | 12.1 KB pseudocode |
| `opt_interior_point_qp_z_x64` | `decompile` (Ghidra 12.2) | `solve_kkt_step` | `ev_8285b1e242fc4a97d854d101ded084a2eb0b645f052aba55386acd7650dd181f` | 15.9 KB pseudocode |
| `opt_interior_point_qp_z_x64` | `inspect-with-objdump` | `s1_arr_get_checked_other.isra.0` | `ev_f76f8db85aaa9eac0...` | 75 insns (4-level 8-way trie walk = 51.4% total!) |
| `opt_interior_point_qp_c_arm64.o` | `list-procedures` + `decompile` (Ghidra 12.2) | `main` / `solve_kkt_step` | `ev_5a01cbdc0800e79e8698318dc3968f3cddfd4872207be2219a83dec67a5c3ff1` / `ev_3ce3a4b90aae18e95190325a344c9f0b22dcc58ee57cd534c181fce5c58c3227` / `ev_65b2b4f15ea33ed495d409ff586afc847c87b730d9dc7f6183a7f202a3cd9526` | 209 insns (`solve_kkt_step`) |
| `simplex_lp_z_x64` vs `_c_x64` | `inspect-with-objdump` | `pivot_tableau` | `ev_b61ac67f7696f6b20...` vs `ev_93dac9737652055c6...` | 447 insns (61 spills, 21 calls) vs 192 insns (1 spill, AVX2 `vmulpd`) |
| `tarjan_dijkstra_z_x64` | `inspect-with-objdump` | `heap_pop` / `dijkstra_single` | `ev_75d046329319da2a7...` / `ev_098c11a27490a3c80...` | 1,224 / 1,103 insns; 362 / 237 spills; 0 `s1_box_take_field` |
| `pagerank_csr_z_x64` | `inspect-with-objdump` | `pagerank_step` / `csr_spmv` | `ev_043fc1ac814e628ae...` / `ev_2d3a8a315f048fdcc...` | 1,305 / 612 insns; **557 / 250 spills**; 16 / 11 `bi` |
| `finance_heston_pde_adi_z_x64` vs `_c_x64` | `inspect-with-objdump` | `apply_a0` / `solve_s_sweep` | `ev_614091622e36d8f53...` / `ev_21725bc910cf3c6ca...` vs `ev_99bf4ef0a140190ae...` / `ev_1db6ed62b804c6e5b...` | 1,522 insns (634 spills) vs 85 insns (0 spills) |
| `graph_pagerank_louvain_z_x64` | `inspect-with-objdump` | `ppr_step` | `ev_3ebba76199775279e...` | 1,198 insns, 427 spills, 14 `bi` |

---

## 3. Deep-Dive Reverse Projection of Every Waste Pattern

### Root Cause #1 (THE 46.22× / 32.60× KILLER): False `rc == 2` -> Permanent Irreversible 8-Way Trie Poisoning

**Benchmarks Hit (9 of 20):** `opt_interior_point_qp` (**46.22×**, 60.4% in `rt_shim`), `tarjan_dijkstra` (**32.60×**, 72.9% in `rt_shim`), `graph_astar_contraction` (**16.76×**, 60.3%), `graph_maxflow_dinic_push` (**16.59×**, 59.2%), `graph_dinic_maxflow` (**14.53×**, 41.3%), `pagerank_csr` (**14.35×**, 48.4%), `theta_star` (**9.99×**, 58.9%), `orderbook_lob` (**9.68×**, 46.3%), `vroom_vrp_alns_2opt` (**8.24×**, 16.5%).

**Three Compiler Bugs Create Spurious `rc == 2` on Single-Owner Arrays:**
1. **Loop-generation statement ordering (`zed/selfhost/stage1_driver/lower_steps_loop.zed`):** In `opt_interior_point_qp.zed:179-184`, `compute_residuals` writes:
   ```zed
   a' = sf(a, 3096 + i, acc);
   nrp' = fmax2(nrp, fabs_d(acc));
   sz' = sz + gf(a, 2976 + i) * gf(a, 3024 + i);
   ```
   Because Zed lowers loop updates sequentially in source order rather than scheduling pure reads of old generation `a` before destructive writes `a' = sf(a, ...)`, `a` stays live across `sf(a, ...)`. Perceus therefore emits an inline `rc` increment (`40de07: mov -0x10(%rbx), %r10; add $1, %r10; mov %r10, -0x10(%rbx)`) **immediately before** `cmp $1, -0x10(%rbx)` at `40de43`, guaranteeing `rc == 2` on **every single call to `compute_residuals`**, and dropping `rc` back to 1 ten lines later at `40df18`!
2. **Nested destructive-arg0 + pure-arg2 evaluation order (`lower_call.zed` / `lower_expr.zed`):** Idiomatic swaps/chained updates like:
   - `graph_maxflow_dinic_push.zed:208`: `cap' = si(si(cap, pe, nc), rev, gi(cap, rev) + pushed);`
   - `vroom_vrp_alns_2opt.zed:171`: `a' = si(si(a, r*32+i+k, gi(a, r*32+j-k)), r*32+j-k, gi(a, r*32+i+k));`
   - `orderbook_lob.zed:132,163,224`: `lvl3 = si(si(lvl2, lbase+2, gi(lvl2, lbase+2)-qty), lbase+3, gi(lvl2, lbase+3)-1);`
   evaluate the inner `si(a, ...)` **before** the outer `gi(a, ...)`, keeping `a` live across the inner `si` and forcing `s1_rc_dup(a)` (`rc = 2`).
3. **Borrow-vs-own inversion on struct containers (`zed/selfhost/stage1_driver/rc_borrow_analyze.zed:152-186`, `inst_forces_owned`):** `inst_forces_owned` only checks direct uses of `IR_PARAM` `pv` (never whether a field loaded from `pv` via `IR_LOAD_I64(pv, off)` is passed to a mutating op like `s1_arr_set_checked_rc` or a loop phi). As a result, `rc_borrow_analyze` marks `h: MinHeap` in `tarjan_dijkstra::heap_pop` and `heap_push` (and `graph_astar_contraction`, `theta_star`) as **borrowed**. This strips `s1_rc_drop(h)` from `heap_pop` (`0` `s1_box_take_field` calls in `ev_75d04632...`), preventing `ir_opt_field_steal` (`ir_opt_field_steal.zed:56`) from stealing `h.hd` and `h.hu`. Both heap arrays enter every sift loop with **`rc == 2`**!

**Runtime Amplifier in `zed/selfhost/stage1_driver/rt_shim.c` Turns Any 2 Transitory `rc == 2` Writes into Permanent 4-Level Pointer Chasing:**
- **`rt_shim.c:4199-4210` (`s1_arr_set_checked_rc_slow`), `rt_shim.c:3522-3535` (`s1_arr_push_rc_slow`), `rt_shim.c:4653-4666` (`s1_arr_pop`):** On the **1st** `rc > 1` write on any array with `len > 512` (`4 KB`!), `rt_shim.c` clones the flat buffer AND permanently stamps **`S1_ARR_AUX_SHARED_COW` (`0x400 << 3 = 0x2000`)** onto `na->meta` (even though `na->rc == 1`!).
- **Immediate Fast-Path Breakage (`rt_shim.c:4129`, `4067`):** `s1_arr_get_checked` tests **exact equality** `meta == (S1_KIND_ARR | S1_ARR_META_FLAT)` (`0x4001`). The sticky `S1_ARR_AUX_SHARED_COW` bit (`0x6001`) immediately fails that check and sends every read to `noinline s1_arr_get_checked_other` even before trie conversion!
- **Irreversible 8-Way Radix Trie Conversion (`rt_shim.c:4199`):** On the **2nd** `rc > 1` write (`i = 1` of QP #0 in `opt_interior_point_qp`!), `(aux & S1_ARR_AUX_SHARED_COW) != 0` calls `s1_arr_flat_to_trie`, permanently converting `buf[3480]` into a **4-level 8-way radix trie** (`8^4 = 4096`). There is **zero trie-to-flat reconversion** even when `rc` drops back to `1`.
- **Measured Disassembly Proof (`ev_f76f8db8...`, `ev_89d2b4d3...`):** In `opt_interior_point_qp::factor_normal_eq`, `ir_opt_arr_uniq` *did* hoist the flat+unique guard (`40e537: cmp $0x4000, %r8; jne`), so because `buf` is already an 8-way trie from `compute_residuals`, `%rbx` is **always 0**, routing **100% of billions of Cholesky/KKT reads** into `s1_arr_get_checked` -> `s1_arr_get_checked_other.isra.0` (`41c9f0..41ca35`, 4 dependent pointer loads `sar $9; and $7; mov (%rax,%rdx,8)` = **51.40% of total program instructions**!). In `tarjan_dijkstra`, trie COW updates + recursive trie node drops burn **72.86%** of all instructions (`s1_arr_set_trie_scalar_fast` 19.96%, `s1_drop_push_child` 19.51%, `s1_rc_drop_iter` 18.30%, `s1_arr_get_checked_other` 15.09%).

**Exact Fixes:**
1. **`lower_steps_loop.zed` & `lower_call.zed`:** In `loop` bodies, topologically schedule pure expressions reading old-generation `x` ahead of consuming `x' = x.set(...)` statements; in call lowering, evaluate pure/borrowed arguments before consuming `a.set(...)` argument 0 when they share a base variable.
2. **`rc_borrow_analyze.zed:152-186` (`inst_forces_owned`):** Transitively mark `IR_PARAM` `pv` as **owned** (clear borrow bit) whenever any `IR_LOAD_I64(pv, off)` flows into an owned runtime arg (`s1_arr_set*`, `s1_arr_push*`) or a loop-carried phi mutated in-place, unlocking `ir_opt_field_steal` (`s1_box_take_field`) so `MinHeap`/`Sol`/`Graph` arrays stay `rc == 1`.
3. **`rt_shim.c:4199, 3522, 4653, 4129, 4067`:** (a) Mask out `S1_ARR_AUX_SHARED_COW` in `s1_arr_get_checked`/`s1_arr_get_unchecked` (`(meta & ~S1_ARR_META_SHARED_COW) == (S1_KIND_ARR | S1_ARR_META_FLAT)`); (b) DO NOT stamp `S1_ARR_AUX_SHARED_COW` onto the freshly allocated unique copy `na` (`extra = 0u`), and replace the sticky bit with a saturation counter / raise flat COW threshold from `512` to `8192` words (matching `S1_BUF_SLAB_MAX_CAP = 8192`) or 32-way trie (`idx & 31`, 2 levels instead of 4) with `rc == 1` flattening hysteresis!

**Estimated Savings:** **-85% to -95% instructions** on `opt_interior_point_qp` (46.2× -> ~3–5×), **-75% to -88%** on `tarjan_dijkstra` (32.6× -> ~4–6×), **-55% to -70%** on `graph_astar_contraction`, `graph_maxflow_dinic_push`, `graph_dinic_maxflow`, `pagerank_csr`, `theta_star`, `orderbook_lob`.

---

### Root Cause #2 (THE 8.45×–19.71× FLAT-ARRAY FP KILLER): `#outOfBounds` Handler Breaks BOTH `ir_opt_arr_uniq` AND `ir_opt_cold_calls` -> Total XMM Register Starvation

**Benchmarks Hit:** `simplex_lp` (**19.71×**, 87.4% in `pivot_tableau`), `eigen_svd` (**8.45×**, 88.4% in `jacobi_sweep` + `rot_s_upper`), plus every benchmark using `a.set(i, v) else #outOfBounds -> <fallback>`.

**Disassembly & Ghidra Proof (`ev_4de8f275...`, `ev_8b416562...`, `ev_b61ac67f...`):**
In `eigen_svd::rot_s_upper` (`40e70c..40e8c7`), there are only **4 live `f64` scalars** (`sr`, `rho`, `sp`, `sq`) while x86-64 has **16 XMM registers** — yet **ALL FOUR are spilled to `(%rbp)`** (`-0x68`, `-0x70`, `-0x60`, `-0x80(%rbp)`) and reloaded on every single FP op (`movsd -0x70(%rbp), %xmm0; movsd -0x60(%rbp), %xmm14; mulsd; movsd -0x80(%rbp), %xmm14; addsd; movsd -0x68(%rbp), %xmm14; mulsd; subsd`). Similarly, in `simplex_lp::pivot_tableau` (`40cc75`, `40cccf`), `inv_piv` is spilled to `-0xa0(%rbp)` and reloaded on every single column iteration, AND every single read+write in the pivot loop executes **27 instructions of unhoisted null+flat+rc==1+bounds checks** (`40cc9a..40cd1e`).

**Exact Double Root Cause in `stage1_driver` + `x64_full`:**
1. **`zed/selfhost/stage1_driver/ir_opt_cold_calls.zed:39-61` (`is_cold_fallback_sym`) + `:130-169` (`cold_fallback_block_kind`):** When `a.set(i, v) else #outOfBounds -> []` lowers its slow fallback block (`40e9ee..40ea2f` in `rot_s_upper`; `40d116..40d137` in `pivot_tableau`), the `#outOfBounds` handler calls **`s1_rc_drop_tagged`** and **`s1_arr_empty`**. Neither symbol is in `is_cold_fallback_sym()`! Because those calls are NOT marked `IR_COLD_CALL = 5`, `x64_full/liveness.zed:346` (`compute_liveness`) adds them to `pass1.calls`, marking **every `f64` vreg in the enclosing loop as `crosses_call = 1`**. Then `x64_full/regalloc.zed:341-343` (`if cc == 0 then ... else -1`) **bans all 14 XMM registers**, spilling 100% of loop-live `f64` values to stack!
2. **`zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed:115-160` (`match_set_tail`):** Line 118 requires `while gop(f, sti) == IR[#jmp]` on the slow block `sl` of `s1_arr_set_checked_rc` and line 154 requires `psrc(f, sti, mb) == sc + 1`. When `a.set` has an `else #outOfBounds -> ...` handler, `sl` ends with **`IR[#br_if]`** (branching on `tag == #outOfBounds` before merging into `mg`), so `match_set_tail` **rejects every `a.set(...) else #outOfBounds` site**, disabling loop-carried uniqueness/flat/data-pointer hoisting for all of `eigen_svd` and `simplex_lp`!

**Exact Fixes:**
1. Add `"s1_rc_drop_tagged"`, `"s1_rc_drop_taglist"`, `"s1_arr_empty"`, `"s1_rc_drop"` (inside cold OOB/slow blocks) to `is_cold_fallback_sym` in `ir_opt_cold_calls.zed:39-61`, and allow `cold_fallback_block_kind` to propagate coldness transitively along single-entry cold chains (`sl -> oob_handler -> merge`).
2. Extend `match_set_tail` in `ir_opt_arr_uniq_helpers.zed:115-160` to recognize the 2-block `IR[#br_if]` `#outOfBounds` diamond (`sl -> (ok_jmp | oob_blk) -> mg`), treating `mg`'s phi as the set lineage output.

**Estimated Savings:** **-55% to -70% instructions** on `simplex_lp` (19.7× -> ~6× before AVX2) and `eigen_svd` (8.45× -> ~3.5×).

---

### Root Cause #3 (PASS-ORDERING & STRUCT-FIELD ARRAY HOISTING + `movsd` SIB + `shl %cl`): 5×–12× Overhead on Struct-Heavy Loops

**Benchmarks Hit:** `finance_heston_pde_adi` (**12.08×**; `solve_s_sweep` 1,522 insns / 634 spills vs C99 85 insns / 0 spills), `vroom_vrp_alns_2opt` (**8.24×**; `eval_v` 53.4% of runtime, 1,767 insns / 746 spills), `graph_maxflow_dinic_push` (`find_admissible` `ev_b75326ce...`), `opt_branch_bound_tsp` (**8.06×**), `robotics_rrt_star_ik` (**5.19×**).

**Disassembly & Ghidra Proof (`ev_af27864b...`, `ev_c190d9d4...`, `ev_61409162...`):**
- In `vroom_vrp_alns_2opt::eval_v` (`40fbce..40fe1a`), the direct parameter `rt` (`%rsi`) WAS hoisted out of the loop (`40f8d2..40f920`), yet `ins.p` (`mov 0x8(%rdi), %r15`) is **reloaded and checked (null + flat `0x4000` + len + bounds + data_ptr = 13 instructions) FIVE SEPARATE TIMES PER ITERATION** (`40fbce`, `40fc9c`, `40fd11`, `40fd7c`, `40fdfc`), and `gi(ins.p, 65 + u)` is **computed twice with zero CSE** (`40fc99` + `40fd11`)!
- In `finance_heston_pde_adi::apply_a0` (`40fa86..40fb77`), `grid.dv_m/dv_c/dv_p/v` (`0x28/0x30/0x38/0x8(%rdi)`) repeat the exact same 13-insn descriptor check on every row.
- **Exact Compiler Cause (`zed/selfhost/stage1_driver/ir_opt_pipeline.zed:446-456`):** `optimize_arr_licm_workspace` (`s2`) runs **BEFORE** `optimize_licm_scalar_workspace` (`s7`) and `optimize_gvn_workspace` (`s9`). Because `load_i64(param_box, const_off)` is still inside the loop body during `s2`, `ir_opt_licm_arr.zed:64` (`inv(dom, db, lp, arr)`) returns `false` for **every struct-field array**!
- **Secondary `x64_full` Codegen Waste Verified Directly in Disassembly:**
  1. **No SIB scaled-index encoding for `movsd` (`zed/backend/x64_full/lower_ops.zed:90-146`):** Every `f64` array read/write emits `lea (%r12,%r14,8), %r15; movsd (%r15), %xmm6` (`40fc2e`, `40e7e0`, `40e80b`, `40e88f`, `40cc3e`) instead of 1-insn `movsd (%r12,%r14,8), %xmm6` (+1 instruction + 1 clobbered GPR per `f64` access!).
  2. **Spilled small `i32` constants (`zed/backend/x64_full/regalloc.zed:124, 396`):** In `eval_v` (`40f959..40f988`), constants `1`, `65`, `120`, `130`, `195` fail `compute_imm_only` because a checked op uses them (`!is_chk`), so `regalloc.zed` allocates stack spill slots `-0x60/-0xa8/-0xc8/-0xd0/-0xe0(%rbp)` and reloads them in the loop instead of calling `remat_const_gpr` (`lower_ops_direct.zed:52`)!
  3. **Dynamic `shl %cl` for constant shift (`zed/backend/x64_full/lower_ops_direct.zed:373-395`):** `eigen_svd::rot_s_upper` emits `mov $0x5, %rcx; shl %cl, %rax` **twice** (`40e761`, `40e77b`) because `direct_lower_int_shift` never checks `const_ok[u1]` to emit `shl $5, %rax`.
  4. **Unfused `setcc + movzbq + test + cmovne` (`eval_v` `40fa66..40fa76`, `40fb1b..40fb32`):** 5 instructions instead of `cmp; cmovl` (2 instructions).
  5. **Zero AVX2/FMA vectorization (`zed/backend/x64_full/simd_avx2_match.zed:1-160`):** `simd_avx2_match` only matches standalone 4-block functions with zero bounds checks; **0 of 20** benchmarks trigger AVX2, while GCC `-O3` emits 4-wide `vmulpd`/`vmovupd` (`simplex_lp` `ev_93dac973...`: 10 `vmulpd` ops scale the entire 41-element pivot row in 20 instructions!).

**Exact Fixes:**
1. Hoist immutable box-field loads (`load_i64(param, const_off)`) in `ir_opt_licm_scalar` + `ir_opt_gvn` **before** `optimize_arr_licm_workspace` (or run a second lightweight `optimize_arr_licm_workspace` after `s9`), and add `ir_opt_gvn` CSE over identical flat-array loads `arr[idx]` between non-aliasing stores.
2. Add SIB scaled-index `[base + idx*8]` addressing to `OP[#movsd_load]` / `OP[#movsd_store]` in `x64_full/{inst,encode,lower_ops,x64_peephole}.zed`.
3. Never assign spill slots to `fits_i32` `IR_CONST_I64` in `regalloc.zed` (always rematerialize via `load_or_remat_gpr`), and fold constant shift counts into `OP[#shl_ri]`/`#sar_ri`/`#shr_ri` in `lower_ops_direct.zed:373`.

**Estimated Savings:** **-45% to -60% instructions** on `vroom_vrp_alns_2opt` (`eval_v`), `finance_heston_pde_adi`, `robotics_rrt_star_ik`, `opt_branch_bound_tsp`.

---

### Root Cause #4 (18 OF 20 BENCHMARKS): `workspace_is_bigint_free` Collapse & Unhoisted `g_s1_bigint_active` Inside CSR Inner Loops

**Benchmarks Hit:** **18 of 20** primary benchmarks (`bi_active` = 40 to 358 relocs; `int_slow_rc` = 94 to 1,191 stubs); only `simplex_lp` and `eigen_svd` passed `workspace_is_bigint_free`.

**Disassembly Proof (`ev_2d3a8a31...`, `ev_3ebba761...`, `ev_2a92df47...`):**
In `pagerank_csr::csr_spmv` (`4109e0..410ab2`), the **innermost 1-FMA CSR edge loop** (`sum += val[e] * x[col_idx[e]]`) executes **THREE separate `mov [rip + g_s1_bigint_active], %r11; test %r11, %r11; jne cold` checks per edge** (`4109e0` for `e < end`, `410a1d` after `col_idx[e]`, `410aa8` for `e + 1`)! In `graph_pagerank_louvain::ppr_step` (`419f1f..419fba`), the exact same guards sit inside the CSR loop (319 total `bi_active` relocs).

**Exact Compiler Causes:**
1. **`zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:119-123` (`mark_low63_uses`):** Clears `low63` for **every `phi_src`** (`a' = si(a, s, 0)`). Any loop-carried masked PRNG or hash (`xs32`, `lcg_next`, `fnv_u32`, `rng_next`: `s' = bitAnd(s * A + C, M32)`) therefore fails `compute_mod64_safe`, leaving `IR_INT_CHECKED` on its `mul`/`add`.
2. **`ir_opt_bigint_elim_rewrite.zed:346-360` (`workspace_is_bigint_free`):** A **single** remaining `IR_INT_CHECKED` `add..div|neg|shl` anywhere in any reachable function (even in cold `parse_pos_int` or `fmt_fixed6`!) makes `workspace_is_bigint_free` return `false` for the entire binary, blocking `strip_ws_bigint_free_fn` (`:370`) across all hot loops.
3. **`zed/backend/x64_full/lower_bigint.zed:137-145` (`emit_check_bi_active`):** Reloads `g_s1_bigint_active` from RIP-relative memory at every individual checked op rather than hoisting a single function/loop-entry `g_s1_bigint_active == 0` guard (or loop-versioning a fast `i64`-only loop body where `cmp`/`bitAnd`/`bitXor`/`shr` need ZERO guards and `add`/`sub`/`mul` need only 1 hardware `jo`).

**Exact Fixes:**
1. Allow `mark_low63_uses` (`ir_opt_bigint_elim_rewrite.zed:119-123`) to preserve `low63` across `phi_srcs` whose defining `block_param` is masked with `bitAnd(..., M32)` or proven `non_bi` (`eff_nb == 1`).
2. Add loop-entry `g_s1_bigint_active == 0` hoisting / fast-loop versioning in `stage1_driver` or `x64_full/lower_bigint.zed`: once checked at loop preheader, eliminate all in-loop `mov [rip + g_s1_bigint_active]; test; jne` loads inside overflow-free/cold-stubbed loops.

**Estimated Savings:** **-15% to -35% instructions** across all 18 affected benchmarks (and huge icache/register-pressure relief in `dinic_bfs`, `pagerank_csr`, `louvain`, `vroom`, `tarjan_dijkstra`).

---

### Root Cause #5 (CRITICAL WASI & ARM64 CROSS-TARGET GAPS)

#### A. WASI (`wasm32-wasi`): 4 GiB Linear-Memory OOM Trap on 10/13 Benchmarks & 249×–872× Instruction Bloat
- **Measured Failure:** Out of 20 primary benchmarks, 8 fail `zedc`'s strict pure-zed frontend (`#divByZero` diagnostics on `mod`/`div` where `stage2_latest` compiled them), and **10 of the 12 primary benchmarks that build (`eigen_svd`, `opt_interior_point_qp`, `graph_maxflow_dinic_push`, `tarjan_dijkstra`, `vrp_vroom_local_search`, `mpc_quadrotor_qp`, `finance_heston_pde_adi`, `astar_grid`, `graph_astar_contraction`, `theta_star`) immediately trap in `wasmtime` at `scale=1` with `wasm trap: unreachable` at `func[4]` (`$alloc`)!** Even `simplex_lp` traps at `scale=8` after retiring **2,147,958,171** instructions (and retires **785.9M** at `scale=1` vs C99 x64 **0.90M** = **872×**!).
- **Disassembled Evidence (`wasm-objdump -d eigen_svd_z_wasi.wasm`, `simplex_lp_z_wasi.wasm`) -> Exact Source (`zed/selfhost/codegen/s3_core/wasm_wat_core.zed`):**
  1. **`$alloc` (`wasm_wat_core.zed:26-39`, `func[4]`):** Monotonic bump allocator with **zero free-list / zero reclamation**, trapping `unreachable` when `$end > 4294967280` (`0xFFFFFFF0`, 4 GiB).
  2. **`$array_set` (`wasm_wat_core.zed:264-269`, `func[41]` -> `func[21]` `$slice` -> `func[16]` `$seq` -> `func[4]` `$alloc`):** **Unconditionally `memory.copy`-clones the ENTIRE array on every single `a.set(i, v)`** with zero `rc == 1` in-place reuse! In `eigen_svd` (`scale=1`, only 32 KiB live!), ~500K `sf()` calls × 8 KiB = >4 GiB -> instant OOM trap!
  3. **`$f64` (`wasm_wat_core.zed:116-119`, `func[28]` -> `func[9]` `$scalar` -> `func[4]` `$alloc`):** **Every single `f64` arithmetic op allocates a 16-byte heap box** (`i64.const 8; call $alloc; i64.store`) and leaks it permanently! Compare C99 WASI `simplex_lp::pivot_tableau` (`f64.load; f64.mul; f64.store` = 6 ops, 0 allocs) vs Zed WASI `func[98]` (164 all-`i64` boxed locals, `call 10`/`call 11` box/unbox even for integer literals `i64.const 31; call 10`, `call 26`/`call 28` heap-box on every FLOP!).
  4. **`$mul` (`wasm_wat_core.zed:142-145`) AND `zed/backend/wasm_full/lower_bigint.zed:177-197` (`lower_wasm_checked_mul`):** Both emit a **64-bit hardware `i64.div_s`** (`(a * b) / b != a`) on **every single checked integer multiply**!
- **Exact Fix:** Migrate `zedc build --target wasm32-wasi` off the boxed/bump-alloc `s3_core/wasm_wat_core.zed` interpreter-style runtime onto `stage1_driver` unboxed Low-ZIR + `zed/backend/wasm_full/` with (a) native Wasm `f64`/`i64` locals, (b) Perceus RC + `rc == 1` in-place `$array_set` + segregated size-class free-list in linear memory, and (c) replace `i64.div_s` overflow check in `wasm_full/lower_bigint.zed:191` with 32×32 split-half or `clz` fast-guard (`(clz(|a|) + clz(|b|)) > 64`).

#### B. ARM64 (`aarch64-linux`): Pipeline Stub + 6.3× Scratch-Bounce / Trampoline / Inline-BigInt Inflation in `zed/backend/arm64_full/`
- **Observed Build Status:** `zedc build --target aarch64-linux` rejects `.args` (pre-evaluated stdout replay binary of 984–1,080 bytes on fixed-scale copies), and `zedc build --backend pure-zed --target aarch64-linux --emit-obj` emits a fixed 3,248-byte 11-function `arm64_full` corpus stub (`zed_fn0..zed_fn10`, `ev_b76c08a1...`) rather than lowering user modules through `stage1_driver -> arm64_full`.
- **Direct Disassembly (`ev_b76c08a1...` vs C99 ARM64 `ev_0ea546ea...`, `ev_2fe28417...`) & Source Audit of `zed/backend/arm64_full/`:**
  1. **Mandatory `x16`/`x17`/`d29`/`d30` scratch bounce (`arm64_full/lower_alu.zed:46-115`, `lower_ops.zed:78-107`, `lower.zed:143-155`):** In `eigen_svd_z_arm64.o <zed_fn1>` (`0x84..0xcc`), a 2-op loop (`mul; sub #1; cmp; b.gt`) expands to **19 AArch64 instructions (6.33×)** because every ALU op moves `vreg -> x16/x17`, executes on `x16/x17`, and moves `x16 -> dst`! `x64_full` already eliminated this via `lower_ops_direct.zed`; `arm64_full` still lacks direct-register lowering.
  2. **Unfused `CMP + CSET + CBZ + B + B` branch trampolines (`arm64_full/lower_step.zed:240-310`):** `zed_fn1` emits 7 instructions (`cmp; cset x16; mov x12,x16; mov x16,x12; cbz x16,+8; b body; b exit`) vs C99 ARM64's 2 instructions (`cmp; b.le exit`).
  3. **No FP scaled-index addressing or `tbz`/`tbnz` (`arm64_full/consts.zed:40-41`, `encode.zed:394`):** C99 ARM64 `solve_dinic` (`ev_0ea546ea...`) runs the entire Dinic BFS inner edge loop in **15 instructions** using `ldr x19, [x15, x14, lsl #3]`, `cmn x14, #1`, and `tbz x20, #63, loop`. `arm64_full` lacks `ldr_d_reg`/`str_d_reg` (`f64` scaled loads), `tbz`/`tbnz`, and NEON 2×`f64` `ldp q + fmul v.2d` (used in C99 ARM64 `simplex_lp::pivot_tableau`, `ev_2fe28417...`).
  4. **Inline 19-word checked `MUL` & 4-word `ADRP+ADD+LDR+CBNZ` BigInt guards (`arm64_full/lower_bigint.zed:176-265`) + Regalloc Call Poisoning (`arm64_full/regalloc.zed:121-122`):** Every checked op emits `ADRP+ADD+LDR+CBNZ` + inline slow call jumped over by `B` (using `MOVZ #63 + ASRV` instead of single-insn `CMP x9, x8, ASR #63`!), AND `regalloc.zed:121` counts every checked op as a full clobbering call, banning `x9..x15` and `d16..d28` across the loop!

---

## 4. Prioritized Top-5 Fix Roadmap (Estimated Impact)

| Priority | Fix & Exact Compiler Locations | Estimated Savings | Targets Unlocked |
|---:|---|---|---|
| **P0** | **Eliminate False `rc=2` + Irreversible 8-Way Trie Poisoning:** (1) Schedule pure old-gen reads before `a' = a.set(...)` in `lower_steps_loop.zed` & pure args before consuming arg0 in `lower_call.zed`; (2) Transitively force owned-param in `rc_borrow_analyze.zed:152-186` when struct fields flow into `arr_set`/`arr_push`; (3) Mask `S1_ARR_AUX_SHARED_COW` in `rt_shim.c:4067,4129`, stop stamping it on fresh `na` (`rt_shim.c:4206`), raise flat COW cap `512 -> 8192` + allow `rc==1` reconversion. | **-60% to -95% insns** (cuts 46.2× `opt_interior_point_qp` & 32.6× `tarjan_dijkstra` by 8–15×!) | 9/20 primary benchmarks (all graph, heap, QP, LOB, VRP) |
| **P1** | **Unblock `arr_uniq` & XMM Regalloc on `else #outOfBounds`:** (1) Add `s1_rc_drop_tagged`, `s1_arr_empty` to `is_cold_fallback_sym` in `ir_opt_cold_calls.zed:39-61` and propagate coldness across `sl -> oob -> mg`; (2) Extend `match_set_tail` in `ir_opt_arr_uniq_helpers.zed:115-160` to match `IR[#br_if]` OOB diamonds. | **-55% to -70% insns** on FP flat-array kernels | `simplex_lp` (19.7×), `eigen_svd` (8.45×), all `a.set(...) else` loops |
| **P2** | **Fix Loop-Mem Pass Order + `x64_full` SIB/Remat/Shift:** (1) Hoist immutable box-field loads (`ir_opt_licm_scalar` + `ir_opt_gvn`) *before* `optimize_arr_licm_workspace` in `ir_opt_pipeline.zed:446-456`; (2) Add SIB `[base+idx*8]` to `movsd_load`/`movsd_store` (`x64_full/lower_ops.zed:90-146`); (3) Never spill `fits_i32` constants (`regalloc.zed:124,396`) & fold const shift immediates (`lower_ops_direct.zed:373`). | **-40% to -60% insns** on struct-array & PDE/VRP loops | `vroom_vrp_alns_2opt`, `finance_heston_pde_adi`, `robotics_rrt_star_ik`, `opt_branch_bound_tsp` |
| **P3** | **Fix `workspace_is_bigint_free` & Hoist `g_s1_bigint_active`:** (1) Allow `mark_low63_uses` (`ir_opt_bigint_elim_rewrite.zed:119-123`) across masked loop-carried `phi_srcs`; (2) Version/hoist `g_s1_bigint_active == 0` at loop preheaders (`x64_full/lower_bigint.zed:137`) instead of reloading 3× inside CSR inner loops. | **-15% to -35% insns** across 18/20 benchmarks | `pagerank_csr`, `graph_pagerank_louvain`, `dinic`, `tarjan_dijkstra`, `vroom`, `tsp` |
| **P4** | **Cross-Target WASI & ARM64 Parity:** (1) Replace `s3_core/wasm_wat_core.zed` bump-alloc + boxed-`f64` + full-clone `$array_set` with unboxed `wasm_full` + RC=1 in-place set + free-list + non-`div_s` mul check (`wasm_full/lower_bigint.zed:177`); (2) Wire `stage1_driver -> arm64_full`, add direct-reg lowering (`arm64_full/lower_alu.zed`), `cmp+b.cond` fusion (`lower_step.zed:240`), `ldr_d_reg` SIB, and out-of-line cold BigInt stubs (`arm64_full/lower_bigint.zed:176`, `regalloc.zed:121`). | **Fixes 10/13 WASI OOM traps + ~50–200× WASI speedup + ~4–6× ARM64 speedup** | All WASI & ARM64 targets |
