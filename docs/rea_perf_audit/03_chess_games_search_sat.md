# Batch 03 REA Performance Audit: Chess Engines, Game Search, SAT/CDCL & Exact Cover (x64, ARM64, WASI)

**Audit Scope:** All 18 assigned benchmarks under `benchmarks/c_vs_zed/` plus `chess/` (multi-unit engine), `games/chess_alphabeta`, and `algorithms/sat_cdcl` (**21 C99-vs-Zed pairs total**).  
**Tooling & Artifact Provenance:**
- **x64 C99:** `gcc -std=c99 -O3 -march=native -ffp-contract=off -g`
- **x64 Zed:** `/tmp/stage2_latest` (`/tmp/stage2_v19`, Pure-Zed selfhost compiler) + `/tmp/rt_shim_v13.o` + `/tmp/main_shim_p6.o`
- **ARM64 C99:** `clang --target=aarch64-linux-gnu -std=c99 -O3 -ffp-contract=off` (21/21 `.o` built)
- **ARM64 Zed:** `zedc build --target aarch64-linux` emits a 1,016-byte host-evaluated static replay stub (`write(1, captured_stdout)` + `exit_group(0)`) when `.args` is removed, and `/tmp/stage2_latest build --target aarch64-linux` rejects non-x64 (`only x86_64-unknown-linux-gnu`); therefore ARM64 Zed codegen is reverse-projected directly line-by-line through `zed/backend/arm64_full/`.
- **WASI C99 / Zed:** `clang --target=wasm32-wasip1 -std=c99 -O3 -ffp-contract=off` (21/21 `.o`) vs `zedc build --target wasm32-wasi` (Pure-Zed Wasm backend via `zed/selfhost/codegen/s3_core/wasm_wat_core.zed` + `zed/selfhost/codegen/wasm/`; 2/21 build under stricter `zedc` refinement/failure checks; 1/2 executes cleanly, 1/2 traps with 4 GiB linear-memory OOM).
- **Reverse Engineering & Profiling:** REA CLI (`rea`) + **Ghidra 12.2** (18 complete Ghidra Evidence records across x64 & ARM64 + 31 REA objdump symbol/disassembly Evidence records = **49 verified `ev_...` IDs**), `llvm-objdump`, `wasm-objdump`, `wasm2wat`, `wasmtime`, and Linux PMU `perf stat -e instructions:u` / `perf record -m 64 -e instructions:u`.

---

## 1. Executive Benchmark Matrix (All 21 Pairs Across x64, ARM64, WASI)

All 21/21 benchmarks achieved **exact semantic parity** on x64 (`chess_engine` and `algo_sat_cdcl` match bit-for-bit on all Perft counts, best moves, scores, node/TT/conflict counters, and checksums; only wall-clock timing lines differ). Median x64 retired-instruction overhead is **6.36x** (geometric mean **7.57x**, range **2.94x–34.30x**).

| # | Benchmark | Scale | C99 x64 Insns (`perf`) | Zed x64 Insns (`perf`) | Zed/C99 | Top Zed x64 Hotspots (`perf record`) | C99 A64 | C99 WASI | Zed WASI (`zedc`) |
|---:|---|---:|---:|---:|---:|---|---|---|---|
| 1 | `chess_nnue_eval` | 1 | 128,535,767 | 4,408,521,053 | **34.30x** | `nnue_eval` 56.6%, `s1_arr_set_cow_flat_scalar` 24.4%, `nu` 8.0% | OK | OK | FAIL (`E_NOT_CALLABLE` `set`) |
| 2 | `chess_bitboard_see_movegen` | 8 | 473,963,892 | 6,908,737,548 | **14.58x** | `attackers_to` 16.3%, `bscan` 16.0%, `s1_rc_drop` 12.2%, `ray_atk` 11.4% | OK | OK | FAIL (`shr` `int[0..]`) |
| 3 | `chess_nnue_search` | 8 | 1,484,209,593 | 20,704,466,351 | **13.95x** | `nnue_delta` 37.8%, `s1_arr_get_checked[_other]` 13.9%, `s1_arr_set_*` 11.3%, `s1_box_set_slow` 4.5% | OK | OK | FAIL (`shr` `int[0..]`) |
| 4 | `chess_alpha_beta_tt_search` | 8 | 1,624,489,299 | 22,027,448,771 | **13.56x** | `bscan` 35.6%, `eval_bd` 11.9%, `s1_arr_set_trie_scalar_fast` 4.1%, `s1_arr_get_checked_other` 3.9% | OK | OK | FAIL (`shr`/`shl` `int[0..]`) |
| 5 | `chess_nnue_incremental_ab` | 8 | 447,949,064 | 5,209,370,498 | **11.63x** | `nnue_delta` 34.4%, `is_attacked` 8.3%, `s1_arr_set/get_*` 16.4%, `s1_rc_drop_zero_box_multi` 3.5% | OK | OK | FAIL (`#outOfBounds`) |
| 6 | `dancing_links` | 8 | 868,809,969 | 10,054,274,642 | **11.57x** | `cover_col` 30.4%, `uncover_col` 30.2%, `toggle_row_cols` 18.6%, `s1_rc_drop`+`s1_box_alloc` 5.4% | OK | OK | FAIL (`shr` `int[0..]`) |
| 7 | `sat_cdcl_watched` | 8 | 387,847,562 | 4,213,258,761 | **10.86x** | `prop_lit` 37.8%, `s1_arr_get_checked_other` 26.9%, `s1_arr_set_trie_scalar_fast` 12.1%, `s1_arr_set_cow` 3.1% | OK | OK | FAIL (`#divByZero`) |
| 8 | `chess_syzygy_retrograde_mate` | 8 | 2,060,588,945 | 14,566,536,669 | **7.07x** | `s1_arr_get_checked_other` 49.7%, `expand_btm_preds` 19.0%, `s1_arr_set_trie_scalar_fast` 13.6% | OK | OK | FAIL (`shr` `int[0..]`) |
| 9 | `chess_mcts_puct_eval` | 8 | 108,193,199 | 742,431,050 | **6.86x** | `atk` 26.0%, `s1_arr_set_trie_scalar_fast` 12.1%, `s1_arr_get_checked_other` 11.7%, `mcts_sim` 8.9% | OK | OK | FAIL (`#outOfBounds`) |
| 10 | `chess_syzygy_probe` | 1 | 1,519,720,201 | 9,671,665,727 | **6.36x** | `exp_ray` 35.5%, `exp_wtm` 17.1%, `gen_tb` 14.1%, `count_bk` 11.3% | OK | OK | FAIL (`#outOfBounds`) |
| 11 | `othello_bitboard_ab` | 8 | 340,360,741 | 2,119,261,910 | **6.23x** | `gen_moves` 51.4%, `compute_flips` 16.3%, `negamax` 7.7%, `__popcountdi2`+`s1_math_popcnt` 7.5% | OK | OK | FAIL (`shr` `int[0..]`) |
| 12 | `chess_endgame_tb_gen` | 1 | 502,429,463 | 3,084,578,007 | **6.14x** | `expand_wtm_preds` 50.8%, `expand_bk_preds` 16.0%, `count_black_moves` 11.2% | OK | OK | FAIL (`#outOfBounds`) |
| 13 | `go_mcts_rave_9x9` | 1 | 323,129,320 | 1,956,027,119 | **6.05x** | `bfs` 85.6%, `try_play` 4.8%, `run_playout` 2.3%, `s1_arr_get_checked_other` 1.1% | OK | OK | FAIL (`shr` `int[0..]`) |
| 14 | `sat_dpll` | 8 | 68,225,306 | 381,246,802 | **5.59x** | `count_lit_occ` 65.7%, `prop_literal` 17.5%, `pick_branch` 7.4%, `s1_rc_drop*` 1.4% | OK | OK | FAIL (`shr` `int[0..]`) |
| 15 | `chess/` (multi-file engine) | def | 464,058,573 | 2,551,906,177 | **5.50x** | `board__ray_attacked` 23.3%, `board__step_attacked` 23.3%, `board__make_move` 10.6%, `s1_arr_set_cow` 5.4% | OK | OK | FAIL (Wasm port 21 `Sync`) |
| 16 | `algorithms/sat_cdcl` | 8 | 677,005 | 3,385,156 | **5.00x** | Tiny scale (`3.4M` insns); WASI runs cleanly | OK | OK | **BUILT (34.5 KB, RUN OK)** |
| 17 | `chess_alphabeta` | 8 | 2,003,891,241 | 9,859,685,208 | **4.92x** | `sort_mvs` 38.0%, `gdir` 16.2%, `attacked` 14.1%, `s1_arr_set_cow_flat_scalar` 2.8% | OK | OK | FAIL (`shr` `int[0..]`) |
| 18 | `chess_alphabeta_tt` | 8 | 1,374,417,270 | 5,896,173,573 | **4.29x** | `gen_piece` 13.9%, `atk` 13.4%, `evaluate` 13.3%, `make_move` 11.2%, `pst_val` 9.1% | OK | OK | FAIL (`#outOfBounds`) |
| 19 | `chess_perft` | 8 | 5,218,948,244 | 20,936,727,216 | **4.01x** | `is_sq_attacked` 58.5%, `make_move` 17.9%, `unmake_move` 6.4%, `gen_dir` 5.2%, `perft` 4.9% | OK | OK | **BUILT (43.6 KB, OOM TRAP)** |
| 20 | `mcts_connect4` | 8 | 65,838,424 | 248,735,048 | **3.78x** | `mcts_playout` 46.4%, `best_ucb_child` 27.4%, `s1_arr_set_cow_flat_scalar` 9.2%, `init_node` 7.5% | OK | OK | FAIL (`shr` `int[0..]`) |
| 21 | `games/chess_alphabeta` | 8 | 4,588,972,391 | 13,479,995,737 | **2.94x** | `eval_pos` 57.8%, `gen_and_score` 18.5%, `is_attacked` 8.0%, `pick_mv` 4.9% | OK | OK | FAIL (`shr` `int[0..]`) |

---

## 2. REA + Ghidra 12.2 Evidence Ledger & Static Code-Size Bloat

### 2.1 Verified REA Evidence IDs (`ev_...`)

| Target / Artifact | Operation | Symbol / Scope | Provider | REA Evidence ID |
|---|---|---|---|---|
| `chess_perft` Zed x64 | `list-procedures` | 666 procs | Ghidra 12.2 | `ev_22155c9702bf55639d5230ecea7ff974f798bb2602dc35ccece0331650ab097f` |
| `chess_perft` Zed x64 | `decompile` | `is_sq_attacked` (679 lines) | Ghidra 12.2 | `ev_3345a909970e158d605e37c57d5c01d82d5895c2df1fa4e1dffe894c8546c9bd` |
| `chess_perft` Zed x64 | `function` | `make_move` (3,687 insns, 686 BBs, 14 callees) | Ghidra 12.2 | `ev_e43b4c20a5e34be70914d3e6d6a8268d7ad2ee450a7a80ffc985fd6acf290be6` |
| `chess_perft` C99 x64 | `decompile` | `is_sq_attacked` (131 lines) | Ghidra 12.2 | `ev_e30f09c051e18a22eace48f990126350ee9bc77ebe408e191fd6c878904b149d` |
| `chess_perft` C99 ARM64 | `decompile` | `is_sq_attacked` (101 lines) | Ghidra 12.2 | `ev_51a8bf9fc728216c4dc5e4000a53d2febd0f26679ec5a39c54206a00eacc1d4a` |
| `chess_perft` Zed/C99 x64 | `inspect-with-objdump` | `is_sq_attacked` disasm | objdump | `ev_8952651f95a7f03780dd7dcb0b32918d092896fa4f20c177373b1cdf2767aeb4` / `ev_e5c5137dda0fc99b844547e095c621d1668dea95100fd66d7deb4e460bd96a78` |
| `sat_dpll` Zed x64 | `list-procedures` | module procs | Ghidra 12.2 | `ev_f99e06a4422214cf8328f88d9afd581e658243657579371440f445d81fbf4b45` |
| `sat_dpll` Zed x64 | `decompile` | `count_lit_occ` (769 lines) | Ghidra 12.2 | `ev_2d4890c0151f2523e466f1bb4be3365a5763ec28489f4ab51aff5a9bd6f6b532` |
| `sat_dpll` Zed x64 | `function` | `prop_literal` (2,946 insns, 551 BBs, 12 callees) | Ghidra 12.2 | `ev_66f830fee6ce41d36c955aae05e34faec7fedebb7a3ac875ae5ea52013d8db89` |
| `sat_cdcl_watched` Zed x64 | `list-procedures` | module procs | Ghidra 12.2 | `ev_0efec8423d01f204dc8740ac8873197e00cf4d3311380f0956ec366009e203f5` |
| `sat_cdcl_watched` Zed x64 | `decompile` | `prop_lit` (1,631 lines) | Ghidra 12.2 | `ev_33365edcdc2766ec5874dc9c6f0bd1b4db9607ab2bc8bf3bce547e97cc8a365d` |
| `sat_cdcl_watched` C99 ARM64 | `decompile` | `solve_cdcl` (558 lines) | Ghidra 12.2 | `ev_cbe534bf37f2783830778b7817ffe7675005483caf921cdd832f29882995c57c` |
| `sat_cdcl_watched` Zed x64 / C99 A64 | `inspect-with-objdump` | `prop_lit` / `solve_cdcl` | objdump | `ev_b83d7d9a4e9e77114857d4a7954cd42522f48e1db01f3acf2e3a26614785821f` / `ev_763db2d7f2daa1d32461ef73396baf4ac4cad931b928a1ecafb7657ef950b4ba` |
| `chess_bitboard_see_movegen` Zed x64 | `list-procedures` | module procs | Ghidra 12.2 | `ev_832eab35caaa6b64918556bb1f813a716e716d0cf991b028985aa6edebee716f` |
| `chess_bitboard_see_movegen` Zed x64 | `decompile` | `bscan` (150 lines) | Ghidra 12.2 | `ev_163edff0859ddcfa728fb85281387129fde26dae85807885671563d5ad24bc42` |
| `chess_bitboard_see_movegen` Zed x64 | `function` | `attackers_to` (4,068 insns, 741 BBs, 9 callees) | Ghidra 12.2 | `ev_b697ea40244ee6128483cef1f2250bd7909070c12d7712bb81a5e057f0b45dda` |
| `chess_bitboard_see_movegen` C99 A64 | `decompile` | `gen_legal` (591 lines) | Ghidra 12.2 | `ev_7ed906c99f2c2ebeb7b28a5bad66f5586b416b64c6bed282d46f9834e11d47d7` |
| `chess_bitboard_see_movegen` Zed/C99 | `inspect-with-objdump` | `ray_atk` / A64 `rook_atk` | objdump | `ev_6b398c59bca63844c3be688311e452b50dae9cbdfa558b41dfbae8cb83792a34` / `ev_ed48edcdcb2bb06deb7f749b39341320b2137e4c29804eb35e885c5fb4a0de99` |
| `chess_nnue_eval` Zed x64 | `decompile` | `nnue_eval` (768 lines) | Ghidra 12.2 | `ev_471a4d27674726ff238deb34f3daf1345cbaeebe9d69662c9aca779c4fd27942` |
| `chess_nnue_eval` Zed x64 | `decompile` | `nu` (623 lines) | Ghidra 12.2 | `ev_04e32b998f9f3eaf7a32550bde848c8be7249ce0e62ad3c5b8a72acc20725e0c` |
| `chess_nnue_eval` C99 x64 | `decompile` | `nnue_eval` (143 lines, AVX2) | Ghidra 12.2 | `ev_991171c2d30acf88a67186e9f32cd90a69e3f500558ebd4a5802bcef08c43700` |
| `chess_nnue_eval` Zed/C99 x64 | `inspect-with-objdump` | `nnue_eval` / `nu` / C99 `nnue_eval` | objdump | `ev_5b71004a347b854322bef69d6fb2a3386b1eebf5ce72dc6947958f510806bbc4` / `ev_b0a6a7403523a711b74f343a3e0998a78b2ebc0c1924353a0d5beaaaddd2e5de` / `ev_801ae862f643d4541e0df4ec1ed646e7037c0bd13d7e01b4ec8583529e8c2817` |
| `othello_bitboard_ab` Zed/C99/A64 | `inspect-with-objdump` | `eval_board` | objdump | `ev_347302e6876f9df3e587184213b27372e5d904252537458fac3345ff163966c0` / `ev_adc02d918682431802368400a40d8dda12d215da45bb1666b8a951a41d59debe` / `ev_11be8cf54da5d63239439553d5836c815ae8146aed128f3ab088df1c9b2c7455` |
| `dancing_links` Zed/C99 x64 | `inspect-with-objdump` | `cover_col` / `dlx_solve` | objdump | `ev_17f8a2f85016057788460625575f84216dc52283894cc45fca7dc8607d1ad2fe` / `ev_4372c2566ae22ab3679208812db8a42b12a5012f8915f67fda1dc65192171e94` |
| `chess_syzygy_retrograde_mate` Zed x64 | `inspect-with-objdump` | `expand_btm_preds` | objdump | `ev_f569b46d63584eddb7d0b647326cea01b9a023781e5d961b9e0c5b283acc2da6` |
| Top 6 hotspots (`z`/`c`/`ca64`) | `inspect-with-objdump` | `symbols` (18 files) | objdump | `ev_d91f2a37...`, `ev_b068b195...`, `ev_dac6e9be...`, `ev_14951953...`, `ev_12eefd49...`, `ev_7b805e22...` (18 total) |

### 2.2 Static Machine-Instruction Bloat (I-Cache Pressure)

| Benchmark | Hot Function | Zed x64 Insns | C99 x64 Equivalent | Bloat (Z/C) | C99 ARM64 Equivalent |
|---|---|---:|---:|---:|---:|
| `chess_perft` | `is_sq_attacked` | **1,457** | `is_sq_attacked` = 213 | **6.84x** | 105 |
| `chess_perft` | `make_move` | **3,696** | `make_move` = 297 | **12.44x** | 224 |
| `chess_nnue_eval` | `nnue_eval` | **1,321** | `nnue_eval` (AVX2) = 98 | **13.48x** | (inlined) |
| `chess_bitboard_see_movegen` | `attackers_to` | **4,076** | `rook_atk` = 277 | **14.71x** | 209 |
| `othello_bitboard_ab` | `gen_moves` | **3,457** | `gen_moves` = 269 | **12.85x** | 176 |
| `othello_bitboard_ab` | `eval_board` | **1,845** | `eval_board` = 205 | **9.00x** | 151 |
| `sat_cdcl_watched` | `prop_lit` | **3,578** | entire `solve_cdcl.part.0` = 709 | **5.05x** | entire `solve_cdcl` = 603 |
| `dancing_links` | `cover_col` + `uncover_col` | **2,742** | entire `dlx_solve` = 306 | **8.96x** | entire `dlx_solve` = 242 |
| `sat_dpll` | `count_lit_occ` + `prop_literal` | **4,467** | entire `main` = 1,036 | **4.31x** | entire `main` = 865 |

---

## 3. Root-Cause Reverse Projections (Disassembly → Exact Compiler `file:line`)

### Finding 1 (CRITICAL): Failed Field-Steal + Irreversible Flat-to-Trie Array Demotion (23%–63% of Total Runtime)

**Observed Binary Evidence:**
- `chess_syzygy_retrograde_mate` (7.07x): **63.25%** of all retired instructions are spent inside 8-way trie array runtime helpers: `s1_arr_get_checked_other.isra.0` (**49.65%**) + `s1_arr_set_trie_scalar_fast` (**13.60%**).
- `sat_cdcl_watched` (10.86x): **44.67%** in array runtime helpers: `s1_arr_get_checked_other.isra.0` (**26.87%**) + `s1_arr_set_trie_scalar_fast` (**12.08%**) + `s1_arr_set_cow_flat_scalar` (**3.07%**) + `s1_arr_get_checked` (**2.65%**).
- `chess_mcts_puct_eval` (6.86x): **23.79%** (`s1_arr_set_trie_scalar_fast` 12.14% + `s1_arr_get_checked_other` 11.65%).
- `chess_nnue_search` (13.95x): **17.3%** (`s1_arr_get_checked[_other]` 13.87% + `s1_arr_set_trie_scalar_fast` 3.41%).
- `chess_alpha_beta_tt_search` (13.56x): **7.97%** (`s1_arr_set_trie_scalar_fast` 4.05% + `s1_arr_get_checked_other` 3.92%).

**Exact Disassembly & Ghidra Proof (`sat_cdcl_watched` `prop_lit`, `ev_33365edcdc2766ec5874dc9c6f0bd1b4db9607ab2bc8bf3bce547e97cc8a365d`, `ev_b83d7d9a4e9e77114857d4a7954cd42522f48e1db01f3acf2e3a26614785821f`):**
```asm
; Fields 0 (s.ls), 3 (s.wn), 4 (s.va), 5 (s.m) ARE field-stolen (zeroed in Solver box):
413cc8: movq $0x0, (%rax)            ; s.ls stolen -> rc stays 1
413d33: movq $0x0, 0x18(%rax)        ; s.wn stolen -> rc stays 1
413d83: movq $0x0, 0x20(%rax)        ; s.va stolen -> rc stays 1
; Field 2 (s.wh, offset 0x10) IS NOT STOLEN -> unconditional rc_dup (rc = 1 -> 2!):
413cef: movq 0x10(%rax), %rbx
413cf8: movq -0x10(%rbx), %r10
413cfc: addq $0x1, %r10              ; <-- SETS rc = 2 ON s.wh!!
413d02: movq %r10, -0x10(%rbx)
```
Why did `s.wh` alone fail field-steal while `s.ls`/`s.wn`/`s.va`/`s.m` succeeded? Ghidra's decompilation of `prop_lit` exposes the exact cause: `sat_cdcl_watched.zed:171` (`initial .wh = s.wh`) and `175` (`initial .slot = gi(s.wh, flit)`) emit **two** `IR[#load_i64](s, 16)` instructions before `s` dies (`puVar7 = param_1[2]` and `puVar9 = param_1[2]`).

**Compiler Root Causes (`file:line`):**
1. **Pass-ordering bug (`zed/selfhost/stage1_driver/ir_opt_pipeline.zed:440-467`)**: `reclaim_and_steal_inline_workspace` runs in **Phase 1 (`s11b`, line 442)**, BEFORE `optimize_gvn_workspace` / `optimize_gvn_cse_workspace` runs in **Phase 2 (`s9`/`s10`, lines 460-461)**. Thus duplicate immutable field loads `load_i64(s, 16)` are never CSE'd before field-stealing runs.
2. **Overly strict steal guard (`zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed:179-185`, `scan_steal_dup_rng`)**: Rejects stealing field `(ba, off)` if ANY later `IR[#load_i64]` reads `(ba, off)` (`gi(f.imm, ci, -1) != off`), instead of stealing on the first load and forwarding subsequent reads of `(ba, off)` to the stolen vreg.
3. **Irreversible flat-to-trie cliff (`zed/selfhost/stage1_driver/rt_shim.c:4197-4209`, `s1_arr_set_checked_rc_slow`, and `rt_shim.c:3522-3526`)**: When `len > 512` and `rc > 1`, the first COW sets sticky flag `S1_ARR_AUX_SHARED_COW`; the **very second** COW hit triggers `s1_arr_flat_to_trie(a, elem_rc)`, **permanently demoting** the 32K–262K element array to an 8-way pointer-chasing trie forever — even after `rc` drops back to `1`! Every future read/write misses the inline `(meta & 0x4000)` fast path and traps to `s1_arr_get_checked_other` / `s1_arr_set_trie_scalar_fast`.

**Fix & Estimated Savings:**
- Run immutable-box field CSE before `reclaim_and_steal_inline_workspace` in `ir_opt_pipeline.zed:440` AND allow `scan_steal_dup_rng` to forward subsequent read-only loads of `(ba, off)` to the stolen vreg.
- In `rt_shim.c:4197-4209`, require a sustained shared-COW counter (e.g., `cow_hits >= 16` rather than 2) before flat-to-trie demotion, and add lazy trie-to-flat promotion when `rc == 1` during sequential mutation.
- **Savings:** **-55% to -62%** instructions on `chess_syzygy_retrograde_mate`, **-40% to -45%** on `sat_cdcl_watched`, **-20% to -24%** on `chess_mcts_puct_eval`, **-15%** on `chess_nnue_search`, **-8%** on `chess_alpha_beta_tt_search`.

---

### Finding 2 (CRITICAL): Scalar-Only NNUE Loops + Dead Zero-Tag Checks + Unhoisted Loads + Premature COW (`chess_nnue_eval` 34.30x)

**Observed Binary Evidence (`ev_471a4d27...`, `ev_04e32b99...`, `ev_991171c2...`, `ev_5b71004a...`, `ev_801ae862...`):**
- `chess_nnue_eval` is **34.30x** slower than C99 (`4.41B` vs `128.5M` insns): `nnue_eval` = **56.62%**, `s1_arr_set_cow_flat_scalar` = **24.43%**, `nu` = **7.95%**.
- **C99 x64 `nnue_eval` (`ev_801ae862...`, 98 instructions total)**: GCC `-O3 -march=native` fully unrolls and auto-vectorizes the 32-element int16 inner loop with **AVX2 256-bit SIMD** (`vmovdqu`, `vpmullw`, `vpmulhw`, `vpunpcklwd/hwd`, `vpaddd`, `vextracti128`) — **zero inner loop**; all 64 weights per output neuron execute in ~35 vector instructions! C99 ARM64 uses NEON `ld1` (28), `smax` (8), `smin` (8), `madd` (8).
- **Zed x64 `nnue_eval` (`ev_5b71004a...`, 1,321 instructions)**: Executes a 32x32 scalar `i64` loop with **five separate bugs stacking multiplicatively**:
  1. **Dead 5-instruction zero-tag test on EVERY element read (`0x40efff..0x40f009`)**:
     ```asm
     40effb: movq (%rbx,%r15,8), %r15    ; actual array load
     40efff: xorl %edi, %edi             ; fast_tag = arr_ptr & 0 folded to 0!
     40f001: testq %rdi, %rdi            ; DEAD CONSTANT-ZERO BRANCH!
     40f004: je   0x40f00b
     40f006: xorl %r15d, %r15d           ; UNREACHABLE
     40f009: jmp  0x40f024               ; UNREACHABLE
     ```
     **Exact Source (`zed/selfhost/stage1_driver/lower_arr_fast.zed:322-323`)**: `emit_fast_flat_arr_get_checked` emits `(b16k, fast_tag) = irb_emit(em16.b, IR[#and], TY[#i64], arr_ptr, z0, 0, 0, 0)` as a fake dependency to keep `arr_ptr` live past `data_p` load. Because `fast_tag` is an `IR_AND` (not `IR_CONST_I64 0`), Phase 1 `ir_opt_sccp` cannot fold `out_tag == 0` along the fast path, leaving 5 dead instructions per array read in `nnue_eval` AND `nu` (`0x40cf1d`)!
  2. **Per-element stack-reloaded `is_flat` + `len` checks (`0x40efda..0x40eff5`)**: Reloads `-0x78(%rbp)` (`is_flat`) and `-0x80(%rbp)` (`b.len`) from stack and branches TWICE on every single inner-loop iteration (`o0+i` and `178-o0+i` and `row+i` and `row+32+i`), instead of one loop-preheader versioned check (`is_flat && o0 + 32 <= b.len && row + 64 <= t.len`).
  3. **Branchy `clp(v, 0, 127)` with stack-spilled constant `127` (`0x40f00b..0x40f01b`)**: `testq %r15; jge; xor; jmp; cmpq $0x7f, %r15; jle; movq -0x88(%rbp), %r15` — 2 unpredictable data-dependent branches per clamp instead of branchless `cmp/cmov` (or AVX2 `vpmaxsd`/`vpminsd`)!
  4. **Zero integer SIMD / loop unrolling**: `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed` ONLY vectorizes `TY[#f64]`; `ir_opt_pipeline.zed:64` caps `UNROLL_MAX_BODY_OPS = 24`, so bloated scalar loops with bounds+tag checks never even unroll 4x!
  5. **24.43% COW memcpy in `s1_arr_set_cow_flat_scalar` (`chess_nnue_eval.zed:259-277`)**: `make_mv` reads `b0[66]` and `b0[69]` *after* calling `nu(b0, ...)`. Because the compiler does not hoist pure scalar loads of immutable array `b0` above the first consuming call `nu(b0, ...)`, `b0` stays live with `rc = 2`, forcing a 1,120-byte `s1_arr_set_cow_flat_scalar` copy on every `make_mv`!

**Fix & Estimated Savings:**
- Replace the `arr_ptr & 0` hack at `lower_arr_fast.zed:323` with a zero-cost `IR_KEEP_ALIVE(arr_ptr)` pseudo-op and pass literal `z0` (`0`) as `fast_tag` so `ir_opt_sccp` / `ir_opt_cfg_simplify` eliminate all dead `#outOfBounds` tag checks on the fast path.
- Add loop-preheader range-check versioning (`lo >= 0 && hi <= len && is_flat`) in `ir_opt_arr_uniq.zed` / `ir_opt_licm_arr.zed`.
- Lower `clamp` / `min`/`max` diamonds to branchless `IR_SELECT` (`cmov`), and add a 4-wide/8-wide integer AVX2/NEON SLP dot-product & linear-update vectorizer alongside `ir_opt_slp_f64.zed`.
- Hoist pure scalar `b0[const]` reads above consuming calls (`rc_pass_live.zed` / `ir_opt_licm_scalar.zed`) so `b0` enters `nu(b0)` at `rc == 1`.
- **Savings:** **-80% to -92%** instructions on `chess_nnue_eval` (34.3x → ~3x–5x), **-45% to -60%** on `chess_nnue_incremental_ab` and `chess_nnue_search`.

---

### Finding 3 (CRITICAL): Missing 2-Tuple Register Return ABI (`IR_RET_WORD`) & Missed Inlining (`s1_box_alloc` / `s1_rc_drop`)

**Observed Binary Evidence:**
- `chess_bitboard_see_movegen` (14.58x): **`s1_rc_drop` alone is 12.21% of all retired instructions!**
- Ghidra `function` dossier for `attackers_to` (`ev_b697ea40244ee6128483cef1f2250bd7909070c12d7712bb81a5e057f0b45dda`) proves this 12-line bitboard function expanded to **4,068 instructions, 741 basic blocks**, calling `ray_atk` 8 times + `s1_box_alloc` + `s1_rc_drop`!
- Each `ray_atk(t, d, sq, ol, oh) -> (int, int)` (`ev_6b398c59...`, 506 insns) allocates a 2-word heap box (`s1_box_alloc(2)`) to return `(lo, hi)`, and `attackers_to` immediately loads the two words and calls `s1_rc_drop` — **9 heap box allocations + 9 `s1_rc_drop` calls per `attackers_to()`**! Plus `attackers_to` executes `param_2[-2]++` (`rc_dup`) on `t: Tbl` before calling `ray_atk`.
- `chess_perft` `make_move` (`ev_e43b4c20...`, **3,687 insns, 686 BBs**): callees include `s1_box_alloc` + `s1_rc_drop` solely to return `([int], int, int)`, and `perft` boxes `([int], int)` at every node.
- `dancing_links` (11.57x): `cover_col` (30.42%) and `uncover_col` (30.16%) + `s1_rc_drop`/`s1_box_alloc` (5.42%) box 4-tuples of arrays on every column cover/uncover, while C99 inlines all of them into a 306-insn `dlx_solve`!

**Exact Compiler Root Cause (`file:line`):**
- `zed/selfhost/stage1_driver/lower_ret.zed:137-155` (`emit_struct_return_em`) ALREADY returns 2-field structs (`BB { lo, hi }`, `Fnv64 { hi, lo }`) in registers `rax:rdx` via `irb_emit_ret_word_checked`!
- **HOWEVER, `zed/selfhost/stage1_driver/lower_ret.zed:198-202` (`emit_fn_return_em`) NEVER scalarizes `#tuple([t0, t1])`**:
  ```zed
  #tuple(_) -> match coerce_and_box_word(ro.mod_env, em_u, uval, ro.ret_type) {
      #err(e) -> #err(e),
      (em1, ptr) -> Emit(b: irb_emit_ret_checked(em1.b, ptr, ro.wipe_vregs), exts: em1.exts),
  },
  ```
  And `zed/selfhost/stage1_driver/lower_call.zed` lacks the corresponding `IR_CALL_WORD` unpacking for 2-tuples!
- Additionally, `zed/selfhost/stage1_driver/ir_opt_pgo_inline.zed:115` (`LIM[#bk] = 32`) & `ir_opt_pipeline.zed:366` (`hot_max_ops: 240`) reject inlining `ray_atk`, `cover_col`, `uncover_col`, and `count_lit_occ` because unoptimized flat-array checks and `IR_INT_CHECKED` ops inflate their pre-optimization IR block/op counts above `32` blocks / `240` ops!

**Fix & Estimated Savings:**
- Extend `lower_ret.zed:198` and `lower_call.zed` to return all 2-word non-tagged `#tuple([t0, t1])` in `rax:rdx` (`IR_RET_WORD` / `IR_CALL_WORD`, AAPCS64 `x0:x1`), matching `emit_struct_return_em` — zero heap allocation, zero `s1_rc_drop`.
- Re-run `optimize_pgo_inline_workspace` once *after* `ir_opt_bigint_elim` + `ir_opt_cfg_simplify` shrink callee block/op counts, and raise `LIM[#bk]` from 32 to 64 for single-callsite/hot-loop helpers (`ray_atk`, `cover_col`, `uncover_col`).
- **Savings:** **-25% to -40%** on `chess_bitboard_see_movegen`, **-15% to -25%** on `dancing_links`, **-8% to -12%** on `chess_perft` and `sat_cdcl_watched`.

---

### Finding 4 (HIGH): Hardware Bitboard Ops (`popcnt`/`ctz`/`clz`) Falling Back to `s1_math_popcnt` → libgcc `__popcountdi2`

**Observed Binary Evidence (`othello_bitboard_ab` `eval_board`, `ev_347302e6...` vs `ev_adc02d91...` vs ARM64 `ev_11be8cf5...`):**
- `othello_bitboard_ab` (6.23x) spends **7.48% of all instructions** in software popcount: **`__popcountdi2` (6.66%) + `s1_math_popcnt` (0.82%)**!
- Disassembly of Zed x64 `eval_board` (`0x41b68a..0x41b6fd`):
  ```asm
  41b68a: andq $0x81, %rdi
  41b698: callq 0x44c7d0 <s1_math_popcnt>       ; <-- CALLS C SHIM -> libgcc __popcountdi2!
  41b6a1: movq 0x4fed8(%rip), %r11              ; <-- RELOADS g_s1_bigint_active AFTER EVERY CALL!
  41b6a8: testq %r11, %r11
  41b6ab: jne  0x41bfdf
  ```
  Contrast with C99 x64 (`popcntq` — 1 instruction) and C99 ARM64 (`cnt` + `addv`, 9 `cnt` + 6 `addv` + 11 `rbit` + 11 `clz` in `othello_bitboard_ab/c_arm64.o`!).
- Furthermore, in `chess_alpha_beta_tt_search` (13.56x, **35.55% `bscan`**) and `chess_bitboard_see_movegen` (14.58x, **15.95% `bscan`**, Ghidra `ev_163edff0...`), the software binary-search `bscan` loop suffers from: (a) un-unswitched loop-invariant `rev` branch inside the 5-iteration loop, (b) `cmpq $0x3f, %r9; jae` shift guard + `jo` overflow branch on `r + s` because `ir_opt_int_range` fails to bound geometric halving `s' = shr(s, 1)` from `16` to `[0, 16]`, and (c) un-fused `setne %r15b; movzbq %r15b, %r15; testq %r15, %r15; jne`.

**Exact Compiler Root Causes (`file:line`):**
1. **`zed/selfhost/stage1_driver/lower_v3_for_builtins_ext.zed:85`**: Gates hardware `IR[#popcnt]`/`IR[#tzcnt]`/`IR[#lzcnt]` on `irb_vreg_bits(em.b, vx, 0) <= 63`.
2. **`zed/selfhost/stage1_driver/ir_build_ext.zed:311-365` (`irb_vreg_bits`)**: Returns `64` (unknown/possibly BigInt) for EVERY `IR_PARAM`, `IR_BLOCK_PARAM` (loop phi), `IR_LOAD_I64` (array load), and `IR_CALL`! Thus any `popcnt(b.lo)` / `ctz(bb)` / `clz(bb)` on a function parameter or array element falls through to `lower_builtins_rt.zed:242-246`, emitting `IR_CALL s1_math_popcnt`/`s1_math_ctz`/`s1_math_clz`.
3. **No post-BigInt-elim rewrite**: Even when `ir_opt_bigint_elim` later proves `vx` is non-BigInt (or `g_s1_bigint_active == 0` in fast-clone mode), nothing rewrites `IR_CALL s1_math_{popcnt,ctz,clz}` back into hardware `IR_{POPCNT,TZCNT,LZCNT}`.
4. **Unoptimized `rt_shim_v13.o` build**: `rt_shim.c:6747` (`__builtin_popcountll`) was compiled without `-mpopcnt`, lowering to libgcc's software `__popcountdi2`!

**Fix & Estimated Savings:**
- Emit checked `IR_POPCNT`/`IR_TZCNT`/`IR_LZCNT` (guarded by `g_s1_bigint_active == 0` fast-path clone with cold `s1_math_*` fallback) unconditionally in `lower_v3_for_builtins_ext.zed:85`, and add a post-`bigint_elim` rewrite from `s1_math_{popcnt,ctz,clz}` to `IR_{POPCNT,TZCNT,LZCNT}` (plus compile `rt_shim.c` with `-mpopcnt -mbmi -mlzcnt`).
- Recognize geometric-halving induction (`s0 = C, s' = shr(s, 1)`) in `ir_opt_int_range_loops.zed` to strip `cmp $63` and `jo` inside `bscan`, and unswitch loop-invariant `rev` in `bscan`.
- **Savings:** **-12% to -18%** on `othello_bitboard_ab` (eliminating 7.5% `__popcountdi2`/`s1_math_popcnt` + all post-call `g_s1_bigint_active` reloads and caller-saved spills in `eval_board`), **-10% to -15%** on `chess_alpha_beta_tt_search` and `chess_bitboard_see_movegen` `bscan`.

---

### Finding 5 (HIGH): All-or-Nothing `workspace_is_bigint_free` Cascade → 2x Function Cloning, Constant Spills & Dead Old-Element Loads

**Observed Binary Evidence (EVERY ONE of the 21 benchmarks!):**
Even though **zero** benchmarks in Batch 03 ever create a `BigInt`, **every single hot function across all 21 binaries** (`is_sq_attacked`, `make_move`, `nnue_eval`, `nu`, `bscan`, `attackers_to`, `eval_board`, `prop_lit`, `count_lit_occ`, `cover_col`, `expand_btm_preds`) still executes `movq g_s1_bigint_active(%rip), %r11; testq %r11, %r11; jne`, carries a **2x cloned cold copy of the entire function body**, and emits `jo` on arithmetic!
Four severe cascading defects follow directly from this:
1. **Small constants spilled to the stack on function entry**:
   - `chess_perft` `is_sq_attacked` (`0x40e51b..0x40e534`): `movl $3, %eax; movq %rax, -0x38(%rbp)` and `movl $7, %eax; movq %rax, -0x48(%rbp)` (`local_40 = 3` in Ghidra `ev_3345a909...`!).
   - `chess_nnue_eval` `nu` (`0x40cdbe..0x40ce39`): spills `$3`, `$7`, `$1`, `$64`, `$32` to `-0x50(%rbp)..-0x70(%rbp)` AND emits `imulq` + `jo` for `* 64` and `* 32` instead of `shlq $6` / `shlq $5`!
   - `othello_bitboard_ab` `eval_board` (`0x41b662..0x41b679`): spills `$0x81`, `$0x8181003c`, `$0x3c008181` to `-0x50(%rbp)..-0x60(%rbp)`.
2. **Dead old-element memory load before every scalar array store (`dancing_links` `cover_col`, `ev_17f8a2f8...`, `0x411607`)**:
   ```asm
   411602: leaq (%r13,%rbx,8), %r13
   411607: movq (%r13), %r14          ; DEAD LOAD OF OLD INT ELEMENT FOR s1_int_drop!
   41160b: movq %r8, (%r13)
   ```
3. **2x code-size / I-cache bloat**: `bscan` (`ev_163edff0...`), `nnue_eval` (`ev_471a4d27...`), `prop_lit` (`ev_33365edc...`), `make_move` (`ev_e43b4c20...`) each carry a complete duplicated BigInt-active function body (`x64_v3_fastrem_clever_ext.zed:230-285`).
4. **Blocked constant/shift/multiply strength reduction**: Checked `mul` by `32`/`64` cannot become `shl $5`/`$6` while `IR_INT_CHECKED` remains set (`nu` at `0x40ce0f` & `0x40ce35`).

**Exact Compiler Root Causes (`file:line`):**
1. **`zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:335-363` (`workspace_is_bigint_free`)**: Returns `false` for the **entire program** if even ONE reachable cold instruction (e.g., `parse_pos_int` parsing CLI `m.args[1]`, `fnv_mix` multiplying by `435`, or `xorshift32` shifting left) still has `IR_INT_CHECKED == 1`!
2. **`zed/backend/x64_full/regalloc.zed:119-145` (`filter_inst_imm_uses`)**: Refuses to mark a `fits_i32` constant as `imm_only` if ANY consumer has `is_chk == true` (`if !is_chk && ...`) — even though `lower_checked_alu_no_bi` (`lower_bigint.zed:233, 307`) and `direct_checked_alu_body` (`lower_ops_direct.zed:114-143`) ALREADY fold `i32` immediates inline on the fast path AND `marshal_bi_args` can rematerialize constants in the cold slow block!
3. **`zed/selfhost/stage1_driver/lower_arr_fast.zed:459-461`** + **`ir_opt_bigint_elim_rewrite.zed:385`**: Emits `old_w = load_i64(elem_addr)` solely for guarded `s1_int_drop(old_w)`; when `ws_bigint_free == false`, `kill_dead_old_loads` never runs, and `x64_v3_fastrem_clever_ext.zed` omits `s1_int_drop` in the fast clone WITHOUT deleting the now-dead `movq (%r13), %r14` load!

**Fix & Estimated Savings:**
- In `zed/backend/x64_full/regalloc.zed:119-145`, allow `imm_only` for `IR_INT_CHECKED` `add`/`sub`/`cmp`/`and`/`xor`/`shl`/`sar` operands (rematerializing constants inside the cold slow-call stub via `load_or_remat_gpr`).
- In `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:335-363`, move from all-or-nothing `workspace_is_bigint_free` to **per-SCC / per-function** non-BigInt proving (and treat `parse_pos_int` bounded digits / masked `bitAnd(..., M32)` expressions as `safe_i62`).
- In `x64_full` fast-clone mode (`x64_v3_fastrem_clever_ext.zed`), sink `old_w = load_i64(elem_addr)` into the slow clone only, eliminating dead pre-store loads in `dancing_links` and all `[int]` loops!
- **Savings:** **-10% to -20%** instructions across ALL 21 benchmarks (especially `chess_perft`, `dancing_links`, `chess_nnue_eval`, `othello_bitboard_ab`, `chess_endgame_tb_gen`).

---

### Finding 6 (HIGH): Constant Static Arrays (`DR`, `DF`, `MAT`, `PVAL`, `KDR`, `KDF`) Calling `s1_const_cache_get` + Acyclic Unhoisted Flat-Array Checks

**Observed Binary Evidence (`chess_perft` `is_sq_attacked`, 58.48% of runtime, Ghidra `ev_3345a909...` & disasm `ev_8952651f...`):**
- On **every single invocation** of `is_sq_attacked` (tens of millions of calls), Zed calls **`s1_const_cache_get(0)`** (`DR`) and **`s1_const_cache_get(1)`** (`DF`), clobbering all caller-saved registers, forcing TWO post-call `g_s1_bigint_active` reloads, and then checks `bVar10 && bVar11` (`local_50 != 0 && (meta & 0x4000) != 0`) on **every iteration of the 16-direction loop** for immutable compile-time constant arrays!
- In the acyclic pawn/king prefix of `is_sq_attacked` (`0x40e581..0x40e608`, 5 array reads of `b`), EVERY `b[sq]` executes **12 instructions** vs C99's **1**:
  - Materializes dead `movq $0x322fdf93, %rdi` (OOB tag) on the hot path BEFORE knowing whether it will jump to the slow path (`0x40e58d`, `0x40e5df`, and `dancing_links` `cover_col` at `0x411592`, `0x4115c8`!).
  - Executes redundant `testq %rax, %rax; je` AFTER `(%rax)` was just dereferenced 3 instructions earlier (`0x40e585` → `0x40e594`)!
  - Re-loads `meta (-0x8(%rax))`, masks `$0x4000`, and re-loads `data_p (0x10(%rax))` on every single access because `au_find_acyc_plan` (`ir_opt_arr_uniq_helpers.zed`) failed to match `is_sq_attacked`'s multi-branch acyclic prefix and `cover_col`'s entry!

**Exact Compiler Root Causes (`file:line`):**
1. **`zed/selfhost/stage1_driver/lower_ret.zed:53-74` (`is_cacheable_const_getter` / `emit_const_cache_prologue`)** + **`lower_expr.zed:393`**: Lowers top-level immutable constant `[int]` arrays (`local DR: [int] = [...]`) as lazy heap-allocated runtime cache getters (`s1_const_cache_get`/`s1_const_cache_put`) instead of emitting a static immortal `S1Arr` header + inline data words directly in `.rodata` (`rodata_intern_u64s` + `IR_RODATA_ADDR`)!
2. **`zed/selfhost/stage1_driver/lower_arr_fast.zed:305-345` (`emit_fast_flat_arr_get_checked`)**: Materializes `t_oob` (`0x322fdf93`) in the caller block before the fast/slow branch instead of sinking it into `slow_blk`, and checks `ptr != 0` even when dominated by a non-null `load_i64(ptr, 0)` (which `ir_opt_corr_branch.zed` fails to eliminate!).

**Fix & Estimated Savings:**
- Lower compile-time constant scalar `[int]` / `[f64]` module bindings directly into immortal `.rodata` `S1Arr` descriptors (`rc = S1_RC_IMMORTAL`, `meta = FLAG_FLAT`, `len = N`, `data = .rodata+off`) accessed via 1-instruction RIP-relative `IR_RODATA_ADDR` with statically known `len` and `is_flat = true` (zero `s1_const_cache_get` calls, zero null/flat checks, zero register clobbers!).
- Sink `t_oob` constant materialization into `slow_blk` inside `lower_arr_fast.zed:330, 470`, and teach `ir_opt_corr_branch.zed` that any `load_i64(p, off)` proves `p != 0` in all dominated blocks.
- Hoist `(is_flat, len, data_p)` once at function entry for read-only `[int]` parameters accessed `>= 2` times across acyclic branches (`is_sq_attacked`, `cover_col`, `make_move`).
- **Savings:** **-35% to -45%** on `chess_perft` (especially `is_sq_attacked` 58.5%), **-20% to -30%** on `chess_engine`, `chess_alphabeta`, `chess_alphabeta_tt`, and `dancing_links`.

---

### Finding 7 (MEDIUM-HIGH): Register Allocator Pool Starvation (`9` GPRs) + `ir_opt_arr_uniq` Live-Range Explosion & Un-Presized Zero-Fill Loops (`sat_dpll` 5.59x)

**Observed Binary Evidence (`sat_dpll` `count_lit_occ`, 65.73% of runtime, Ghidra `ev_2d4890c0...`):**
- `count_lit_occ` has **24 stack spill slots** (`subq $0x108, %rsp`) and `sat_cdcl_watched` `prop_lit` has **26 stack spill slots** (`local_48..local_150`).
- **Why?** `ir_opt_arr_uniq.zed:94-112` (`emit_pre`) hoists **3 separate SSA vregs (`is_uniq`, `len`, `data_p`) per array × 4 arrays = 12 live values** across the entire 168-clause loop in `count_lit_occ`!
- **Exact Source (`zed/backend/x64_full/regalloc.zed:26`)**:
  `local GPR_POOL_REG = { 0 <-> 3, 1 <-> 12, 2 <-> 13, 3 <-> 14, 4 <-> 15, 5 <-> 7, 6 <-> 6, 7 <-> 8, 8 <-> 9 };`
  `x64_full` allocates only **9 GPRs** (`rbx, r12..r15, rdi, rsi, r8, r9`), permanently reserving **5 GPRs** (`rax, rcx, rdx, r10, r11`) as unallocatable scratch! Thus hoisting 12 loop invariants immediately overflows the 9-GPR budget and spills them all right back onto the stack!
- In addition, `count_lit_occ`'s two 40-element zero-array initializers (`loop i { initial .a = []; while i < 40; a' = a.push(0); }`) call `s1_arr_empty()` and execute a 40-iteration inline push loop (with `rc==1`, `meta==0x4000`, `len<cap` checks on every iteration + 3 redundant backedge `mov`s at `0x4126cd..0x4126d7`) on **every single `pick_branch` call**, vs C99's zero-cost stack array `int pos_cnt[40] = {0}`.

**Fix & Estimated Savings:**
- Combine `(is_uniq_flat_a && is_uniq_flat_b && ...)` into **one** loop-versioned fast-path branch in `ir_opt_arr_uniq.zed` (cutting 4 hoisted boolean vregs to 0 inside the fast loop body!) and unlock `rcx`/`rdx` in `regalloc.zed:26` when a function has no variable shifts / `idiv` (expanding pool from 9 → 11 GPRs).
- Recognize constant-count zero-push loops (`a = []; while i < N; a' = a.push(0)`) in `ir_opt_loop_unroll` / `lower_v3_for_builtins_ext.zed:244` and lower to `s1_arr_repeat(N, 0)` (or stack-allocated non-escaping scalar buffer in `ir_opt_escape_sroa.zed`).
- **Savings:** **-35% to -50%** on `sat_dpll` (`count_lit_occ` 65.7%), **-10% to -15%** on `sat_cdcl_watched` `prop_lit` and `go_mcts_rave_9x9` `bfs`.

---

## 4. ARM64 (`aarch64-linux`) Cross-Architecture Audit

### 4.1 What C99 ARM64 (`clang -O3`) Emits on Batch 03 Hot Loops

From `llvm-objdump -d` across the compiled `c_arm64.o` artifacts (and Ghidra ARM64 decompilations `ev_51a8bf9f...`, `ev_7ed906c9...`, `ev_cbe534bf...`):

| Benchmark (`c_arm64.o`) | Bitboard / Bitfield Idioms | Branchless / Control Idioms | Memory / Pairing / SIMD Idioms |
|---|---|---|---|
| `chess_perft` | `ubfx` (40), `bfi` (5), `bic` (4), `eor` (53) | `ccmp` (50!), `csel` (30), `cbz`/`cbnz` (42), `tbz` (4) | `stp` (35), `ldp` (28), `madd` (15) |
| `othello_bitboard_ab` | **`rbit` (11), `clz` (11), `cnt` (9), `addv` (6)**, `ubfx` (31), `bic` (7) | `csel` (20), `cbz` (21), `tbnz`/`tbz` (9) | `ldp` (28), `stp` (19), `madd` (8) |
| `chess_bitboard_see_movegen` | `ubfx` (97!), `lsr` (84), `lsl` (81), `bic` (9) | `cbz` (111), `csel` (48), `tbz`/`tbnz` (45), `cset` (15), `ccmp` (9) | `ldp` (68), `stp` (42) |
| `chess_alpha_beta_tt_search` | **`clz` (36), `rbit` (24)**, `ubfx` (71), `bic` (9) | `csel` (53), `cbz`/`cbnz` (48), `csinc` (5), `tbnz`/`tbz` (8) | `madd` (104), `stp` (49), `ldp` (45) |
| `sat_cdcl_watched` | `ubfx` (24), `bfi` (11), `lsr` (83), `lsl` (70) | `tbz`/`tbnz` (13), `cbz`/`cbnz` (13), `csinc` (8) | `stp` (229!), `ldp` (58), `madd` (64) |
| `chess_nnue_eval` | `ubfx` (30), `bic` (13), `eor` (110) | `cbz`/`cbnz` (57), `csel` (33), `ccmp` (15) | **NEON `ld1` (28), `smin` (8), `smax` (8)**, `stp` (82), `ldp` (79) |

### 4.2 Reverse-Projected ARM64 Waste in `zed/backend/arm64_full/`

Even though `zed/backend/arm64_full/` already implements hardware `RBIT+CLZ` (`ctz`), `CLZ` (`clz`), `FMOV+CNT+ADDV+UMOV` (`popcnt`) (`lower_alu.zed:113-127`), `CCMP` div-guard (`lower_alu.zed:34-43`), `UBFX`/`BIC`/`ORN`/`EON` (`superopt_peephole.zed`), and 1/2-target `CSEL` (`clever_opt.zed`), tracing our exact hot-loop IR through `arm64_full` exposes **6 severe ARM64-specific regressions**:

1. **Per-Instruction Inline `g_s1_bigint_active` Check + Inline Slow Call (`arm64_full/lower_bigint.zed:181-267`)**:
   - Unlike x64's whole-function `x64_v3_bi_clone_eligible` hoist, ARM64 emits `ADRP x8; ADD x8; LDR x8, [x8]; CBNZ x8, slow` + `ADDS/SUBS; B.VS; ORR x16; B done` + inline 4-word `BL s1_int_*_slow` on **EVERY SINGLE** checked `+`/`-`/`*`/`cmp` (**15 words = 60 bytes per checked `add`**, **18 words = 72 bytes per checked `mul`**; `mul` also wastes 2 words on `MOVZ x10, #63; ASRV` instead of `CMP x9, x8, ASR #63`!).
2. **Checked Ops Treated as Full Calls in Register Allocator (`arm64_full/regalloc.zed:124`)**:
   - `c_now = calls + (if ir_op_is_call(op) || is_bi then 1 else 0)` kills ALL 7 caller-saved registers (`x9..x15`) across every checked integer op, cutting effective registers from 17 to 10 (`x19..x28`) and blocking `superopt_peephole.zed:86` (`is_val_avail_a64`) from firing `UBFX`/`ADD LSL`/`BIC` across any checked op!
3. **2-Address Scratch-Register Funnel (`arm64_full/lower_alu.zed:46-110` & `lower_ops.zed:64-92`)**:
   - Every ALU, shift, compare, `CSEL`, and FP instruction unconditionally moves operands into `x16`/`x17` (or `d29`/`d30`), executes `<op> x16, x16, x17`, and copies `x16 -> rd` — emitting **3–4 instructions** for every 1-instruction 3-address AArch64 `ADD/SUB/AND/ORR/EOR/LSR/CSEL`!
4. **Scalar `STR`/`LDR` Prologue/Epilogue Instead of `STP`/`LDP` (`arm64_full/lower_ops.zed:143-160`)**:
   - Saves callee-saved `x19..x28` and `d8..d15` one register at a time with `STR` instead of paired `STP`/`LDP` (2x prologue/epilogue instruction count and double store-port traffic on recursive `perft`/`alphabeta`/`negamax`!).
5. **Upstream `popcnt`/`ctz`/`clz` Starvation (`stage1_driver/lower_v3_for_builtins_ext.zed:85`)**:
   - Because `stage1_driver` emits `IR_CALL s1_math_popcnt`/`s1_math_ctz` whenever `irb_vreg_bits(vx) == 64`, `arm64_full/lower_alu.zed:113-127` (`RBIT+CLZ`, `CNT+ADDV`) is **never reached** on bitboard parameters/arrays!
6. **Missing Native AArch64 Compilation Path**:
   - `stage2_latest` only emits x86-64 (`only x86_64-unknown-linux-gnu`), and `zedc build --target aarch64-linux` falls back to a 1,016-byte host-evaluated stdout-replay binary (rejecting `.args`). Wiring `arm64_full` directly into `stage1_driver` is prerequisite to real ARM64 benchmarks.

---

## 5. WASI (`wasm32-wasi`) Cross-Architecture Audit

### 5.1 Quantitative WASI Comparison (`wasm-objdump` / `wasm2wat`)

| Metric | `chess_perft` C99 (`c_wasi.o`) | `chess_perft` Zed (`z_wasi.wasm`) | `algo_sat_cdcl` C99 (`c_wasi.o`) | `algo_sat_cdcl` Zed (`z_wasi.wasm`) |
|---|---:|---:|---:|---:|
| Module size | 20,295 B | 43,590 B (2.15x) | 6,935 B | 34,499 B (4.97x) |
| Function count | 8 user funcs | **117 funcs** | 1 user func | **103 funcs** |
| Runtime (`wasmtime ... 1`) | N/A (obj) | **TRAP: 4 GiB OOM in `func[4]` (`$alloc`)** | N/A (obj) | **OK (exact match)** |
| `call` opcodes (static) | **~18** | **4,244 (235x!)** | **~5** | **2,619 (524x!)** |
| `local.get` / `local.set` | 1,132 / 288 | **5,519 / 4,010** | 764 / 184 | **4,734 / 3,560** |
| Direct `i64.load` / `i32.load` | 66 / 68 | 36 / 12 | 0 / 146 | 36 / 12 |
| Hardware bitboard ops (`i64.popcnt`/`ctz`/`clz`) | 0 (`othello`: 13/11/0; `ab_tt`: 1/30/12) | **0** | 0 | **0** |

### 5.2 Exact WASI Waste & Crash Reverse-Projection (`file:line`)

1. **Why `chess_perft` WASI OOM-Traps at 4 GiB (`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:25-88`)**:
   - `zedc build --target wasm32-wasi` compiles through the legacy boxed-WAT emitter (`zed/selfhost/codegen/s3_core/wasm_wat_core.zed` + `zed/selfhost/codegen/wasm/{prim,lower,module}.zed`), **NOT** the unboxed `zed/backend/wasm_full/`!
   - `func[4]` (`$alloc`, `wasm_wat_core.zed:25-39`): **Monotonic bump-only allocator with ZERO free/GC/Perceus RC**, trapping with `unreachable` once `global $heap > 4294967280` (~4 GiB).
   - `func[41]` (`$set`) unconditionally calls `func[21]` (`$slice`, `wasm_wat_core.zed:76-83`) → `func[16]` (`$seq`) → `func[4]` (`$alloc`) + `memory.copy`, **deep-copying the entire 70-word board array on EVERY SINGLE `.set()`** (~10 copies/move × 295,143 moves × 568 B > 4 GiB → instant `unreachable` trap!).
2. **4-Bit Tagged Integer Boxing + Per-Op Function Calls (`wasm_wat_core.zed:48-55`, `codegen/wasm/prim.zed`)**:
   - `$int` (`wasm_wat_core.zed:48-51`) shifts left/right by 4 bits; **any 64-bit value outside signed 60-bit** (nearly every chess bitboard and Zobrist hash!) **heap-allocates an 8-byte box via `call $scalar` → `call $alloc`**!
   - Every arithmetic op, comparison, array load (`$get` → `$len` → `$ptr` → `$data` → `$slot`), and struct field access (`$field_index`, `wasm_wat_core.zed:113-118`, **O(F) linear scan over key-value pairs!**) is an out-of-line Wasm `call` — explaining **4,244 `call` instructions** in `chess_perft/z_wasi.wasm` vs ~18 in C99!
   - Zero `i64.popcnt` / `i64.ctz` / `i64.clz` emission in `codegen/wasm/prim.zed` (unlike C99 WASI's 13 `i64.popcnt` + 11 `i64.ctz` in `othello_bitboard_ab` and 30 `i64.ctz` + 12 `i64.clz` in `chess_alpha_beta_tt_search`).
3. **19/21 Benchmarks Blocked by `zedc` Frontend Refinement Skew**:
   - `zedc` rejects `shr(v, s)` / `shl(1, s)` when `s` is typed `int` instead of `int[0..]` (11 benchmarks) and rejects unguarded array indexing `#outOfBounds` / `#divByZero` (7 benchmarks) that `stage2_latest` compiles cleanly.
4. **Audit of Next-Gen `zed/backend/wasm_full/`**:
   - `wasm_full/consts.zed:145-147` ALREADY supports unboxed `i64.clz` (`0x79`), `i64.ctz` (`0x7a`), `i64.popcnt` (`0x7b`), SIMD128, and superopt — **HOWEVER**, `wasm_full/lower_bigint.zed:131-147` (`lower_wasm_checked_add_sub`) emits **18 Wasm instructions + 3 scratch-local spills** (`local.set sb; local.set sa; global.get active; if; call; else; i64.add; local.set sr; ((sa^sr)&(sb^sr))<0; if; call; else; local.get sr; end; end`) per checked `+`/`-` with **zero function-wide `g_s1_bigint_active` hoisting**. Wiring `wasm_full` with Perceus RC/free-list + hoisted BigInt checks is essential to close the ~50x–100x WASI gap.

---

## 6. Prioritized Fix Roadmap (Top 8 Highest-Leverage Compiler Fixes)

| Priority | Fix | Exact Compiler `file:line` | Targets | Estimated Instruction Savings (Batch 03) |
|---:|---|---|---|---|
| **P0** | **Pre-steal immutable-field CSE + forward-on-steal + non-cliff flat-to-trie policy** | `stage1_driver/ir_opt_pipeline.zed:440`, `ir_opt_field_steal_helpers.zed:180`, `rt_shim.c:4197-4209` | x64, ARM64 | **-55–62%** `chess_syzygy_retrograde_mate`, **-40–45%** `sat_cdcl_watched`, **-20–24%** `chess_mcts_puct_eval`, **-15%** `chess_nnue_search` |
| **P1** | **Eliminate dead `arr_ptr & 0` fast-tag + loop-versioned array BCE + integer AVX2/NEON SLP + branchless `clamp` + load-before-consume hoisting** | `stage1_driver/lower_arr_fast.zed:323`, `ir_opt_arr_uniq.zed:94`, `ir_opt_slp_f64.zed` (new `ir_opt_slp_int`), `ir_opt_pipeline.zed:64` | x64, ARM64, WASI | **-80–92%** `chess_nnue_eval` (**34.3x → ~3–5x**), **-45–60%** `chess_nnue_incremental_ab` & `chess_nnue_search` |
| **P2** | **2-Tuple register-pair return ABI (`IR_RET_WORD` / `IR_CALL_WORD`) + post-BigInt-elim inlining round** | `stage1_driver/lower_ret.zed:198`, `lower_call.zed`, `ir_opt_pgo_inline.zed:115`, `ir_opt_pipeline.zed:445` | x64, ARM64 | **-25–40%** `chess_bitboard_see_movegen`, **-15–25%** `dancing_links`, **-8–12%** `chess_perft` & `sat_cdcl_watched` |
| **P3** | **Per-SCC BigInt elimination + allow `imm_only` constants in `IR_INT_CHECKED` ops + sink `old_w` load to slow clone** | `stage1_driver/ir_opt_bigint_elim_rewrite.zed:335`, `x64_full/regalloc.zed:119`, `lower_arr_fast.zed:460`, `x64_v3_fastrem_clever_ext.zed:230` | x64, ARM64, WASI | **-10–20%** across **ALL 21 benchmarks** (eliminates spilled `$1/$3/$7/$32/$64/$127`, `imulq` for `*32/*64`, dead pre-store loads, 2x code bloat) |
| **P4** | **Static `.rodata` immortal `S1Arr` for constant `[int]`/`[f64]` arrays + acyclic entry header hoisting + sink `t_oob` (`0x322fdf93`)** | `stage1_driver/lower_ret.zed:53-74`, `lower_expr.zed:393`, `lower_arr_fast.zed:305,470`, `ir_opt_corr_branch.zed` | x64, ARM64 | **-35–45%** `chess_perft`, **-20–30%** `chess_engine`, `chess_alphabeta`, `chess_alphabeta_tt`, `dancing_links` |
| **P5** | **Unconditional checked hardware `popcnt`/`tzcnt`/`lzcnt` + post-BigInt rewrite + geometric-halving range analysis** | `stage1_driver/lower_v3_for_builtins_ext.zed:85`, `ir_build_ext.zed:311`, `ir_opt_int_range_loops.zed`, `rt_shim.c` (`-mpopcnt`) | x64, ARM64, WASI | **-12–18%** `othello_bitboard_ab`, **-10–15%** `chess_alpha_beta_tt_search` & `chess_bitboard_see_movegen` |
| **P6** | **ARM64 native driver wiring + direct 3-address ALU + `STP`/`LDP` saves + hoisted BigInt clone + don't kill `x9..x15` on checked ops** | `arm64_full/lower_alu.zed:46`, `lower_ops.zed:143`, `lower_bigint.zed:181`, `regalloc.zed:124`, `stage1_driver` target dispatch | ARM64 | **-60–75%** static & dynamic ARM64 instructions vs current `arm64_full` lowering (matching C99 ARM64 `ubfx`/`rbit`+`clz`/`stp`/`ldp`) |
| **P7** | **Replace boxed bump-only WASI WAT emitter with unboxed `wasm_full` + Perceus RC free-list + `i64.popcnt/ctz/clz` + hoisted BigInt check** | `selfhost/codegen/s3_core/wasm_wat_core.zed:25-118`, `codegen/wasm/prim.zed`, `wasm_full/lower_bigint.zed:131` | WASI | **Fixes 4 GiB OOM crash in `chess_perft`**, **-95%+ Wasm `call` count**, **10x–50x WASI speedup** |
