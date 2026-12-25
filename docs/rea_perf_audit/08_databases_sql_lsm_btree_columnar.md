# REA Performance & Reverse-Engineering Audit — Batch 08: Databases, SQL Engines, LSM/B-Tree, Columnar & Vector Search

**Date:** 2026-12-25  
**Scope:** All 22 benchmarks in `benchmarks/c_vs_zed/` covering analytical query engines, B+Tree/MVCC/WAL storage engines, LSM-tree compaction & Bloom filters, relational SQL planners/joins, Parquet/RLE columnar codecs, HNSW vector search, R-Tree GIS, and JSON DOM parsing.  
**Targets Audited:** `x86_64-linux` (GCC 99 `-O3 -march=native -ffp-contract=off` vs pure-Zed `/tmp/stage2_latest` + `/tmp/rt_shim_v13.o`), `aarch64-linux` (Clang `-O3` + pure-Zed `zed/backend/arm64_full/`), and `wasm32-wasi` (Clang `-O3` vs `zedc build --target wasm32-wasi` + pure-Zed `zed/backend/wasm_full/`).  
**Forensic Tooling:** REA CLI (`rea decompile-all`, `rea decompile`, `rea function`, `rea inspect-with-objdump`) with **Ghidra 12.2**, `llvm-objdump`, `wasm-objdump`, `wasmtime`, and Linux `perf stat`/`perf record`/`perf annotate`.

---

## 1. Executive Summary

Across all 22 Batch 08 benchmarks:

1. **One P0 Soundness Miscompilation (Infinite Loop):** `db_lsm_bloom_compaction` hangs indefinitely under `/tmp/stage2_latest` (while C99 completes in 6.37M instructions / 9.8 ms and `zedc --target wasm32-wasi` passes). Ghidra 12.2 decompilation (`ev_967fd414597080b4a04499e18bc1d65a036659483e7aab917d0821f058c5d97b`) proves `sl_put` was miscompiled into an unconditional `do { ... uVar5 = uVar5 - 1; } while (true);` loop because [`ir_opt_int_range_loops.zed:418`](../../zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed#L418) clamps countdown step `sc.dm <= 1` to lower bound `0` even for non-strict `while l >= 0`, causing [`ir_opt_int_range_guards.zed:408`](../../zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed#L408) to fold the loop exit guard to constant `1`.
2. **Overall x64 Instruction Ratio (21 measurable benchmarks, 100% bit-identical output parity):**
   - **Geometric mean:** **8.67x** (median **9.48x**, range **3.08x – 29.00x**, aggregate **26.99B Zed vs 2.59B C99 = 10.42x**).
   - **Bimodal split by persistent-trie demotion:**
     - **12 Trie-Afflicted Benchmarks** (`rtree_gis` 29.00x, `sqlite_btree_join` 27.22x, `db_btree_wal_engine` 20.51x, `sqlite_query_opt` 14.49x, `db_bplus_mvcc_range_scan` 13.36x, `db_mvcc_ssi_txns` 13.30x, `hnsw_vec_search` 11.89x, `db_duckdb_hash_agg_late_mat` 10.94x, `sqlite_wal_btree` 9.76x, `db_lsm_compaction_iter` 9.51x, `sql_hash_join_agg` 9.48x, `json_dom` 6.65x): **geomean = 13.34x** — with **20% to 83%** of all retired instructions spent inside `s1_arr_get_checked_other`, `s1_arr_set_trie_scalar_fast`, `s1_rc_drop_trie_scalar`, `s1_arr_flat_to_trie`, and `s1_arr_set_cow_flat_scalar`.
     - **9 Flat-Only Benchmarks** (`bplus_index_scan` 6.95x, `lsm_memtable_compaction` 6.32x, `btree_join` 5.60x, `mini_sql_engine` 5.45x, `db_columnar_simd_agg` 5.22x, `db_columnar_vectorized` 4.74x, `parquet_rle_columnar` 4.04x, `sql_engine` 3.78x, `bloom_cuckoo_filter` 3.08x): **geomean = 4.88x** — driven by stack spilling (up to **45.8%** of all instructions in `agg_selected` due to the 9-GPR allocator), un-inlined hot predicates (`row_passes` > 240-op budget), zero AVX2/NEON/SIMD128 vectorization, dead `old_w` loads before every flat `[int]` write, un-GVN'd `IR_INT_CHECKED` arithmetic, and `g_s1_bigint_active` / `jo` guard churn.
3. **WASI Linear-Memory Catastrophe:** Of the 8/22 benchmarks that pass `zedc`'s strict refinement checker for `wasm32-wasi`, **3/8 trap at scale=1 with 4 GiB WASM32 OOM** (`unreachable` in `func[4]` at `0xFFFFFFF0` in `db_bplus_mvcc_range_scan`, `btree_join`, `sqlite_btree_join`) because `func[25]` (`arr_set`) performs an unconditional $O(N)$ slice copy out of a monotonic never-freeing bump allocator (`func[4]`), `func[28]` heap-boxes every `f64` result onto linear memory, and `func[10]`/`func[11]` emit non-inlined SMI box/unbox calls (**up to 710x more `call` instructions than C99 WASI**: 3,549 vs 5 in `sqlite_btree_join`). Even the 5 WASI benchmarks that complete burn **~370x–460x** more instructions than C99 native (`hnsw_vec_search`: 7.53B insns in `wasmtime` at scale 1; `db_lsm_bloom_compaction`: 2.93B insns).
4. **ARM64 Backend Amplification:** C99 ARM64 uses NEON `fsub.2d`/`fmul.2d`/`faddp` (183 NEON insns in `hnsw_vec_search`, 145 in `db_columnar_simd_agg`), `ccmp`/`cset`/`madd` (101–177 per binary), and 1-instruction `MUL`. In contrast, pure-Zed `arm64_full` treats every `IR_INT_CHECKED` op as a full caller-saved-clobbering call in [`arm64_full/regalloc.zed:119-121`](../../zed/backend/arm64_full/regalloc.zed#L119-L121), emits **16 instructions for a single checked 64-bit multiply** (4-insn `ADRP+ADD+LDR+CBNZ` + 8-insn `MUL+SMULH+MOVZ+ASRV+CMP+B.NE+ORR+B` + 4 reg moves) in [`arm64_full/lower_bigint.zed:173-250`](../../zed/backend/arm64_full/lower_bigint.zed#L173-L250), and lacks `#l2DistF64` or predicate SIMD in [`arm64_full/peephole_neon.zed:52`](../../zed/backend/arm64_full/peephole_neon.zed#L52).

---

## 2. Full 22-Benchmark Measurement Matrix (x64, ARM64, WASI)

All 22/22 benchmarks built cleanly for C99 x64, Zed x64 (`/tmp/stage2_latest`), C99 ARM64 (`clang --target=aarch64-linux-gnu`), and C99 WASI (`clang --target=wasm32-wasip1`). The 14 `Zwsm = FAIL` entries fail `zedc`'s strict refinement typecheck on `shl`/`shr` shift amounts (`expected int[0..], found int`), while `zedc --target aarch64-linux` rejects dynamic `.args` in cross-target replay.

| # | Benchmark | Scale | C99 x64 Insns | Zed x64 Insns | Z/C Ratio | x64 Parity | Zwsm Build | WASI `wasmtime` (scale=1) | Top Zed x64 Hotspot (Perf `%`) |
|---|---|---:|---:|---:|---:|:---:|:---:|:---:|---|
| 0 | `db_lsm_bloom_compaction` | 1 | 6,370,966 | **∞ (TIMEOUT)** | **∞ (P0 BUG)** | **HANG** | OK | OK (2.93B insns) | **99.81% `sl_put`** (infinite loop!) |
| 1 | `rtree_gis` | 8 | 51,138,289 | 1,483,146,956 | **29.00x** | MATCH | FAIL | — | **46.9% `arr_get_other` + 13.8% `set_trie` + 5.2% `drop_iter`** |
| 2 | `sqlite_btree_join` | 8 | 20,695,287 | 563,390,414 | **27.22x** | MATCH | OK | **TRAP OOM (4 GiB)** | **30.3% `set_trie` + 27.8% `arr_get_other` + 17.4% `drop_trie`** |
| 3 | `db_btree_wal_engine` | 8 | 15,410,836 | 316,106,142 | **20.51x** | MATCH | FAIL | — | **28.1% `arr_get_other` + 16.6% `set_trie` + 15.8% `drop_push`** |
| 4 | `sqlite_query_opt` | 8 | 561,387,495 | 8,135,982,314 | **14.49x** | MATCH | FAIL | — | **33.9% `best_split` + 23.0% `arr_get_other` + 19.7% `set_trie` + 12.8% `drop_trie`** |
| 5 | `db_bplus_mvcc_range_scan` | 1 | 92,495,707 | 1,235,819,602 | **13.36x** | MATCH | OK | **TRAP OOM (4 GiB)** | **75.8% `arr_get_other`** + 8.2% `resolve_version` |
| 6 | `db_mvcc_ssi_txns` | 8 | 39,950,917 | 531,357,556 | **13.30x** | MATCH | FAIL | — | 16.3% `mvcc_vacuum_verify` + **10.3% `arr_get_other` + 10.2% `cow_flat` + 6.8% `flat_to_trie`** |
| 7 | `hnsw_vec_search` | 8 | 162,734,226 | 1,935,609,837 | **11.89x** | MATCH | OK | OK (7.53B insns) | 23.5% `select_neighbors` + 11.4% `sorted_insert` + 11.0% `link_back` + **20.6% trie** |
| 8 | `db_duckdb_hash_agg_late_mat` | 8 (1) | 640,518,287 (94.8M) | 7,008,278,804 (981.5M) | **10.94x** (10.36x) | MATCH | FAIL | — | **26.4% `set_trie` + 21.8% `fill_and_filter` + 21.2% `drop_trie` + 14.1% `arr_get_other`** |
| 9 | `sqlite_wal_btree` | 8 | 95,438,237 | 931,038,689 | **9.76x** | MATCH | FAIL | — | **29.7% `arr_get_other`** + 25.6% `crc_slice` + 12.5% `wal_replay` + **11.1% `set_trie`** |
| 10 | `db_lsm_compaction_iter` | 8 | 65,735,919 | 625,305,603 | **9.51x** | MATCH | FAIL | — | **13.3% `arr_get_other` + 11.5% `cow_flat`** + 8.9% `decode_block` |
| 11 | `sql_hash_join_agg` | 8 | 25,383,286 | 240,706,601 | **9.48x** | MATCH | FAIL | — | **17.0% `set_trie`** + 13.6% `probe_row` + 13.5% `radix_partition` + **8.0% `cow_flat`** |
| 12 | `bplus_index_scan` | 8 | 26,958,695 | 187,433,331 | **6.95x** | MATCH | FAIL | — | 55.8% `run_scans` + 32.3% `btree_upsert` + 11.9% `build_and_update` |
| 13 | `json_dom` | 8 | 92,012,134 | 611,968,985 | **6.65x** | MATCH | OK | OK (1.68B insns) | **20.4% `arr_get_other` + 18.5% `push_rc_slow` + 5.0% `drop_iter` + 4.5% `push_tail`** |
| 14 | `lsm_memtable_compaction` | 8 | 30,809,691 | 194,738,898 | **6.32x** | MATCH | OK | OK (1.67B insns) | 39.8% `merge_pick_step` + 18.4% `merge_min_key` + 16.1% `lsm_write` + 10.4% `s1_box_alloc` |
| 15 | `btree_join` | 8 | 20,927,944 | 117,142,366 | **5.60x** | MATCH | OK | **TRAP OOM (4 GiB)** | 48.3% `run_range_scans` + 40.5% `btree_insert` + 5.4% `run_hash_join_agg` |
| 16 | `mini_sql_engine` | 8 | 9,179,280 | 50,022,723 | **5.45x** | MATCH | FAIL | — | 23.2% `exec_q3` + 21.0% `exec_q1` + 18.8% `exec_q2` + 17.7% `filter_orders` |
| 17 | `db_columnar_simd_agg` | 8 | 207,553,806 | 1,083,860,165 | **5.22x** | MATCH | FAIL | — | 37.6% `build_table` + **30.8% `row_passes`** + 24.8% `agg_selected` + 4.1% `filter_batch_4x` |
| 18 | `db_columnar_vectorized` | 8 | 44,001,749 | 208,683,293 | **4.74x** | MATCH | FAIL | — | 40.0% `gen_lineitem` + 16.5% `sel_range` + 13.4% `radix_partition` + 10.7% `join_partition` |
| 19 | `parquet_rle_columnar` | 8 | 303,876,601 | 1,228,918,332 | **4.04x** | MATCH | FAIL | — | 17.3% `fnv1a_i64_vec` + 9.8% `delta_bp_decode` + 9.5% `delta_encode_block` |
| 20 | `sql_engine` | 8 | 64,108,929 | 242,033,579 | **3.78x** | MATCH | FAIL | — | 53.7% `build_lineitems` + 31.1% `run_line_join_agg` + 5.0% `compact_and_sort` |
| 21 | `bloom_cuckoo_filter` | 8 | 19,503,525 | 60,079,029 | **3.08x** | MATCH | OK | OK (603M insns) | 50.4% `insert_batch` + 49.4% `run_round` |

> **Hash-Table Probing Note:** **Zero (`0 / 22`)** Batch 08 benchmarks use Zed's persistent HAMT `Map` (`s1_map_get` / `s1_map_set_rc` in `rt_shim.c:6586-6816`). Every SQL/DB benchmark (`db_duckdb_hash_agg_late_mat`, `db_columnar_simd_agg`, `sql_hash_join_agg`, `sqlite_btree_join`, `sql_engine`, `btree_join`) manually implements flat open-addressed linear-probing tables over `[int]` arrays (`ht_key`, `ht_gid`, `salt`, `kv`). Despite avoiding `s1_map_*`, the compiler still demotes those flat hash tables and group-aggregate arrays to **8-way persistent tries** via the three `rc == 2` bugs documented in §4.

---

## 3. REA + Ghidra 12.2 Evidence Ledger

All machine-code claims below are backed by retained REA CLI observations (Ghidra 12.2 headless + `objdump`):

| Artifact | Operation / Target | REA Evidence ID (`ev_...`) | Key Observation |
|---|---|---|---|
| `db_duckdb_hash_agg_late_mat_z_x64` | `decompile-all` (Ghidra 12.2) | `ev_79ab1921aca6bd9487126637c2f0c01b49d57bc84d06ddda830b93f60578b4b7` | `late_mat_aggregate` (`0x4111b0`) bumps `gr[-2]` `1→2` before `si(gr, gp+1, ...)`, forcing permanent 5-level trie demotion + `s1_rc_drop_trie_scalar`. |
| `db_duckdb_hash_agg_late_mat_c_x64` | `decompile-all` (Ghidra 12.2) | `ev_1bd2f200a4d6d328db9c79d1743cbb6188c38c0ea1402ffa108ccb9437262814` | Entire benchmark inlined into `main` (`0x401080`), flat contiguous heap buffers, AVX2 vectorization, zero RC or trie overhead. |
| `db_duckdb_hash_agg_late_mat_z_x64` | `inspect-with-objdump` (`fill_and_filter`, `probe_groups`, `late_mat_aggregate`, `run_query`) | `ev_2fa76f6dc1851b042a81330cafcea811194c388d52544cdd76fe310354b5d0be`, `ev_97e0285f62ff181e0e58c7237f2a1cef94905c399a26c4c1abdba9161506b328`, `ev_d6a6f81396d1945bae3a92c5c9da084cdbfff6b8f32ca9c058fd5922800e6c93`, `ev_033c74c160709a111e3b83f8aae0085e250f357b54478a39d9449e994fdf36ec` | Dead `mov (%r8), %rax` load before every flat `[int]` store (`0x40c649`, `0x40c697`, `0x40cb7f`), constants `1,2,3` spilled to `-0x68..-0x90(%rbp)`, 110 calls in `late_mat_aggregate`. |
| `db_lsm_bloom_compaction_z_x64` | `decompile` `sl_put` (Ghidra 12.2) + `objdump` | `ev_967fd414597080b4a04499e18bc1d65a036659483e7aab917d0821f058c5d97b`, `ev_5c179ef895c57f010da63e4cf1e0c49bc7fafb69f9e5dbca16ffc5de3e7b6b06` | `void sl_put(...)`: outer `while l >= 0` loop compiled to `uVar5 = 5; do { ... uVar5 = uVar5 - 1; } while (true);` (`0x4110ef: jmp 410f50` with zero exit compare!). |
| `sqlite_btree_join_z_x64` | `decompile` `sift_down`, `btree_insert` (Ghidra 12.2) + `objdump` | `ev_26840491ebb886ecac17e24509c43e89761b2ec0df8903d830e0fc4003bad54f`, `ev_4eed6d6e828e962bc577faf75a2e22453bd359f0049e2b09be5c6b960a5177aa`, `ev_24a4a60a2115d65...` | `sift_down` bumps `param_1[-2]++` before `si(a, root, gi(a, best))` because `gi(a, root)` is evaluated after — killing uniqueness and causing **79.9%** trie churn + duplicate `root*2+1` overflow checks. |
| `sqlite_btree_join_c_x64` & `_c_arm64.o` | `decompile` / `function` `main` (Ghidra 12.2) | `ev_314cd70e4ab6d1b4ba12d31ecba0ce76a26be44804169017968f76ad8fe3c109`, `ev_c871a9b96478f0b1011182194a9d07836ae7241ac34626a27320a164ce43450f` | Flat in-place heapsort & B-Tree; ARM64 `1,517` insns with `145` NEON and `101` `ccmp`/`csel`/`madd`. |
| `db_columnar_simd_agg_z_x64` | `decompile` `build_table`, `row_passes`, `agg_selected` (Ghidra 12.2) + `objdump` | `ev_b944fe53f71c8a0e68a95b9ad32a5076c6d306a874ec18797f139496b98a39c1`, `ev_457791bae3849e908c62ef61ab226c3e2abbd4f7e152bdedee92256864f90fbb`, `ev_0ee049803294f67b26fd67524cc455ede67ecb6597443b3e6097c3dc0effeffb`, `ev_87f798cfe68124f...`, `ev_847fd25041a15d2...`, `ev_f6697fe8d655419...` | `row_passes` (645 insns, 164 spills, 32 BigInt guards) NOT inlined into `filter_batch_4x`; `agg_selected` bloats to **5,392 insns, 2,472 spills (45.8%), 243 BigInt guards, 0 SIMD** (88,589 chars Ghidra C). |
| `db_columnar_simd_agg_c_x64` & `_c_arm64.o` | `decompile` / `function` `main` (Ghidra 12.2) + `objdump` | `ev_f6efe278e61284042b490b7b7c4af7fab0e5ef1ea536eb731db0aaaf3c3631c0`, `ev_e5e917134582b6cadcba23ae02fdb7c15975f28d0b9dbd3265220161a8ae37cf`, `ev_2629266c3134930...` | Entire C99 benchmark = 2,579 x64 insns (58 SIMD, 310 spills); ARM64 = 1,753 insns (145 NEON, 177 `ccmp`/`csel`/`madd`). |
| `hnsw_vec_search_z_x64` | `decompile` `select_neighbors`, `sorted_insert` (Ghidra 12.2) + `objdump` | `ev_ac842aa5f0b597dcb3e318d880df23515ddca6ffc9d47b7280b2f18082ee0814`, `ev_e64eda20c84d6062c8282aaeaa0e9a45f3f63598313d90f9c9a5ea0c26925479`, `ev_4e8d4204fa0602f...` | `sorted_insert` bumps `s.ids[-2]++` & `s.ds[-2]++` then immediately tests `== 1` (dead fast path!) because `rc_borrow_analyze` mis-borrowed `Buf`; `select_neighbors` runs checked `imul * 16` + `g_s1_bigint_active` inside the inner loop with 0 AVX2. |
| `hnsw_vec_search_c_x64` & `_c_arm64.o` | `decompile` `main` (Ghidra 12.2) | `ev_1e91cdc0726bf968fd7662de3e7da5edd7b735ef4b67eeef6ee2f511aa6a7e02`, `ev_a86bbb62d22eeee8d4dfe9843952661aee095dc0c44288d6b6da5db7b2aef9a1` | Unrolled 4x AVX2 `vsubpd`/`vmulpd` on x64 (`0x403367`) and 8x NEON `fsub.2d`/`fmul.2d` on ARM64 (`0x1358`). |
| `rtree_gis_z_x64` | `inspect-with-objdump` `add_or_split` | `ev_eb87e99ade6b171...` | 1,162 insns, 76 calls, 203 spills, 56 BigInt guards; `rt.bb` & `rt.cnt` read before `rt with { ... }` fail linear stealing and permanently demote to 8-way tries (65.9% total runtime). |

---

## 4. Deep Root-Cause Reverse-Projection (Machine Code → Compiler `file:line`)

### Finding 0 [P0 SOUNDNESS BUG]: Countdown Loop Exit Guard Deleted (`while l >= 0; l' = l - 1`)
- **Symptom:** `db_lsm_bloom_compaction` hangs forever in `sl_put` (99.81% of 7.78B sampled instructions in 2s vs 6.37M total in C99).
- **Binary & Ghidra Proof (`ev_967fd414597080b4a04499e18bc1d65a036659483e7aab917d0821f058c5d97b`, `ev_5c179ef895c57f010da63e4cf1e0c49bc7fafb69f9e5dbca16ffc5de3e7b6b06`):**
  In `db_lsm_bloom_compaction.zed:137-145`:
  ```zed
  u = loop { initial .cur = 0; initial .l = 5; initial .upd = zeros_i(6); while l >= 0; ... l' = l - 1; };
  ```
  Ghidra decompiles `sl_put` with return type **`void`** because the loop exit was completely eliminated:
  ```c
  uVar5 = 5;
  do { ... uVar5 = uVar5 - 1; } while (true);   // 0x4110dc: lea -1(%rbx),%r8; mov %r8,%rbx; jmp 410f50
  ```
  Once `l` decrements to `-1`, `cur * 6 + (-1)` underflows unsigned bounds, returns sentinel `0`, causing inner `sl_step` to spin forever on `nx = 0`.
- **Exact Compiler Source Cause:**
  1. [`zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:166-167`](../../zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed#L166-L167): `find_loop_guard` assigns `gk = 2` to BOTH `CC[#g]` (`l > 0`) AND non-strict `CC[#ge]` (`l >= 0`).
  2. [`zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:418`](../../zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed#L418) (`refine_iv_down`):
     ```zed
     set_fr(st, phi, 1, min(sc.lc, if sc.dm <= 1 then 0 else 0 - sc.dm), sc.hc, 0, 0, 1)
     ```
     For `while l >= 0; l' = l - 1`, `sc.dm == 1`, so `if sc.dm <= 1 then 0` falsely proves `phi ∈ [0, 5]` (omitting the exit value `-1` on the backedge after `l == 0` runs!).
  3. [`zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed:408`](../../zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed#L408) (`fold_static_cmps`): evaluates `eval_static_scmp(CC[#ge], 0, 5, 0, 0) == 1` and replaces `l >= 0` with `IR[#const_i64] 1`, deleting the loop exit!
- **Concrete Fix:** In `ir_opt_int_range_loops.zed:418`, distinguish strict `>` (`min_in = lv.lo + 1`, so backedge min = `lv.lo + 1 - sc.dm`) from non-strict `>=` (`min_in = lv.lo`, so backedge min = `lv.lo - sc.dm`, i.e., `0 - 1 = -1` for `l >= 0`!). Never clamp `sc.dm == 1` to `0` for `CC[#ge]`.

---

### Finding 1 [BIGGEST PERF BUG — ~60–80% OF 12 TRIE-AFFLICTED BENCHMARKS]: The `rc == 2` → Irreversible Flat-to-8-Way-Trie Death Spiral

Every single one of the top 12 worst benchmarks (`rtree_gis` 29.00x, `sqlite_btree_join` 27.22x, `db_btree_wal_engine` 20.51x, `sqlite_query_opt` 14.49x, `db_bplus_mvcc_range_scan` 13.36x, `db_mvcc_ssi_txns` 13.30x, `hnsw_vec_search` 11.89x, `db_duckdb_hash_agg_late_mat` 10.94x, `sqlite_wal_btree` 9.76x, `db_lsm_compaction_iter` 9.51x, `sql_hash_join_agg` 9.48x, `json_dom` 6.65x) suffers the **same runtime catastrophe** triggered by **three distinct compiler front/mid-end defects**:

#### Runtime Mechanism (`rt_shim.c`)
- [`zed/selfhost/stage1_driver/rt_shim.c:4197-4209`](../../zed/selfhost/stage1_driver/rt_shim.c#L4197-L4209) (`s1_arr_set_checked_rc_slow`) & [`rt_shim.c:3522-3534`](../../zed/selfhost/stage1_driver/rt_shim.c#L3522-L3534) (`s1_arr_push_rc_slow`): Whenever a flat array with `len > 512` is mutated with `rc >= 2`:
  - **1st shared mutation:** Copies the entire flat array (e.g., 114,688 × 8 = 917 KB in `db_duckdb_hash_agg_late_mat`!) and sets `S1_ARR_AUX_SHARED_COW` on BOTH arrays.
  - **2nd shared mutation:** Calls `s1_arr_flat_to_trie(a)` (`rt_shim.c:3210-3267`), permanently converting the flat contiguous buffer into an **8-way persistent vector trie** (depth 4–5 for 6K–115K elements).
  - **Permanent penalty:** There is **zero trie-to-flat promotion** when `rc` returns to `1`. Every subsequent read falls off the inline flat fast path into `s1_arr_get_checked_other` (`rt_shim.c:4092`, walking 4–5 trie pointers), every write calls `s1_arr_set_trie_scalar_fast` (`rt_shim.c:4403`, path-copying 4–5 slab nodes + bumping 32 child refcounts when `rc == 2`), and every drop calls `s1_rc_drop_trie_scalar` (`rt_shim.c:1714`, decrementing 32 child refcounts + freeing 5 nodes).

#### Compiler Trigger 1A: Left-to-Right Argument Evaluation Order on Self-Referencing Nested `arr.set` (`db_duckdb_hash_agg_late_mat`, `sqlite_btree_join`, `sql_hash_join_agg`)
- **Pattern:**
  - `db_duckdb_hash_agg_late_mat.zed:226-227`: `g1 = si(si(gr, gp + 1, gi(gr, gp + 1) + 1), gp + 2, gi(gr, gp + 2) + qty);`
  - `sqlite_btree_join.zed:96` (`sift_down`): `a' = si(si(a, root, gi(a, best)), best, gi(a, root));`
- **Ghidra Proof:** Both `late_mat_aggregate` (`ev_79ab1921aca6bd9487126637c2f0c01b49d57bc84d06ddda830b93f60578b4b7`, lines 257–295) and `sift_down` (`ev_26840491ebb886ecac17e24509c43e89761b2ec0df8903d830e0fc4003bad54f`, lines 141–177) emit:
  ```c
  param_1[-2] = param_1[-2] + 1;                   // UNCONDITIONALLY BUMPS rc: 1 -> 2!
  if (... || (param_1[-2] != 1)) {                 // ALWAYS TRUE! Inline flat store is 100% DEAD CODE!
    s1_arr_set_checked_rc(param_1, idx, val, ...); // ALWAYS COW -> s1_arr_flat_to_trie!
  }
  uVar7 = s1_arr_get_checked(param_1, idx2, ...);  // reads OLD trie
  s1_rc_drop(param_1);                             // s1_rc_drop_trie_scalar (17%–21% of total runtime!)
  ```
- **Exact Compiler Source Cause:** [`lower_call.zed`](../../zed/selfhost/stage1_driver/lower_call.zed) lowers call arguments strictly left-to-right, so `arg0 = si(a, i1, v1)` runs while `a` is still live for `arg2 = gi(a, i2)`. [`rc_pass_emit.zed:152`](../../zed/selfhost/stage1_driver/rc_pass_emit.zed#L152) (`emit_owned_dups`: `ndup = if la.contains(u) then c else c - 1`) therefore emits `s1_rc_dup(a)` before `si(a, i1, v1)`. Neither [`ir_opt_rc_coalesce.zed`](../../zed/selfhost/stage1_driver/ir_opt_rc_coalesce.zed) nor [`ir_opt_arr_uniq_helpers.zed:215-245`](../../zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed#L215-L245) (`safe_loop`) reorders pure reads before consuming mutations.
- **Why Fixing This Is Unconditionally Sound (Zero Alias Analysis Needed!):** Under Zed's pure value semantics, `gi(a, i2)` in `outer(si(a, i1, v1), ..., gi(a, i2))` **ALWAYS** reads the pre-mutation value `a` even if `i1 == i2`. Therefore, evaluating pure read-only expressions of `a` (`arr_get`, `arr_len`, pure arithmetic) **before** evaluating an argument that consumes `a` (`arr.set`, `arr.push`, or a user function taking `a` owned) is **100% semantically identical for all indices**, eliminates the `s1_rc_dup`/`s1_rc_drop` pair completely, keeps `rc == 1`, keeps the array flat forever, and unlocks `ir_opt_arr_uniq`!
- **Estimated Savings:** **61.7% – 79.9%** instruction reduction on `db_duckdb_hash_agg_late_mat` (10.94x → ~3.5x) and `sqlite_btree_join` (27.22x → ~4.5x).

#### Compiler Trigger 1B: `rc_borrow_analyze` Mis-Infers Multi-Field Struct Parameters as Borrowed (`hnsw_vec_search`, `json_dom`, `rtree_gis`, `db_columnar_simd_agg`, `db_bplus_mvcc_range_scan`)
- **Ghidra Proof (`hnsw_vec_search` `sorted_insert`, `ev_e64eda20c84d6062c8282aaeaa0e9a45f3f63598313d90f9c9a5ea0c26925479`, lines 31–62):**
  ```c
  puVar7 = (ulong *)*param_2;                 // s.ids
  puVar7[-2] = puVar7[-2] + 1;                // BUMPS rc 1 -> 2 because param_2 (s: Buf) is BORROWED!
  local_68 = (ulong *)param_2[1];             // s.ds
  local_68[-2] = local_68[-2] + 1;            // BUMPS rc 1 -> 2!
  if (((puVar7[-1] & 0x4008) == 0x4000) && (puVar7[-2] == 1)) { ... } // ALWAYS FALSE! DEAD FAST PATH!
  ```
- **Exact Compiler Source Cause:**
  1. [`zed/selfhost/stage1_driver/rc_borrow_analyze.zed:143-175`](../../zed/selfhost/stage1_driver/rc_borrow_analyze.zed#L143-L175) (`inst_forces_owned`) only checks **direct** uses of `pv` (`IR_RET`, `IR_STORE_I64`, `IR_JMP`, `IR_CALL`). It **never** checks whether an RC child field loaded from `pv` (`ld = IR_LOAD_I64(pv, off)`) is subsequently `s1_rc_dup`'d and passed to a consuming/mutating operation (`s1_arr_set_checked_rc`, `s1_arr_push_rc`, `s1_box_set`, or a loop phi).
  2. Because `rc_borrow_analyze_workspace` runs **first** in [`ir_opt_pipeline.zed:396`](../../zed/selfhost/stage1_driver/ir_opt_pipeline.zed#L396) (before `optimize_field_steal_workspace` at line 407 and FIP reuse), it strips `s1_rc_drop(pv)` from `sorted_insert`, `heap_push`, `add_or_split`, `agg_selected`, and `json_dom` token/DOM builders — **permanently blocking `ir_opt_field_steal` from stealing child arrays with `rc == 1`** and forcing COW copies + trie demotion on every call!
- **Concrete Fix:** In `rc_borrow_analyze.zed:143-175`, add a 12-line check: if `pv` has an `IR_LOAD_I64(pv, off)` result `ld` that is `s1_rc_dup`'d and flows into any owned consumer (including `s1_arr_set*`, `s1_arr_push*`, `s1_box_set`, `IR_JMP` loop phi, or an owned callee arg), return `true` (force `pv` **OWNED** so `ir_opt_field_steal` steals `ld` in-place with `rc == 1` and `ir_opt_fip_reuse` reuses the struct box!).

#### Compiler Trigger 1C: `lower_with.zed` & `ir_opt_field_steal_helpers.zed` Fail to Steal Fields Across Multi-Statement `with` Updates (`rtree_gis` 29.00x, `db_bplus_mvcc_range_scan` 13.36x, `db_btree_wal_engine` 20.51x, `db_mvcc_ssi_txns` 13.30x)
- **Pattern (`rtree_gis.zed:255-259`, `db_bplus_mvcc_range_scan.zed:282-290`):**
  ```zed
  bb1 = sbox(rt.bb, shl(u, 5) + shl(c, 2), b);  // read BEFORE `with` -> dup rt.bb (rc = 2)!
  cn1 = si(rt.cnt, u, c + 1);                   // read BEFORE `with` -> dup rt.cnt (rc = 2)!
  r1 = rt with { bb = bb1, ref_id = si(rt.ref_id, shl(u, 3) + c, rid), cnt = cn1 };
  ```
- **Exact Compiler Source Cause:**
  1. [`zed/selfhost/stage1_driver/lower_with.zed:364-419`](../../zed/selfhost/stage1_driver/lower_with.zed#L364-L419) (`try_linear_take_with`) ONLY inserts `s1_box_take_field` for fields read *syntactically inside* `with { ... }`, completely missing fields (`rt.bb`, `rt.cnt`, `t.keys`, `t.vals`) read in preceding `let` statements. Furthermore, [`lower_with.zed:284`](../../zed/selfhost/stage1_driver/lower_with.zed#L284) (`scan_with_reads`) aborts for ALL fields if the base variable itself appears anywhere inside `with { ... }`.
  2. [`zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed:164-184`](../../zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed#L164-L184) (`scan_steal_dup_rng`) ONLY permits stealing when `ba` terminates in `s1_rc_drop(ba)` — it **rejects** `s1_box_set(ba, nw, fp, new_val)` overwriting the exact same field `fp = off / 8`, even though `s1_box_set` unconditionally drops the old slot `fp`!
- **Concrete Fix:** Extend `scan_steal_dup_rng` (`ir_opt_field_steal_helpers.zed:164-184`) and `fs_can_steal_dup` so `s1_box_set(ba, nw, fp, _)` (where `fp == off / 8` and `ba` is uniquely consumed) counts as a field-consuming sink for slot `fp` (zeroing slot `fp` via `s1_box_take_field` before `sbox(rt.bb, ...)` so `rt.bb` arrives with `rc == 1`, and `s1_box_set` sees a null slot and writes `bb1` in-place!).
- **Combined Savings (1A + 1B + 1C):** Eliminates **~60–80%** of retired instructions across all 12 trie-afflicted benchmarks, dropping their geomean from **13.34x → ~4.0–4.8x**!

---

### Finding 2 [x64 + ARM64 REGISTER ALLOCATION & SPILLS]: 9-GPR Pool on x64 (45.8% Spills in `agg_selected`) & Checked-Int Clobbering on ARM64
- **Binary Proof (`db_columnar_simd_agg_z_x64`):**
  - `agg_selected` (`ev_f6697fe8d655419...`, `ev_0ee049803294f67b26fd67524cc455ede67ecb6597443b3e6097c3dc0effeffb`): **5,392 instructions**, **2,472 stack spills/reloads (45.8% of every instruction!)**, 243 BigInt checks, 253 calls.
  - `fill_and_filter` (`ev_2fa76f6dc1851b042a81330cafcea811194c388d52544cdd76fe310354b5d0be`, `0x40c58e..0x40c5b1`): spills loop-invariant constants `1`, `2`, `3` to `-0x68(%rbp)`, `-0x78(%rbp)`, `-0x90(%rbp)` and reloads `len` (`-0x58(%rbp)`) on every array write!
  - `select_neighbors` (`ev_4e8d4204fa0602f...`): 204/666 insns (**30.6%**) are stack spills; `sift_down` (`ev_24a4a60a2115d65...`): 207/761 (**27.2%**) spills.
- **Exact Compiler Source Causes:**
  1. **x64 (`zed/backend/x64_full/regalloc.zed:28`):**
     ```zed
     local GPR_POOL_REG = { 0 <-> 3, 1 <-> 12, 2 <-> 13, 3 <-> 14, 4 <-> 15, 5 <-> 7, 6 <-> 6, 7 <-> 8, 8 <-> 9 };
     ```
     Only **9 GPRs** (`rbx, r12–r15, rdi, rsi, r8, r9`) are allocatable; **5 of 14 usable GPRs (`rax, rcx, rdx, r10, r11` = 35.7% of the register file!)** are permanently excluded as scratch, AND `ir_opt_licm_scalar` hoists small constants (`1, 2, 3`) out of loops into live ranges that then get spilled onto the stack instead of rematerialized as `imm8`/`imm32`!
  2. **ARM64 (`zed/backend/arm64_full/regalloc.zed:119-121`):**
     ```zed
     is_bi = !fn.cryptosafe && ir_op_is_checked_int(op, gi(fn.imm, i, 0));
     c_now = calls + (if ir_op_is_call(op) || is_bi then 1 else 0);
     ```
     Every single checked integer op on ARM64 is marked as a full clobbering call (because [`arm64_full/lower_bigint.zed:190-200`](../../zed/backend/arm64_full/lower_bigint.zed#L190-L200) emits inline `BL s1_int_*_slow` without an out-of-line caller-save-preserving cold stub like x64's `x64_cold_stubs.zed`!). That wipes out all 16 caller-saved GPRs (`x0..x15`) across any loop with checked arithmetic.
- **Concrete Fix:** (a) Add `rax`, `rcx`, `rdx` (and `r10` outside scratch windows) to `GPR_POOL_REG` + rematerialize `IR[#const_i64]` fitting `imm32` instead of spilling; (b) give `arm64_full/lower_bigint.zed` out-of-line preserving cold stubs (matching `x64_cold_stubs.zed`) and remove `|| is_bi` from `arm64_full/regalloc.zed:120`.
- **Estimated Savings:** **20–35%** instruction reduction across register-heavy SQL/columnar loops (`agg_selected`, `build_table`, `fill_and_filter`, `probe_groups`).

---

### Finding 3 [PER-ELEMENT & PER-OP MICRO-WASTE]: Dead `old_w` Load on Every Flat `[int]` Store + Un-GVN'd Checked Ops + Un-Inlined `row_passes` + 31-Bit Lemire Div Guard

1. **Dead `mov (%r8), %rax` Load Before Every Flat `[int]` Write (`fill_and_filter` `0x40c649`, `0x40c697`, `0x40cb7f`, `sl_put` `0x4110c4`):**
   - **Source:** [`zed/selfhost/stage1_driver/lower_arr_fast.zed:464-468`](../../zed/selfhost/stage1_driver/lower_arr_fast.zed#L464-L468) emits `old_w = irb_load_i64(b25, elem_addr, 0)` before `irb_store_i64(b25o, elem_addr, val_w, 0)` purely to feed `emit_int_rc_guard(..., "s1_int_drop", old_w)`. When [`ir_opt_bigint_elim_rewrite.zed`](../../zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed) strips `s1_int_drop(old_w)`, [`ir_opt_scalar.zed:283-290`](../../zed/selfhost/stage1_driver/ir_opt_scalar.zed#L283-L290) (`is_dce_pure`) refuses to delete `IR[#load_i64]`, leaving a dead L1 memory load before **every single flat `[int]` store in the entire language**!
   - **Fix:** When `strip_and_mark_dead_ext` (`ir_opt_bigint_elim_rewrite.zed:240+`) marks `s1_int_drop(old_w)` dead, also mark `old_w` dead if `ops[old_w] == IR[#load_i64]`, `uses[old_w] == 1`, and the immediately following op is `IR[#store_i64]` to the exact same `(base, disp)` (guaranteed non-trapping!).
   - **Savings:** Eliminates 1 load + 1 register live range on 100% of flat `[int]` writes (~6–12% on write-heavy flat benchmarks like `build_table`, `fill_and_filter`, `gen_lineitem`, `bloom_cuckoo_filter`).

2. **GVN Skips ALL `IR_INT_CHECKED` Ops (`ir_opt_gvn.zed:82`) & Blocks Power-of-2 Strength Reduction:**
   - **Ghidra Proof:** In `late_mat_aggregate` (`ev_79ab1921aca6bd9487126637c2f0c01b49d57bc84d06ddda830b93f60578b4b7`, lines 242–246), `gp + 1` is computed **twice** with two `SCARRY8` overflow checks; in `sift_down` (`ev_26840491ebb886ecac17e24509c43e89761b2ec0df8903d830e0fc4003bad54f`, lines 47–55), `root * 2 + 1` is computed **twice** with four `SCARRY8` checks; in `select_neighbors` (`ev_ac842aa5f0b597dcb3e318d880df23515ddca6ffc9d47b7280b2f18082ee0814`, lines 195–217), `id * 16` stays a checked `imul` + `g_s1_bigint_active` branch inside the inner loop instead of `shl 4`!
   - **Source:** [`zed/selfhost/stage1_driver/ir_opt_gvn.zed:82`](../../zed/selfhost/stage1_driver/ir_opt_gvn.zed#L82): `local is_pure_gvn_op(op, im) = if is_imm_key_op(op) { true } else if im != 0 { false } ...`. Because `IR_INT_CHECKED` sets `im = 1`, GVN ignores ALL checked arithmetic! Yet two identical dominating `IR_INT_CHECKED` ops on the same SSA operands have identical deterministic values and overflow behavior (and `s1_int_add/mul_slow` is referentially transparent when `uses` are preserved by RC).

3. **Hot Predicate `row_passes` Blocked From Inlining by Raw Pre-Optimization Op Budget (`db_columnar_simd_agg` = 30.8% of total runtime!):**
   - **Ghidra Proof (`ev_457791bae3849e908c62ef61ab226c3e2abbd4f7e152bdedee92256864f90fbb`):** `row_passes` (7 `gi(...)` column reads + 2 shift guards = 645 x64 insns) is called **4 times per loop iteration** from `filter_batch_4x`, re-loading all 6 `ColumnTable` array pointers and 6 `QuerySpec` fields and re-checking all 7 `meta & 0x4000` flat flags on every single row!
   - **Source:** [`zed/selfhost/stage1_driver/ir_opt_pipeline.zed:335-343`](../../zed/selfhost/stage1_driver/ir_opt_pipeline.zed#L335-L343) sets `hot_max_ops: 240`. Because each `gi(...)` expands to ~35 Low-ZIR ops (`lower_arr_fast.zed:353`), a 7-line predicate function hits ~280 ops and misses inlining — which in turn prevents `ir_opt_arr_licm` from hoisting all 6 column base pointers and `len` checks out of the 4x batch loop!
   - **Fix:** Discount cold-fallback blocks (`s1_arr_get_checked` / `IR_INT_CHECKED` slow paths) when counting callee size in `ir_opt_pgo_inline.zed`, or raise `hot_max_ops` to `420` for leaf functions called inside loops.

4. **Double-Allocation + Per-Iteration `if (i == 0)` Branch in `for _i in 0..<n { 0 }` (`run_query` & `sl_put`):**
   - **Ghidra Proof (`ev_79ab1921aca6bd9487126637c2f0c01b49d57bc84d06ddda830b93f60578b4b7` lines 79–140, `ev_967fd414597080b4a04499e18bc1d65a036659483e7aab917d0821f058c5d97b` lines 33–46):** Every `zeros(n)` allocates `n*8` bytes via `s1_heap_alloc`, fills it with a scalar loop containing `if (i == 0) *base = 0; else *ptr = 0;`, then calls `s1_arr_from_words_rc` which allocates a **second** `S1Arr` buffer, `memcpy`s all `n` words, and frees the first buffer!
   - **Source:** [`zed/selfhost/stage1_driver/lower_for.zed:163,237`](../../zed/selfhost/stage1_driver/lower_for.zed#L163) & [`lower_v3_for_builtins_ext.zed:252`](../../zed/selfhost/stage1_driver/lower_v3_for_builtins_ext.zed#L252) (`emit_for_presize_preheader`).
   - **Fix:** Directly allocate a flat `S1Arr` via `s1_arr_alloc_zeroed(n)` (`calloc`/slab zeroed) for `for _ in 0..<n { 0 }` (and fill directly into `S1Arr.u.f.data` for general presized comprehensions!).

5. **31-Bit Lemire Division Fallback Branch on `div 100` / `div 10000` (`x64_full/fast_rem_bounds.zed:22,424`):**
   - **Ghidra Proof (`ev_79ab1921aca6bd9487126637c2f0c01b49d57bc84d06ddda830b93f60578b4b7`, lines 231–238):** `if (0x7fffffff < uVar15) { uVar15 % 100; } ... uVar15 / 100;` — emits a branch + `idiv` slow path on every revenue/tax division because [`x64_full/fast_rem_bounds.zed:22,424`](../../zed/backend/x64_full/fast_rem_bounds.zed#L22) restricts Lemire magic multiply to `|x| <= 2^31 - 1` instead of full 64-bit Granlund–Montgomery `imul rdx` (`mulq` high half).

---

### Finding 4 [CROSS-ARCH VECTORIZATION GAP — x64 AVX2, ARM64 NEON, WASM SIMD128]: Zero Vectorization Across All Columnar & HNSW Kernels

| Benchmark | C99 x64 (`-O3 -march=native`) | C99 ARM64 (`-O3`) | Zed x64 (`x64_full`) | Zed ARM64 (`arm64_full`) | Zed WASI (`wasm_full` / WAMI) |
|---|---|---|---|---|---|
| `hnsw_vec_search` (`dist2_vecs`, 16×`f64`) | **4× AVX2 `vsubpd` + 4× `vmulpd` (`ymm0–ymm7`)** (`0x403367`) | **8× NEON `fsub.2d` + 8× `fmul.2d` + `faddp`** (`0x1358`, 183 NEON insns) | **0 AVX2** (scalar `subsd`/`mulsd`, `ev_4e8d4204fa0602f...`) | **0 NEON** (`peephole_neon.zed:52` lacks `#l2DistF64`) | **0 `v128` SIMD128** + heap-boxes EVERY `f64` (`func[28]`)! |
| `db_columnar_simd_agg` (filter + agg) | **58 AVX2/SSE SIMD insns** (`ev_2629266c3134930...`) | **145 NEON + 177 `ccmp`/`csel`/`madd`** (`0xb80`) | **0 SIMD** across all 3 hot funcs (`ev_87f798...`, `ev_847fd2...`, `ev_f6697f...`) | **0 NEON**, `ccmp_fuse` blocked by un-inlined `row_passes` | Fails strict shift refinement; `wasm_full/simd128_lower.zed` only covers 7 toy ops |

- **Exact Compiler Source Causes:**
  1. [`zed/backend/x64_full/simd_avx2_lower.zed:73-78,131`](../../zed/backend/x64_full/simd_avx2_lower.zed#L73-L78): `is_disqual_op` rejects any loop containing a cold `s1_arr_get_checked` fallback call, AND `nsq = (fs == 0 && ...)` (`line 131`) rejects any `fsub`+`fmul`+`fadd` L2 distance kernel (`dist2_vecs`)!
  2. [`zed/backend/arm64_full/peephole_neon.zed:52`](../../zed/backend/arm64_full/peephole_neon.zed#L52): `NeonKernelKind` only defines `#dotF64 | #axpyF64 | #mapAddF64 | #mapMulF64` (no `#l2DistF64`, no integer `cmeq`/`cmgt`/`and` columnar filter SIMD).
  3. [`zed/backend/arm64_full/lower_bigint.zed:173-250`](../../zed/backend/arm64_full/lower_bigint.zed#L173-L250): Checked integer ops emit 4-insn `ADRP+ADD+LDR+CBNZ` (reloading `g_s1_bigint_active` every op) + `MOVZ x10, #63; ASRV x10, x8, x10; CMP x9, x10` (3 instructions that collapse to 1 instruction `CMP x9, x8, ASR #63`!).

---

### Finding 5 [WASI LINEAR-MEMORY & CALL CHURN]: 4 GiB Bump-Allocator OOM + 710x Call Blowup + Checked-Mul `i64.div_s`

Direct `wasm-objdump -d` comparison of `zedc build --target wasm32-wasi` vs Clang `wasm32-wasip1 -O3`:

| Benchmark | Zed WASI Insns | Zed WASI `call`s | C99 WASI Insns | C99 WASI `call`s | Call Ratio | Runtime (`wasmtime`, scale=1) |
|---|---:|---:|---:|---:|---:|---|
| `sqlite_btree_join` | 19,005 | **3,549** | 3,535 | **5** | **710x** | **TRAP `func[4]` `0x234` (4 GiB OOM)** |
| `hnsw_vec_search` | 18,735 | **3,294** | 6,120 | **31** | **106x** | 7,531,870,647 insns (~370x C99) |
| `db_lsm_bloom_compaction` | 18,216 | **3,428** | 4,776 | **23** | **149x** | 2,929,815,743 insns (460x C99) |
| `bloom_cuckoo_filter` | 10,461 | **1,865** | 3,479 | **6** | **311x** | 603,132,487 insns (~247x C99) |
| `json_dom` | 17,658 | **3,362** | 10,183 | **262** | **12.8x** | 1,675,638,256 insns (~146x C99) |

Disassembly of `sqlite_btree_join_z_wasi.wasm` & `db_bplus_mvcc_range_scan_z_wasi.wasm` pinpoints **four fatal WASI defects**:
1. **Unconditional $O(N)$ Array Copy + Monotonic Never-Freeing 4 GiB Bump Allocator (`func[4]` & `func[25]`):** `func[25]` (`0x614..0x62c`) unconditionally calls `call 21` (full slice copy of `0..arr.len`) on every `.set()` via `func[4]` (`global[0] = (global[0] + size + 15) & ~15; if > 0xFFFFFFF0 unreachable;`), with **zero RC header, zero in-place reuse, and zero deallocation** — exhausting all 4 GiB of WASM32 address space at scale=1 on `db_bplus_mvcc_range_scan`, `btree_join`, and `sqlite_btree_join`!
2. **Heap-Boxing Every `f64` Arithmetic Result (`func[28]` → `func[9]` → `func[4]`):** Every `f64` op in `hnsw_vec_search` allocates 8 bytes on linear memory to box the `f64` with tag `10`, then immediately unboxes it via `func[26]`!
3. **Non-Inlined Tagged-SMI Boxing/Unboxing (`func[10]` = 789 calls, `func[11]` = 840 calls, `func[24]` = 6 nested calls per `arr_get`, `func[31]` = 168 calls for `checked_i64_add`):** Dynamic 4-bit tag boxing turns every scalar loop into thousands of nested helper calls instead of unboxed Wasm `i64`/`f64` locals.
4. **Pure-Zed `wasm_full` Checked-Multiply Emits `i64.div_s` (`zed/backend/wasm_full/lower_bigint.zed:173-193`):** Even in the pure-Zed `wasm_full` backend, every `IR_INT_CHECKED` multiply emits **28 Wasm ops including a full 64-bit signed division (`(a * b) / a != b`)**, and every checked add/sub emits **24 Wasm ops** (`wasm_full/lower_bigint.zed:131-145`). Running `ir_opt_bigint_elim` + replacing `(a*b)/a != b` with 32×32 high-word check (or `i64.clz` fast-path) cuts checked mul cost by >10x.

---

## 5. Prioritized Top-5 Actionable Fixes & Projected Impact

| Priority | Fix | Exact Compiler File(s) & Line(s) | Estimated Impact on Batch 08 |
|---:|---|---|---|
| **P0 (Correctness)** | **Fix countdown `CC[#ge]` lower bound in `refine_iv_down`** — compute `lv.lo - sc.dm` (yielding `-1` for `while l >= 0; l' = l - 1`) instead of clamping `sc.dm <= 1` to `0`. | [`zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:418`](../../zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed#L418) (paired with `find_loop_guard:166-167`) | Fixes **100% infinite-loop miscompilation** in `db_lsm_bloom_compaction` (`∞ → ~8x`, then `~2.5x` with fixes below) and any `while i >= 0; i' = i - 1` loop language-wide. |
| **P1 (Biggest Perf Win)** | **Eliminate spurious `rc == 2` → irreversible trie demotion** via 3 coordinated fixes: (A) schedule pure reads (`arr_get`/`arr_len`) BEFORE consuming `arr.set`/`arr.push` args (sound for all indices under value semantics); (B) force owned params in `rc_borrow_analyze` when a loaded RC field flows into a mutator/phi; (C) allow `s1_box_set(ba, nw, fp, _)` as a steal sink in `fs_can_steal_dup` + multi-statement `with` stealing. | [`lower_call.zed`](../../zed/selfhost/stage1_driver/lower_call.zed) / [`rc_pass_emit.zed:152`](../../zed/selfhost/stage1_driver/rc_pass_emit.zed#L152); [`rc_borrow_analyze.zed:143-175`](../../zed/selfhost/stage1_driver/rc_borrow_analyze.zed#L143-L175); [`ir_opt_field_steal_helpers.zed:164-184`](../../zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed#L164-L184); [`lower_with.zed:364-419`](../../zed/selfhost/stage1_driver/lower_with.zed#L364-L419); [`rt_shim.c:4198`](../../zed/selfhost/stage1_driver/rt_shim.c#L4198) | Cuts **60–80%** of instructions on **12/22 benchmarks** (`rtree_gis` 29x→~5x, `sqlite_btree_join` 27x→~4.5x, `db_btree_wal_engine` 20.5x→~4.5x, `db_bplus_mvcc` 13.4x→~3.5x, `db_duckdb` 10.9x→~3.5x, `hnsw` 11.9x→~5x). **Batch geomean: 8.67x → ~4.1x!** |
| **P2 (Register Pressure & Spill Elim)** | **Expand x64 allocatable GPRs (`+rax, +rcx, +rdx` + rematerialize `imm32` constants) & add ARM64 preserving cold stubs for checked ints** (removing `\|\| is_bi` clobber barrier in ARM64 regalloc + fusing `CMP x9, x8, ASR #63`). | [`zed/backend/x64_full/regalloc.zed:28`](../../zed/backend/x64_full/regalloc.zed#L28); [`zed/backend/arm64_full/regalloc.zed:119-121`](../../zed/backend/arm64_full/regalloc.zed#L119-L121); [`zed/backend/arm64_full/lower_bigint.zed:173-250`](../../zed/backend/arm64_full/lower_bigint.zed#L173-L250) | Cuts **20–35%** of instructions on register-heavy flat loops (`agg_selected` 45.8% spills → <10%, `fill_and_filter`, `build_table`, `probe_groups`) across x64 & ARM64. |
| **P3 (IR Scalar / Inline / Dead-Load Cleanup)** | **(a)** Delete dead `old_w = IR[#load_i64]` when `s1_int_drop(old_w)` is stripped before `IR[#store_i64]` to the same address; **(b)** allow GVN on deterministic `IR_INT_CHECKED` ops; **(c)** exclude cold fallback blocks from `ir_opt_pgo_inline` op count so `row_passes` inlines into `filter_batch_4x`; **(d)** lower `for _ in 0..<n { 0 }` directly to `s1_arr_alloc_zeroed(n)` + 64-bit Granlund–Montgomery `div`/`mod`. | [`lower_arr_fast.zed:464-468`](../../zed/selfhost/stage1_driver/lower_arr_fast.zed#L464-L468) + [`ir_opt_scalar.zed:283`](../../zed/selfhost/stage1_driver/ir_opt_scalar.zed#L283); [`ir_opt_gvn.zed:82`](../../zed/selfhost/stage1_driver/ir_opt_gvn.zed#L82); [`ir_opt_pipeline.zed:335`](../../zed/selfhost/stage1_driver/ir_opt_pipeline.zed#L335); [`lower_for.zed:163`](../../zed/selfhost/stage1_driver/lower_for.zed#L163); [`x64_full/fast_rem_bounds.zed:424`](../../zed/backend/x64_full/fast_rem_bounds.zed#L424) | Cuts **25–45%** on flat-only benchmarks (`db_columnar_simd_agg` 5.22x→~2.5x, `bplus_index_scan`, `parquet_rle_columnar`, `bloom_cuckoo_filter`). **Batch geomean: ~4.1x → ~2.2x!** |
| **P4 (WASI + Cross-Arch SIMD)** | **WASI:** Unbox typed `i64`/`f64` locals, add RC-based `rc == 1` in-place `arr_set` + free-list allocator in WASI runtime (eliminating 4 GiB OOM & $O(N^2)$ copies), and eliminate `i64.div_s` in [`wasm_full/lower_bigint.zed:173-193`](../../zed/backend/wasm_full/lower_bigint.zed#L173-L193). **SIMD:** Allow hoisted-guard cold calls & `#l2DistF64` (`fsub+fmul+fadd`) in [`x64_full/simd_avx2_lower.zed:73,131`](../../zed/backend/x64_full/simd_avx2_lower.zed#L73) and [`arm64_full/peephole_neon.zed:52`](../../zed/backend/arm64_full/peephole_neon.zed#L52). | [`zed/backend/wasm_full/lower_bigint.zed:173-193`](../../zed/backend/wasm_full/lower_bigint.zed#L173-L193); WAMI WASI runtime (`func[4,10,11,24,25,28]`); [`x64_full/simd_avx2_lower.zed:73,131`](../../zed/backend/x64_full/simd_avx2_lower.zed#L73); [`arm64_full/peephole_neon.zed:52`](../../zed/backend/arm64_full/peephole_neon.zed#L52) | Fixes **3/8 WASI 4 GiB OOM traps**, cuts WASI runtime **50x–200x**, and unlocks 2x–4x AVX2/NEON speedup on `hnsw_vec_search` and `db_columnar_simd_agg` (**Batch geomean → ~1.5–1.8x**). |
