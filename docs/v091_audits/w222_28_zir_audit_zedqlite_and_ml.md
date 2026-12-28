# Wave 222-28 ZIR & Low-ZIR Audit: `zedqlite_vs_sqlite` and ML / Tensor / Transformer Benchmarks

- **Audit ID**: `w222_28_zir_lowzir_audit_bench_zedqlite_ml`
- **Compiler Under Audit**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Repositories Audited**: `ZedPL/zedc` (`zed/selfhost/stage1_driver/`), `ZedPL/zed-benchmarks` (`benchmarks/zedqlite_vs_sqlite`, `ml_llama_q4_gemv`, `ml_torch_autograd`, `ml_jax_vmap_scan`, `ml_pushdown_shootout`, `linalg_dense_matmul`, `float16_quant_gemv`), and `ZedPL/libzed` (`src/zedqlite/`, `src/ml/`, `tests/ml_transformer_test.zed`)
- **Scope**: End-to-end ZIR/Low-ZIR lowering, pass-pipeline wiring, emitted `x86_64` object disassembly (`objdump -dr`, `readelf -r`), root-cause attribution of `zedqlite`'s ~80x gap vs C `libsqlite3` and ML/tensor/transformer kernel overhead, and a phased optimization plan.

## 1. Executive Summary

Compiling and disassembling all 8 benchmark targets with `s1_v25 check` and `s1_v25 emit-obj` exposes a sharp set of systemic compiler-pipeline and data-representation causes behind `zedqlite`'s ~80x gap vs C `libsqlite3` and the remaining 2.5x–3.0x gap (plus high transformer-attention overhead) in the ML/tensor kernels:

1. **93.6% of all call sites in `zedqlite_vs_sqlite` (48,226 / 51,511) are runtime helper calls**, led by `s1_rc_drop` (12,333), `g_s1_bigint_active` guards (11,725 relocations), `s1_int_drop` (6,819), `s1_arr_empty` (3,189), `s1_arr_get_checked` (3,160 vs 230 unchecked — 93.2% checked), `s1_box_alloc` (2,781), `s1_int_dup` (1,713), `s1_box_pair_rc` (1,419), `s1_int_cmp_slow` (1,409), `s1_int_bitand` (1,354), and `s1_int_add_slow` (1,266).
2. **One-line closed-world visibility bug in `ir_opt_multival_reg_ret.zed:372`**: `scan_ineligible_callees` disqualifies `!fns[i].is_local` instead of `collect_exported_fn_mask(fns)[i] != 0` (`types.zed:423-430`). Because `libzed::zedqlite` is factored across 30 modules, 100% of cross-module 2-word tuple returns (`get_varint`, `put_varint_into`, `pager_take_page`, `pager_alloc_page`, `bt_search_table_leaf`) fail `(rax, rdx)` register-return scalarization and heap-allocate on every call. `get_varint` (`varint.zed:93`) compiles to **852 x86-64 instructions** with **8 `s1_box_alloc`** and **52 total calls** (vs ~15 inline instructions in C `sqlite3GetVarint`).
3. **Zero Perceus FIP reuse and dead borrow-read pass**: `s1_try_reuse`, `s1_box_alloc_reuse`, and `s1_arr_get_unchecked_borrowed` emit **0 relocations across all 8 binaries**. `ir_opt_pipeline_beyond_perceus.zed:330` invokes `optimize_arr_borrow_read_fn` without ever interning `"s1_arr_get_unchecked_borrowed"` (interning exists only in unused `optimize_arr_borrow_read_ext` at `ir_opt_arr_borrow_read.zed:391`), making the pass a complete no-op.
4. **Workspace-wide BigInt pessimism cascades into Beyond-Perceus gating**: `workspace_is_bigint_free_with_sigs` (`ir_opt_bigint_elim_rewrite.zed:315-355`) returns `false` for the entire 603-function workspace if any single reachable function contains an un-narrowed `IR_INT_CHECKED` op or `s1_int_*` call. That single boolean then gates off `run_ir_opt_v12_sroa_record_unbox_fc` (step 32), `run_ir_opt_v13_escape_stack_promote_at` (step 33), and `run_ir_opt_v12_dead_store_rc_elim_with_stats` (step 34) at `ir_opt_pipeline_beyond_perceus.zed:319-327` for every struct storing an un-narrowed `int` (`VmState`, `Pager`, `BtCursor`, `TableLeafCell`, `SqlValue`).
5. **9 already-implemented, fail-closed Low-ZIR passes in `zed/selfhost/stage1_driver/` are completely unwired (`0` references in `ir_opt_pipeline*.zed`)**: `ir_opt_tagged_union_unbox`, `ir_opt_static_uniq_fip`, `ir_opt_v12_loop_cow_hoist`, `ir_opt_quic_slice_varint`, `ir_opt_iv_nonneg_bce`, `ir_opt_v12_avx2_fma_unroll4`, `ir_opt_slp_f64`, `ir_opt_v11_dense_tensor_bce_licm`, and `ir_opt_matmul_reg_jam`.
6. **8x page bloat and tagged-union array churn in `libzed::zedqlite`**: `Pager.pages` (`pager.zed:40`) stores each 4,096-byte page as `[int]` (32 KiB per page — 8x SQLite's `uint8_t[4096]`), every byte write goes through `set_i` -> `s1_arr_set_checked_rc` + `s1_rc_drop_tagged` + `s1_arr_empty`, and `SqlValue` (`value.zed:21`) turns `[SqlValue]` into a heap-boxed `taglist` (`1,145` `s1_rc_drop_taglist`, `445` `s1_rc_dup_taglist`, `358` `s1_box_pair_taglist`).
7. **Zero packed SIMD FP arithmetic and 26%–41.5% inner-loop spill density in ML / tensor / transformer kernels**: Across all 7 ML/tensor/transformer `.o` files, every detected `pd`/`ps` instruction is `xorpd` (scalar zeroing/negation); **0** `addpd`, `mulpd`, `vaddpd`, `vmulpd`, or `vfmadd*` instructions are emitted. In-loop `s1_int_*` and `s1_arr_get_checked` calls clobber all caller-saved registers, inflating stack frames to `232–584 B` and causing `26.3%–41.5%` stack-memory spill traffic in hot loops (`gemv_q4_q8`, `dot2x8_panel`, `linear_dw`, `gqa_attention`, `gqa_paged_attention`).

## 2. Benchmark Corpus & Emitted Low-ZIR / x86-64 Inventory

All 8 targets passed `s1_v25 check` and `s1_v25 emit-obj` cleanly with `0` errors (`ml_transformer_test.zed` emitted one `W_UNCALLED_TEST_FN` warning on `test_compiler_ad_vjp_parity`).

| Target | Fns | Structs | IR Blks | IR Insts | `.o` Bytes | x64 Insts | RT Calls / Total | Stack Ops | Scalar FP | Packed SIMD FP |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `zedqlite_vs_sqlite` | 603 | 41 | 9,126 | 53,693 | 4,570,080 | 647,294 | 48,226 / 51,511 (93.6%) | 91,779 (14.2%) | 534 | 0 (`xorpd`: 240) |
| `ml_llama_q4_gemv` | 26 | 2 | 448 | 2,603 | 59,928 | 10,026 | 380 / 442 (86.0%) | 1,926 (19.2%) | 443 | 0 (`xorpd`: 83) |
| `ml_torch_autograd` | 22 | 2 | 353 | 2,034 | 61,304 | 10,332 | 383 / 417 (91.8%) | 2,126 (20.6%) | 346 | 0 (`xorpd`: 78) |
| `ml_jax_vmap_scan` | 14 | 0 | 268 | 1,413 | 43,920 | 6,369 | 347 / 372 (93.3%) | 880 (13.8%) | 166 | 0 (`xorpd`: 30) |
| `ml_pushdown_shootout` | 34 | 1 | 370 | 2,674 | 81,744 | 13,383 | 563 / 614 (91.7%) | 2,019 (15.1%) | 832 | 0 (`xorpd`: 90) |
| `linalg_dense_matmul` | 20 | 2 | 315 | 2,261 | 58,896 | 9,472 | 471 / 500 (94.2%) | 1,739 (18.4%) | 182 | 0 (`xorpd`: 48) |
| `float16_quant_gemv` | 20 | 0 | 171 | 986 | 27,424 | 4,122 | 249 / 275 (90.5%) | 408 (9.9%) | 49 | 0 (`xorpd`: 8) |
| `ml_transformer_test` | 263 | 15 | 3,242 | 17,366 | 528,736 | 86,576 | 4,681 / 4,983 (93.9%) | 12,842 (14.8%) | 855 | 0 (`xorpd`: 274) |

### Key Runtime Symbol Relocation Counts (`readelf -r`)

| Benchmark | `g_s1_bigint_active` | `s1_rc_drop` | `s1_int_drop` | `arr_get_chk` | `arr_get_unchk` | `arr_push_rc` | `arr_set_chk` | `box_alloc` | `int_cmp_slow` | `int_bitand` | `try_reuse` / `borrowed` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `zedqlite_vs_sqlite` | 11,725 | 12,333 | 6,819 | 3,160 | 230 | 943 | 547 | 2,781 | 1,409 | 1,354 | 0 / 0 |
| `ml_llama_q4_gemv` | 73 | 77 | 75 | 36 | 1 | 33 | 3 | 3 | 27 | 10 | 0 / 0 |
| `ml_torch_autograd` | 73 | 83 | 70 | 26 | 5 | 30 | 0 | 3 | 32 | 9 | 0 / 0 |
| `ml_jax_vmap_scan` | 74 | 74 | 92 | 6 | 4 | 6 | 2 | 2 | 28 | 4 | 0 / 0 |
| `ml_pushdown_shootout` | 105 | 96 | 78 | 29 | 2 | 24 | 5 | 3 | 41 | 22 | 0 / 0 |
| `linalg_dense_matmul` | 127 | 94 | 82 | 30 | 14 | 17 | 0 | 3 | 54 | 0 | 0 / 0 |
| `float16_quant_gemv` | 44 | 69 | 38 | 7 | 1 | 9 | 0 | 1 | 16 | 14 | 0 / 0 |
| `ml_transformer_test` | 955 | 789 | 839 | 272 | 63 | 359 | 80 | 186 | 397 | 145 | 0 / 0 |

## 3. Deep-Dive Audit: `zedqlite_vs_sqlite` (~80x Gap vs C `libsqlite3`)

`zed-benchmarks/benchmarks/zedqlite_vs_sqlite/zed/main.zed` exercises 8 SQLite workloads (`bulk_insert` L788, `pk_point_select` L850, `idx_lookup_range` L916, `join_where` L921, `group_agg_order` L926, `oltp_mixed` L932, `linear_txn_sp` L938, `map_store_kv` L945) over `libzed/src/zedqlite/`.

### 3.1 Hot Engine Function Profiles (`zedqlite.o` Disassembly)

| Engine Function (`libzed::zedqlite`) | x64 Insts | Frame | Backedges | In-Loop Insts | Loop Spills | Dominant In-Loop Runtime Calls |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `vdbe_exec$vm_step` | 5,770 | 280 B | 361 | 5,735 | 761 | `s1_box_take_field`:116, `g_s1_bigint_active`:91, `s1_int_dup`:76, `s1_arr_empty`:75, `s1_rc_drop`:75, `s1_box_alloc`:54, `s1_rc_drop_tagged`:27, `s1_rc_drop_taglist`:22 |
| `btree$tbl_ins_leaf` | 5,745 | 232 B | 349 | 5,680 | 1,179 | `s1_rc_drop`:100, `s1_int_drop`:92, `g_s1_bigint_active`:75, `s1_arr_get_checked`:38, `s1_int_dup`:19, `s1_box_take_field`:18, `s1_box_alloc`:14, `s1_arr_set_checked_rc`:12 |
| `btree_page$bt_page_insert_cell` | 2,797 | 184 B | 141 | 2,738 | 580 | `g_s1_bigint_active`:51, `s1_int_drop`:45, `s1_arr_empty`:28, `s1_arr_get_checked`:22, `s1_arr_set_checked_rc`:20, `s1_rc_drop_tagged`:20, `s1_rc_drop`:20 |
| `record$encode_record` | 1,563 | 104 B | 82 | 1,505 | 194 | `g_s1_bigint_active`:42, `s1_rc_drop_taglist`:30, `s1_arr_get_checked`:12, `s1_rc_drop_tagged`:12, `varint_len`:8, `s1_rc_drop`:8, `s1_rc_dup_taglist`:6, `s1_arr_push_rc`:6 |
| `varint$get_varint` | 852 | 88 B | 32 | 811 | 185 | `s1_int_drop`:17, `s1_box_alloc`:8, `s1_arr_get_checked`:8, `s1_int_add_slow`:8, `s1_int_bitand`:6, `g_s1_bigint_active`:4, `s1_int_shl`:3 |
| `pager$pager_take_page` | 797 | 104 B | 24 | 750 | 140 | `s1_rc_drop`:18, `s1_arr_empty`:6, `s1_arr_get_checked`:4, `s1_box_take_field`:4, `s1_box_alloc`:4, `s1_arr_set_checked_rc`:2, `s1_rc_drop_tagged`:2 |
| `btree_page$bt_search_table_leaf` | 750 | 88 B | 36 | 700 | 173 | `s1_int_drop`:23, `s1_arr_get_checked`:8, `g_s1_bigint_active`:7, `s1_rc_drop`:6, `get_varint`:4, `s1_box_alloc`:4, `s1_int_bitand`:4, `s1_int_add_slow`:4 |
| `vdbe_exec$vm_reg` / `vm_cur` / `vm_pc` | 378 / 399 / 207 | — | — | — | — | `s1_box_take_field`:6/6/3, `s1_box_alloc`:2/2/1, `s1_arr_set_checked_rc`:2/2/0, `s1_box_pair_taglist`:2/0/0 |

### 3.2 Seven Pinpointed Hotspots Explaining the ~80x Gap

#### Hotspot Z1: 8x `[int]` Page Representation, COW Journal Clones, and Checked-Union Byte Writes (~8–15x impact)
- **Source**: `libzed/src/zedqlite/pager.zed:40` (`struct Pager { pages: [[int]], ... }`), `pager.zed:82-86` (`make_zero_page`), `pager.zed:138-150` (`pager_take_page`), `btree_page.zed:234-310` (`bt_extract_cells`, `bt_rebuild_page`, `bt_page_insert_cell`), `format.zed` (`write_db_header`: 3,923 insts, 67 `s1_arr_set_checked_rc`, 67 `s1_rc_drop_tagged`, 66 `s1_arr_empty`).
- **Low-ZIR Mechanism**:
  1. Each 4,096-byte SQLite page is stored as `[int]` (4,096 × 8-byte tagged words = **32 KiB** per page), inflating L1/L2 cache pressure by 8x and requiring a 4,096-iteration `push(0)` loop in `make_zero_page`.
  2. Every byte write uses `set_i(xs, idx, v)` -> `xs.set(idx, v) else #outOfBounds -> @sentinel []`. In Low-ZIR this lowers to `s1_arr_set_checked_rc` (returning a heap-boxed union `[int] | #outOfBounds`), followed by tag inspection, `s1_rc_drop_tagged`, and an `s1_arr_empty` fallback allocation (`bt_page_insert_cell`: 20 `s1_arr_set_checked_rc` + 20 `s1_rc_drop_tagged` + 28 `s1_arr_empty`).
  3. Inside transactions (`p.meta.in_txn == true`), `pager_take_page` (`pager.zed:142`) calls `pager_journal_page` which pushes `pg` into `saved_pages`, raising `pg`'s RC to `2`. The first byte write to that page then triggers a full 32 KiB COW copy inside `s1_arr_set_checked_rc`.
  4. `ir_opt_arr_uniq.zed` only eliminates checked-set overhead for single-loop flat-array shapes and cannot eliminate cross-call `set_i` wrappers; `ir_opt_v12_loop_cow_hoist.zed` and `ir_opt_static_uniq_fip.zed` are unwired (`0` pipeline refs).

#### Hotspot Z2: Cross-Module 2-Word Tuple Return Boxing Bug (~4–6x impact on B-tree search & varint decode)
- **Compiler Location**: `zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed:366-376` (`scan_ineligible_callees`).
- **Root Cause**: Line 372 marks any function with `!fns[i].is_local` as ineligible, whereas `collect_exported_fn_mask` (`zed/selfhost/stage1_driver/types.zed:423-430`) already distinguishes closed-world executables (`has_main == true` -> only `fns[i].is_export_c` is externally callable).
- **Measured Impact**: Every cross-module 2-word tuple return in `libzed::zedqlite` (`varint.zed:93` `get_varint`, `varint.zed:76` `put_varint_into`, `pager.zed:138` `pager_take_page`, `pager.zed:178` `pager_alloc_page`, `btree_page.zed:184` `bt_search_table_leaf`) is skipped by `ir_opt_multival_reg_ret`. In `bt_search_table_leaf` (`btree_page.zed:184-206`), each binary-search probe calls `get_varint` twice, heap-allocating 2 boxes per probe (`s1_box_alloc`: 8 in `get_varint`, 4 in `bt_search_table_leaf`) plus 1 box for `(idx, found)`.

#### Hotspot Z3: `SqlValue` Heap Boxing & `[SqlValue]` Taglist RC Churn (~3–5x impact on VDBE & record codec)
- **Source**: `libzed/src/zedqlite/value.zed:21` (`type SqlValue = #sqlNull | #sqlInt(v: int) | #sqlReal(v: f64) | #sqlText(v: Utf8String) | #sqlBlob(v: [int])`), `record.zed:81-120` (`encode_record`, `decode_val_body`), `vdbe_exec.zed:58` (`regs: [SqlValue]`).
- **Compiler Location**: `zed/selfhost/stage1_driver/ir_opt_tagged_union_unbox.zed` (**0 references in `ir_opt_pipeline*.zed`**).
- **Measured Impact**: Every `#sqlInt(i)` / `#sqlReal(r)` allocates a 2-word tagged box, and `[SqlValue]` arrays use tagged-element RC helpers (`1,145` `s1_rc_drop_taglist`, `445` `s1_rc_dup_taglist`, `358` `s1_box_pair_taglist`, `1,123` `s1_rc_drop_tagged`). `encode_record` allocates three separate `[int]` buffers (`sts`, `body`, `out0/out1`) and executes `30` `s1_rc_drop_taglist` + `12` `s1_rc_drop_tagged` + `6` `s1_rc_dup_taglist` calls per encoded row.

#### Hotspot Z4: Zero Perceus FIP Reuse on VDBE `VmState` & `Pager` (~3–4x impact on VDBE dispatch)
- **Source**: `libzed/src/zedqlite/vdbe_exec.zed:52-140` (`VmState`, `vm_pc`, `vm_reg`, `vm_cur`, `vm_push_row`).
- **Compiler Location**: `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed:319-327`, `ir_opt_field_steal.zed:19`, `ir_opt_static_uniq_fip.zed` (unwired).
- **Measured Impact**: Every VDBE instruction step unpacks the 11-field `VmState` via `s1_box_take_field` (`116` sites in `vm_step`, `6` in `vm_reg`, `6` in `vm_cur`), allocates a brand-new 11-word box via `s1_box_alloc` (`54` sites in `vm_step`, `2` in `vm_reg`, `2` in `vm_cur`), and drops the old box via `s1_rc_drop`. Across all 603 functions in `zedqlite.o`, `s1_try_reuse` and `s1_box_alloc_reuse` fire **0 times**. Because `bi_free == false`, `ir_opt_pipeline_beyond_perceus.zed:319-327` also disables `v12_sroa_record_unbox` (step 32), `v13_escape_stack_promote` (step 33), and `v12_dead_store_rc_elim` (step 34) for any function storing an un-narrowed `int` into a box.

#### Hotspot Z5: Workspace-Wide BigInt Deoptimization & Uninlined Bitwise Ops (~2–3x impact)
- **Compiler Location**: `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:228-247,315-355`; unwired `ir_opt_quic_slice_varint.zed`.
- **Measured Impact**: `workspace_is_bigint_free_with_sigs` fails globally whenever any reachable function has an un-narrowed `IR_INT_CHECKED` op or calls a `s1_int_*` runtime helper. This leaves `11,725` `g_s1_bigint_active` global loads, `6,819` `s1_int_drop`, `1,713` `s1_int_dup`, `1,409` `s1_int_cmp_slow`, `1,354` `s1_int_bitand`, `1,266` `s1_int_add_slow`, `612` `s1_int_sub_slow`, and `294` `s1_int_mul_slow` across `zedqlite.o`. Even byte-masked expressions like `bitAnd(get_i(page, off, 0), 255)` (`btree_page.zed:47`, `varint.zed:94`) call `s1_int_bitand` out-of-line instead of narrowing to an inline `and $0xff, %rax`.

#### Hotspot Z6: Dead `optimize_arr_borrow_read_fn` Pass & 93.2% Checked Array Reads (~1.5–2x impact)
- **Compiler Location**: `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed:330` calls `optimize_arr_borrow_read_fn(..., fc, exts.names)` without interning `"s1_arr_get_unchecked_borrowed"` (interning only happens in unused `optimize_arr_borrow_read_ext` at `ir_opt_arr_borrow_read.zed:391`); `ir_opt_iv_nonneg_bce.zed` is unwired (`0` refs).
- **Measured Impact**: `3,160` `s1_arr_get_checked` vs `230` `s1_arr_get_unchecked` (93.2% checked) and `0` `s1_arr_get_unchecked_borrowed` calls across `zedqlite.o`.

#### Hotspot Z7: Per-Step Cursor & Split Allocations (`btree_cursor.zed:38-42`, `btree_page.zed:234-249`)
- `pop_int` (`btree_cursor.zed:38-42`) allocates a fresh `[int]` and copies `xs.len - 1` elements on every B-tree upward step; `bt_extract_cells` (`btree_page.zed:234-249`) materializes `[[int]]` by pushing byte-by-byte into fresh `[int]` cell arrays on every split/compaction; `snap_has_page` (`pager.zed:105-109`) linearly scans `saved_pgnos` on every `pager_take_page`.

## 4. Deep-Dive Audit: ML, Tensor & Transformer Benchmarks

In `zed-benchmarks/results/ml_benchmarks.json`, the ML-3 suite achieves a `1.889x` geomean vs GCC `-O3` (`ml_jax_vmap_scan`: `0.887x`, `ml_llama_q4_gemv`: `2.564x`, `ml_torch_autograd`: `2.966x`). Inspecting the emitted x86-64 for all 7 ML/tensor/transformer targets exposes the exact Low-ZIR and codegen bottlenecks preventing `<1.0x` parity on quantized GEMV, autograd MLP, dense matmul, and transformer GQA/paged-KV attention.

### 4.1 Hot Kernel Inner-Loop Disassembly Metrics

| Benchmark / Kernel (`file:line`) | x64 Insts | Frame | Backedges | Loop Insts | Loop Spills (%) | Loop Scalar FP / SIMD FP | Key In-Loop Runtime Calls |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `ml_llama_q4_gemv`: `gemv_q4_q8` (`main.zed:268`) | 648 | 232 B | 24 | 612 | 254 (41.5%) | 3 / 0 | `s1_int_drop`:12, `bi_act`:11, `arr_get_chk`:5, `int_bitand`:2, `int_mul_slow`:2 |
| `ml_llama_q4_gemv`: `quantize_q8` (`main.zed:240`) | 625 | 152 B | 40 | 591 | 96 (16.2%) | 15 / 0 | `bi_act`:8, `trunc_i`:4, `arr_get_chk`:4, `s1_int_drop`:4, `int_cmp_slow`:4, `arr_push_rc`:3 |
| `ml_llama_q4_gemv`: `attn_step` (`main.zed:314`) | 1,276 | 392 B | 49 | 1,226 | 297 (24.2%) | 122 / 0 | `arr_get_chk`:5, `arr_push_rc`:4, `arr_empty`:2, `exp_f`:2, `rc_drop`:2 |
| `ml_torch_autograd`: `linear_dw` (`main.zed`) | 1,028 | 392 B | 34 | 984 | 334 (33.9%) | 26 / 0 | `s1_int_drop`:8, `bi_act`:7, `int_mul_slow`:4, `int_add_slow`:4, `int_cmp_slow`:3, `arr_get_chk`:2 |
| `ml_torch_autograd`: `linear_dx` (`main.zed`) | 901 | 376 B | 36 | 867 | 255 (29.4%) | 34 / 0 | `bi_act`:8, `s1_int_drop`:4, `int_cmp_slow`:3, `arr_get_chk`:2, `int_mul_slow`:2, `int_add_slow`:2 |
| `ml_torch_autograd`: `adamw_update` (`main.zed`) | 701 | 296 B | 27 | 612 | 120 (19.6%) | 38 / 0 | `arr_push_rc`:6, `rc_drop`:4, `arr_get_chk`:3, `arr_get_unchk`:2, `box_alloc`:1 |
| `ml_jax_vmap_scan`: `run_vmap_energy` (`main.zed`) | 697 | 104 B | 23 | 680 | 89 (13.1%) | 68 / 0 | `s1_int_drop`:10, `bi_act`:5, `int_cmp_slow`:4, `int_mul_slow`:2, `int_div_slow`:2 |
| `ml_jax_vmap_scan`: `run_ssm_kinematics` (`main.zed`) | 991 | 376 B | 45 | 969 | 233 (24.0%) | 42 / 0 | `arr_get_chk`:6, `rc_drop`:6, `int_to_lowfloat`:5, `bi_act`:3, `arr_push_rc`:3 |
| `ml_pushdown_shootout`: `q4k_row_dot` (`w1_q4k_gemv.zed`) | 636 | 264 B | 35 | 608 | 169 (27.8%) | 14 / 0 | `bi_act`:14, `s1_int_drop`:10, `arr_get_chk`:9, `int_to_lowfloat`:6, `int_bitand`:4, `int_shr`:2 |
| `ml_pushdown_shootout`: `run_w2_fused_mlp_vjp` (`w2_fused_mlp_vjp.zed`) | 3,052 | 504 B | 141 | 3,029 | 575 (19.0%) | 116 / 0 | `rc_drop`:28, `arr_get_chk`:14, `arr_empty`:11, `int_to_lowfloat`:10, `arr_push_rc`:10, `f64_bits_round_i64`:8 |
| `linalg_dense_matmul`: `dot2x8_panel` (`main.zed`) | 1,321 | 344 B | 26 | 1,299 | 472 (36.3%) | 64 / 0 | `arr_get_chk`:16, `arr_get_unchk`:4, `int_cmp_slow`:4, `bi_act`:3, `box_alloc`:2 |
| `linalg_dense_matmul`: `score_row_pair` (`main.zed`) | 1,381 | 280 B | 53 | 1,336 | 273 (20.4%) | 46 / 0 | `int_to_lowfloat`:18, `bi_act`:16, `int_cmp_slow`:9, `arr_get_unchk`:5, `rc_drop`:4 |
| `float16_quant_gemv`: `run_gemv` (`main.zed`) | 705 | 312 B | 31 | 674 | 191 (28.3%) | 20 / 0 | `bi_act`:12, `s1_int_drop`:9, `int_bitand`:7, `int_to_lowfloat`:5, `arr_get_chk`:4, `int_shr`:3 |
| `ml_transformer_test`: `gqa_paged_attention` (`transformer_block.zed`) | 3,527 | 440 B | 182 | 3,487 | 917 (26.3%) | 16 / 0 | `bi_act`:71, `s1_int_drop`:69, `int_cmp_slow`:42, `int_add_slow`:23, `int_mul_slow`:18, `rc_drop`:17, `arr_empty`:13, `arr_get_chk`:10 |
| `ml_transformer_test`: `gqa_attention` (`transformer_block.zed`) | 2,614 | 584 B | 136 | 2,584 | 762 (29.5%) | 72 / 0 | `bi_act`:40, `s1_int_drop`:31, `int_cmp_slow`:20, `int_mul_slow`:10, `int_add_slow`:9, `arr_empty`:5, `arr_get_chk`:4 |
| `ml_transformer_test`: `paged_kv_append_seq` (`paged_kv_cache.zed`) | 1,274 | 136 B | 51 | 1,208 | 199 (16.5%) | 0 / 0 | `rc_drop`:20, `s1_int_drop`:20, `bi_act`:15, `int_cmp_slow`:13, `arr_empty`:10, `int_mul_slow`:8, `arr_push_rc`:4, `box_alloc`:2 |

### 4.2 Five Pinpointed ML / Tensor / Transformer Bottlenecks

1. **Hotspot M1 — Zero Packed SIMD / AVX2 / FMA Codegen**: Every `pd`/`ps` opcode across all 7 ML/tensor/transformer `.o` files is `xorpd` (83 in `ml_llama_q4_gemv`, 78 in `ml_torch_autograd`, 48 in `linalg_dense_matmul`, 90 in `ml_pushdown_shootout`, 274 in `ml_transformer_test`). Three existing passes — `ir_opt_v12_avx2_fma_unroll4.zed` (4-wide AVX2 FMA dot/axpy/gemv), `ir_opt_slp_f64.zed` (strict-IEEE-754 AVX/AVX2 SLP), and `ir_opt_matmul_reg_jam.zed` (4x unroll-and-jam with `f64` scalar accumulator promotion) — all have `0` references in `ir_opt_pipeline*.zed`.
2. **Hotspot M2 — Extreme Inner-Loop Register Spilling (26%–41.5%)**: `gemv_q4_q8` (41.5% spills, 232 B frame), `dot2x8_panel` (36.3% spills, 344 B frame), `linear_dw` (33.9% spills, 392 B frame), `gqa_attention` (29.5% spills, 584 B frame), and `gqa_paged_attention` (26.3% spills, 440 B frame) spill accumulators and base pointers on almost every loop iteration because in-loop calls to `s1_int_*_slow`, `s1_int_drop`, `s1_int_to_lowfloat`, and `s1_arr_get_checked` clobber all SysV caller-saved GPRs and XMM0–XMM15.
3. **Hotspot M3 — In-Loop BigInt Checks on Tensor Shape Indexing**: Because tensor dimensions (`rows`, `cols`, `head_dim`, `n_heads`, `seq_len`, `kv_heads`) are unannotated `int` parameters or struct fields, `i * cols + j` cannot be proven `safe_i62`, leaving `g_s1_bigint_active` + `s1_int_mul_slow` + `s1_int_add_slow` + `s1_int_drop` inside inner loops (`gqa_paged_attention`: 71 `g_s1_bigint_active`, 69 `s1_int_drop`, 42 `s1_int_cmp_slow`; `q4k_row_dot`: 14 `g_s1_bigint_active`, 10 `s1_int_drop`).
4. **Hotspot M4 — Uneliminated 2D Tensor Bounds Checks**: `dot2x8_panel` executes `16` `s1_arr_get_checked` calls inside its 2×8 microkernel; `run_w2_fused_mlp_vjp` executes `14`; `gqa_paged_attention` executes `10`; `q4k_row_dot` executes `9`. `ir_opt_v11_dense_tensor_bce_licm.zed` (2D `M * N <= a.len` preheader versioning + `i * N` row-base LICM) and `ir_opt_iv_nonneg_bce.zed` are unwired (`0` refs).
5. **Hotspot M5 — Quantized Dequantization & Loop-Carried `.push()` Overhead**: `gemv_q4_q8`, `q4k_row_dot`, and `float16_quant_gemv:run_gemv` call `s1_int_bitand`, `s1_int_shr`, and `s1_int_to_lowfloat` inside the inner K-loop instead of inline `and`/`sar`/`cvtsi2sd`, while `adamw_update` (`6` `s1_arr_push_rc`), `attn_step` (`4` `s1_arr_push_rc`), and `paged_kv_append_seq` (`4` `s1_arr_push_rc`, `10` `s1_arr_empty`) grow output vectors via dynamic `.push()` rather than pre-allocated unique buffers.

## 5. Concrete Optimization Plan

### Phase P0 — High-Leverage Single-File Compiler Bug Fixes (Immediate, Low Risk)

1. **Fix closed-world callee eligibility in `ir_opt_multival_reg_ret.zed:372`**:
   - Replace `!fns[i].is_local` in `scan_ineligible_callees` with `exported[i] != 0` using `collect_exported_fn_mask(fns)` (`types.zed:423-430`).
   - **Expected impact**: Immediately eliminates `s1_box_alloc` on all cross-module 2-word tuple returns in `libzed::zedqlite` (`get_varint`, `put_varint_into`, `pager_take_page`, `pager_alloc_page`, `bt_search_table_leaf`) and `libzed::ml`; cuts `zedqlite_vs_sqlite` heap allocations by ~30–40%.
2. **Intern `"s1_arr_get_unchecked_borrowed"` before step 35 in `ir_opt_pipeline_beyond_perceus.zed:330`**:
   - Call `optimize_arr_borrow_read_ext` (or pre-intern `"s1_arr_get_unchecked_borrowed"` once in `bp_run_step` when `HAS_ARR_CALL` is set) so `ir_opt_arr_borrow_read` activates instead of returning early on `bp_find_ext == -1`.
   - **Expected impact**: Eliminates paired RC bump + `s1_rc_drop` on read-only array reads across `zedqlite` and `ml_transformer_test`.
3. **Decouple per-function BigInt-free analysis from global `workspace_is_bigint_free_with_sigs` (`ir_opt_bigint_elim_rewrite.zed:315-355` & `ir_opt_pipeline_beyond_perceus.zed:319-327`)**:
   - Compute per-function `fn_is_non_bi` (or SCC-level reachability excluding cold formatting/parser functions that call `s1_int_from_lit_str` / `parse_sql_int_exact`) and propagate `0 <= x <= 255` through `bitAnd(x, 255)` -> inline `IR_AND` + `non_bi = 1`.
   - **Expected impact**: Unlocks steps 32 (`v12_sroa_record_unbox`), 33 (`v13_escape_stack_promote`), and 34 (`v12_dead_store_rc_elim`) on `VmState`, `Pager`, `BtCursor`, and ML structs, and eliminates `g_s1_bigint_active` / `s1_int_drop` / `s1_int_bitand` from `get_varint`, `bt_search_table_leaf`, `gemv_q4_q8`, `q4k_row_dot`, and `gqa_paged_attention`.

### Phase P1 — Wire the 9 Existing Fail-Closed Low-ZIR Passes into `bp_pipeline_seq()` (`ir_opt_pipeline_beyond_perceus.zed:61-64`)

Wire each already-implemented pass behind `IrFuncSummary` feature gates and `ir_validate` fail-closed rollback, in dependency order:

| Priority | Unwired Pass (`zed/selfhost/stage1_driver/`) | Gate Bitmask | Primary Target Benchmarks | Expected Impact |
| ---: | --- | --- | --- | --- |
| 1 | `ir_opt_tagged_union_unbox.zed` | `box_call \| rc_pair_call` | `zedqlite_vs_sqlite` (`SqlValue`, `[int] \| #outOfBounds`) | Unboxes 2-word tagged unions into `(tag, payload)` vregs; slashes `s1_box_alloc` & `s1_rc_drop_tagged` |
| 2 | `ir_opt_static_uniq_fip.zed` | `box_call \| arr_call` | `zedqlite_vs_sqlite` (`VmState`, `Pager`, `bt_page_insert_cell`) | Activates `s1_try_reuse` / `s1_box_alloc_reuse` and prunes dead COW fallback blocks |
| 3 | `ir_opt_v12_loop_cow_hoist.zed` | `HAS_BACKEDGE & arr_call` | `zedqlite` (`bt_rebuild_page`, `make_zero_page`), `adamw_update`, `paged_kv_append_seq` | Hoists `ensure_unique` to loop preheader; eliminates per-iteration COW checks |
| 4 | `ir_opt_iv_nonneg_bce.zed` | `HAS_BACKEDGE & arr_call` | All 8 targets | Converts IV-indexed `s1_arr_get_checked` -> `s1_arr_get_unchecked` |
| 5 | `ir_opt_quic_slice_varint.zed` | `HAS_EXT_CALL` | `zedqlite` (`get_varint`, `format`, `wal`), `q4k_row_dot`, `float16_quant_gemv` | Branchless shift/mask folding & `s1_int_bitand`/`s1_int_shr`/`s1_int_drop` elimination |
| 6 | `ir_opt_v11_dense_tensor_bce_licm.zed` | `HAS_BACKEDGE & arr_call` | `linalg_dense_matmul`, `ml_torch_autograd`, `gqa_attention`, `gqa_paged_attention` | Hoists `M * N <= a.len` + `i * N` row-base LICM out of 2D/3D tensor loops |
| 7 | `ir_opt_matmul_reg_jam.zed` | `HAS_BACKEDGE & float` | `linalg_dense_matmul`, `ml_torch_autograd`, `ml_llama_q4_gemv` | 4x unroll-and-jam with `f64` scalar accumulator promotion |
| 8 | `ir_opt_v12_avx2_fma_unroll4.zed` | `HAS_BACKEDGE & float` | `ml_llama_q4_gemv`, `ml_torch_autograd`, `ml_pushdown_shootout`, `linalg_dense_matmul` | Emits 4-wide AVX2 FMA reductions + scalar tail |
| 9 | `ir_opt_slp_f64.zed` | `float` | All ML/tensor/transformer benchmarks | Straight-line strict-IEEE-754 AVX/AVX2 SLP vectorization |

### Phase P2 — `libzed::zedqlite` & `libzed::ml` Data-Representation Refactoring (Remaining ~8–10x on `zedqlite`)

1. **Packed byte pages (`Bytes` / `[u8]`) in `libzed/src/zedqlite/pager.zed:40`**:
   - Replace `pages: [[int]]` (32 KiB/page) with packed 4,096-byte buffers (`Bytes` / `[u8]`), cutting page memory footprint by **8x** and eliminating 4,096-iteration `make_zero_page` push loops (`pager.zed:82-86`) in favor of a single zero-filled allocation.
   - Replace linear `snap_has_page` (`pager.zed:105-109`) with a compact dirty-page bitset or `Map(int, int)`.
2. **Inline unboxed `SqlValue` register file in `vdbe_exec.zed:52-64`**:
   - Split `VmState.regs: [SqlValue]` into parallel flat arrays (`reg_tags: [int]`, `reg_i64: [int]`, `reg_f64: [f64]`, `reg_obj: [Utf8String]`) — matching SQLite's `struct Mem` layout — so integer/real VDBE operations execute with **0** `s1_box_alloc` and **0** `s1_rc_drop_taglist`.
3. **Single-pass `encode_record` & in-place `BtCursor` stack (`record.zed:81-105`, `btree_cursor.zed:28-42`)**:
   - Compute `encode_record` header size in a scalar first pass and write directly into one pre-sized byte buffer instead of allocating `sts`, `body`, and `out0/out1`.
   - Track `depth: int` on a fixed-capacity `[int]` stack in `BtCursor` instead of allocating a new slice in `pop_int` (`btree_cursor.zed:38-42`).
4. **Range-annotated tensor dimensions & pre-allocated output arrays in `libzed/src/ml/`**:
   - Annotate shape parameters (`0..1073741824`) on `gqa_attention`, `gqa_paged_attention`, and `paged_kv_append_seq` so `ir_opt_bigint_elim` and `ir_opt_v11_dense_tensor_bce_licm` can statically prove `i * head_dim + d` overflow-free and in-bounds.

### Phase P3 — Verification & Regression Gates

Every optimization landed from P0–P2 must pass:
1. `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` Perceus leaks) and Valgrind `0 errors / 0 leaks` on `zedqlite_vs_sqlite` and all ML/tensor/transformer benchmarks.
2. Bit-exact differential parity (`zedqlite` vs system C `libsqlite3 3.54.1` across all 8 workloads and 2-way `.sqlite` interop; ML-3 / `ml_pushdown_shootout` / `linalg_dense_matmul` SHA-256 parity vs GCC `-O3 -march=native -flto -ffp-contract=off`).
3. Emitted `.o` relocation regression assertions: `s1_try_reuse > 0`, `s1_arr_get_unchecked_borrowed > 0`, `get_varint` `s1_box_alloc == 0`, `gqa_paged_attention` `g_s1_bigint_active == 0`, and packed `vfmadd*`/`vmulpd` count `> 0` on ML/matmul kernels.
4. Core-0 PMU scaling (`ZED_BENCH_REQUIRE_PMU=1 taskset -c 0`) confirming expected reduction in `zedqlite` vs `libsqlite3` (~80x -> <4x after P0–P2) and ML-3 geomean (`1.889x` -> `<1.0x`).
