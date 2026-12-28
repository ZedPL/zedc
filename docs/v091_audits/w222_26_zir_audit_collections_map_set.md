# Wave 222.26 ZIR & Low-ZIR Audit: Map, Set, ZSet, ISet, AVL, and Trie Benchmarks

- **Task ID**: `w222_26_zir_lowzir_audit_bench_collections`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, `x86_64-unknown-linux-gnu`)
- **Repository Revisions**: `ZedPL/zedc` @ `1375f5a9`, `ZedPL/zed-benchmarks` @ `c026069`
- **Scope**: Emitted ZIR/Low-ZIR diagnostics, ELF64 x86-64 codegen, Perceus single-RC (`RC == 1`) ownership elision, and Copy-on-Write (CoW) fast-paths across `Map`, `Set`, `ZSet`, `ISet`, arena `AVL`, and radix `Trie` workloads.

## 1. Executive Summary

Inspection of 20 compiled collection benchmarks (`18` from `zed-benchmarks`, `2` from `zedc/benchmarks/c_vs_zed`, plus `1` blocked on an external `libzed` path) and a self-contained 6-collection reproducer under `s1_v25 check`, `s1_v25 emit-obj`, `readelf -r`, and `objdump -d` reveals **eight concrete compiler and runtime bottlenecks** preventing single-RC ownership elision and CoW fast-paths:

1. **Six implemented Stage 1 RC/CoW passes have zero production callers** (`ir_opt_map_borrow_read`, `ir_opt_map_direct_idx`, `ir_opt_v12_loop_cow_hoist`, `ir_opt_static_uniq_fip`, `ir_opt_rc_borrow_param`, `ir_opt_v11_unique_field_arr_steal`) in `zed/selfhost/stage1_driver/ir_opt_pipeline.zed` and `ir_opt_pipeline_beyond_perceus.zed`.
2. **Zero `s1_map_get_borrowed` / `s1_map_index_get_borrowed` emissions** across all 20 benchmarks (`178` non-borrowed `s1_map_get` / `s1_map_index_get` sites vs. `0` borrowed sites), even though the runtime exports both symbols in `zed/prelude/rt_exports_s1_gap/s1_gap_map_borrow.zed:433,449`.
3. **Unconditional RC increment in binary Set/ZSet runtime ops defeats `RC == 1` CoW reuse**: `s1_set_union` (`s1_full_gap_exports.zed:445`), `s1_set_diff` (`s1_full_gap_exports.zed:454`), and `s1_zset_add` (`s1_num_ad_zset_abi.zed:402`) unconditionally duplicate `a_ptr` on entry, forcing `RC >= 2` path-copying even when the caller uniquely owns `a_ptr`. Additionally, `zset_sub` lowers to two separate calls (`s1_zset_negate` + `s1_zset_add`, `lower_zset_ops.zed:63-66,174-176`).
4. **Dead `IntervalSet` constructor specialization & missing `s1_iset_union` dispatch**: `s1_iset_ctor_rt_sym` (`lower_iset_ctor.zed:68-81`) has `0` callers because line `104` hardcodes `"s1_iset_from_arr"`, triggering a `getpid` syscall and per-element heap probing (`s1_tail_iset_abi.zed:349-377`). Meanwhile `s1_iset_union` (`s1_tail_iset_abi.zed:387`) has `0` callers in `stage1_driver`, and `ISet.union` lowers to `s1_set_union` (`lower_coll_ext.zed:302`, `lower_builtins_ext.zed:131`).
5. **UMP Map/Set producer-consumer deforestation (`cross_fn_fuse`) is unwired in Stage 1**: All 6 UMP Map/Set benchmarks (`ump7_map_fusion`, `ump_map_pipeline_m2c`, `ump_map_injective_fold`, `ump_map_homomorphic_hist`, `ump_map_point_query`, `ump_set_idempotent_reduce`) materialize full persistent AVL maps, allocate temporary key/value arrays (`s1_map_to_keys_arr=69`, `s1_map_to_vals_arr=10`), and allocate heap closures (`s1_box_pair_rc` + `s1_arr_foldl`).
6. **Multi-field struct-array stealing and static uniqueness elision gaps in AVL & Trie code**: While `ir_opt_arr_uniq` successfully hoists flat-array `-0x8`/`-0x10` checks to the loop preheader in `dbsp_reactive_shootout`, `b_tree_ordered_set` (`rotate_left`, `rotate_right`) and our `MiniAvl`/`MiniTrie` reproducers emit `0` `s1_box_take_field` calls and repeat per-site `rc == 1` + `meta == flat` checks due to unwired `ir_opt_v11_unique_field_arr_steal` and `ir_opt_static_uniq_fip`.
7. **No exclusive-owner `Map`/`Set` update fast-path**: `s1_map_set_rc` (`s1_full_gap_exports.zed:345`) calls `gap_node_ensure_unique` (`s1_full_gap_exports.zed:104,194`) at every AVL tree level and rotation; neither `ir_opt_arr_uniq` nor `ir_opt_v12_loop_cow_hoist` (`KIND` at line `26`) models `Map`, `Set`, `ZSet`, or `ISet`.
8. **BigInt RC guard pollution across collection reads**: `s1_map_get` and `s1_arr_get_checked` erase small-int range facts for `ir_opt_bigint_elim`, emitting `g_s1_bigint_active` loads and `s1_int_drop`/`s1_int_dup` calls inside hot `int`-typed collection loops.

## 2. Measured Benchmark Corpus Inventory

All 21 targets were checked with `s1_v25 check` and compiled to x86-64 ELF64 object files with `s1_v25 emit-obj`. Note: `s1_rc_inc` is inlined by x86-64 codegen (visible as `-0x10(%reg)` header reads/writes in disassembly), while slow-path drops emit `s1_rc_drop` / `s1_rc_drop_tagged` relocations.

| Benchmark | Category | `check` (fns / blks / insts) | `.o` Bytes | `s1_rc_drop` (+tagged) | Key Collection Runtime Relocations |
| :--- | :--- | ---: | ---: | ---: | :--- |
| `hashmap_word_counts` | Map | 16 / 106 / 693 | 30,880 | 109 (0) | `s1_map_get=4`, `s1_map_set_rc=2` |
| `dsa_shootout/hashmap_flatmap` | Map | 16 / 105 / 743 | 25,368 | 52 (0) | `s1_map_set_rc=32`, `s1_map_get=12` |
| `dsa_shootout/bimap_bidir` | BiMap | 13 / 130 / 848 | 43,472 | 91 (4) | `s1_map_set_rc=132`, `s1_map_get=8`, `s1_map_index_get=6`, `s1_map_invert=2` |
| `bimap_and_queries` | BiMap | 15 / 196 / 1,261 | 65,704 | 234 (4) | `s1_map_set_rc=80`, `s1_map_index_get=8`, `s1_arr_push_rc=10` |
| `ump7_map_fusion` | Map UMP | 18 / 94 / 568 | 44,488 | 73 (0) | `s1_map_get=40`, `s1_map_set_rc=28`, `s1_map_to_keys_arr=20` |
| `ump_map_pipeline_m2c` | Map UMP | 11 / 65 / 397 | 35,656 | 143 (0) | `s1_map_set_rc=16`, `s1_map_to_keys_arr=16`, `s1_map_get=16`, `s1_map_map_vals_rc=8` |
| `ump_map_injective_fold` | Map UMP | 12 / 68 / 399 | 37,600 | 136 (0) | `s1_map_set_rc=20`, `s1_map_to_keys_arr=16`, `s1_map_get=16`, `s1_map_len=7` |
| `ump_map_homomorphic_hist` | Map UMP | 11 / 55 / 327 | 26,872 | 90 (0) | `s1_map_get=10`, `s1_map_set_rc=10`, `s1_map_to_vals_arr=10` |
| `ump_map_point_query` | Map UMP | 11 / 61 / 380 | 23,464 | 73 (0) | `s1_map_get=32`, `s1_map_set_rc=8` |
| `ump7_perceus_unique` | Map/Arr | 16 / 131 / 731 | 35,264 | 47 (2) | `s1_map_get=20`, `s1_map_set_rc=10`, `s1_arr_push_rc=13` |
| `ump_set_idempotent_reduce` | Set UMP | 10 / 55 / 337 | 26,160 | 122 (0) | `s1_map_to_keys_arr=17`, `s1_arr_foldl=17`, `s1_map_contains=17`, `s1_map_set_rc=10` |
| `dbsp_reactive_shootout` | ZSet/DBSP | 28 / 473 / 2,756 | 109,000 | 286 (30) | `s1_arr_set_checked_rc=30`, `s1_arr_get_checked=28`, `s1_arr_push_rc=22` |
| `dbsp_reactive_window` | ZSet/DBSP | 11 / 271 / 1,336 | 41,472 | 94 (4) | `s1_arr_get_checked=20`, `s1_arr_set_checked_rc=20`, `s1_arr_push_rc=12` |
| `lang_suite/dbsp_graph_delta` | ZSet/DBSP | 7 / 117 / 580 | 14,656 | 23 (0) | `s1_arr_get_checked=8`, `s1_map_set_rc=6`, `s1_arr_push_rc=6`, `s1_arr_set_checked_rc=4` |
| `b_tree_ordered_set` | AVL | 18 / 336 / 1,888 | 65,928 | 150 (0) | `s1_arr_get_checked=86`, `s1_arr_set_checked_rc=24`, `s1_box_set=20`, `s1_arr_push_rc=18` |
| `word_freq_hash` | Flat Hash | 17 / 401 / 2,295 | 45,008 | 88 (4) | `s1_arr_push_rc=17`, `s1_arr_get_checked=10`, `s1_arr_set_checked_rc=8` |
| `solver_shootout/w1_cdcl_sat` | ISet/SAT | 18 / 293 / 1,673 | 64,104 | 64 (0) | `s1_arr_get_checked=40`, `s1_arr_set_checked_rc=32`, `s1_arr_push_rc=27` |
| `db_art_adaptive_radix_tree` | ART Trie | 57 / 1,302 / 7,431 | 247,888 | 355 (0) | `s1_arr_get_checked=208`, `s1_arr_set_checked_rc=162`, `s1_arr_from_words_rc=70`, `s1_box_set=40` |
| `text_aho_corasick_scan` | AC Trie | 28 / 488 / 2,740 | 106,624 | 126 (12) | `s1_arr_get_checked=90`, `s1_arr_set_checked_rc=66`, `s1_arr_from_words_rc=27` |
| `http_arena/net/router` | HTTP Trie | 98 / 1,137 / 5,105 | 150,040 | 227 (0) | `s1_arr_push_rc=143`, `s1_arr_empty=141`, `s1_arr_get_checked=115` |
| `zedqlite_vs_sqlite` | Map/SQL | N/A (external `libzed` dep) | — | — | Blocked: missing sibling `libzed/src/zedqlite/value.zed` |
| `w222_26_collections_repro` | All 6 | 10 / 127 / 792 | 36,896 | 139 (13) | `s1_map_get=8`, `s1_map_set_rc=10`, `s1_set_union=7`, `s1_zset_add=8`, `s1_iset_from_arr=6` |

## 3. Detailed Line-Numbered Engineering Findings

### F1 (P0): Six Implemented Single-RC & CoW Passes Are Unwired in `ir_opt_pipeline.zed`

`zed/selfhost/stage1_driver/ir_opt_pipeline.zed` (dispatch `run_one_fn` at lines `375-410`, `run_ws_step` at lines `439-463`) and `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed` (`bp_pipeline_seq` at lines `61-64`) execute `ir_opt_arr_uniq`, `ir_opt_field_steal`, `ir_opt_arr_borrow_read`, `ir_opt_zero_alias_sroa`, `ir_opt_v12_dead_store_rc_elim`, `ir_opt_v12_borrow_drop_sink`, and `rc_borrow_analyze`. However, **six collection/RC optimization modules in `zed/selfhost/stage1_driver/` have zero production callers**:

| Unwired Module (`zed/selfhost/stage1_driver/`) | Entry Symbols & Line Numbers | Intended Optimization | Production Callers |
| :--- | :--- | :--- | ---: |
| `ir_opt_map_borrow_read.zed` | `optimize_map_borrow_read_fn` (`:335`), `optimize_map_borrow_read_workspace` (`:405`) | Rewrite non-escaping `s1_map_get` / `s1_map_index_get` to zero-RC `s1_map_get_borrowed` / `s1_map_index_get_borrowed` + delete paired `s1_rc_drop` / `s1_int_drop` | 0 |
| `ir_opt_map_direct_idx.zed` | `optimize_map_direct_idx_fn` (`:469`), `optimize_map_direct_idx_workspace` (`:488`) | Immutable map/array lookup CSE, load-forwarding, disjoint-index RAW CoW-clone elimination, unique-RC `rc == 1` update fusion | 0 |
| `ir_opt_v12_loop_cow_hoist.zed` | `run_ir_opt_v12_loop_cow_hoist_at` (`:382`), `run_ir_opt_v12_loop_cow_hoist_with_stats` (`:459`) | Hoist `ensure_unique` into loop preheader for single-preheader array/box PHIs | 0 |
| `ir_opt_static_uniq_fip.zed` | `optimize_static_uniq_fip_fn` (`:373`), `optimize_static_uniq_fip_workspace` (`:388`) | Static `UNIQ=1` linear ownership: elide redundant `rc == 1` / `meta` branches, prune dead copy-fallback blocks, cancel `dup`/`drop` pairs | 0 |
| `ir_opt_rc_borrow_param.zed` | `rc_borrow_param_infer_masks` (`:200`), `optimize_rc_borrow_param_workspace` (`:370`) | Interprocedural read-only borrowed-parameter inference + caller `dup` / callee `drop` elision | 0 |
| `ir_opt_v11_unique_field_arr_steal.zed` | `v11_unique_field_arr_steal_at` (`:350`), `v11_unique_field_arr_steal_workspace` (`:389`) | Multi-field, cross-block, and loop-PHI struct-field array stealing (`s1_box_take_field`) to eliminate `RC == 2` demotion | 0 |

### F2 (P0): Zero Borrowed Map Lookups & Double-Traversal `get`+`set` Hot Loops

Across the 10 `Map`/`BiMap` benchmarks, `s1_v25` emits **178** calls to `s1_map_get` / `s1_map_index_get` and **0** calls to `s1_map_get_borrowed` / `s1_map_index_get_borrowed`.

- **Compiler cause**: `ir_opt_map_borrow_read.zed:335,405` is unwired (F1).
- **Runtime evidence**: `zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed:357-365` (`s1_map_get`) executes `gap_zedbi_retain(k)` + `gap_map_find` + conditional `gap_rc_dup_one(v)` on every lookup, whereas `zed/prelude/rt_exports_s1_gap/s1_gap_map_borrow.zed:433-439` (`s1_map_get_borrowed`) skips `gap_rc_dup_one(v)` (note: line `434` still calls `mb_zedbi_retain(k)` despite the line `431` doc comment claiming zero BigInt retain — worth auditing for scalar-int keys).
- **Disassembly evidence (`hashmap_word_counts::zed$entry$run_events`, 468 insns, `rc_hdr_ops=0`)**:
  - Offset `0x43e`: unconditional `call s1_map_get` (hot loop body, no inline fast-path).
  - Offsets `0x449–0x453`, `0x4a4–0x4ae`: two `g_s1_bigint_active` global loads + branches per iteration.
  - Offsets `0x476–0x487`: inline BigInt sentinel mask (`0x5a45444249000000`) check on `old + delta`.
  - Offset `0x49c`: unconditional `call s1_map_set_rc`, traversing the AVL tree a **second time** for the same key `k`.
- **Constant map materialization (`dsa_shootout/hashmap_flatmap::hashmap__flatmap$const$HM_C`, 308 insns, `rc_hdr_ops=48`)**: Builds a 24-entry compile-time constant atom-to-int map via `24` `s1_box_pair_rc` + `24` `s1_map_set_rc` calls at runtime before caching via `s1_const_cache_put`.

### F3 (P0): Unconditional `RC` Bumps in `s1_set_union`, `s1_set_diff`, and `s1_zset_add` Break CoW Reuse

Even when a caller passes a uniquely owned (`RC == 1`) `Set` or `ZSet` that dies at the call site:

1. `zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed:441-446` (`s1_set_union`):
   - Line `445` invokes `gap_set_union_rec(b_ptr, gap_rc_dup_one(a_ptr), kk, gap_node_kv_rc(a_ptr))`.
   - `gap_rc_dup_one(a_ptr)` increments `a_ptr`'s refcount to `>= 2` before `gap_set_union_rec` runs, **guaranteeing** `gap_node_ensure_unique` (`:104`) takes the clone branch on every node along every insertion path.
2. `zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed:450-455` (`s1_set_diff`):
   - Line `454` identically invokes `gap_set_diff_rec(b_ptr, gap_rc_dup_one(a_ptr), kk)`, forcing full path-copying on every deletion.
3. `zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed:390-402` (`s1_zset_add`):
   - Line `402` invokes `mt.mt_zset_fold_add(rtk_rc_dup(mem, a_ptr).mem, a_ptr, b_ptr)`, unconditionally bumping `a_ptr` to `RC >= 2`.
4. `zed/selfhost/stage1_driver/lower_zset_ops.zed:63-66` and `:174-176` (`zset_sub` / binary `-` on `#zset`):
   - Lowers `a.zset_sub(b)` to **two** runtime calls: `nb = s1_zset_negate(b)` (allocates a full negated copy of `b`) followed by `s1_zset_add(a, nb)` (dups `a`, folds `nb`, then drops `nb`).
   - Verified in `w222_26_collections_repro::zed$entry$repro_zset_ops` (547 insns, `rc_hdr_ops=24`, `s1_rc_drop=24`, `s1_zset_negate=2`, `s1_zset_add=4`, `s1_zset_insert=4`).
   - Also note `repro_zset_ops` emits generic `s1_zset_insert` rather than `s1_zset_insert_krc` when the key expression (`bitAnd(i, 31)`) does not satisfy the `lower_zset_ops.zed:116` `ktri` guard or is routed through `lower_builtins_rt.zed:470`.

### F4 (P1): Dead `IntervalSet` Constructor Specialization & Missing `s1_iset_union` Dispatch

- **Dead constructor specialization**: `zed/selfhost/stage1_driver/lower_iset_ctor.zed:68-81` defines `s1_iset_ctor_rt_sym` to route `[int]` -> `s1_iset_from_arr_ints`, `[(int, int)]` -> `s1_iset_from_arr_ranges`, and `#union(_)` -> `s1_iset_from_arr_mixed`. However, `s1_iset_ctor_rt_sym` has **0 callers**; line `104` hardcodes `"s1_iset_from_arr"`.
- **Runtime impact**: In `zed/prelude/rt_exports_s1_tail/s1_tail_iset_abi.zed:342-383`, when `s1_iset_from_arr` receives a range array (`bitAnd(meta, 8) != 0`), line `349` executes a `getpid` syscall (`tis_sys6(39, 0, 0, 0, 0, 0, 0)`) and line `355` probes heap page ownership (`tis_probe_heap`) on every element.
- **Missing `s1_iset_union` dispatch**: `zed/prelude/rt_exports_s1_tail/s1_tail_iset_abi.zed:387` exports `@export_c("s1_iset_union")`, yet `grep` confirms **0 callers** in `zed/selfhost/stage1_driver/`. In `w222_26_collections_repro::zed$entry$repro_iset_ops` (165 insns), `a.union(b)` lowers to `s1_set_union` (`lower_coll_ext.zed:302`, `lower_builtins_ext.zed:131`), `a.contains(6)` lowers to generic `s1_coll_contains`, and both `IntervalSet([...])` calls lower to `s1_iset_from_arr`. Furthermore, `s1_iset_union` itself (`s1_tail_iset_abi.zed:392`) unconditionally allocates a temporary `tis_tmp_alloc` buffer plus a fresh normalized `S1ISet` without an `RC == 1` in-place reuse check.

### F5 (P1): UMP Map/Set Deforestation (`cross_fn_fuse`) Unwired in Stage 1

The UMP-7 producer-consumer fusion passes `zed/selfhost/opt/cross_fn_fuse/hoist_map.zed:41` (`try_hoist_map_producer`) and `zed/selfhost/opt/cross_fn_fuse/hoist_set.zed:42` (`try_hoist_set_producer`) live in the ZIR `opt/` tree and are **not wired into `stage1_driver`**. Measured impact on the 6 UMP Map/Set benchmarks:

- `ump7_map_fusion`: `s1_map_set_rc=28`, `s1_map_get=40`, `s1_map_to_keys_arr=20`, `s1_rc_drop=73`.
- `ump_map_pipeline_m2c`: `s1_map_set_rc=16`, `s1_map_to_keys_arr=16`, `s1_map_get=16`, `s1_map_map_vals_rc=8`, `s1_rc_drop=143`.
- `ump_map_injective_fold`: `s1_map_set_rc=20`, `s1_map_to_keys_arr=16`, `s1_map_get=16`, `s1_map_len=7`, `s1_rc_drop=136`.
- `ump_map_homomorphic_hist`: `s1_map_set_rc=10`, `s1_map_get=10`, `s1_map_to_vals_arr=10`, `s1_rc_drop=90`.
- `ump_map_point_query`: `s1_map_get=32`, `s1_map_set_rc=8`, `s1_rc_drop=73`.
- `ump_set_idempotent_reduce`: `Set(int)` lowers to `Map` (`s1_map_set_rc=10`), and `max_and_has_target` (75 insns) allocates a keys array (`s1_map_to_keys_arr`), allocates a closure (`s1_box_pair_rc` for `__s1_clo_0_41`), calls `s1_arr_foldl`, drops both via `s1_rc_drop`, and then calls `s1_map_contains`.

### F6 (P1): Hot vs. Cold Path Audit on Arena AVL, DBSP, and Radix Trie Struct-Array Code

Disassembly distinguishes **successful hoisted fast paths** from **missing struct-field stealing and redundant per-site RC checks**:

- **What ALREADY works (`dbsp_reactive_shootout::zed$entry$w2_delta_tco`, 539 insns)**: `ir_opt_arr_uniq` (wired in `ir_opt_pipeline.zed:10`) hoists the flat-meta (`mov -0x8(%r12), %rsi` at `0x3604`) and uniqueness (`mov -0x10(%r12), %rsi` at `0x3621`) checks to the loop preheader, relegating `s1_arr_get_checked`, `s1_arr_set_checked_rc`, and `s1_rc_drop_tagged` (`0x38af–0x393c`) to cold fallback blocks.
- **Where AVL & Trie still lose (`b_tree_ordered_set`, `db_art_adaptive_radix_tree`, `w222_26_collections_repro`)**:
  - `b_tree_ordered_set::zed$entry$avl_insert` (2,561 insns, `rc_hdr_ops=198`, `s1_rc_drop=44`, `s1_arr_push_rc=18`) benefits partially from wired `ir_opt_field_steal` (`s1_box_take_field=14`), but `rotate_left` (422 insns, `rc_hdr_ops=34`) and `rotate_right` (442 insns, `rc_hdr_ops=34`) emit **0** `s1_box_take_field` calls and repeat inline `-0x10`/`-0x8` RC+meta checks on every field write (`0x23f5–0x2423`, `0x2445–0x2473`, `0x248e–0x2496`) plus paired inline RC dec + `s1_rc_drop` (`0x24a5–0x24d6`).
  - `db_art_adaptive_radix_tree` (57 fns, 247,888 B `.o`) emits `208` `s1_arr_get_checked`, `162` `s1_arr_set_checked_rc`, `355` `s1_rc_drop`, and `72–80` inline RC header ops per node-growth function (`grow_4_to_16`: 1,828 insns, `rc_hdr_ops=72`; `grow_16_to_48`: 2,020 insns, `rc_hdr_ops=80`; `add_child`: 1,644 insns, `rc_hdr_ops=76`).
  - `w222_26_collections_repro::repro_avl_rotate_left` (815 insns, `rc_hdr_ops=62`) and `repro_trie_insert` (347 insns, `rc_hdr_ops=34`) emit **0** `s1_box_take_field` calls despite unique ownership at the call site, because `ir_opt_v11_unique_field_arr_steal.zed:350,389` and `ir_opt_static_uniq_fip.zed:373,388` are unwired (F1).

### F7 (P1): Per-Level `gap_node_ensure_unique` & Missing Exclusive-Owner Map/Set Fast-Path

In `zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed:190-210`, `gap_map_insert_rec` invokes `u = gap_node_ensure_unique(n)` (`:104`, checking `gap_load_u64(n - 16) == 1`) at **every AVL tree level** (`O(log N)` checks per insert) and again inside `gap_balance` rotations (`:123`). Neither `ir_opt_arr_uniq.zed` nor the unwired `ir_opt_v12_loop_cow_hoist.zed:26` (`local KIND = { #none -> 0, #arr -> 1, #farr -> 2, #box -> 3 }`) includes `Map`, `Set`, `ZSet`, or `ISet` in its loop-carried uniqueness domain. Adding a single-RC exclusive-owner runtime entry (`s1_map_set_uniq` / `s1_map_update_int_uniq` for `get`+`set` accumulation) eliminates both the double tree traversal and per-level RC checks when root ownership is statically unique.

### F8 (P2): `g_s1_bigint_active` & `s1_int_drop`/`s1_int_dup` Pollution Across Collection Reads

Because `s1_map_get` and `s1_arr_get_checked` return general tagged `int` words whose bounded range is opaque to `ir_opt_bigint_elim`, every integer read from a `Map` or `[int]` array re-introduces BigInt RC guards inside hot loops:

- `hashmap_word_counts::run_events`: `g_s1_bigint_active=5`, `s1_int_drop=6`, `s1_int_dup=2`, `s1_int_cmp_slow=4`, `s1_int_add_slow=3`.
- `b_tree_ordered_set::avl_insert`: `g_s1_bigint_active=38`, `s1_int_drop=23`, `s1_int_dup=12`; `rebalance_node`: `s1_int_drop=33`, `s1_int_dup=12`.
- `dbsp_reactive_shootout::w3_delta_slide_tco`: `g_s1_bigint_active=16`, `s1_int_drop=29`, `s1_int_dup=6`.
- `db_art_adaptive_radix_tree::run_round`: `g_s1_bigint_active=26`, `s1_int_drop=85`, `s1_int_dup=13`.

Propagating flat-`int` / bounded-`int` element type metadata (`#flat_i64` / `int[lo..=hi]`) across `s1_map_get` and `s1_arr_get_checked` in `ir_opt_bigint_elim` will eliminate these guards and unlock additional scalarization.

## 4. Minimal 6-Collection Reproducer

Save the following pure-Zed reproducer (`PortCaps = []`) as `w222_26_collections_repro.zed` and inspect with:

```sh
s1_v25 fmt --check w222_26_collections_repro.zed
s1_v25 check w222_26_collections_repro.zed
s1_v25 emit-obj w222_26_collections_repro.zed w222_26_collections_repro.o
objdump -d -r w222_26_collections_repro.o
```

```zed
//! Minimal 6-collection ZIR/Low-ZIR audit reproducer (`w222_26_zir_lowzir_audit_bench_collections`).
//!
//! Exercises single-RC ownership & CoW fast-paths across `Map`, `Set`, `ZSet`, `ISet`, arena `AVL`, and
//! radix `Trie` under `s1_v25 check` and `s1_v25 emit-obj`.

PortCaps = [];

/// 1. `Map(int, int)`: single-RC loop-carried `get` + `set` + read-only borrowed lookup candidate.
repro_map_churn(n: int) -> int {
    m1 = loop i {
        initial .m: Map(int, int) = Map();
        while i < n;
        k = bitAnd(i * 13 + 7, 63);
        old = .m.get(k) else #notFound -> 0;
        .m' = .m.set(k, old + 1);
    }.m;
    loop i {
        initial .acc = 0;
        while i < 64;
        v = m1.get(i) else #notFound -> 0;
        .acc' = .acc + v;
    }.acc
}

/// 2. `Set(int)`: insert, union, diff, and idempotent fold over unique sets.
repro_set_ops(n: int) -> int {
    sa = loop i {
        initial .s: Set(int) = Set();
        while i < n;
        .s' = .s.insert(bitAnd(i * 7 + 3, 127));
    }.s;
    sb = loop i {
        initial .s: Set(int) = Set();
        while i < n;
        .s' = .s.insert(bitAnd(i * 11 + 5, 127));
    }.s;
    su = sa.union(sb);
    sd = su.diff(sb);
    hi = sd.values.foldl(0, (a, x) -> if x > a { x } else { a });
    hi + (if sd.contains(3) then 1 else 0)
}

/// 3. First-class `ZSet`: insert, add, sub (`s1_zset_negate` + `s1_zset_add`), distinct, count.
repro_zset_ops(n: int) -> int {
    za = loop i {
        initial .z = zset([(0, 1)]);
        while i < n;
        .z' = .z.zset_insert(bitAnd(i, 31), 1);
    }.z;
    zb = loop i {
        initial .z = zset([(1, 2)]);
        while i < n;
        .z' = .z.zset_insert(bitAnd(i + 4, 31), 2);
    }.z;
    z_sum = za.zset_add(zb);
    z_dif = z_sum.zset_sub(zb);
    z_dst = z_dif.zset_distinct();
    z_dst.zset_count()
}

/// 4. First-class `ISet` (`IntervalSet`): int array ctor, range array ctor, union, contains.
repro_iset_ops() -> int {
    a = IntervalSet([1, 2, 3, 5, 6, 10]);
    b = IntervalSet([4..=7, 10..=15]);
    u = a.union(b);
    c = if u.contains(6) then 1 else 0;
    u.interval_count + u.len + c
}

/// 5. Arena AVL struct: single-RC multi-field `[int]` mutation + rotation pattern.
struct MiniAvl {
    keys: [int],
    left: [int],
    right: [int],
    ht: [int],
}

local gi(a: [int], idx: int) -> int = a[idx] else #outOfBounds -> 0;

local si(a: [int], idx: int, v: int) -> [int] = a.set(idx, v) else #outOfBounds -> a;

repro_avl_rotate_left(t: MiniAvl, x: int) -> (MiniAvl, int) {
    y = gi(t.right, x);
    t2 = gi(t.left, y);
    r1 = si(t.right, x, t2);
    l1 = si(t.left, y, x);
    hx = gi(t.ht, x) + 1;
    h1 = si(si(t.ht, x, hx), y, hx + 1);
    (t with { left = l1, right = r1, ht = h1 }, y)
}

/// 6. Radix Trie node: single-RC flat `[int]` child-slot update and lookup.
struct MiniTrie {
    children: [int],
    vals: [int],
}

repro_trie_insert(tr: MiniTrie, key: int, val: int) -> MiniTrie {
    slot = bitAnd(key, 63);
    c1 = si(tr.children, slot, slot + 1);
    v1 = si(tr.vals, slot, val);
    tr with { children = c1, vals = v1 }
}

main() -> int {
    m = repro_map_churn(128);
    s = repro_set_ops(64);
    z = repro_zset_ops(32);
    iv = repro_iset_ops();
    av0 = MiniAvl(keys: [10, 20, 30], left: [0, 2, 0], right: [1, 0, 0], ht: [1, 2, 1]);
    (av1, r) = repro_avl_rotate_left(av0, 0);
    tr0 = MiniTrie(
        children: loop i {
            initial .a: [int] = [];
            while i < 64;
            .a' = .a.push(0);
        }.a,
        vals: loop i {
            initial .a: [int] = [];
            while i < 64;
            .a' = .a.push(0);
        }.a,
    );
    tr1 = repro_trie_insert(tr0, 19, 42);
    ok = m > 0 && s >= 0 && z >= 0 && iv > 0 && r == 1 && gi(av1.ht, 1) > 0 && gi(tr1.vals, 19) == 42;
    if ok then 0 else 1
}
```

### Measured Reproducer Codegen (`s1_v25`, `10` fns, `127` blocks, `792` insts, `36,896` B)

| Symbol | x86-64 Insns | Inline RC Hdr Ops | Key Emitted Relocations (Measured) |
| :--- | ---: | ---: | :--- |
| `zed_main` | 2,335 | 144 | `s1_rc_drop=70`, `g_s1_bigint_active=60`, `s1_int_drop=24`, `s1_map_set_rc=6`, `s1_map_get=4`, `s1_set_union=4`, `s1_zset_add=4`, `s1_iset_from_arr=4` |
| `zed$entry$repro_avl_rotate_left` | 815 | 62 | `s1_rc_drop=14`, `s1_arr_set_checked_rc=8`, `s1_rc_drop_tagged=8`, `s1_arr_get_checked=6`, `s1_box_set=2`, `s1_box_take_field=0` |
| `zed$entry$repro_zset_ops` | 547 | 24 | `s1_rc_drop=24`, `s1_zset_insert=4`, `s1_zset_add=4`, `s1_zset_negate=2`, `s1_zset_distinct=2`, `s1_zset_count=2` |
| `zed$entry$repro_set_ops` | 385 | 14 | `s1_rc_drop=14`, `s1_map_set_rc=4`, `s1_set_union=2`, `s1_set_diff=2`, `s1_map_to_keys_arr=2`, `s1_box_pair_rc=2`, `s1_arr_foldl=2` |
| `zed$entry$repro_trie_insert` | 347 | 34 | `s1_rc_drop=8`, `s1_arr_set_checked_rc=4`, `s1_rc_drop_tagged=4`, `s1_box_set=2`, `s1_box_take_field=0` |
| `zed$entry$repro_map_churn` | 248 | 2 | `s1_map_get=4`, `s1_map_set_rc=2`, `s1_int_drop=5`, `g_s1_bigint_active=4`, `s1_map_get_borrowed=0` |
| `zed$entry$repro_iset_ops` | 165 | 10 | `s1_iset_from_arr=2`, `s1_set_union=1`, `s1_coll_contains=1`, `s1_iset_union=0`, `s1_iset_from_arr_ints=0` |

## 5. Prioritized Remediation Roadmap

1. **P0 — Wire `ir_opt_map_borrow_read` and `ir_opt_map_direct_idx` into `ir_opt_pipeline_beyond_perceus.zed`**: Immediately converts read-only `s1_map_get`/`s1_map_index_get` sites to `s1_map_get_borrowed`/`s1_map_index_get_borrowed` and eliminates paired `s1_rc_drop`/`s1_int_drop` calls (0-risk fail-closed via `ir_validate`).
2. **P0 — Add consuming-owner CoW fast-paths to `s1_set_union`, `s1_set_diff`, `s1_zset_add`, and fused `s1_zset_sub`**: Avoid unconditional `gap_rc_dup_one(a_ptr)` / `rtk_rc_dup(mem, a_ptr)` when `a_ptr` is consumed with `RC == 1`, and lower `zset_sub` directly to `s1_zset_sub` instead of `s1_zset_negate` + `s1_zset_add`.
3. **P1 — Wire `ir_opt_v11_unique_field_arr_steal`, `ir_opt_static_uniq_fip`, and `ir_opt_rc_borrow_param` into `ir_opt_pipeline.zed`**: Unlocks multi-field `s1_box_take_field` stealing and static `UNIQ=1` branch/drop elision across AVL (`b_tree_ordered_set`) and Trie (`db_art_adaptive_radix_tree`, `text_aho_corasick_scan`, `http_arena/net/router`) workloads.
4. **P1 — Fix `IntervalSet` lowering (`lower_iset_ctor.zed:104`, `lower_coll_ext.zed:302`)**: Call `s1_iset_ctor_rt_sym` to emit `s1_iset_from_arr_ints`/`s1_iset_from_arr_ranges`, and dispatch `#iset` `.union` to `s1_iset_union` with an `RC == 1` buffer-reuse fast-path.
5. **P1 — Wire Stage 1 `cross_fn_fuse` (`hoist_map` / `hoist_set`) & add `s1_map_update_int_uniq`**: Deforest UMP Law M1/M2a/M2b/M2c/M3 pipelines and fuse `m.get(k)` + `m.set(k, f(old))` into a single AVL traversal with root-level uniqueness elision.
6. **P2 — Propagate bounded/flat-`int` range metadata across `s1_map_get` and `s1_arr_get_checked`**: Allows `ir_opt_bigint_elim` to elide `g_s1_bigint_active`, `s1_int_dup`, and `s1_int_drop` inside integer-keyed/integer-valued collection loops.
