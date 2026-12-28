# Wave 224 Audit (w224_20): C-Parity, IR/Low-ZIR, and Perceus Reuse Audit for ECS, Discrete-Event Simulation, Bytecode VM, Interpreter, and Regex Benchmarks

- **Task ID**: `w224_20_bench_audit_sim_ecs_vm_interp`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Repository Baseline (`ZedPL/zedc`)**: `origin/main` (`27b4072`)
- **Benchmark Corpus (`ZedPL/zed-benchmarks`)**: `origin/main` (`c026069`, 102 benchmark directories) plus 6 literal ECS / bytecode-VM / regex cross-checks in `zedc/benchmarks/c_vs_zed/`
- **Method**: Ran `s1_v25 check` and `s1_v25 emit-obj` across 15 simulation/event-loop/interpreter/dispatch/regex/Perceus-reuse benchmarks in `ZedPL/zed-benchmarks` and 6 literal ECS/bytecode-VM/regex benchmarks in `ZedPL/zedc/benchmarks/c_vs_zed/` (21 total), disassembled all 21 emitted ELF64 objects with `objdump -dr` and `nm`, mapped hot-loop backedges (`hdr..backedge`) and recursive call sites, audited C-vs-Zed algorithmic and memory-layout parity line-by-line, and cross-referenced every missed optimization directly against `zed/selfhost/stage1_driver/`.

## Executive Summary

| Gate / Category | Result | Key Findings |
|---|---|---|
| `s1_v25 check` & `emit-obj` | **21 / 21 PASS** | Zero front-end, typecheck, or Low-ZIR backend failures across all 21 audited benchmarks. |
| Corpus Coverage Gap (`ZedPL/zed-benchmarks`) | **P2 (Naming / Parity Gap)** | Literal `ecs_*`, `discrete_event_*`, `bytecode_vm`, and CLBG `regex-redux` do **not** exist in `ZedPL/zed-benchmarks` (`c026069`); instead `zed-benchmarks` hosts `event_loop_pipeline`, `scaling_1to16/sharded_event_loop`, `physika`, `bvh_raytrace`, `adt_pattern_match_eval`, `lang_suite/adt_expr_eval`, `s0_pe_lut_dispatch`, `ump7_sm_product`, `ump_sm_rle_early_exit`, `regex_nfa_dfa`, `regex_dfa_shootout`, `ump_record_tree_reuse`, `ump7_perceus_unique`, `ump_unique_cow_poly`, and `binary_trees`. Literal `ecs_min_aws_4_pillars`, `bytecode_vm`, `vm`, `vm_lua_register_interp`, `regex_pikevm_dfa`, and `sys_regex_thompson_dfa_min` live in `zedc/benchmarks/c_vs_zed/`. |
| Perceus Tree Reuse (`TryReuse` / `DismantleTake`) | **P0 MISS** | `ump_record_tree_reuse::rebuild_tree` (`zed-benchmarks/benchmarks/ump_record_tree_reuse/zed/main.zed:44-47`) emits **0** `rc == 1` reuse checks and **3 unconditional heap allocations per node** (`2x s1_box_pair_rc` at `0x452`/`0x467` + `1x s1_box_alloc(3, 6)` at `0x47d`) — **3x more heap allocations than naive `malloc`/`free` C** (`c/main.c:53`). Root cause: `rebuild_tree` takes `t: Tree` by borrow (0 `s1_rc_drop` inside callee), so `ir_opt_fip_reuse.zed:38-46` cannot pair a dead-owner drop with the allocation, and `ir_opt_static_uniq_fip.zed` / `ir_opt_v11_beyond_perceus.zed` have **0** call sites in `ir_opt_pipeline.zed`. |
| Polyvariant CoW Specialization | **P1 MISS** | `ump_unique_cow_poly` (`zed/main.zed:124`) emits only **1** `zed$entry$mutate_buf` symbol (`nm` verified) with runtime `s1_arr_set_checked_rc` / `s1_arr_push_rc` checks rather than `Unique`/`Shared` clones. |
| `S0` Constant-Map LUT Dispatch | **P1 MISS** | `s0_pe_lut_dispatch::run_dispatch` (`zed/main.zed:258-282`) executes **6 `s1_const_cache_get` + 6 `s1_map_index_get`** on every single protocol frame (`0x1e2f..0x20b2`, 24M runtime calls at `DEFAULT_STEPS = 2,000,000`) plus **192 `s1_map_set_rc`** in cold init blocks vs. C's flat `ProtoTables` array load (`c/main.c:46-49`). Same miss hits `lang_suite/adt_expr_eval::simplify_node` (`OP_WEIGHT`, `16 s1_map_set_rc`, `2 s1_map_index_get`). Root cause: `ir_opt_map_direct_idx.zed` and `ir_opt_const_arr_rodata.zed` have **0** refs in `ir_opt_pipeline.zed`. |
| Record Boxing & Field-Steal in Event Loops / ADTs | **P1 SYSTEMIC** | `scaling_1to16/sharded_event_loop` emits **28 `s1_box_alloc` / 50 `s1_rc_drop`** in `step_stage1` and **20 / 42** in `step_ingress` for idiomatic `RingQueue`/`BoundedChan` records (`zed/sharded_event_loop.zed:126-129, 197-233`). `adt_pattern_match_eval::simplify_node` emits **36 `s1_box_alloc`, 36 `s1_box_pair_rc`, 124 `s1_rc_drop`** vs. C's flat 32-byte `ExprNode` array (`adt_pattern_match_eval.c:56-61`). Root cause: `ir_opt_tagged_union_unbox.zed`, `ir_opt_v11_sroa_fip_unbox.zed`, `ir_opt_v11_unique_field_arr_steal.zed`, `ir_opt_v9_multifield_steal.zed`, and `ir_opt_v9_soa_split.zed` all have **0** external refs. |
| Checked Array Ops & BCE in ECS / VM / Regex | **P1 SYSTEMIC** | Even inside explicit `if idx >= 0 && idx < b.len` or `if i + 3 < v.len` guards, `s1_v25` emits `s1_arr_get_checked` and `s1_arr_set_checked_rc` across `event_loop_pipeline` (`18 set / 18 get`), `ecs_min_aws_4_pillars` (`107 get / 55 set` + `s1_arr_empty` on `#outOfBounds -> []`), `bytecode_vm::vm_run` (`34 get / 22 set / 22 s1_arr_empty`), `vm` (`271 set`), `vm_lua_register_interp::vm_exec` (`30 get / 12 set`), `regex_pikevm_dfa` (`248 get / 90 set`), and `sys_regex_thompson_dfa_min` (`300 get / 314 set`). Root cause: `ir_opt_iv_nonneg_bce.zed`, `ir_opt_v11_dense_tensor_bce_licm.zed`, `ir_opt_v12_flat_arr_ptr_hoist.zed`, `ir_opt_v12_loop_cow_hoist.zed`, and `ir_opt_dfa_byte_loop.zed` have **0** refs. |
| C-vs-Zed Algorithmic Parity Asymmetry | **P2 (Benchmark Fairness)** | `regex_nfa_dfa` (`zed/main.zed:10-14, 266-319`) fuses log synthesis + all 4 DFAs into 1 pass over register-packed `U56` chunks (`0` heap/RC/array calls in `synth_and_scan_line`), while C (`c/main.c:205-225`) formats into `char buf[128]` and runs 4 separate passes. `binary_trees` (`zed/main.zed:3-7, 20-35`) uses a flat `[int]` pool (`s1_arr_push_rc`) instead of pointer-linked recursive nodes. `ump7_sm_product` and `ump_sm_rle_early_exit` still materialize full `[int]` buffers in their modular paths (`decode_rle_stream` / `decode_rle`) without fusing early exit. |

## 1. Full 21-Benchmark Compile, Emit, and Hot-Path Matrix

### 1.1 `ZedPL/zed-benchmarks` Corpus (15 Benchmarks)

| # | Benchmark | Source Path (`zed-benchmarks`) | `check` | `emit-obj` | Obj Size | Primary Hot-Path / Perceus / Parity Finding |
|---|---|---|---|---|---|---|
| 1 | `ump_record_tree_reuse` | `benchmarks/ump_record_tree_reuse/zed/main.zed` | PASS | PASS | 25,952 B | **P0**: `rebuild_tree` has `0` Perceus reuse (`2 s1_box_pair_rc` + `1 s1_box_alloc` per node = 3x C `malloc`); `fold_tree` has `2 s1_box_alloc` in loop |
| 2 | `ump7_perceus_unique` | `benchmarks/ump7_perceus_unique/zed/main.zed` | PASS | PASS | 35,264 B | **P1**: `mutate_unique_step` emits runtime `s1_arr_push_rc:6`, `s1_arr_set_checked_rc:2`, `s1_arr_pop_checked:2`, `s1_rc_drop_tagged:2`; `run_unique_map` emits `s1_map_get:4, s1_map_set_rc:2` |
| 3 | `ump_unique_cow_poly` | `benchmarks/ump_unique_cow_poly/zed/main.zed` | PASS | PASS | 33,136 B | **P1**: Single `zed$entry$mutate_buf` symbol (no polyvariant `Unique`/`Shared` clone); `s1_arr_push_rc:6`, `s1_arr_set_checked_rc:2` |
| 4 | `s0_pe_lut_dispatch` | `benchmarks/s0_pe_lut_dispatch/zed/main.zed` | PASS | PASS | 48,032 B | **P1**: `run_dispatch` executes `6 s1_const_cache_get` + `6 s1_map_index_get` per frame (`192 s1_map_set_rc` total) instead of `.rodata` LUT |
| 5 | `scaling_1to16/sharded_event_loop` | `benchmarks/scaling_1to16/zed/sharded_event_loop.zed` | PASS | PASS | 86,440 B | **P1**: `step_stage1` (`28 s1_box_alloc, 50 s1_rc_drop`), `step_ingress` (`20 s1_box_alloc, 42 s1_rc_drop`), `run_shard` (`20 s1_box_alloc, 34 s1_rc_drop`) |
| 6 | `event_loop_pipeline` | `benchmarks/event_loop_pipeline/zed/main.zed` | PASS | PASS | 44,416 B | **P1**: Manual 230-slot flat slab avoids record boxing, but `step_ingress` retains `18 s1_arr_set_checked_rc, 6 s1_arr_get_checked`; `run_event_loop` retains `12 s1_arr_get_checked` |
| 7 | `adt_pattern_match_eval` | `benchmarks/adt_pattern_match_eval/adt_pattern_match_eval.zed` | PASS | PASS | 76,240 B | **P1**: `simplify_node` emits `36 s1_box_alloc, 36 s1_box_pair_rc, 124 s1_rc_drop, 24 s1_arr_get_checked`; `eval_arena` emits `32 s1_arr_get_checked, 30 s1_rc_drop` |
| 8 | `lang_suite/adt_expr_eval` | `benchmarks/lang_suite/adt_expr_eval/adt_expr_eval.zed` | PASS | PASS | 26,856 B | **P1**: `simplify_node` emits `26 s1_arr_get_checked, 18 s1_box_pair_rc, 16 s1_map_set_rc, 2 s1_map_index_get`; `eval_arena` loop has `4 s1_rc_drop, 2 s1_arr_push_rc` |
| 9 | `physika` | `benchmarks/physika/zed/main.zed` | PASS | PASS | 418,272 B | **P1**: `182 s1_arr_get_checked`, `167 s1_arr_empty`, `162 s1_arr_push_rc`; `integrator$integrate_bodies` & `broadphase$body_cell_box` have `s1_box_alloc` in loop |
| 10 | `bvh_raytrace` | `benchmarks/bvh_raytrace/zed/main.zed` | PASS | PASS | 96,768 B | **P1**: `66 s1_arr_get_checked`, `37 s1_arr_set_checked_rc`; `bvh__build$build_bvh` has `23 s1_arr_set_checked_rc, 13 s1_heap_alloc, 13 s1_arr_from_words_rc` |
| 11 | `ump7_sm_product` | `benchmarks/ump7_sm_product/zed/main.zed` | PASS | PASS | 29,624 B | **P1**: `decode_rle_stream` (`run_modular_m4`) still materializes full `[int]` via `s1_arr_push_rc` in inner loop; no automatic producer-consumer fusion |
| 12 | `ump_sm_rle_early_exit` | `benchmarks/ump_sm_rle_early_exit/zed/main.zed` | PASS | PASS | 21,856 B | **P1**: `decode_rle` (`run_pipeline`) still materializes full `[int]` via `s1_arr_push_rc` despite early exit in `find_marker_pos` |
| 13 | `binary_trees` | `benchmarks/binary_trees/zed/main.zed` | PASS | PASS | 28,944 B | **P2**: `make_tree` uses flat `[int]` pool (`s1_arr_push_rc:2` in loop); `check_tree_with_stack` retains `12 s1_arr_get_checked, 4 s1_arr_set_checked_rc` |
| 14 | `regex_dfa_shootout` | `benchmarks/regex_dfa_shootout/zed/bench_zed.zed` | PASS | PASS | 106,208 B | **P2**: Hot `U56` DFA scan kernels are allocation-free, but `dfa__core$pack_bytes_u56` retains `28 s1_arr_get_checked` and `dfa_core` uses `U56` packing not present in C |
| 15 | `regex_nfa_dfa` | `benchmarks/regex_nfa_dfa/zed/main.zed` | PASS | PASS | 39,608 B | **CLEAN IR / P2 PARITY**: `synth_and_scan_line` has `0` heap/RC/array calls in loop, but fuses synthesis + 4 DFAs over `U56` chunks vs. C's 4-pass `char buf[128]` |

### 1.2 `ZedPL/zedc/benchmarks/c_vs_zed/` Cross-Check Corpus (6 Literal ECS / VM / Regex Benchmarks)

| # | Benchmark | Source Path (`zedc`) | `check` | `emit-obj` | Obj Size | Primary Hot-Path / Perceus / Parity Finding |
|---|---|---|---|---|---|---|
| 16 | `ecs_min_aws_4_pillars` | `benchmarks/c_vs_zed/ecs_min_aws_4_pillars/ecs_min_aws_4_pillars.zed` | PASS | PASS | 75,408 B | **P1**: All 4 `step_*_f32` physics loops retain `12 s1_arr_get_checked`, `8 s1_arr_set_checked_rc`, `6 s1_rc_drop_tagged`, `6 s1_arr_empty` (sentinel `[]`); `0` SIMD |
| 17 | `bytecode_vm` | `benchmarks/c_vs_zed/bytecode_vm/bytecode_vm.zed` | PASS | PASS | 194,760 B | **P1**: `vm_run` retains `34 s1_arr_get_checked`, `22 s1_arr_set_checked_rc`, `22 s1_arr_empty`, `22 s1_rc_drop_tagged`; `si` helper has `2 s1_arr_empty` in loop |
| 18 | `vm` (`bytecode_reg_vm`) | `benchmarks/c_vs_zed/vm/bytecode_reg_vm.zed` | PASS | PASS | 212,648 B | **P1**: `271 s1_arr_set_checked_rc`, `252 s1_box_take_field`, `162 s1_box_set` across emitter/VM helpers (`bind`, `emit_u32`, `em` box/mutate in loops) |
| 19 | `vm_lua_register_interp` | `benchmarks/c_vs_zed/vm_lua_register_interp/vm_lua_register_interp.zed` | PASS | PASS | 126,936 B | **P1**: `vm_exec` retains `30 s1_arr_get_checked`, `12 s1_arr_set_checked_rc`, `13 s1_rc_drop`, `1 s1_box_alloc`; `copy_upvals`/`copy_rets` check bounds per element |
| 20 | `regex_pikevm_dfa` | `benchmarks/c_vs_zed/regex_pikevm_dfa/regex_pikevm_dfa.zed` | PASS | PASS | 228,168 B | **P1**: `248 s1_arr_get_checked`, `90 s1_arr_set_checked_rc`, `367 s1_rc_drop`; `bget`/`copy12`/`mix_sl` retain checked indexing inside inner loops |
| 21 | `sys_regex_thompson_dfa_min` | `benchmarks/c_vs_zed/sys_regex_thompson_dfa_min/sys_regex_thompson_dfa_min.zed` | PASS | PASS | 334,104 B | **P1**: `314 s1_arr_set_checked_rc`, `300 s1_arr_get_checked`; `sub_step` (`44 get / 8 set / 4 s1_box_alloc`), `run_banks` (`30 set / 24 get / 14 s1_rc_drop`) |

## 2. Detailed Engineering Findings

### Finding P0-1: Zero Perceus Reuse in `ump_record_tree_reuse::rebuild_tree` (3x Heap Allocation Regression vs. Naive `malloc`/`free` C)

- **Severity**: **P0 (Core Perceus Reuse Failure)**
- **Affected Files**:
  - `zed-benchmarks/benchmarks/ump_record_tree_reuse/zed/main.zed:30, 44-47, 60-68`
  - `zed-benchmarks/benchmarks/ump_record_tree_reuse/c/main.c:49-61, 93-98`
  - `zedc/zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed:38-46`
  - `zedc/zed/selfhost/stage1_driver/ir_opt_static_uniq_fip.zed` (0 external refs)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_v11_beyond_perceus.zed` (0 external refs)
- **Disassembly Evidence (`zed$entry$rebuild_tree`, `0x350..0x4a4`)**:
  - `ump_record_tree_reuse/zed/main.zed:44-47` declares:
    ```zed
    local rebuild_tree(t: Tree, delta: int) -> Tree = match t {
        #leaf -> #leaf,
        (val, left, right) -> ((val + delta) mod VAL_MOD, rebuild_tree(left, delta), rebuild_tree(right, delta)),
    };
    ```
  - In the emitted ELF64 object, `zed$entry$rebuild_tree` performs **zero** `rc == 1` checks and **zero** `s1_rc_drop` calls, and unconditionally executes **three** heap allocations per interior node:
    - `0x452`: `call s1_box_pair_rc` (allocates 2-word tagged-union box for rebuilt `left`)
    - `0x467`: `call s1_box_pair_rc` (allocates 2-word tagged-union box for rebuilt `right`)
    - `0x47d`: `call s1_box_alloc` (`rdi=3, rsi=6`, allocates 3-word tuple box for `(val, left, right)`)
  - Meanwhile, `zed$entry$run_pipeline` (`0xb93..0xc09`) keeps the old `t` live until `rebuild_tree(t, delta)` returns, and only then invokes `s1_rc_drop` (`2` calls in loop).
  - **C Parity Comparison**: The naive C11 baseline (`ump_record_tree_reuse/c/main.c:49-61`) performs **1** `malloc(sizeof(Node))` per interior node (31 per pass). Because Zed boxes both child `Tree` union values via `s1_box_pair_rc` and the 3-tuple via `s1_box_alloc` without firing Perceus reuse, Zed executes **93 heap allocations per pass (3.0x C's naive `malloc`/`free` baseline)** on the benchmark explicitly written to demonstrate `TryReuse` + `DismantleTake`.
- **Root Cause**:
  1. `rebuild_tree` receives `t: Tree` under borrowed calling convention, so `s1_rc_drop(t)` is emitted in the caller (`run_pipeline`) rather than inside `rebuild_tree`.
  2. `ir_opt_fip_reuse.zed:38-46` (`ReusePair { drop_idx, alloc_idx, ... }`) only pairs an intra-procedural dead-owner `s1_rc_drop` with a dominated `s1_box_alloc`. With zero `s1_rc_drop` instructions inside `rebuild_tree`, FIP reuse cannot trigger.
  3. Furthermore, `ir_opt_static_uniq_fip.zed`, `ir_opt_v11_beyond_perceus.zed`, and `ir_opt_tagged_union_unbox.zed` all have **0** external references in `zed/selfhost/stage1_driver/`, so neither owned-parameter specialization for recursive ADTs nor inline 2-word tagged-union unboxing runs.
- **Recommended Fix**: Wire owned-parameter specialization for uniquely-consumed recursive ADT arguments (passing `t` owned when the caller's last use is `t' = rebuild_tree(t, delta)`), emit `s1_rc_drop`/dismantle inside `rebuild_tree`, and wire `ir_opt_tagged_union_unbox.zed` + `ir_opt_static_uniq_fip.zed` into `ir_opt_pipeline_beyond_perceus.zed`.

### Finding P1-1: `S0` Constant-Map LUT Dispatch Fails to Fold into `.rodata` Tables (`s0_pe_lut_dispatch` & `lang_suite/adt_expr_eval`)

- **Severity**: **P1 (Severe Inner-Loop Throughput Regression)**
- **Affected Files**:
  - `zed-benchmarks/benchmarks/s0_pe_lut_dispatch/zed/main.zed:107-140, 252-282`
  - `zed-benchmarks/benchmarks/s0_pe_lut_dispatch/c/main.c:46-49, 76-105`
  - `zed-benchmarks/benchmarks/lang_suite/adt_expr_eval/adt_expr_eval.zed:14-23, 97-120`
  - `zedc/zed/selfhost/stage1_driver/ir_opt_map_direct_idx.zed` (0 external refs)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_const_arr_rodata.zed` (0 external refs)
- **Disassembly Evidence**:
  - In `s0_pe_lut_dispatch`, `zed$entry$run_dispatch` (`0x1d54..0x20b7`) executes **6 `s1_const_cache_get` + 6 `s1_map_index_get`** calls on every loop iteration:
    - `0x1e2f` / `0x1e6a` (`OP_MULT[opcode]`)
    - `0x1ea6` / `0x1ee1` (`OP_BIAS[opcode]`)
    - `0x1f1d` / `0x1f58` (`OP_SHIFT[opcode]`)
    - `0x1f94` / `0x1fcf` (`OP_NEXT_MODE[opcode]`)
    - `0x2077` / `0x20b2` (inlined `crc_nibble_step` high nibble `CRC16_NIBBLE_LUT[idx]`)
    - plus a 6th pair for the low nibble `crc_nibble_step`.
  - Across the 2,000,000 default protocol frames, Zed performs **24,000,000 runtime cache/hash-map calls** plus **192 `s1_map_set_rc`** cold-init insertions, while C (`c/main.c:46-49`) performs 1 flat `OpcodeRule rules[16]` load + 2 `uint16_t crc_lut[16]` loads per frame (`0` calls).
  - In `lang_suite/adt_expr_eval`, `zed$entry$simplify_node` similarly emits `s1_const_cache_get:2`, `s1_map_index_get:2`, and `s1_map_set_rc:16` for the 8-entry atom-keyed constant map `OP_WEIGHT` (`adt_expr_eval.zed:14-23`).
- **Root Cause**: Dense integer-keyed (`0..=15`) and finite atom-enum-keyed constant maps are lowered through the generic runtime `s1_const_cache_get` + `s1_map_index_get` hash-map path; neither `ir_opt_const_arr_rodata.zed` nor `ir_opt_map_direct_idx.zed` is wired into `ir_opt_pipeline.zed` (`0` refs each), and `ir_opt_const_cache_licm_cse.zed` does not hoist `s1_const_cache_get` out of `run_dispatch`.
- **Recommended Fix**: Lower total constant maps with contiguous integer keys `0..K-1` or finite atom-enum keys directly to static `.rodata` `i64[K]` tables indexed by `(key)` with zero runtime map allocation, and wire `ir_opt_const_arr_rodata.zed` + `ir_opt_map_direct_idx.zed`.

### Finding P1-2: Missing Polyvariant CoW Specialization (`ump_unique_cow_poly` & `ump7_perceus_unique`)

- **Severity**: **P1 (Missed Uniqueness Specialization)**
- **Affected Files**:
  - `zed-benchmarks/benchmarks/ump_unique_cow_poly/zed/main.zed:65-80, 124-128`
  - `zed-benchmarks/benchmarks/ump7_perceus_unique/zed/main.zed:57-72, 82-108`
  - `zedc/zed/selfhost/stage1_driver/ir_opt_v12_loop_cow_hoist.zed` (0 external refs)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_static_uniq_fip.zed` (0 external refs)
- **Disassembly & Symbol Evidence**:
  - `nm` on `ump_unique_cow_poly.o` shows exactly **13** defined functions and a **single** `zed$entry$mutate_buf` symbol (`0x0070`) shared by both `run_unique_path` (`rc == 1`) and `run_shared_path` (`rc == 2`).
  - Inside `zed$entry$mutate_buf` (`ump_unique_cow_poly`) and `zed$entry$mutate_unique_step` (`ump7_perceus_unique`), every update executes dynamic-RC runtime helpers (`s1_arr_push_rc:6`, `s1_arr_set_checked_rc:2`, plus `s1_arr_pop_checked:2` and `s1_rc_drop_tagged:2` in `ump7_perceus_unique`).
  - **C Parity Comparison**: Both C baselines mutate a flat heap buffer directly in-place with zero RC checks. Although Zed's `s1_arr_set_checked_rc` / `s1_arr_push_rc` reuse the buffer dynamically when `rc == 1`, failing to clone a static `Unique` specialization leaves per-operation bounds + RC branch + function-call overhead in the hot loop.
- **Recommended Fix**: Wire `ir_opt_v12_loop_cow_hoist.zed` and polyvariant `Unique`-caller specialization so `run_unique_path` / `run_unique_array` call an unguarded in-place fast path while `run_shared_path` retains the CoW check.

### Finding P1-3: Record Boxing and Missed Field-Steal in Discrete-Event Loops & AST Evaluators (`sharded_event_loop`, `adt_pattern_match_eval`, `vm`)

- **Severity**: **P1 (Systemic Heap-Boxing & RC Churn)**
- **Affected Files**:
  - `zed-benchmarks/benchmarks/scaling_1to16/zed/sharded_event_loop.zed:126-129, 197-233, 236-299`
  - `zed-benchmarks/benchmarks/adt_pattern_match_eval/adt_pattern_match_eval.zed:9-12` vs. `adt_pattern_match_eval.c:44-61`
  - `zedc/benchmarks/c_vs_zed/vm/bytecode_reg_vm.zed` (`bind`, `emit_u32`, `em`)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_v11_unique_field_arr_steal.zed` (0 refs)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_v9_multifield_steal.zed` (0 refs)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_v9_soa_split.zed` (0 refs)
  - `zedc/zed/selfhost/stage1_driver/ir_opt_v11_sroa_fip_unbox.zed` (0 refs)
- **Disassembly Evidence**:
  - **`scaling_1to16/sharded_event_loop`**: Unlike `event_loop_pipeline` (which hand-packs all queues into a single 230-slot `[SlotVal]` slab at `event_loop_pipeline/zed/main.zed:71-101`), `sharded_event_loop` uses idiomatic records `RingQueue` and `BoundedChan` (`sharded_event_loop.zed:126-129`) matching C's structs (`sharded_event_loop.c`). `s1_v25` boxes every record update and tuple return:
    - `zed$entry$step_stage1`: **28 `s1_box_alloc`**, **50 `s1_rc_drop`**, **6 `s1_arr_get_checked`**
    - `zed$entry$step_ingress`: **20 `s1_box_alloc`**, **42 `s1_rc_drop`**, **6 `s1_arr_set_checked_rc`**
    - `zed$entry$run_shard`: **20 `s1_box_alloc`**, **34 `s1_rc_drop`**, **10 `s1_arr_empty`**, **10 `s1_arr_push_rc`**
    - `zed$entry$rq_push` / `chan_push`: **4 `s1_box_alloc`** each.
  - **`adt_pattern_match_eval`**: C (`adt_pattern_match_eval.c:56-61`) stores `ExprNode` as a flat 32-byte value struct in a contiguous array (`0` per-node heap allocs). Zed (`adt_pattern_match_eval.zed:12`) heap-boxes every `ExprNode` record AND boxes the 9-variant `ExprTag` field as a tagged pair, causing `zed$entry$simplify_node` to emit **36 `s1_box_alloc`, 36 `s1_box_pair_rc`, 124 `s1_rc_drop`, and 24 `s1_arr_get_checked`**.
  - **`zc:vm` (`bytecode_reg_vm.zed`)**: Heavy emitter/VM state mutation triggers **252 `s1_box_take_field`**, **162 `s1_box_set`**, and **271 `s1_arr_set_checked_rc`** across the object (`bind` has `s1_box_set:2, s1_arr_set_checked_rc:2` inside its loop `0xde1..0xf15`).
- **Root Cause**: Although `ir_opt_escape_sroa`, `ir_opt_zero_alias_sroa`, and `ir_opt_v12_sroa_record_unbox` are wired in `ir_opt_pipeline_beyond_perceus.zed:50-52`, they do not scalarize records threaded across helper calls (`rq_push`/`rq_pop`/`chan_push`/`chan_pop`) or arrays of records (`[ExprNode]`), while `ir_opt_v11_unique_field_arr_steal.zed`, `ir_opt_v9_multifield_steal.zed`, `ir_opt_v9_soa_split.zed`, `ir_opt_v11_sroa_fip_unbox.zed`, and `ir_opt_tagged_union_unbox.zed` all have **0** external refs.

### Finding P1-4: Uneliminated Bounds Checks & `#outOfBounds -> []` Sentinel Allocations in ECS, Bytecode VMs, Event Loops, and Regex Engines

- **Severity**: **P1 (Systemic Hot-Loop Overhead Across 10+ Benchmarks)**
- **Affected Files**:
  - `zed-benchmarks/benchmarks/event_loop_pipeline/zed/main.zed:307, 311, 315, 323-328` (`18 s1_arr_set_checked_rc`, `18 s1_arr_get_checked`)
  - `zed-benchmarks/benchmarks/bvh_raytrace/zed/bvh_build.zed` (`66 s1_arr_get_checked`, `37 s1_arr_set_checked_rc`)
  - `zed-benchmarks/benchmarks/physika/zed/solver.zed`, `glue.zed` (`182 s1_arr_get_checked`, `167 s1_arr_empty`)
  - `zedc/benchmarks/c_vs_zed/ecs_min_aws_4_pillars/ecs_min_aws_4_pillars.zed:205-240` (`step_*_f32`: `12 get_checked`, `8 set_checked_rc`, `6 s1_arr_empty`, `6 s1_rc_drop_tagged` each)
  - `zedc/benchmarks/c_vs_zed/bytecode_vm/bytecode_vm.zed:140-185` (`vm_run`: `34 get_checked`, `22 set_checked_rc`, `22 s1_arr_empty`, `22 s1_rc_drop_tagged`; `si` loop `0x16b..0x293`: `2 s1_arr_empty`, `2 s1_rc_drop_tagged`, `2 s1_arr_set_checked_rc`)
  - `zedc/benchmarks/c_vs_zed/vm_lua_register_interp/vm_lua_register_interp.zed:362-402` (`vm_exec`: `30 get_checked`, `12 set_checked_rc`, `13 s1_rc_drop`)
  - `zedc/benchmarks/c_vs_zed/regex_pikevm_dfa/regex_pikevm_dfa.zed` (`248 get_checked`, `90 set_checked_rc`)
  - `zedc/benchmarks/c_vs_zed/sys_regex_thompson_dfa_min/sys_regex_thompson_dfa_min.zed` (`300 get_checked`, `314 set_checked_rc`)
- **Specific Pattern**:
  - In `ecs_min_aws_4_pillars.zed:223-228` and `bytecode_vm.zed`'s `si(...)` helper, the source explicitly guards `if i + 3 < v.len { a0 = v.set(i, ...) else #outOfBounds -> @sentinel []; ... }`. Because `ir_opt_iv_nonneg_bce.zed`, `ir_opt_v11_dense_tensor_bce_licm.zed`, `ir_opt_v12_flat_arr_ptr_hoist.zed`, and `ir_opt_dfa_byte_loop.zed` all have **0** external refs in `zed/selfhost/stage1_driver/`, the dominating length guard is **never** propagated to eliminate the bounds check or dead `#outOfBounds -> []` cold arm (which still emits `s1_arr_empty` + `s1_rc_drop_tagged`).
  - Furthermore, in `ecs_min_aws_4_pillars.zed:211-227`, the 4-way manually unrolled `f32` SoA physics integration emits scalar `f32->f64->f32` conversions with 20 checked array runtime calls per 4-entity iteration and **0** AVX2/SSE packed vector instructions.

### Finding P1-5: Unfused State-Machine Producer-Consumer Pipelines (`ump7_sm_product` & `ump_sm_rle_early_exit`)

- **Severity**: **P1 (Missed Deforestation / Early-Exit Fusion)**
- **Affected Files**:
  - `zed-benchmarks/benchmarks/ump7_sm_product/zed/main.zed:68-110, 159-162`
  - `zed-benchmarks/benchmarks/ump_sm_rle_early_exit/zed/main.zed:107-110`
- **Disassembly Evidence**:
  - Both `ump7_sm_product::run_modular_m4` (`zed/main.zed:159-162`) and `ump_sm_rle_early_exit::run_pipeline` (`zed/main.zed:107-110`) call a decoding producer (`decode_rle_stream` / `decode_rle`) followed by an early-exiting FSM consumer (`scan_marker_fsm` / `find_marker_pos`).
  - In both objects, `decode_rle_stream` / `decode_rle` (`0x3b2..0x411`) still execute `s1_arr_empty:2` and in-loop `s1_arr_push_rc`, materializing 100% of decoded tokens on the heap even when the consumer terminates early on the marker triple. Only the manually hand-fused `fused_fsm_stream` (`ump7_sm_product/zed/main.zed:113-156`) avoids heap allocation.

### Finding P2-1: C-vs-Zed Algorithmic & Representation Parity Asymmetries (`regex_nfa_dfa`, `regex_dfa_shootout`, `binary_trees`)

- **Severity**: **P2 (Benchmark Parity & Corpus Gaps)**
- **Findings**:
  1. **`regex_nfa_dfa` (`zed-benchmarks/benchmarks/regex_nfa_dfa/`)**:
     - C (`c/main.c:205-225`) materializes each synthetic log line into `char buf[128]` and scans it in **4 separate passes** (`dfa_match_timestamp`, `dfa_match_severity`, `dfa_match_hex_id`, `dfa_count_kv`).
     - Zed (`zed/main.zed:10-14, 266-319`) skips buffer materialization completely, packing ASCII bytes directly into 7-byte `U56` integers (`feed_chunk`) and stepping all 4 DFAs in **1 fused register loop** (`0` heap/RC/array calls in `synth_and_scan_line`). While this produces clean zero-alloc Zed machine code, it is not an apples-to-apples comparison against C's 4-pass `char buf[128]` implementation.
  2. **`regex_dfa_shootout` (`zed-benchmarks/benchmarks/regex_dfa_shootout/`)**:
     - Zed pre-packs byte corpora into 7-byte `U56` chunks (`zed/dfa_core.zed:29, 89-90`), and `pack_bytes_u56` retains `28 s1_arr_get_checked` calls. Neither `regex_nfa_dfa` nor `regex_dfa_shootout` implements CLBG `regex-redux` (9 DNA variant counts + 5 regex-substitution passes).
  3. **`binary_trees` (`zed-benchmarks/benchmarks/binary_trees/`)**:
     - Zed (`zed/main.zed:3-7, 20-35`) encodes each tree as a flat `[int]` index pool (`(2*k, 2*k+1)` child indices) built with `s1_arr_push_rc` and traversed via an explicit 64-slot DFS stack (`check_tree_with_stack`, which retains `12 s1_arr_get_checked, 4 s1_arr_set_checked_rc`), rather than pointer-linked recursive tree nodes.
  4. **Missing Literal Benchmarks in `ZedPL/zed-benchmarks`**:
     - `ecs_*`, `discrete_event_*`, `bytecode_vm`, and `regex_redux` are absent from `ZedPL/zed-benchmarks` (`c026069`). Porting `ecs_min_aws_4_pillars`, `bytecode_vm`, `vm_lua_register_interp`, and a true CLBG `regex_redux` benchmark into `ZedPL/zed-benchmarks` (with matched C11 baselines) would close the coverage gap.

## 3. Unwired Stage-1 Optimizer Pass Inventory (`zed/selfhost/stage1_driver/`)

Cross-referencing all 21 benchmark disassemblies against `zedc/zed/selfhost/stage1_driver/` (`27b4072`) confirms **14 implemented optimizer passes** directly relevant to ECS, simulation, VM, regex, and Perceus reuse have **0 external call sites**:

| Pass Module (`zed/selfhost/stage1_driver/`) | External Refs | Benchmarks Directly Impacted |
|---|---:|---|
| `ir_opt_static_uniq_fip.zed` | 0 | `ump_record_tree_reuse`, `ump_unique_cow_poly`, `ump7_perceus_unique` |
| `ir_opt_v11_beyond_perceus.zed` | 0 | `ump_record_tree_reuse`, `sharded_event_loop`, `adt_pattern_match_eval` |
| `ir_opt_tagged_union_unbox.zed` | 0 | `ump_record_tree_reuse` (`s1_box_pair_rc`), `adt_pattern_match_eval` (`36 s1_box_pair_rc`), `lang_suite/adt_expr_eval` (`18`) |
| `ir_opt_v11_sroa_fip_unbox.zed` | 0 | `sharded_event_loop` (`68 s1_box_alloc`), `adt_pattern_match_eval`, `zc:vm` |
| `ir_opt_v11_unique_field_arr_steal.zed` | 0 | `sharded_event_loop` (`RingQueue`/`BoundedChan`), `zc:vm`, `bvh_raytrace` |
| `ir_opt_v9_multifield_steal.zed` | 0 | `sharded_event_loop`, `physika` (`WorldState`), `zc:vm` |
| `ir_opt_v9_soa_split.zed` | 0 | `adt_pattern_match_eval` (`[ExprNode]`), `lang_suite/adt_expr_eval` |
| `ir_opt_map_direct_idx.zed` | 0 | `s0_pe_lut_dispatch` (`192 s1_map_set_rc`), `lang_suite/adt_expr_eval` (`OP_WEIGHT`) |
| `ir_opt_const_arr_rodata.zed` | 0 | `s0_pe_lut_dispatch`, `lang_suite/adt_expr_eval` |
| `ir_opt_iv_nonneg_bce.zed` | 0 | `event_loop_pipeline`, `ecs_min_aws_4_pillars`, `bytecode_vm`, `vm_lua_register_interp`, `bvh_raytrace` |
| `ir_opt_v11_dense_tensor_bce_licm.zed` | 0 | `ecs_min_aws_4_pillars`, `physika`, `bvh_raytrace` |
| `ir_opt_v12_flat_arr_ptr_hoist.zed` | 0 | `ecs_min_aws_4_pillars`, `bytecode_vm`, `vm`, `vm_lua_register_interp`, `event_loop_pipeline` |
| `ir_opt_v12_loop_cow_hoist.zed` | 0 | `ump_unique_cow_poly`, `ump7_perceus_unique`, `ecs_min_aws_4_pillars`, `bytecode_vm` |
| `ir_opt_dfa_byte_loop.zed` | 0 | `regex_pikevm_dfa`, `sys_regex_thompson_dfa_min`, `regex_dfa_shootout` |

## 4. Prioritized Remediation Roadmap

1. **P0 — Fix Perceus Reuse on Recursive ADTs (`ump_record_tree_reuse`)**:
   - Enable owned-parameter specialization for recursive functions whose caller drops the input immediately after the call (`t' = rebuild_tree(t, delta)`), emit inline `rc == 1` reuse inside `rebuild_tree`, and wire `ir_opt_tagged_union_unbox.zed` + `ir_opt_static_uniq_fip.zed` to eliminate the `3x` `s1_box_pair_rc`/`s1_box_alloc` regression.
2. **P1 — Fold Total Constant Maps to `.rodata` LUTs (`s0_pe_lut_dispatch`, `adt_expr_eval`)**:
   - Wire `ir_opt_const_arr_rodata.zed` and `ir_opt_map_direct_idx.zed` and lower contiguous-int (`0..=15`) and finite-atom constant maps directly to static `.rodata` arrays, eliminating all 24M `s1_const_cache_get`/`s1_map_index_get` calls in `s0_pe_lut_dispatch`.
3. **P1 — Wire BCE + Flat-Array Pointer Hoisting + Dead `#outOfBounds -> []` Elimination**:
   - Wire `ir_opt_iv_nonneg_bce.zed`, `ir_opt_v12_flat_arr_ptr_hoist.zed`, and `ir_opt_v12_loop_cow_hoist.zed` (plus `ir_opt_dfa_byte_loop.zed` for regex kernels) so dominating `i + 3 < v.len` / `idx < b.len` guards eliminate `s1_arr_get_checked`, `s1_arr_set_checked_rc`, and cold `s1_arr_empty` calls across `ecs_min_aws_4_pillars`, `bytecode_vm`, `vm_lua_register_interp`, `event_loop_pipeline`, `bvh_raytrace`, and `regex_pikevm_dfa`.
4. **P1 — Wire Record/Field-Steal & Polyvariant `Unique` CoW Specialization**:
   - Wire `ir_opt_v11_unique_field_arr_steal.zed`, `ir_opt_v9_soa_split.zed`, and `ir_opt_v11_sroa_fip_unbox.zed` to eliminate per-tick record boxing in `sharded_event_loop` (`68 s1_box_alloc`) and `[ExprNode]` boxing in `adt_pattern_match_eval` (`36 s1_box_alloc + 36 s1_box_pair_rc`), and emit `Unique`/`Shared` clones for `ump_unique_cow_poly::mutate_buf`.
5. **P2 — Align C-vs-Zed Benchmark Parity & Close Corpus Gaps**:
   - Match `regex_nfa_dfa` C and Zed pass structure (either single-pass C or buffered 4-pass Zed), and add literal `ecs_min_aws_4_pillars`, `bytecode_vm`, and CLBG `regex_redux` benchmarks with matched C11 baselines to `ZedPL/zed-benchmarks`.
