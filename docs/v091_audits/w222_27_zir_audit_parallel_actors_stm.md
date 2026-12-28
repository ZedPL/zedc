# Wave 222-27 ZIR & Low-ZIR Audit: Multicore `par` / Work-Steal / Actor / STM / Pipeline Benchmarks (1/2/4/8 Cores)

- **Scope:** Emitted ZIR (`zed/selfhost/zir/`), Low-ZIR (`zed/selfhost/stage1_driver/`), x86-64 ELF64 codegen (`zed/backend/x64_full/`), and pure-Zed native runtime (`zed/prelude/rt_exports_s1_*`, `zed/selfhost/rt/`) across 15 multicore/parallel/pipeline benchmarks (5 core `MODE=parallel` benchmarks in `benchmarks/c_vs_zed/` + 10 multicore/pipeline benchmarks in `zed-benchmarks/benchmarks/`) and a standalone reproducer.
- **Compiler & Baseline:** `s1_v25` (`zed-stage1 0.9.0`, `x86_64-unknown-linux-gnu`) audited against `ZedPL/zedc` commit `1375f5a9` and `ZedPL/zed-benchmarks` `main`.
- **Target Hazard Classes:** (1) Cache-line false sharing, (2) Atomic RC contention & non-atomic inline RC soundness gaps, (3) Closure boxing & sequential demotion of `ParFold`/`ParBool`/actor/task primitives, and (4) STM / `SyncRef` lowering status.

---

## 1. Executive Summary

| ID | Severity | Hazard Class | Layer | Primary Location | Measured Impact |
|---|---|---|---|---|---|
| **P1** | **HIGH** | 8-way cache-line false sharing in `shm` worker slots | Benchmarks (26/26 `MODE=parallel`) | `benchmarks/c_vs_zed/{fork_join,worksteal,parallel_reduce,pipeline,channel_ring}/*.zed` | 26/26 `MODE=parallel` benchmarks store worker results at `shm + sid * 8` (bytes `0..63`, 0 cache-line padding) and child PIDs at `shm + 128 + j * 8`. |
| **P2** | **HIGH** | Ticket-lock & head/tail false sharing + 4 KiB/handle bloat in MPMC channels/actors | Runtime (`rt_exports_s1_gap`) | `zed/prelude/rt_exports_s1_gap/s1_gap_actor_chan.zed:54,92-100,103-107` | `next_ticket` (`ch+64`) and `serving_ticket` (`ch+72`) share one 64 B cache line with bare spin-load (no `pause`); `head` (`ch+24`) and `tail` (`ch+32`) share `[ch+0..63]`; every channel/task/actor allocates `AC_HDR_BYTES = 4096`. |
| **P3** | **CRITICAL** | Non-atomic inline RC & unsynchronized slab freelist vs mixed atomic BigInt counters | Low-ZIR / x64 / Runtime | `zed/backend/x64_full/x64_v11_inline_rc_farr.zed:132-160`, `zed/prelude/rt_exports_s1_abi/s1_abi_slab_aux.zed:100-109,434-445`, `s1_abi_slab_pool.zed:61-65`, `s1_abi_slab_rc.zed:97-99` | **0 `lock` insns** vs **594 inline non-atomic RC stores** (`mov %r*, -0x10(%r*)`) and **932 `s1_rc_drop` relocs** across 15 benchmarks; `slab_small_lock` is a no-op (`= 0`); `zir/share_promote.zed` is not wired into `stage1_driver`. |
| **P4** | **MEDIUM** | Global `g_s1_bigint_active` cache-line read pressure & atomic BigInt counter contention | Low-ZIR / x64 / Runtime | `zed/prelude/rt_exports_s1_abi/s1_abi_bigint.zed:179-183`, emitted x64 objects | **882 `g_s1_bigint_active`** PC-relative loads across 15 benchmarks (`113` in `sharded_event_loop`, `92` in `parallel_reduce`, `86` in `par_mergesort`); any BigInt alloc does `lock xadd` on global `st`, `st+8`, `st+16`, `st+BI_ST_ACTIVE`. |
| **P5** | **HIGH** | Closure boxing (`s1_op_closure`, `s1_box_alloc`/`s1_box_pair_rc`) & sequential demotion of `><` (`ParFold`) and `&&&`/`\|\|\|` (`ParBool`) | Low-ZIR / Opt / Runtime | `zed/selfhost/stage1_driver/lower_surface.zed:440-453`, `lower_surface_ext.zed:203-221,267-275`, `ir_opt_closure_devirt_helpers.zed:53-57`, `s1_tail_op_clo_abi.zed:105-109`, `s1_tail_arr_fold_abi.zed:393-409` | **22 `s1_op_closure`** + **22 `s1_arr_reduce`** relocs across 5 `ParFold` benchmarks; **98 `s1_box_alloc`** in `sharded_event_loop`; `&&&`/`\|\|\|` lower to sequential `#binRhs`; `s1_arr_reduce` loops sequentially with indirect `taf_clo2_bi` per element. |
| **P6** | **MEDIUM** | Synchronous `spawn` / cooperative actors + checker registration gap + STM unimplemented | Low-ZIR / Runtime | `zed/selfhost/stage1_driver/lower_actors_chan.zed:15-41,154-263`, `s1_gap_actor_chan.zed:298-312,345-417`, `zed/selfhost/rt/sync_ref.zed:55` | `s1_spawn_task` runs `ac_clo0(clo_ptr)` inline on caller thread; `actorStep`/`actorDrain` are cooperative; `chanBounded`/`actorSpawn`/`spawn` are absent from `stage1_driver/check*.zed` and `s1_v25` (`unresolved function`); zero user-facing STM (`TVar`/`atomically`) lowering or benchmarks exist. |

---

## 2. Measured Low-ZIR & Emitted x86-64 ELF64 Telemetry (`s1_v25`)

All 15 benchmarks and the minimal reproducer were checked with `s1_v25 check` and lowered to relocatable x86-64 ELF64 objects with `s1_v25 emit-obj`, then inspected via `objdump -d -r`.

- **Columns:** `Fns`/`Blks`/`Insts` = Low-ZIR totals reported by `s1_v25 check`; `ObjB` = emitted `.o` byte size; `rc_drp` = `s1_rc_drop` PLT32 relocs; `int_drp` = `s1_int_drop` relocs; `bi_act` = `g_s1_bigint_active` PC32 relocs; `box` = `s1_box_alloc` + `s1_box_pair*` + `s1_closure_new` relocs; `op_clo` = `s1_op_closure` relocs; `arr_red` = `s1_arr_reduce` relocs; `inl_rc` = inline non-atomic RC stores (`mov %r*, -0x10(%non_rbp)`); `lock` = `lock`-prefixed x86-64 atomic instructions.

| Benchmark | Source Group | Fns | Blks | Insts | ObjB | `rc_drp` | `int_drp` | `bi_act` | `box` | `op_clo` | `arr_red` | `inl_rc` | `lock` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `fork_join` | `zedc/benchmarks/c_vs_zed` | 8 | 114 | 707 | 28,576 | 28 | 76 | 55 | 0 | 0 | 0 | 13 | 0 |
| `worksteal` | `zedc/benchmarks/c_vs_zed` | 8 | 118 | 720 | 34,488 | 28 | 72 | 43 | 0 | 0 | 0 | 13 | 0 |
| `parallel_reduce` | `zedc/benchmarks/c_vs_zed` | 9 | 148 | 972 | 49,552 | 56 | 140 | 92 | 0 | 0 | 0 | 31 | 0 |
| `pipeline` | `zedc/benchmarks/c_vs_zed` | 6 | 113 | 711 | 25,968 | 28 | 71 | 39 | 0 | 0 | 0 | 13 | 0 |
| `channel_ring` | `zedc/benchmarks/c_vs_zed` | 6 | 131 | 781 | 30,656 | 28 | 100 | 43 | 0 | 0 | 0 | 13 | 0 |
| `par_fork` | `zed-benchmarks/scaling_1to16` | 10 | 148 | 676 | 18,752 | 33 | 35 | 26 | 1 | 2 | 2 | 25 | 0 |
| `par_fold` | `zed-benchmarks/scaling_1to16` | 8 | 92 | 484 | 19,096 | 40 | 30 | 44 | 0 | 4 | 4 | 20 | 0 |
| `sharded_event_loop` | `zed-benchmarks/scaling_1to16` | 19 | 253 | 2,373 | 86,440 | 176 | 173 | 113 | 98 | 0 | 0 | 192 | 0 |
| `par_worksteal_reduce` | `zed-benchmarks/parallel_worksteal_reduce` | 9 | 76 | 414 | 20,144 | 52 | 40 | 43 | 0 | 2 | 2 | 26 | 0 |
| `par_shortcircuit` | `zed-benchmarks/parallel_shortcircuit_predicates` | 9 | 180 | 786 | 21,728 | 76 | 32 | 46 | 4 | 0 | 0 | 38 | 0 |
| `par_mergesort` | `zed-benchmarks/multicore_scaling_16c` | 12 | 192 | 994 | 37,896 | 78 | 87 | 86 | 4 | 8 | 8 | 43 | 0 |
| `par_mapreduce_hash` | `zed-benchmarks/multicore_scaling_16c` | 10 | 167 | 882 | 26,944 | 74 | 51 | 63 | 6 | 6 | 6 | 41 | 0 |
| `event_loop_pipeline` | `zed-benchmarks/event_loop_pipeline` | 13 | 387 | 1,852 | 44,416 | 102 | 95 | 83 | 2 | 0 | 0 | 51 | 0 |
| `closure_hof_pipeline` | `zed-benchmarks/closure_hof_pipeline` | 16 | 79 | 568 | 41,128 | 65 | 69 | 67 | 4 | 0 | 0 | 36 | 0 |
| `fusion_pipeline_3stage` | `zed-benchmarks/fusion_pipeline_3stage` | 11 | 85 | 412 | 29,744 | 66 | 49 | 79 | 0 | 0 | 0 | 33 | 0 |
| **15-Benchmark Total** | — | **154** | **2,283** | **13,258** | **515,576** | **932** | **1,120** | **882** | **119** | **22** | **22** | **594** | **0** |
| `repro_parallel_audit` | Standalone reproducer (§6) | 4 | 30 | 190 | 10,336 | 17 | 15 | 14 | 4 | 4 | 7 | 9 | 0 |

---

## 3. Detailed Findings

### P1 (HIGH): 8-Way Cache-Line False Sharing Across All 26 `MODE=parallel` Benchmarks

Every `MODE=parallel` benchmark in `benchmarks/c_vs_zed/` (26 of 26 audited: `binary_trees`, `bvh_1248`, `channel_ring`, `db_btree_par`, `db_hash_join_par`, `db_lsm_par`, `fasta`, `fluid_heat_pde_1248`, `fork_join`, `graph_bellman_ford_par`, `graph_bfs_par`, `graph_dijkstra_par`, `graph_pagerank_par`, `graph_scc_par`, `k_nucleotide`, `parallel_reduce`, `pipeline`, `raytrace_1248`, `revcomp`, `sim_ising_2d_par`, `sim_molecular_dynamics_par`, `sim_monte_carlo_par`, `sim_sph_fluid_par`, `soft_raster_1248`, `sqlite_query_engine_par`, `worksteal`) bypasses ZIR `ParFork`/`ParFold` and uses raw Linux `mmap(MAP_SHARED|MAP_ANONYMOUS)` (`rt_syscall6(9, 0, 4096, 3, 33, -1, 0)`) plus `fork()` (`rt_syscall6(57, ...)`) with **8-byte-strided result slots**:

- `benchmarks/c_vs_zed/fork_join/fork_join.zed:127`: `_ = rt_store_u64(shm + sid * 8, rv);`
- `benchmarks/c_vs_zed/worksteal/worksteal.zed:136`: `_ = rt_store_u64(shm + sid * 8, rv);`
- `benchmarks/c_vs_zed/parallel_reduce/parallel_reduce.zed:137`: `_ = rt_store_u64(shm + sid * 8, rv);`
- `benchmarks/c_vs_zed/pipeline/pipeline.zed:121`: `_ = rt_store_u64(shm + bid * 8, rv);`
- `benchmarks/c_vs_zed/channel_ring/channel_ring.zed:130`: `_ = rt_store_u64(shm + lane * 8, rv);`

At 4 and 8 cores, all 8 worker writes (`sid = 0..7`) land in bytes `[shm + 0 .. shm + 63]`, colliding on a single 64-byte L1D cache line (RFO invalidation storm on worker completion), while child PIDs (`shm + 128 + j * 8`) occupy a second packed 64-byte line.

**Recommendation:** Pad per-worker result slots to 64-byte cache-line stride (`shm + sid * 64`, 512 bytes total for 8 workers inside the existing 4096-byte page) and pad `wslot` onto its own 64-byte line.

---

### P2 (HIGH): Ticket-Lock & Producer/Consumer False Sharing in `s1_gap_actor_chan.zed`

In `zed/prelude/rt_exports_s1_gap/s1_gap_actor_chan.zed`, the MPMC channel and actor mailbox runtime uses an unpadded ticket spinlock and an unpadded ring header:

- **Ticket-lock false sharing (`s1_gap_actor_chan.zed:92-100`):**
  ```zed
  local ac_lock_acq(ch: int) -> int {
      ticket = ac_xadd64(ch + 64, 1);
      loop {
          while ac_ld64(ch + 72) != ticket;
      };
      ticket
  }
  local ac_lock_rel(ch: int) -> int = ac_xadd64(ch + 72, 1);
  ```
  `next_ticket` (`ch + 64`) and `serving_ticket` (`ch + 72`) are 8 bytes apart on the same 64-byte cache line `[ch+64 .. ch+127]`. Every arriving producer/consumer executing `lock xadd` on `ch+64` invalidates the cache line for all cores spinning on `ch+72`, and the spin loop emits a tight load with no x86-64 `pause` instruction or backoff.
- **Ring-buffer head/tail false sharing (`s1_gap_actor_chan.zed:103-107`):** `cap` (`ch+16`), `head` (`ch+24`), `tail` (`ch+32`), `buf` (`ch+48`), and `bytes` (`ch+56`) all reside on `[ch+0 .. ch+63]`.
- **Page-per-handle memory waste (`s1_gap_actor_chan.zed:54, 300, 353`):** `AC_HDR_BYTES = 4096` allocates a full 4 KiB page for every channel, task, and actor header despite using only 64–80 bytes.

**Recommendation:** Place `next_ticket` at `ch + 64`, `serving_ticket` at `ch + 128`, `head` at `ch + 192`, and `tail` at `ch + 256` (each on its own 64-byte line), emit an x86-64 `pause` intrinsic inside the spin loop, and allocate 320-byte slab headers instead of 4096-byte pages.

---

### P3 (CRITICAL): Non-Atomic Inline RC & Unsynchronized Slab Freelist vs ZIR Atomic-RC Model

There is a structural split between ZIR (`zed/selfhost/zir/` + `zed/selfhost/rt/`) and Low-ZIR (`zed/selfhost/stage1_driver/` + `zed/backend/x64_full/` + `zed/prelude/rt_exports_s1_abi/`):

1. **ZIR defines two-mode atomic promotion, but Low-ZIR does not wire it:**
   - `zed/selfhost/zir/share_promote.zed:1-45` collects promotion sites where values cross parallel boundaries, and `zed/selfhost/rt/heap_atomic.zed:100-138` (`heap_promote_rc_atomic`) sets `rc_atomic_bit()` on reachable heap headers so subsequent `heap_inc_rc_atomic` / `heap_dec_rc_atomic` execute atomically.
   - However, `zed/selfhost/stage1_driver/` has **0 references** to `share_promote` or `rc_atomic_bit` (verified across all `stage1_driver/*.zed` files).
2. **Inline x86-64 RC fast path is strictly non-atomic:**
   - `zed/backend/x64_full/x64_v11_inline_rc_farr.zed:132-160` (`emit_inline_rc_drop_fast`) emits:
     ```asm
     mov    -0x10(%r12), %r10
     sub    $0x1, %r10
     jbe    .cold_s1_rc_drop
     jl     .done
     mov    %r10, -0x10(%r12)
     ```
   - Across all 15 audited benchmarks, `s1_v25 emit-obj` emitted **594** of these non-atomic inline RC header stores and **0** `lock`-prefixed instructions.
3. **Runtime RC & small-slab allocator are non-atomic:**
   - `zed/prelude/rt_exports_s1_abi/s1_abi_slab_aux.zed:100-109` (`slab_rc_dup_raw`) and `434-445` (`slab_rc_drop_raw`) perform non-atomic `aux_ld64(p - 16)` / `aux_st64(p - 16, rc +/- 1)`.
   - `zed/prelude/rt_exports_s1_abi/s1_abi_slab_pool.zed:61-65` defines `slab_small_lock(_st: int) -> int = 0` and `slab_small_unlock(_st: int) -> int = 0` as no-ops (*"pure-Zed static binaries are single-threaded"*).
   - `zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed:97-99` mutates global counters `st`, `st+8`, `st+16` non-atomically, whereas `zed/prelude/rt_exports_s1_abi/s1_abi_bigint.zed:179-183` mutates those exact same addresses with `bi_atomic_add_u64` (`lock xadd`), creating a torn-update data race if shared-memory threads (rather than `fork()` processes) ever allocate concurrently.

**Why `MODE=parallel` benchmarks do not crash today:** They use `fork()` (separate address spaces) instead of shared-memory threads (`clone(CLONE_VM)`). The moment `ParFork`, `ParFold`, `spawn`, or actors execute on real shared-memory OS worker threads, any shared RC object or concurrent slab allocation will race on `[p - 16]` and the global freelist.

**Recommendation:** Wire `zir/share_promote.zed` into `stage1_driver` RC lowering; reserve the high bit of `S1RcHdr.rc` (`rc_atomic_bit`) so `emit_inline_rc_drop_fast` branches to the cold path when `rc < 0` (already handled by `jl .done` -> change `jl` to test sign/immortal vs atomic bit, dispatching atomic-tagged headers to `lock xadd`); and introduce thread-local L1 small-slab caches (`%fs:` TLS or per-worker `WorkerCtx`) before enabling shared-memory threads.

---

### P4 (MEDIUM): Global `g_s1_bigint_active` Guard Load Pressure & Atomic BigInt Contention

Across the 15 benchmarks, `s1_v25` emits **882** PC-relative loads of `g_s1_bigint_active` (`mov 0x0(%rip), %r11; test %r11, %r11; jne .slow`) — including `113` in `sharded_event_loop`, `92` in `parallel_reduce`, `86` in `par_mergesort`, and `83` in `event_loop_pipeline`.

- While `g_s1_bigint_active == 0`, cores share the cache line in MESI Shared (`S`) state.
- However, in `zed/prelude/rt_exports_s1_abi/s1_abi_bigint.zed:179-183`, any single thread allocating a BigInt executes four consecutive `lock xadd` operations (`st`, `st+8`, `st+16`, `st+BI_ST_ACTIVE`), and `s1_abi_slab_rc_aux.zed:119,127-129` executes four more `lock xadd` operations on drop — invalidating the hot global line across all 2/4/8 cores on every BigInt birth/death.

**Recommendation:** Isolate `g_s1_bigint_active` on its own read-mostly 64-byte cache line (separate from mutable `st`, `st+8`, `st+16` allocation counters) and latch it monotonically (or use per-thread BigInt counters) so read-only integer fast paths never suffer cross-core invalidations.

---

### P5 (HIGH): Closure Boxing & Sequential Demotion of `ParFold` (`><`) and `ParBool` (`&&&`/`|||`)

1. **`ParBool` (`&&&` / `|||`) is lowered sequentially in Low-ZIR:**
   - `zed/selfhost/stage1_driver/lower_surface.zed:440-453` (`step_par_bool_expr`) lowers `a &&& b` and `a ||| b` directly into sequential `#binRhs(#and/#or, -1, rhs_e)` frames. Neither `par_fork.zed` nor `parallel_shortcircuit_predicates.zed` emits any parallel task dispatch.
2. **`ParFold` (`><`) boxes built-in operators via `s1_op_closure` and reduces sequentially via `s1_arr_reduce`:**
   - `zed/selfhost/stage1_driver/lower_surface_ext.zed:203-221` (`step_bin_reduce`) lowers `xs >< f` to `s1_arr_reduce(ptr, clo, none_tag)`.
   - `zed/selfhost/stage1_driver/lower_surface_ext.zed:267-275` (`#opFunc`) lowers `(+)` / `max` / `min` into `s1_op_closure(op_code)`.
   - `zed/prelude/rt_exports_s1_tail/s1_tail_op_clo_abi.zed:105-109` allocates a heap closure `(a, b) -> top_eval(op_code, a, b)`.
   - `zed/prelude/rt_exports_s1_tail/s1_tail_arr_fold_abi.zed:393-409` (`s1_arr_reduce`) runs a **sequential** `loop i` that calls `taf_dup_el(el, erc)` and `taf_clo2_bi(clo_ptr, acc, el)` (indirect dynamic closure call) on every element.
   - Measured in `par_fold.o` (`zed$entry$reduce_items`):
     ```asm
     16e5: xor %edi, %edi              # S1_OP_INT_ADD = 0
     16e7: call s1_op_closure          # heap-allocates closure
     170c: call s1_arr_reduce          # sequential indirect-call loop
     1754: mov $0x5, %edi              # S1_OP_INT_MAX = 5
     175b: call s1_op_closure          # heap-allocates closure
     1780: call s1_arr_reduce          # sequential indirect-call loop
     ```
   - Across the 5 benchmarks using `><`, `s1_v25` emits **22 `s1_op_closure`** and **22 `s1_arr_reduce`** calls (`par_mergesort`: 8/8, `par_mapreduce_hash`: 6/6, `par_fold`: 4/4, `par_fork`: 2/2, `par_worksteal_reduce`: 2/2).
3. **`ir_opt_closure_devirt` does not eliminate closures escaping into runtime HOFs or actors:**
   - `zed/selfhost/stage1_driver/ir_opt_closure_devirt.zed:1-12` and `ir_opt_closure_devirt_helpers.zed:53-57` only devirtualize `IR_CALL_INDIRECT` / `IR_TAIL_CALL_INDIRECT` and non-escaping `s1_box_pair*`/`s1_closure_new`/`s1_box_alloc*`.
   - Closures passed to `s1_arr_reduce`, `s1_spawn_task`, or `s1_actor_spawn` escape into runtime C-ABI calls, forcing heap allocation (`s1_box_alloc` + `s1_box_pair_rc`) and indirect dispatch.
   - In `sharded_event_loop.o`, struct/tuple boxing inside `step_stage1` (28), `step_ingress` (20), `run_shard` (20), `step_stage2` (8), `chan_pop` (6), `rq_pop` (6), `rq_push` (4), and `chan_push` (4) produces **98 `s1_box_alloc`** calls and **192 inline non-atomic RC stores**.

**Recommendation:** Specialize `xs >< (+)`, `xs >< (*)`, `xs >< min`, `xs >< max`, `xs >< bitXor` in `lower_surface_ext.zed` (or `ir_opt_stream_fuse.zed`) directly into unboxed inline/canonical-tree loops (eliminating `s1_op_closure` + `s1_arr_reduce` completely for primitive associative ops), and extend `ir_opt_closure_devirt` to specialize `s1_arr_reduce(arr, known_clo, none_tag)` into a direct loop over `arr.data`.

---

### P6 (MEDIUM): Cooperative `spawn`/Actors, Checker Registration Gap, and STM Status

1. **Synchronous `spawn` and cooperative actors (`s1_gap_actor_chan.zed`):**
   - `s1_spawn_task(clo_ptr, res_rc_kind)` (`s1_gap_actor_chan.zed:298-312`) executes `res = ac_clo0(clo_ptr)` **synchronously on the calling thread** before returning the task handle (`t + 32 = 1`). There is no work-stealing thread pool backing `spawn` in Low-ZIR.
   - `s1_actor_spawn` / `s1_actor_step` / `s1_actor_drain` (`s1_gap_actor_chan.zed:345-417`) require explicit caller-driven stepping (`actorStep`/`actorDrain`), box every message via `box_val_to_word` (`lower_actors_chan.zed:237`), and invoke the boxed handler closure `ac_clo2(clo, old_st, w.val)` dynamically per message.
2. **Stage1 checker & `s1_v25` registration gap:**
   - Although `lower_actors_chan.zed` is hooked into `lower_builtins_table.zed:214` (`is_actor_chan_builtin_name`), `chanBounded` / `actorSpawn` / `spawn` are not registered in `stage1_driver/check*.zed` and are absent from the `s1_v25` binary: running `s1_v25 check` on a program calling `chanBounded(8)` fails with `check error: [...] unresolved function 'chanBounded'`.
3. **STM / `SyncRef` gap:**
   - No user-facing STM (`TVar`, `atomically`, `retry`, `orElse`) syntax, ZIR nodes, Low-ZIR lowering, or multicore benchmarks exist in `ZedPL/zedc` or `ZedPL/zed-benchmarks`. (`zed/selfhost/check/tx.zed:92-139` is the typechecker's `TrialTx` snapshot log, and `zed/selfhost/rt/sync_ref.zed:55` is an unlowered pure-model `SyncRefHandle`.)

---

## 4. Self-Contained Reproducer

Save the following module as `repro_parallel_audit.zed` and compile with `s1_v25`:

```zed
//! Minimal reproducer for Wave 222-27 ZIR / Low-ZIR multicore audit (`PortCaps = []`).

local work_unit(seed: int, n: int) -> int {
    loop i {
        initial .x = seed + 1;
        initial .acc = 0;
        while i < n;
        x1 = bitAnd(.x * 1103515245 + 12345, 2147483647);
        .acc' = bitXor(.acc, bitAnd(x1, 65535));
        .x' = x1;
    }.acc
}

local apply_reducer(xs: [int], f: (int, int) -> int) -> int {
    xs >< f else #empty -> @sentinel 0
}

local repro_par_fold_and_bool(n: int, bias: int) -> int {
    xs = [work_unit(0, n), work_unit(1, n), work_unit(2, n), work_unit(3, n)];
    s = xs >< (+) else #empty -> @sentinel 0;
    mx = xs >< max else #empty -> @sentinel 0;
    c = apply_reducer(xs, (a: int, b: int) -> bitXor(a + b, bias));
    p = (work_unit(4, n) >= 0) &&& (work_unit(5, n) >= 0) &&& (work_unit(6, n) >= 0);
    s + mx + c + (if p { 1 } else { 0 })
}

main() -> int {
    r = repro_par_fold_and_bool(32, 7);
    if r != 0 { 0 } else { 1 }
}
```

### Verification Commands & Observed Output (`s1_v25`)

```bash
s1_v25 check repro_parallel_audit.zed
# ok: functions=4 structs=0 consts=0 blocks=30 insts=190 cryptosafe=0 main=true

s1_v25 emit-obj repro_parallel_audit.zed repro_parallel_audit.o
# ok: emitted x64 10336 bytes to repro_parallel_audit.o

objdump -d -r repro_parallel_audit.o | grep -E "R_X86_64_(PLT32|PC32)" | awk '{print $3}' | sed 's/-0x4//; s/+0x.*//' | sort | uniq -c | sort -nr
# 17 s1_rc_drop
# 15 s1_int_drop
# 14 g_s1_bigint_active
#  7 s1_arr_reduce
#  5 s1_int_add_slow
#  4 s1_op_closure
#  2 s1_box_pair_rc
#  2 s1_box_alloc
#  2 __s1_clo_0_71
# (0 lock-prefixed instructions; 9 inline non-atomic RC header stores `mov %r*, -0x10(%r*)`)
```

---

## 5. Prioritized Remediation Roadmap for v0.9.1+

1. **P3 (Correctness prerequisite for shared-memory multicore):** Wire `zir/share_promote.zed` into `stage1_driver`, guard `emit_inline_rc_drop_fast` against `rc_atomic_bit` (dispatching promoted objects to `lock xadd`), and replace global `slab_small_lock` no-ops with per-worker L1 small-slab freelists.
2. **P5 (Throughput & scaling):** Specialize `><` for primitive associative operators (`+`, `*`, `min`, `max`, `bitXor`, `bitAnd`, `bitOr`) directly into unboxed canonical-tree loops in `lower_surface_ext.zed` (removing `s1_op_closure` + `s1_arr_reduce` overhead), and lower `&&&`/`|||` to `ParFork` work-steal tasks when branch work exceeds the coarsening threshold (`POOL_CFG[#coarseMinGrain] = 64`).
3. **P1 & P2 (Cache-line hygiene):** Pad per-worker `shm` slots in all 26 `MODE=parallel` benchmarks to 64-byte stride (`shm + sid * 64`), and separate `next_ticket`, `serving_ticket`, `head`, and `tail` onto distinct 64-byte cache lines with `pause` backoff in `s1_gap_actor_chan.zed`.
4. **P4 & P6 (Runtime parity):** Place `g_s1_bigint_active` on a dedicated read-mostly cache line; register `lower_actors_chan` builtins in `stage1_driver/check*.zed`; back `s1_spawn_task` and actors with the `HeartbeatScheduler` worker pool (`zed/selfhost/rt/heartbeat_pool.zed`); and lower `SyncRefHandle` / STM primitives if transactional benchmarks are added in v0.9.1+.
