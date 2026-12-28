# Wave 222.24 ZIR & Low-ZIR Audit: Graph, BFS, Dijkstra, Tarjan SCC, Sorting & Searching Benchmarks

- **Audit ID**: `w222_24_zir_lowzir_audit_bench_graph_algo`
- **Compiler Under Audit**: `zed-stage1 0.9.0` (`s1_v25`, `pure-zed x86_64-linux-elf64`)
- **Compiler Repository Baseline (`ZedPL/zedc`)**: `origin/main` @ `1f0884901713d1934aaf9f173d71d40cda14b0ae`
- **Benchmark Repository Baseline (`ZedPL/zed-benchmarks`)**: `HEAD` @ `c026069`
- **Scope**: 9 graph, shortest-path, SCC, ordered-tree, sorting, and incremental graph benchmarks (`576,056` bytes / `83,195` emitted x86-64 instructions).

---

## 1. Executive Summary

All 9 target benchmarks pass `s1_v25 check` and emit valid ELF64 x86-64 object code via `s1_v25 emit-obj`. However, static Low-ZIR lowering and x86-64 disassembly (`objdump -dr` + back-edge loop-interval analysis) reveal **four systematic inner-loop codegen bottlenecks** that account for the majority of instruction bloat, branch pressure, and runtime call overhead across graph traversal, priority-queue relaxation, SCC DFS, AVL rebalancing, and mergesort kernels:

1. **Zero Unchecked/Unique Array Stores & Low BCE Coverage (`170` in-loop `s1_arr_set_checked_rc` vs `0` unique/unchecked; `350` in-loop `s1_arr_get_checked` vs `60` `s1_arr_get_unchecked`, `14.6%` read BCE rate)**:
   - `emit_fast_flat_arr_set` (`zed/selfhost/stage1_driver/lower_arr_fast.zed:454-498`) expands every `.set(i, v)` into a 4-branch inline diamond (`arr != 0`, `is_flat`, `rc == 1`, `idx <u len`) with a cold `s1_arr_set_checked_rc` fallback merged via a tagged-RC block parameter (`irb_mark_rc_tagged`).
   - Even when guarded by an explicit dominating check (`if idx >= 0 && idx < a.len`) or preceded by an identical `get` on the same `(arr, idx)`, the write path re-checks all 4 invariants and never lowers to an unchecked store.
   - `ir_opt_v12_loop_cow_hoist` (`zed/selfhost/stage1_driver/ir_opt_v12_loop_cow_hoist.zed:102-163`) fails to hoist a single `s1_arr_set_checked_rc` or `s1_arr_push_rc` across all 9 benchmarks (`0` `s1_arr_set_checked_rc_unique`, `0` `s1_arr_push_rc_unique`) because (a) inline flat-set diamonds break `cow_upd_info` direct-call PHI lineage tracing, and (b) `detect_counted_iv` (`L122-163`) rejects compound/state-machine loop conditions (`while pend > 0 && off < BUCKET_BITS_1`, `while head < tail`, `while cur_ei < DONE_MODE`, `while i > 0 && !done`, `while i < mid || j < hi`).
2. **Pervasive BigInt Guard & Tagged-Int RC Churn (`1,439` in-loop `s1_int_drop`, `354` `s1_int_dup`, `954` `g_s1_bigint_active`, `418` `s1_int_cmp_slow`, `290` `s1_int_add_slow`, `81` `s1_int_bitand`, `38` `s1_int_shr`)**:
   - `emit_fast_flat_arr_get_checked` (`lower_arr_fast.zed:327`) and `emit_fast_flat_arr_set` (`lower_arr_fast.zed:475`) emit `emit_int_rc_guard` (`lower_arr_fast.zed:109-114`) for every `#int` element load/store.
   - When integers are loaded from unrefined `[int]` arrays, cross non-inlined function boundaries, or pass through `s1_int_bitand`/`s1_int_shr` (which are absent from `NON_BI_S1_EXTS` in `ir_opt_bigint_elim_rt_facts.zed:35-45`), `ir_opt_bigint_elim` loses `safe_i62` proof, leaving repeated `g_s1_bigint_active` global loads, tagged-int RC stubs, and slow-path arithmetic fallbacks inside hot loops.
3. **Unconditional Heap Boxing on 3+ Word Tuple/Struct Returns (`49` in-loop `s1_box_alloc`, `38` `s1_box_pair_rc`, `1,087` `s1_rc_drop`)**:
   - `ir_opt_multival_reg_ret` (`zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed:4,109`) only scalarizes **2-word** local returns into `(rax, rdx)`. Every 3-, 4-, or 5-tuple helper in hot graph/heap loops (`heap_push`, `heap_pop`, `relax_edge`, `dijk_drain_l0`, `tarjan_dfs`) allocates a heap box via `s1_box_alloc` on every call, followed by ~35 instructions of inline RC/header bitmask unpacking and `s1_rc_drop` at the call site.
4. **Loop-Carried Struct Reconstruction Boxing (`20` in-loop `s1_box_set`, `14` `s1_box_take_field`, `148` `s1_rc_drop` in `b_tree_ordered_set`)**:
   - `ir_opt_v12_sroa_record_unbox` (`zed/selfhost/stage1_driver/ir_opt_v12_sroa_record_unbox.zed:224-236`) only unboxes non-escaping boxes with in-block `box_set`/`store` and does not scalarize loop-PHI-carried structs reconstructed across control-flow diamonds (`AvlArena` in `b_tree_ordered_set/zed/main.zed:277-305`).

---

## 2. Quantitative Benchmark Matrix (Emitted IR & In-Loop x86-64 Call Counts)

Counts below were measured directly via `s1_v25 check`, `s1_v25 emit-obj`, and `objdump -dr` over merged back-edge loop intervals `[target_addr, branch_addr]` per function.

| Benchmark (`zed-benchmarks/benchmarks/...`) | ZIR Blocks / Insts | x64 Bytes / Insns | In-Loop `arr_get_chk` / `unchk` | In-Loop `arr_set_chk_rc` / `push_rc` | In-Loop `int_drop` / `int_dup` | In-Loop `g_bigint` / `cmp_slow` / `add_slow` | In-Loop `rc_drop` / `box_alloc` / `box_pair` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `graph_dijkstra/zed/main.zed` | 397 / 2,065 | 52,616 / 7,730 | 42 / 5 | 12 / 13 | 149 / 23 | 65 / 51 / 28 | 75 / 3 / 0 |
| `graph_tarjan_scc/graph_tarjan_scc.zed` | 350 / 2,046 | 57,208 / 8,013 | 16 / 2 | 12 / 16 | 146 / 62 | 84 / 69 / 32 | 114 / 8 / 0 |
| `graph_and_dp_suite/zed/graph_and_dp_suite.zed` | 224 / 1,294 | 137,496 / 19,450 | 48 / 3 | 26 / 16 | 417 / 57 | 227 / 111 / 109 | 203 / 2 / 0 |
| `dsa_shootout/zed/mergesort_dijkstra.zed` | 446 / 2,393 | 62,456 / 8,893 | 26 / 13 | 12 / 22 | 123 / 35 | 95 / 53 / 28 | 143 / 2 / 30 |
| `hash_graph_shootout/zed/main.zed` | 269 / 1,872 | 90,792 / 13,230 | 56 / 2 | 36 / 28 | 211 / 57 | 158 / 59 / 40 | 199 / 10 / 0 |
| `b_tree_ordered_set/zed/main.zed` | 336 / 1,888 | 65,928 / 9,888 | 86 / 2 | 24 / 18 | 140 / 45 | 130 / 19 / 12 | 148 / 4 / 0 |
| `multicore_scaling_16c/zed/par_dijkstra.zed` | 221 / 1,352 | 57,008 / 8,579 | 42 / 13 | 38 / 11 | 142 / 50 | 102 / 31 / 19 | 104 / 16 / 0 |
| `multicore_scaling_16c/zed/par_mergesort.zed` | 192 / 994 | 37,896 / 5,375 | 26 / 19 | 6 / 7 | 85 / 21 | 71 / 22 / 15 | 78 / 4 / 0 |
| `lang_suite/dbsp_graph_delta/dbsp_graph_delta.zed` | 117 / 580 | 14,656 / 2,037 | 8 / 1 | 4 / 6 | 26 / 4 | 22 / 3 / 7 | 23 / 0 / 8 |
| **Total (In-Loop)** | **2,552 / 14,484** | **576,056 / 83,195** | **350 / 60** | **170 / 137** | **1,439 / 354** | **954 / 418 / 290** | **1,087 / 49 / 38** |

Additional aggregate in-loop counts across the 9 benchmarks:
- `s1_arr_set_checked_rc_unique`: **0** | `s1_arr_push_rc_unique`: **0**
- `s1_int_sub_slow`: **88** | `s1_int_mul_slow`: **112** | `s1_int_bitand`: **81** | `s1_int_shr`: **38**
- `s1_rc_drop_tagged`: **17** | `s1_box_set`: **20** | `s1_box_take_field`: **14** | `s1_heap_alloc`: **28** | `s1_arr_empty`: **49** | `s1_map_set_rc`: **36**

---

## 3. Root-Cause Findings (Tied to Exact Passes & Source Lines)

### Finding 1: Zero Unchecked/Unique Array Stores & Duplicate Bounds/Header/RC Guards

- **Severity**: Critical (Hot-Path Branch & I-Cache Overhead)
- **Compiler Locations**:
  - `zed/selfhost/stage1_driver/lower_arr_fast.zed:454-498` (`emit_fast_flat_arr_set`)
  - `zed/selfhost/stage1_driver/lower_arr_fast.zed:311-353` (`emit_fast_flat_arr_get_checked`)
  - `zed/selfhost/stage1_driver/ir_opt_iv_nonneg_bce.zed:1-95`
  - `zed/selfhost/stage1_driver/ir_opt_v12_loop_cow_hoist.zed:102-163` (`cow_upd_info`, `detect_counted_iv`)
- **Affected Benchmark Hot Loops**:
  - `graph_dijkstra/zed/main.zed:323,346,350` (`dijk_drain_l0`: explicit `if v < rd.len { rd.set(v, nd_c) ... }` still emits `s1_arr_set_checked_rc=6` + 4 inline header/flat/rc/bounds checks per site).
  - `graph_tarjan_scc/graph_tarjan_scc.zed:240-243,272` (`tarjan_dfs`: explicit `if w < d.len { d.set(w, tm) ... }` still emits `s1_arr_set_checked_rc=8`).
  - `hash_graph_shootout/zed/main.zed:328-329,359` (`run_csr_bfs` and `pagerank_step`: `s1_arr_set_checked_rc=6` each).
  - `multicore_scaling_16c/zed/par_dijkstra.zed:140-141,178-179,197` (`heap_push` `12`, `heap_pop` `12`, `relax_edge` `2`).
  - `b_tree_ordered_set/zed/main.zed:285,297` (`avl_insert`: explicit `if parent >= 0 && parent < arena.left.len` still emits `s1_arr_set_checked_rc=8`).
- **Root Cause**:
  1. `emit_fast_flat_arr_set` (`lower_arr_fast.zed:468-496`) eagerly lowers `.set(i, v)` into a 4-branch inline diamond (`br_nz`, `br_fl`, `br_uq`, `br_bd`) with a cold fallback to `s1_arr_set_checked_rc` and merges the result through a tagged-RC block param (`irb_mark_rc_tagged`).
  2. Unlike reads—where explicit `if idx >= 0 && idx < a.len` can lower to `s1_arr_get_unchecked` (verified in our reproducer `get_i`: `38` insns, `s1_arr_get_unchecked=1`)—writes never collapse to an unchecked store (reproducer `set_i`: `82` insns, `s1_arr_set_checked_rc=2`).
  3. Even when `get_int(dist, v)` immediately dominates `set_int(dist, v, nd)` on the exact same array and index (`par_dijkstra.zed:194-197`), the compiler emits a duplicate `cmp (%rbx), %r15; jae` plus redundant `is_flat` and `rc == 1` checks (see Section 4 disassembly at `0x3cde-0x3ce4` vs `0x3dc0-0x3e00`).
  4. `ir_opt_v12_loop_cow_hoist.zed:102-163` has `s1_arr_set_checked_rc -> s1_arr_set_checked_rc_unique` wired at `L116-117`, but fires **0 times** across all 9 benchmarks because `emit_fast_flat_arr_set`'s inline diamond breaks `cow_upd_info` PHI-lineage matching and `detect_counted_iv` (`L122-163`) rejects compound/worklist loop headers (`while head < tail`, `while pend > 0 && off < BUCKET_BITS_1`, `while cur_ei < DONE_MODE`, `while !done`, `while i < mid || j < hi`).
  5. Indirect CSR indices (`v = col_idx[e]; dv = d[v]` in `run_csr_bfs:323-324`), bit-masked radix slots (`bitAnd(base0 + off, BUCKET_MASK)` in `dijk_drain_l0:316`), and heap child/parent indices (`(i - 1) div 2`, `i * 2 + 1` in `par_dijkstra:132,164`) fall outside linear IV range proofs in `ir_opt_iv_nonneg_bce`.

---

### Finding 2: BigInt Guard & Tagged-Int RC Churn Across Array Loads, Bitops, and Call Boundaries

- **Severity**: High (Code Size, Branch Predictor Pressure, Cold Stub Bloat)
- **Compiler Locations**:
  - `zed/selfhost/stage1_driver/lower_arr_fast.zed:109-114` (`emit_int_rc_guard`), `L327` (`s1_int_dup`), `L475` (`s1_int_drop`)
  - `zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed:1-25`
  - `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rt_facts.zed:35-45` (`NON_BI_S1_EXTS`)
- **Affected Benchmark Hot Loops**:
  - `graph_and_dp_suite/zed/graph_and_dp_suite.zed:102-130` (`run_bellman_ford`: `s1_int_drop=59`, `s1_int_add_slow=23`, `g_s1_bigint_active=21`, `s1_int_cmp_slow=17`).
  - `graph_tarjan_scc/graph_tarjan_scc.zed:213-296` (`tarjan_dfs`: `s1_int_drop=76`, `s1_int_dup=31`, `s1_int_cmp_slow=27`, `g_s1_bigint_active=16`, `s1_int_bitand=8`, `s1_int_shr=6`).
  - `graph_dijkstra/zed/main.zed:298-364` (`dijk_drain_l0`: `s1_int_drop=49`, `s1_int_cmp_slow=14`, `g_s1_bigint_active=12`, `s1_int_add_slow=11`, `s1_int_bitand=7`, `s1_int_shr=7`).
- **Root Cause**:
  1. Every inline flat-array `#int` load (`lower_arr_fast.zed:327`) emits `emit_int_rc_guard(..., "s1_int_dup", fast_val)` and every `#int` store (`L475`) emits `emit_int_rc_guard(..., "s1_int_drop", ow)`.
  2. When a benchmark uses packed integer representations (`EdgeWord`, `PoolWord`, `PackedEdge`, `CallFrame`) extracted via `bitAnd` / `shr` / `shl`, `s1_int_bitand` and `s1_int_shr` are called as runtime functions and are **not listed in `NON_BI_S1_EXTS`** (`ir_opt_bigint_elim_rt_facts.zed:35-45`). Even though `bitAnd(x, MASK)` with a small positive mask (`0xfff`, `0x3fffff`, `0x7`) is provably within `[0, MASK]`, the return value loses `safe_i62` status and poisons downstream comparisons, additions, and array indices.
  3. After every non-inlined callee call inside a hot loop (e.g., `call heap_push` in `relax_edge` at `0x3d0b`), the compiler re-emits `mov g_s1_bigint_active(%rip), %r11; test %r11, %r11; jne` (`0x3d13-0x3d1d`) even when the callee is a local module function that cannot allocate BigInts.

---

### Finding 3: Unconditional Heap Boxing (`s1_box_alloc`) on 3+ Word Tuple/Struct Returns

- **Severity**: Critical (Per-Iteration Heap Allocation + RC Drop on Hot Path)
- **Compiler Locations**:
  - `zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed:4-9,109`
- **Affected Benchmark Hot Loops**:
  - `multicore_scaling_16c/zed/par_dijkstra.zed:123` (`heap_push -> ([int], [int], int)`), `L149` (`heap_pop -> ([int], [int], int, int, int)`), `L188` (`relax_edge -> ([int], [int], [int], int)`): **`16` in-loop `s1_box_alloc`**, **`104` in-loop `s1_rc_drop`**.
  - `graph_dijkstra/zed/main.zed:298` (`dijk_drain_l0 -> 5-tuple`), `L239` (`pull_list -> 5-tuple`).
  - `graph_tarjan_scc/graph_tarjan_scc.zed:213` (`tarjan_dfs -> DfsOut` 4-word nested tuple): **`8` in-loop `s1_box_alloc`**, **`114` in-loop `s1_rc_drop`**.
- **Root Cause**:
  - `ir_opt_multival_reg_ret.zed` explicitly restricts register-return scalarization to **2-word** tuples/structs (`(rax, rdx)` via `IR[#ret_word]`).
  - Any local helper returning 3–5 words unconditionally executes `call s1_box_alloc(arity, rc_mask)` before returning, and the caller executes ~35 instructions of inline header/RC-bitmask field extraction (`mov -0x8(%rdi)`, `and $0x10007`, `and $0x7fef`, `movq $0x0, (%rdi)`, `xor $0x20000`) followed by an RC decrement / `s1_rc_drop` on every iteration.

---

### Finding 4: Loop-Carried Struct Reconstruction Boxing & Merge-Pass Array Re-Allocation

- **Severity**: High (Heap Allocation & RC Churn in Tree/Sort/Graph Loops)
- **Compiler Locations**:
  - `zed/selfhost/stage1_driver/ir_opt_v12_sroa_record_unbox.zed:21-23,135-146,224-236`
- **Affected Benchmark Hot Loops**:
  - `b_tree_ordered_set/zed/main.zed:246-305` (`avl_insert` `up = loop k`): reconstructs `AvlArena(keys, left, right, height, sz, root)` in both `if dir == DIR_LEFT` and `else` branches on every tree-height step -> **`20` in-loop `s1_box_set`**, **`14` `s1_box_take_field`**, **`4` `s1_box_alloc`**, **`148` `s1_rc_drop`**.
  - `dsa_shootout/zed/mergesort_dijkstra.zed:61-103` (`merge_pass` / `merge_run`): allocates a fresh empty array (`s1_arr_empty`) per pass and grows via `s1_arr_push_rc` (`22` in-loop `s1_arr_push_rc`), plus `30` in-loop `s1_box_pair_rc` + `30` `s1_map_set_rc` in the Dijkstra/map kernel.
  - `multicore_scaling_16c/zed/par_mergesort.zed:116` (`merge_run`): `12` in-loop `s1_arr_empty`, `12` `s1_heap_alloc`, `7` `s1_arr_push_rc`.
- **Root Cause**:
  - `ir_opt_v12_sroa_record_unbox` only scalarizes non-escaping boxes with in-block constant-index `box_set`/`store`; it does not perform loop-PHI scalarization when a struct (`AvlArena`) is reconstructed across a conditional diamond inside a loop and passed to a callee (`rebalance_node`).

---

## 4. Disassembly Evidence (`zed$entry$relax_edge`, `par_dijkstra.zed:188-199`)

The following excerpt from `objdump -d` on `multicore_scaling_16c/zed/par_dijkstra.zed` (`zed$entry$relax_edge`, `342` instructions total) demonstrates all four findings in a single 12-line Zed function:

```asm
; 1. Speculative BigInt guard on entry (re-emitted again at 0x3d13 right after call heap_push!)
3cb4: mov    0x0(%rip),%r11        # g_s1_bigint_active
3cbb: test   %r11,%r11
3cbe: jne    3f49

; 2. First bounds + flat-array check on dist[v] (%rbx = dist, %r15 = v)
3cc4: test   %rbx,%rbx
3cc7: je     3ebd
3ccd: mov    -0x8(%rbx),%rdi       # header load
3cd1: and    $0x4000,%rdi          # is_flat check
3cd8: je     3ebd
3cde: mov    (%rbx),%rdi           # dist.len
3ce1: cmp    %rdi,%r15             # v <u dist.len
3ce4: jae    3ebd
3cea: mov    0x10(%rbx),%rdi       # data_ptr
3cee: mov    (%rdi,%r15,8),%rdi    # dv = dist[v]
3cf2: cmp    %rdi,%r14             # nd < dv
3cf5: jge    3e82

; 3. Call heap_push (returns heap-allocated 3-tuple box in %rax), then re-check g_s1_bigint_active
3d0b: call   heap_push
3d10: mov    %rax,%rdi
3d13: mov    0x0(%rip),%r11        # REDUNDANT g_s1_bigint_active re-check!
3d1a: test   %r11,%r11
3d1d: jne    3fc2

; 4. 35 instructions (0x3d23..0x3dbc) of inline RC=1 / bitmask / field-take unpacking of the 3-tuple box

; 5. DUPLICATE bounds check on the exact same (dist, v) with zero intervening mutations to dist!
3dc0: mov    (%rbx),%rsi           # dist.len (already checked at 0x3cde!)
3dc3: cmp    %rsi,%r15             # v <u dist.len (already proven at 0x3ce1!)
3dc6: jae    3e6c

; 6. Inline RC drop of the freshly unpacked 3-tuple box, then DUPLICATE flat + RC==1 checks on dist
3dcc: mov    -0x10(%rdi),%r10
3dd0: sub    $0x1,%r10
3dd4: jbe    3f35                  # cold call s1_rc_drop
...
3de0: mov    -0x8(%rbx),%rax       # DUPLICATE header load + is_flat check
3de4: and    $0x4008,%rax
3deb: cmp    $0x4000,%rax
3df2: jne    3f02                  # cold call s1_arr_set_checked_rc
3df8: mov    -0x10(%rbx),%r8       # rc == 1 check
3dfc: cmp    $0x1,%r8
3e00: jne    3f02
3e06: mov    0x10(%rbx),%rsi
3e0e: mov    %r14,(%rsi,%r15,8)    # dist[v] = nd

; 7. UNCONDITIONAL heap allocation of 4-tuple return box (dist, hn1, hd1, hl1)
3e12: mov    $0x4,%rdi
3e19: mov    $0x7,%rsi
3e20: call   s1_box_alloc          # 4-word box allocated on EVERY edge relaxation!
```

---

## 5. Standalone Minimal Reproducer & Verification

Save as `repro_graph_algo_audit.zed` and compile with `s1_v25 check` and `s1_v25 emit-obj`:

```zed
struct ArenaState {
    keys: [int],
    vals: [int],
    count: int,
}

local set_i(a: [int], idx: int, v: int) -> [int] =
    if idx >= 0 && idx < a.len { a.set(idx, v) else #outOfBounds -> @sentinel a } else { a };

local get_i(a: [int], idx: int, def: int) -> int =
    if idx >= 0 && idx < a.len { a[idx] else #outOfBounds -> @sentinel def } else { def };

/// Reproduces: 3-tuple return boxing (s1_box_alloc) + duplicate bounds/header/rc==1 checks.
local relax_step(dist: [int], q: [int], tail: int, v: int, nd: int) -> ([int], [int], int) {
    dv = get_i(dist, v, 999999);
    if nd < dv {
        d1 = set_i(dist, v, nd);
        q1 = set_i(q, tail, v);
        (d1, q1, tail + 1)
    } else {
        (dist, q, tail)
    }
}

/// Reproduces: CSR BFS indirect index BCE miss + s1_int_bitand + BigInt guard/RC churn.
local csr_bfs_repro(n: int, row_ptr: [int], col_idx: [int]) -> int {
    d0 = loop i {
        initial .a: [int] = [];
        while i < n;
        .a' = .a.push(if i == 0 then 0 else 999999);
    }.a;
    q0 = loop i {
        initial .a: [int] = [];
        while i < n;
        .a' = .a.push(0);
    }.a;
    res = loop {
        initial .dist = d0;
        initial .queue = q0;
        initial .head = 0;
        initial .tail = 1;
        initial .chk = 0;
        while .head < .tail;
        u = get_i(.queue, .head, 0);
        du = get_i(.dist, u, 0);
        s = get_i(row_ptr, u, 0);
        e_end = get_i(row_ptr, u + 1, 0);
        inner = loop {
            initial .e = s;
            initial .d = .dist;
            initial .q = .queue;
            initial .t = .tail;
            initial .c = .chk;
            while .e < e_end;
            raw = get_i(col_idx, .e, 0);
            v = bitAnd(raw, 7);
            (d1, q1, t1) = relax_step(.d, .q, .t, v, du + 1);
            .d' = d1;
            .q' = q1;
            .t' = t1;
            .c' = .c + v;
            .e' = .e + 1;
        };
        .dist' = inner.d;
        .queue' = inner.q;
        .tail' = inner.t;
        .chk' = inner.c;
        .head' = .head + 1;
    };
    res.chk + get_i(res.dist, n - 1, 0)
}

/// Reproduces: loop-carried struct reconstruction boxing across a conditional diamond.
local arena_loop_repro(n: int) -> int {
    k0 = [0, 0, 0, 0, 0, 0, 0, 0];
    v0 = [0, 0, 0, 0, 0, 0, 0, 0];
    st = loop i {
        initial .ar = ArenaState(keys: k0, vals: v0, count: 0);
        while i < n;
        slot = bitAnd(i, 7);
        .ar' = if bitAnd(i, 1) == 0 {
            ArenaState(keys: set_i(.ar.keys, slot, i), vals: .ar.vals, count: .ar.count + 1)
        } else {
            ArenaState(keys: .ar.keys, vals: set_i(.ar.vals, slot, i * 3), count: .ar.count + 1)
        };
    }.ar;
    st.count + get_i(st.vals, 7, 0)
}

main() -> int {
    rp = [0, 2, 4, 6, 8, 9, 10, 11, 12];
    ci = [1, 2, 2, 3, 4, 5, 5, 6, 7, 7, 7, 7];
    a = csr_bfs_repro(8, rp, ci);
    b = arena_loop_repro(16);
    a + b
}
```

### Verified `s1_v25` & `objdump -dr` Measurements on Reproducer

- `s1_v25 check`: `ok: functions=6 structs=1 consts=0 blocks=75 insts=531 cryptosafe=0 main=true`
- `s1_v25 emit-obj`: `ok: emitted x64 14616 bytes`
- Per-function emitted runtime call/guard counts:
  - `zed$entry$get_i` (`38` insns): `s1_arr_get_unchecked=1`, `g_s1_bigint_active=1`, `s1_int_drop=1` *(dominating guard lowers read to unchecked)*
  - `zed$entry$set_i` (`82` insns): `s1_arr_set_checked_rc=2`, `g_s1_bigint_active=2`, `s1_int_drop=2` *(identical dominating guard fails to lower write to unchecked)*
  - `zed$entry$relax_step` (`244` insns): `s1_box_alloc=4`, `s1_arr_set_checked_rc=4`, `s1_int_drop=8`, `g_s1_bigint_active=4`, `s1_arr_get_unchecked=2`, `s1_int_cmp_slow=1`, `s1_int_add_slow=1`
  - `zed$entry$csr_bfs_repro` (`897` insns): `s1_int_drop=19`, `g_s1_bigint_active=14`, `s1_arr_get_unchecked=14`, `s1_int_add_slow=7`, `s1_arr_empty=4`, `s1_arr_push_rc=4`, `s1_arr_set_checked_rc=4`, `s1_rc_drop=4`, `s1_int_cmp_slow=3`, `s1_int_bitand=1`
  - `zed$entry$arena_loop_repro` (`592` insns): `g_s1_bigint_active=13`, `s1_int_drop=8`, `s1_rc_drop=6`, `s1_heap_alloc=4`, `s1_arr_from_words_rc=4`, `s1_box_take_field=4`, `s1_arr_set_checked_rc=4`, `s1_box_set=4`, `s1_int_dup=3`, `s1_int_add_slow=3`, `s1_box_alloc=2`

---

## 6. Prioritized Engineering Remediation Roadmap

1. **P0 — Extend `ir_opt_multival_reg_ret` to 3–5 Word Local Returns (or Caller-Allocated SRET Stack Slots)**:
   - In `zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed`, extend register/stack-slot return lowering beyond 2 words (`rax, rdx`) to support 3–5 word local returns (via `rax, rdx, rcx, r8` or hidden caller-stack `sret` pointer). Eliminates `s1_box_alloc` + 35-instruction header/RC unpack + `s1_rc_drop` on every `heap_push`, `heap_pop`, `relax_edge`, `dijk_drain_l0`, and `tarjan_dfs` call.
2. **P0 — Lower Dominated `.set(i, v)` to Unchecked Flat Stores & Hoist `rc == 1` / `is_flat` Out of Non-Counted Loops**:
   - Mirror `lower_arr_dense.zed`'s `s1_arr_get_unchecked` path for `.set(i, v)` when `ir_opt_iv_nonneg_bce` proves `0 <= idx < arr.len` (or when a dominating `get` on `(arr, idx)` already verified `arr != 0`, `is_flat`, and `idx <u len`), eliminating duplicate checks in `relax_edge`, `dijk_drain_l0`, `tarjan_dfs`, and `avl_insert`.
   - Extend `ir_opt_v12_loop_cow_hoist` (`detect_counted_iv` and `cow_upd_info`) to recognize compound worklist loops (`while head < tail`, `while pend > 0 && off < N`, `while !done`) and inline `emit_fast_flat_arr_set` diamonds so `ensure_unique` (`rc == 1` + `is_flat`) is hoisted to the loop preheader.
3. **P1 — Close `ir_opt_bigint_elim` Leaks on Bitops, Masked Indices, and Local Non-BigInt Callees**:
   - Teach `ir_opt_bigint_elim_bitops_phi` / `ir_opt_bigint_elim_rt_facts` that `bitAnd(x, C)` for `0 <= C < 2^62` and `shr(x, k)` for `k >= 1` on `safe_i62` inputs produce `safe_i62` (non-BigInt) results and lower them to raw x86-64 `and`/`sar` instructions instead of calling `s1_int_bitand`/`s1_int_shr`.
   - Propagate whole-program "no-BigInt-allocating callee" summaries across local module calls so `g_s1_bigint_active` is not re-loaded after every helper call inside a loop.
4. **P1 — Loop-PHI Struct Scalarization in `ir_opt_v12_sroa_record_unbox`**:
   - Support scalarizing non-escaping loop-carried structs (`AvlArena`) whose fields are updated across conditional diamonds inside a loop, eliminating `s1_box_alloc`/`s1_box_set`/`s1_box_take_field`/`s1_rc_drop` churn in `b_tree_ordered_set`.
