# v0.9.1 Audit: Tree Benchmarks (`binary_trees`, AVL, Red-Black, Treap, B-Tree) — Perceus Reuse, RC Elision & C Parity

- **Task ID**: `w224_07_bench_audit_trees_avl_rb_btree`
- **Audited Repositories**:
  - `ZedPL/zed-benchmarks` (`c026069`)
  - `ZedPL/zedc` (`e66c5a81`)
- **Compiler Under Test**: `s1_v25` (`zed-stage1 0.9.0`, `x86_64-unknown-linux-gnu`, `--opt release`)
- **C Baseline Compiler**: `gcc 12.2.0` (`-O3 -std=c11 -lm`)

## 1. Executive Summary

An end-to-end source, IR/disassembly (`s1_v25 build --dot-assign --opt release`), and C-parity audit of all tree and Perceus-reuse benchmarks in `ZedPL/zed-benchmarks` uncovered **five concrete findings**:

1. **CRITICAL — Perceus `TryReuse` / `DismantleTake` Fails to Fire on Recursive ADT Trees (`ump_record_tree_reuse`)**: `zed$entry$rebuild_tree` emits **0** reuse checks and **0** `s1_rc_drop` calls, instead unconditionally calling `2x s1_box_pair_rc` + `1x s1_box_alloc(3, 6)` (3 heap allocations per node), causing `36,573,112 B` of heap churn (`7.99x` linear scaling) and `3.89x–5.26x` wall slowdown vs C11 `-O3`. Root cause: `ir_opt_rc_borrow_param` marks parameter `t` as borrowed before `ir_opt_fip_reuse` can pair `s1_rc_drop(t)` with `s1_box_alloc`.
2. **CRITICAL — Misnamed AVL Benchmark + Catastrophic $O(N)$ CoW-Clone Bug (`b_tree_ordered_set`)**: Despite its name, `b_tree_ordered_set` implements an **order-statistic AVL tree**, not a B-tree. Worse, in `update_node`, `rotate_right`, `rotate_left`, and `rebalance_node`, `ir_opt_v11_unique_field_arr_steal` emits **0** `s1_box_take_field` steals (because `.set(...)` is guarded inside `if/else` branches). As a result, `s1_v25` emits an inline `rc_inc` (`rc: 1 -> 2`) on `t.height`/`t.sz`/`t.left`/`t.right` **9 instructions before** checking `cmp $1, rc`, guaranteeing **100% slow-path fallback to `s1_arr_set_checked_rc`** (full $O(N)$ array copy on every node update and rotation).
3. **HIGH — Algorithmic & Structural Non-Parity in `binary_trees`**: Zed represents each tree as a single flat contiguous `[int]` array of `2*(2^d - 1)` interior-node child indices (omitting leaves via `LEAF_IDX = -1`, halving node count) with iterative DFS, whereas C (`c/main.c`) allocates all `2^(d+1) - 1` nodes individually via `malloc(sizeof(Node))` and frees recursively. Default CLI depth also diverges (`N = 12` in Zed vs `N = 18` in C). Reported `0.551x` speedup over C is an apples-to-oranges representation artifact, not Perceus per-node allocation parity.
4. **HIGH — Missing Balanced-Tree Benchmarks (Red-Black, Treap, True B-Tree)**: `ZedPL/zed-benchmarks` currently contains **zero** standalone benchmarks for Red-Black trees, Treaps, or true multi-key B-trees (even though `zedc` already ships `zed/lib/algo/treap_order_stat.zed`, `zed/lib/collections/treap_rope.zed`, and `zed/lib/collections/btree_map.zed`).
5. **MEDIUM — Unboxed/BigInt Guard Overhead in Tree Traversals & Strict-Check Drift**: Even where `AvlArena` / `nodes` RC is cleanly elided (`avl_contains`, `avl_count_le`, `check_tree_with_stack`), hot loops still carry `s1_int_drop`, `s1_int_dup`, `g_s1_bigint_active`, and `s1_arr_get_checked` calls; additionally, `lang_suite/adt_expr_eval/adt_expr_eval.zed` fails `s1_v25 check --deny-warnings --dot-assign` with 3 `W_REDUNDANT_BLOCK_RETURN` warnings.

## 2. Coverage & Build Matrix (`s1_v25` on `ZedPL/zed-benchmarks`)

| Tree Family / Benchmark | Path in `zed-benchmarks` | Status | `s1_v25 fmt` | `s1_v25 check --deny-warnings` | `s1_v25 build --opt release` (`.o`) | C Parity Status |
| --- | --- | --- | --- | --- | --- | --- |
| **Binary Trees (CLBG)** | `benchmarks/binary_trees/zed/main.zed` | Present | PASS | PASS (`10` fns, `156` blks, `819` insts) | PASS (`28,944 B`) | **NON-PARITY** (flat `[int]` vs C `malloc` `Node*`; default `N=12` vs `18`) |
| **AVL Tree** (misnamed B-tree) | `benchmarks/b_tree_ordered_set/zed/main.zed` | Present (misnamed) | PASS | PASS (`18` fns, `1` struct, `336` blks, `1888` insts) | PASS (`65,928 B`) | **NON-PARITY** (SoA `AvlArena` vs C `malloc` `Node*`; $O(N)$ CoW clone bug) |
| **Red-Black Tree** | *(none)* | **MISSING** | N/A | N/A | N/A | Missing in `zed-benchmarks` |
| **Treap** | *(none)* | **MISSING** | N/A | N/A | N/A | Missing in `zed-benchmarks` (stdlib exists in `zedc`) |
| **True B-Tree (multi-key)** | *(none)* | **MISSING** | N/A | N/A | N/A | Missing standalone benchmark (`b_tree_ordered_set` is AVL) |
| **Perceus ADT Tree Reuse** | `benchmarks/ump_record_tree_reuse/zed/main.zed` | Present | PASS | PASS (`11` fns, `59` blks, `440` insts) | PASS (`25,952 B`) | **PARITY OK (algo)**, **REUSE FAIL** (0 `TryReuse`, `36.57 MB` heap) |
| **Perceus Unique Arr/Map** | `benchmarks/ump7_perceus_unique/zed/main.zed` | Present | PASS | PASS (`16` fns, `131` blks, `731` insts) | PASS (`35,264 B`) | **PARITY OK** (`Map` `1.00x` heap; array grows `N/2` net) |
| **Rope Tree (UTF-8)** | `benchmarks/text_rope_utf8_pipeline/zed/text_rope_utf8_pipeline.zed` | Present (adjacent) | — | PASS (`14` fns, `337` blks, `1528` insts) | PASS (`43,408 B`) | `17.944x` slower than C (`BENCHMARK_REPORT.md:77`) |
| **BVH Tree (Raytrace)** | `benchmarks/bvh_raytrace/zed/main.zed` | Present (adjacent) | — | PASS (`31` fns, `2` structs, `596` blks, `3327` insts) | — | Multi-file manifest project |
| **ADT Expr Tree Eval** | `benchmarks/lang_suite/adt_expr_eval/adt_expr_eval.zed` | Present (adjacent) | — | **FAIL** (3x `W_REDUNDANT_BLOCK_RETURN` at lines `83, 88`) | PASS (`26,856 B`) | Warning drift under `--deny-warnings` |

## 3. Detailed Perceus Reuse, RC Elision & IR Disassembly Findings

### 3.1 `ump_record_tree_reuse` — Perceus `TryReuse` / `DismantleTake` Completely Absent

- **Files**:
  - `benchmarks/ump_record_tree_reuse/zed/main.zed:30, 44-47, 60-68`
  - `benchmarks/ump_record_tree_reuse/c/main.c:24-28, 49-70, 92-100`
  - `benchmarks/ump_record_tree_reuse/README.md:33-42`
  - `BENCHMARK_REPORT.md:264`
- **Algorithmic Parity**: Both Zed and C implement a pure functional rebuild of a depth-5 (`31`-node) binary tree over `N = 16,384` passes (`507,904` total node rebuilds).
- **Disassembly Evidence (`ump_record_tree_reuse_rel.o`)**:
  - `zed$entry$rebuild_tree` (`218` insns):
    - `s1_box_alloc`: **2** relocations (`0x47d`: `s1_box_alloc(3, 6)` for `(val, left, right)`)
    - `s1_box_pair_rc`: **4** relocations (`0x452`, `0x467`: 2-word tagged union boxes for `left` and `right` children)
    - `s1_rc_drop`: **0**
    - Inline `rc == 1` uniqueness checks (`-0x10(%reg)` + `cmp $1`): **0**
  - `zed$entry$run_pipeline` (`250` insns):
    - Calls `zed$entry$rebuild_tree` (`2`), then drops the entire prior tree wholesale via `s1_rc_drop` (`4`).
- **Measured Impact**: Every single node rebuild allocates **3 fresh heap boxes** (`2x s1_box_pair_rc` + `1x s1_box_alloc`) instead of reusing the unique (`rc == 1`) node in place. This directly explains the README's Core-0 PMU measurements: **`36,573,112 B`** of heap allocation (`~72 B/node`, `7.99x` scaling from `N = 2,048` to `16,384`) and **`5.26x`** slowdown vs C11 `-O3` (`39.570 ms` vs `7.521 ms`; `3.89x` in `BENCHMARK_REPORT.md:264`).
- **Compiler Root Cause (`zedc`)**:
  1. `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed:1-8` and `zed/selfhost/stage1_driver/ir_opt_v11_beyond_perceus.zed:242-248` infer parameter `t: Tree` of `rebuild_tree` as **strictly read-only borrowed**, eliding the callee-side `s1_rc_drop(t)`.
  2. `zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed:39-46` (`ReusePair`) requires a callee-local `s1_rc_drop` dominated by/paired with a matching-size `s1_box_alloc` / `s1_box_pair_rc`. Because `t` is borrowed, `rebuild_tree` has **0 `DropCand`s**, so Perceus constructor reuse never fires.
  3. Additionally, recursive union lowering of `type Tree = #leaf | (int, Tree, Tree)` (`zed/main.zed:30`) double-boxes every child via `s1_box_pair_rc` instead of storing tagged payload pointers inline (3 allocations per node vs 1 `malloc(24)` in C).

### 3.2 `b_tree_ordered_set` — Misnamed AVL Tree, Missed Field-Steal ($O(N)$ CoW Clone), and C Non-Parity

- **Files**:
  - `benchmarks/b_tree_ordered_set/zed/main.zed:105, 151, 164-196, 199-243, 246-323, 326-364`
  - `benchmarks/b_tree_ordered_set/c/main.c:37-43, 67-134, 136-165`
  - `benchmarks/b_tree_ordered_set/README.md:3-15`
- **Naming & C-Parity Discrepancies**:
  1. **Misnamed**: Both `zed/main.zed:105` (`AvlArena`) and `c/main.c:37-134` (`avl_insert`) implement a binary **order-statistic AVL tree**, not a B-tree.
  2. **Representation Non-Parity**: Zed uses an iterative 5-array SoA arena (`AvlArena { keys, left, right, height, sz, root }`), whereas C uses recursive pointer-based `Node` structs allocated via `malloc`/`free` (`c/main.c:112, 171`).
  3. **Per-Insert Path Heap Allocation**: `avl_insert` (`zed/main.zed:249-250`) allocates two fresh heap `[int]` arrays (`path: [int] = []`, `dirs: [int] = []`) on every insert (`4x s1_arr_empty` + `44x s1_rc_drop` in `zed$entry$avl_insert`), whereas C uses zero-allocation stack recursion (`c/main.c:126-128`).
- **CRITICAL Disassembly & IR Evidence (`b_tree_ordered_set_rel.o`)**:

| Function (`zed/main.zed` lines) | Insns | Inline `rc_inc` (`-0x10` + `add $1`) | Inline `uniq_chk` (`cmp $1`) | `s1_box_take_field` | `s1_box_alloc` | `s1_arr_set/push_rc` | `s1_int_drop` | `s1_rc_drop` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `update_node` (`164-174`) | 866 | **8** | 6 | **0** | 0 | 4 | 20 | 4 |
| `rotate_right` (`177-185`) | 442 | **8** | 6 | **0** | 0 | 4 | 6 | 4 |
| `rotate_left` (`188-196`) | 422 | **8** | 6 | **0** | 0 | 4 | 6 | 4 |
| `rebalance_node` (`199-243`) | 1295 | **8** | 8 | **0** | 0 | 4 | 33 | 4 |
| `avl_insert` (`246-323`) | 2578 | 22 | 38 | **14** | 2 | 26 | 23 | 44 |
| `avl_contains` (`326-341`) | 334 | 0 | 0 | 0 | 0 | 0 | 7 | 0 |
| `avl_count_le` (`344-360`) | 504 | 0 | 0 | 0 | 0 | 0 | 13 | 0 |

- **Exact Instruction-Level Proof of the $O(N)$ CoW-Clone Bug in `zed$entry$update_node`**:
  - At `0xfc5..0xfdf`: loads `t.height` into `%r8` and executes an inline `rc_inc` (`mov -0x10(%r8), %r10; add $1, %r10; mov %r10, -0x10(%r8)`), **raising `rc(t.height)` from `1` to `2`**.
  - **9 instructions later** at `0x1034..0x103c`: checks `mov -0x10(%r8), %rax; cmp $1, %rax; jne 0x13a5` (`s1_arr_set_checked_rc`). Because `rc` was just incremented to `2`, the fast in-place store (`0x104a`) is **unreachable dead code** — execution unconditionally jumps to `s1_arr_set_checked_rc` and performs a **full $O(N)$ array clone** of `height`!
  - The exact same `rc_inc` (`0x105e..0x1068`) -> failed `cmp $1` (`0x10d2..0x10da`) -> `s1_arr_set_checked_rc` (`0x13ea`) sequence repeats for `t.sz`, and identically for `t.left`/`t.right` in `rotate_right`, `rotate_left`, and `rebalance_node`.
  - Ironically, at `0x10f5..0x1141`, `ir_opt_with_fuse_fip` **does** reuse the outer `AvlArena` struct box in place (`0` `s1_box_alloc` in all 4 helpers), dropping the old `height`/`sz` arrays after cloning them!
- **Compiler Root Cause (`zedc`)**: `zed/selfhost/stage1_driver/ir_opt_v11_unique_field_arr_steal.zed:59-105` (`scan_post_blk`) succeeds on straight-line field pushes in `avl_insert` (`268-275`, emitting `14` `s1_box_take_field` calls), but **bails out** whenever `.set(...)` is guarded inside an `if u >= 0 && u < t.height.len { t.height.set(...) } else { t.height }` diamond (`update_node:171-172`, `rotate_right:180-181`, `rotate_left:191-192`, `rebalance_node:213, 231`).
- **Read-Only Traversal RC**: `avl_contains` (`326-341`) and `avl_count_le` (`344-360`) cleanly elide `AvlArena` RC (`0` `rc_inc`, `0` `s1_rc_drop`), but `i_at` (`151`) prevents bounds-check elision (`6`/`10` `s1_arr_get_checked`) and leaves `7`/`13` `s1_int_drop` + `3`/`3` `s1_int_dup` + `4`/`6` `g_s1_bigint_active` checks in the hot loop.

### 3.3 `binary_trees` — Structural Non-Parity vs C & Inner-Loop BigInt/Int-Drop Overhead

- **Files**:
  - `benchmarks/binary_trees/zed/main.zed:10, 20-35, 45-78, 108-116, 162-167`
  - `benchmarks/binary_trees/c/main.c:8-44, 46-71`
  - `BENCHMARK_REPORT.md:35, 64, 166`
- **C-Parity Violations**:
  1. **Node Allocation & Count**: `c/main.c:13-26` allocates `2^(depth+1) - 1` separate 16-byte heap `Node` structs via `malloc` and frees each via recursive `free_tree` (`35-44`). `zed/main.zed:20-35` allocates a **single** flat `[int]` array of `2*(2^depth - 1)` interior-node indices (omitting all `2^depth` leaf nodes via `LEAF_IDX = -1`, halving node count) with `O(log N)` geometric `push` doubling and bulk deallocation on scope exit.
  2. **Traversal Strategy**: `c/main.c:28-33` performs recursive pointer-chasing DFS; `zed/main.zed:45-78` performs iterative array-indexed DFS using a pre-allocated 64-slot `[int]` stack (`make_stack`, lines 38-42).
  3. **Default CLI Depth**: `c/main.c:47` defaults to `N = 18`, whereas `zed/main.zed:163-164` defaults to `N = 12`.
  4. **Benchmark Validity**: Because Zed avoids per-node allocation and leaf representation, the reported `0.551x` wall time vs C (`2,647.79 ms` vs `4,807.89 ms`, `BENCHMARK_REPORT.md:64`) does not measure Perceus tree-node allocation parity.
- **Disassembly & RC Findings (`binary_trees_rel.o`)**:
  - `zed$entry$make_tree` (`586` insns): **0** inline `rc_inc`, `2` `s1_arr_empty`, `12` `s1_arr_push_rc`, `1` `s1_int_drop`, `8` `g_s1_bigint_active`. Unique ownership of `nodes` is cleanly preserved from `part1` (`24-29`) into `loop j` (`30-34`).
  - `zed$entry$check_tree_with_stack` (`1316` insns): **0** inline `rc_inc` and **0** `s1_rc_drop` on `nodes`/`stack`, **but** emits **`33x s1_int_drop`**, **`4x s1_int_dup`**, **`12x s1_arr_get_checked`**, **`4x s1_arr_set_checked_rc`**, **`9x g_s1_bigint_active`**, **`11x s1_int_add_slow`**, and **`4x s1_int_mul_slow`**. Because `acc: int[0..]` (`45, 51`) has no upper bound, `s1_v25` cannot unbox `sum` to a raw `i64` and keeps BigInt slow-path guards and `s1_int_drop` calls inside the DFS loop.

### 3.4 `ump7_perceus_unique` — Unique Array vs Unique Map Contrast

- **Files**: `benchmarks/ump7_perceus_unique/zed/main.zed:57-108`, `benchmarks/ump7_perceus_unique/c/main.c:80-192`, `benchmarks/ump7_perceus_unique/README.md:31-42`
- **Disassembly & RC Findings (`ump7_perceus_unique_rel.o`)**:
  - `zed$entry$run_unique_map` (`390` insns): **0** inline `rc_inc`, `2` `s1_map_set_rc`, `4` `s1_map_get`, `2` `s1_rc_drop` (exit only). Achieves **`1.00x` heap scaling** (`10,064 -> 10,064 B` from `N = 2,048` to `16,384`), proving in-place `Map(int, int)` RC-unique mutation works.
  - `zed$entry$mutate_unique_step` (`826` insns): `2` inline `rc_inc`, `4` inline `uniq_chk`, `2` `s1_arr_set_checked_rc`, `6` `s1_arr_push_rc`, `2` `s1_arr_pop_checked`, `2` `s1_rc_drop_tagged`, `6` `s1_int_drop`, `9` `g_s1_bigint_active`. Because `push` runs every step (`65`) while `pop` runs only on odd steps (`66-68`), the buffer grows by `N/2` elements (`7.98x` heap scaling: `90,392 -> 721,248 B`).

### 3.5 Missing Balanced-Tree Benchmarks (Red-Black, Treap, True B-Tree)

A full scan of `ZedPL/zed-benchmarks` (`manifest.json`, `benchmarks/*`, `BENCHMARK_REPORT.md`) confirms:
- **Red-Black Tree**: `0` benchmarks exist.
- **Treap**: `0` benchmarks exist (despite `zedc` having `zed/lib/algo/treap_order_stat.zed`, `zed/lib/algo/treap_implicit_rope.zed`, and `zed/lib/collections/treap_rope.zed`).
- **True B-Tree (order-`B` multi-key node splitting/merging)**: `0` standalone benchmarks exist (`b_tree_ordered_set` is an AVL tree; `zedqlite_vs_sqlite` only exercises B-tree pages inside a full SQLite engine harness, while `zedc` has `zed/lib/collections/btree_map.zed` and `benchmarks/c_vs_zed/db_btree_*`).

## 4. Prioritized Remediation Plan

1. **P0 (`zedc` — `ir_opt_v11_unique_field_arr_steal.zed`)**: Extend `scan_post_blk` (`59-105`) to handle diamond `if/else` guards around `t.field.set(...)` (where the `else` branch returns `t.field` unchanged and the merge immediately writes back into `t`), eliminating the `rc_inc` -> guaranteed-failed `cmp $1` $O(N)$ CoW clone in `b_tree_ordered_set`'s `update_node`, `rotate_right`, `rotate_left`, and `rebalance_node`.
2. **P0 (`zedc` — `ir_opt_rc_borrow_param.zed` / `ir_opt_fip_reuse.zed`)**: Gate read-only borrow inference so functions that both dismantle a parameter `t` and allocate a constructor of matching size (`rebuild_tree`) keep `t` **owned**, allowing `ir_opt_fip_reuse` to pair `s1_rc_drop(t)` with `s1_box_alloc` (`TryReuse` + `DismantleTake`). Also unbox recursive tagged-union children instead of emitting `2x s1_box_pair_rc` per node.
3. **P1 (`zed-benchmarks` — C-Parity Alignment)**:
   - Add an explicit pointer/ADT-node `binary_trees` variant matching C's `Node(left, right)` per-node allocation (or align C to arena allocation if testing arena parity) and unify default `N = 18`.
   - Rename `b_tree_ordered_set` to `avl_ordered_set` (or implement a true multi-key B-tree in both Zed and C), and align Zed and C on the same representation (either both pointer/ADT-based or both SoA arena-based).
   - Add dedicated C-vs-Zed benchmarks for **Red-Black Tree**, **Treap** (order-statistic + split/merge), and **True B-Tree** (`B = 16/32`) exercising Perceus `TryReuse` on rotations/splits.
4. **P2 (`zed-benchmarks` — Hygiene & Unboxed Bounds)**:
   - Bound `acc: int[0..=2147483647]` in `binary_trees/zed/main.zed:45, 51` to unlock unboxed `i64` arithmetic and eliminate the `33x s1_int_drop` + `9x g_s1_bigint_active` overhead in `check_tree_with_stack`.
   - Fix the 3 `W_REDUNDANT_BLOCK_RETURN` warnings in `benchmarks/lang_suite/adt_expr_eval/adt_expr_eval.zed:83, 88`.
