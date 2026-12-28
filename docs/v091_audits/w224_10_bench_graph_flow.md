# Wave 224 Audit (`w224_10`): C-vs-Zed Parity & Perceus RC Overhead Audit for Tarjan SCC, Dinic Max-Flow, Kruskal/Prim MST, and PageRank Benchmarks

- **Task ID**: `w224_10_bench_audit_graph_scc_flow_mst`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Repository Baselines**:
  - `ZedPL/zed-benchmarks`: `origin/main` (`c026069`)
  - `ZedPL/zedc`: `origin/main` (`650ee40`)
- **Scope & Corpus Inventory**:
  - **Primary (`ZedPL/zed-benchmarks`)**: `graph_tarjan_scc` (Tarjan SCC), `hash_graph_shootout` (CSR BFS + Fixed-Point PageRank), plus secondary CSR graph benchmarks `graph_dijkstra` and `graph_and_dp_suite`.
  - **Repository Coverage Gap**: As of `c026069`, `ZedPL/zed-benchmarks` contains **no** Dinic max-flow benchmark and **no** Kruskal or Prim MST benchmark.
  - **Companion (`ZedPL/zedc/benchmarks/c_vs_zed/`)**: Audited all 13 matching C-vs-Zed graph benchmarks covering the missing families and additional Tarjan/PageRank variants:
    - Tarjan SCC (4): `graph/tarjan_scc_condensation`, `graph_scc_tarjan_condense`, `graph_tarjan_scc_2sat_solver`, `w97_tarjan_scc_big`
    - Dinic Max-Flow (5): `graph/dinic_maxflow`, `graph_dinic_maxflow`, `graph_dinic_maxflow_layered`, `graph_dinic_scaling_flow`, `w96_dinic_maxflow`
    - Kruskal MST (1): `w97_kruskal_mst` (**Prim MST** is absent from both `ZedPL/zed-benchmarks` and `ZedPL/zedc/benchmarks/c_vs_zed/`)
    - PageRank (3): `algorithms/spmm_pagerank`, `graph_pagerank_csr_spmv`, `pagerank_csr`
- **Methodology**: Executed `s1_v25 check` and `s1_v25 emit-obj` on all 17 `.zed` entry points, compiled all 17 `.c` counterparts with `gcc -std=c11 -O3 -march=native -ffp-contract=off -Wall -Wextra -lm`, linked emitted ELF64 objects against the stage-1 runtime shim, executed every Zed binary under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks), verified bit-exact stdout parity against C, and disassembled every emitted `.o` with `objdump -dr` using backedge range detection to isolate hot-loop RC, boxing, and bounds-checked array calls.

---

## Executive Summary

| Gate / Audit Dimension | Result | Headline Finding |
|---|---|---|
| `s1_v25 check` & `emit-obj` | **17 / 17 PASS** | Zero front-end, typecheck, or Low-ZIR codegen failures across all 17 graph benchmarks. |
| Strict Runtime & Leak Gate | **17 / 17 PASS** | `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` exits `0` with `0` live leaks on all 17 benchmarks. |
| Bit-Exact C-vs-Zed Parity | **16 / 17 default, 17 / 17 matched args** | **P0/P1** in `zed-benchmarks/benchmarks/graph_dijkstra`: default `N` mismatches (`100000` in C vs `5000` in Zed) AND Zed replaces C's binary min-heap with a 4-level radix-4096 bucket queue (apples-to-oranges algorithmic asymmetry). |
| Corpus Coverage (`zed-benchmarks`) | **2 / 4 families present** | Tarjan SCC and PageRank exist in `ZedPL/zed-benchmarks`; Dinic max-flow and Kruskal MST exist only in `ZedPL/zedc/benchmarks/c_vs_zed/`; **Prim MST** is missing from both repositories. |
| Hot-Loop Checked Array Calls | **P1 SYSTEMIC (17 / 17)** | Every hot inner loop retains `s1_arr_get_checked` (up to `58` sites in `w96_dinic_maxflow::solve_network`) and `s1_arr_set_checked_rc` (up to `60` sites in `graph_dinic_maxflow_layered::build_raw_edges`), driving `1.36x`–`3.85x` slowdowns vs `-O3` C. |
| OOB `@sentinel []` RC Triplet | **P1 SYSTEMIC (5 / 17)** | Writing `arr.set(i, v) else #outOfBounds -> @sentinel []` emits a lockstep `s1_arr_set_checked_rc` + `s1_rc_drop_tagged` + `s1_arr_empty` triplet on every array mutation site (e.g., `24/24/24` in `dinic_maxflow::dfs_blocking_flow`, `20/20/20` in `w97_tarjan_scc_big::run_tarjan`, `16/16/16` in `w97_kruskal_mst::radix_pass`). |
| In-Loop Tuple Boxing (`s1_box_alloc`) | **P1 HOTSPOT** | `graph_tarjan_scc::tarjan_dfs` allocates a heap-boxed 4-tuple `(dw, w, nei, nlow)` inside its edge-scan loop (`4 s1_box_alloc`, `8 s1_rc_drop_tagged`, `10 s1_rc_drop`). |
| Unhoisted Constant Array in `u32_hex` | **P2 CODEGEN** | `graph_dinic_maxflow_layered::u32_hex` and `graph_pagerank_csr_spmv::u32_hex` each emit `8 s1_heap_alloc` + `8 s1_arr_from_words_rc` + `128 s1_rodata` + `30 s1_rc_drop` for 8 lookups into module constant `HEX_DIGITS`. |

---

## 1. Full 17-Benchmark Compile, Parity, Timing & Disassembly Matrix

### 1A. Primary Corpus (`ZedPL/zed-benchmarks`)

| # | Benchmark | Family | `check` / `emit` | Default Parity | Matched-Scale C vs Zed (Median 3x) | Object Size | Hot-Loop Runtime Calls (Non-Overflow) |
|---|---|---|---|---|---|---|---|
| 1 | `benchmarks/graph_tarjan_scc` | Tarjan SCC | PASS / PASS | **PASS** (`V=4096`) | `V=131072`: `33.01 ms` vs `44.99 ms` (**`1.36x`**) | `57,208 B` | `tarjan_dfs`: `14 get_chk`, `8 set_chk_rc`, `4 box_alloc`, `8 rc_drop_tagged`, `10 rc_drop` |
| 2 | `benchmarks/hash_graph_shootout` | PageRank + CSR BFS | PASS / PASS | **PASS** (`N=8192`) | `N=65536`: `47.31 ms` vs `112.80 ms` (**`2.38x`**) | `90,792 B` | `pagerank_step`: `12 get_chk`, `6 set_chk_rc` (`0` RC/box); `run_csr_bfs`: `12 get_chk`, `6 set_chk_rc`, `2 box_alloc`, `4 rc_drop` |
| 3 | `benchmarks/graph_dijkstra` | Dijkstra (CSR) | PASS / PASS | **FAIL** (`100000` vs `5000`) | `N=100000`: `74.88 ms` vs `48.08 ms` (**`0.64x`** — **algorithmic mismatch**) | `52,616 B` | `dijk_drain_l0`: `12 get_chk`, `6 set_chk_rc`, `2 box_alloc`, `4 rc_drop_tagged`, `4 rc_drop`, `2 push_rc` |
| 4 | `benchmarks/graph_and_dp_suite` | DAG DP + Bellman-Ford | PASS / PASS | **PASS** (`N=8192`) | `N=8192`: `2.4 ms` vs `7.1 ms` (**`2.96x`**) | `137,496 B` | `run_bellman_ford`: `16 get_chk`, `14 set_chk_rc`, `2 push_rc`, `2 rc_drop` |

### 1B. Companion Corpus (`ZedPL/zedc/benchmarks/c_vs_zed/`)

| # | Benchmark | Family | `check` / `emit` | Parity | C vs Zed Wall Time | Ratio | Object Size | Primary Hot-Loop Profile |
|---|---|---|---|---|---|---|---|---|
| 5 | `graph/tarjan_scc_condensation` | Tarjan SCC | PASS / PASS | **PASS** | `153.2 ms` vs `589.2 ms` | **`3.85x`** | `209,896 B` | `run_tarjan`: `30 get_chk`, `38 set_chk_rc`, `12 rc_drop`, `7 heap_alloc` |
| 6 | `graph_scc_tarjan_condense` | Tarjan SCC | PASS / PASS | **PASS** | `72.5 ms` vs `245.7 ms` | **`3.39x`** | `144,800 B` | `run_tarjan_iterative`: `30 get_chk`, `40 set_chk_rc`, `16 rc_drop`, `16 heap_alloc`, `16 arr_empty` |
| 7 | `graph_tarjan_scc_2sat_solver` | Tarjan SCC + 2-SAT | PASS / PASS | **PASS** | `8.4 ms` vs `26.9 ms` | **`3.20x`** | `182,776 B` | `tarjan_dfs_root`: `30 get_chk`, `40 set_chk_rc`, `2 box_alloc`, `2 rc_drop` |
| 8 | `w97_tarjan_scc_big` | Tarjan SCC | PASS / PASS | **PASS** | `104.2 ms` vs `176.6 ms` | **`1.69x`** | `58,208 B` | `run_tarjan`: `36 get_chk`, `20 set_chk_rc`, `20 rc_drop_tagged`, `20 arr_empty`, `4 box_alloc` |
| 9 | `graph/dinic_maxflow` | Dinic Max-Flow | PASS / PASS | **PASS** | `181.7 ms` vs `188.3 ms` | **`1.04x`** | `174,040 B` | `dfs_blocking_flow`: `34 get_chk`, `24 set_chk_rc`, `24 rc_drop_tagged`, `24 arr_empty`, `2 box_alloc` |
| 10 | `graph_dinic_maxflow` | Dinic Max-Flow | PASS / PASS | **PASS** | `30.6 ms` vs `47.1 ms` | **`1.54x`** | `105,856 B` | `dinic_dfs_phase`: `26 get_chk`, `20 set_chk_rc`, `16 rc_drop_tagged`, `16 arr_empty`, `2 box_alloc` |
| 11 | `graph_dinic_maxflow_layered` | Dinic Max-Flow | PASS / PASS | **PASS** | `32.4 ms` vs `52.7 ms` | **`1.63x`** | `165,408 B` | `dinic_dfs_phase`: `50 get_chk`, `32 set_chk_rc`, `2 box_alloc` (`0` `rc_drop_tagged`) |
| 12 | `graph_dinic_scaling_flow` | Dinic Max-Flow | PASS / PASS | **PASS** | `83.9 ms` vs `146.4 ms` | **`1.74x`** | `164,792 B` | `run_dfs_blocking_phase`: `42 get_chk`, `26 set_chk_rc`, `22 rc_drop_tagged`, `22 arr_empty`, `12 rc_drop` |
| 13 | `w96_dinic_maxflow` | Dinic Max-Flow | PASS / PASS | **PASS** | `14.8 ms` vs `14.8 ms` | **`1.00x`** | `95,952 B` | `solve_network`: `58 get_chk`, `38 set_chk_rc`, `2 box_alloc` (`0` `rc_drop` / `rc_drop_tagged`) |
| 14 | `w97_kruskal_mst` | Kruskal MST | PASS / PASS | **PASS** | `17.1 ms` vs `32.7 ms` | **`1.91x`** | `59,848 B` | `radix_pass`: `14 get_chk`, `16 set_chk_rc`, `16 rc_drop_tagged`, `16 arr_empty`; `uf_find`: `8 get_chk`, `2 set_chk_rc`, `2 rc_drop_tagged`, `2 arr_empty` |
| 15 | `algorithms/spmm_pagerank` | PageRank (SpMM) | PASS / PASS | **PASS** | `6.9 ms` vs `6.6 ms` | **`0.96x`** | `89,912 B` | `pr_spmv_step`: `7 get_chk`, `1 set_chk_rc` (`0` RC/box); `run_csr_spmm_k8`: `14 get_chk`, `8 set_chk_rc` |
| 16 | `graph_pagerank_csr_spmv` | PageRank (CSR) | PASS / PASS | **PASS** | `33.1 ms` vs `79.6 ms` | **`2.40x`** | `78,392 B` | `pagerank_spmv_step`: `9 get_chk`, `2 get_unchk`, `1 set_chk_rc` (`0` RC/box) |
| 17 | `pagerank_csr` | PageRank (CSR + BiCG) | PASS / PASS | **PASS** | `6.2 ms` vs `11.9 ms` | **`1.92x`** | `93,488 B` | `pagerank_step`: `8 get_chk`, `4 set_chk_rc`, `1 box_alloc`; `bicg_step`: `20 arr_empty`, `6 box_alloc`, `6 rc_drop` |

---

## 2. Detailed C-vs-Zed Parity, IR, and Perceus RC Findings

### Finding P0-1: Algorithmic & Default-Scale Parity Violation in `zed-benchmarks/benchmarks/graph_dijkstra`

- **Severity**: **P0 (Benchmark Validity / Apples-to-Oranges Parity)**
- **Files & Lines**:
  - `zed-benchmarks/benchmarks/graph_dijkstra/c/main.c:19-72` (binary min-heap `MinHeap`, `heap_push`, `heap_pop`) and `c/main.c:75` (`int32_t n = (argc > 1) ? atoi(argv[1]) : 100000;`)
  - `zed-benchmarks/benchmarks/graph_dijkstra/zed/main.zed:4-6, 310-405` (4-level radix-4096 monotone bucket queue `dijk_drain_l0`, `find_next_bucket`, `dijk_outer`) and `zed/main.zed:472-476` (`raw_n = if m.args.len > 1 { m.args[1] } else { "5000" };`)
  - `zed-benchmarks/manifest.json:215-217` (specifies `"CSR adjacency lists and binary min-heap"`)
- **Observed Impact**:
  - Invoking both binaries without arguments produces mismatched workloads (`vertices=100000` in C vs `vertices=5000` in Zed, a `20x` size discrepancy).
  - At matched `N=100000`, Zed runs in `48.08 ms` vs C's `74.88 ms` (`0.64x`) **solely** because Zed replaces C's `O((V+E) log V)` binary min-heap with an `O(V + E + C)` Cherkassky-Goldberg-Silverstein 4-level radix-4096 bucket queue and bit-packed `EdgeWord`/`PoolWord` arrays.
  - Meanwhile, Zed's `dijk_drain_l0` (`zed/main.zed:310-364`) still incurs `12 s1_arr_get_checked`, `6 s1_arr_set_checked_rc`, `2 s1_box_alloc`, `4 s1_rc_drop_tagged`, `4 s1_rc_drop`, and `2 s1_arr_push_rc` inside its inner loop.
- **Recommendation**: Align `zed/main.zed:474` default to `"100000"` and either port the binary min-heap to Zed or port the 4-level radix-4096 bucket queue to C so the shootout measures compiler codegen rather than asymptotic priority-queue complexity.

### Finding P1-1: Missing Dinic Max-Flow and Kruskal/Prim MST Benchmarks in `ZedPL/zed-benchmarks`

- **Severity**: **P1 (Corpus Coverage Gap)**
- **Observed State**:
  - `ZedPL/zed-benchmarks` (`c026069`) contains `graph_tarjan_scc` and `hash_graph_shootout` (PageRank), but has **zero** Dinic max-flow, Kruskal MST, or Prim MST benchmarks.
  - `ZedPL/zedc/benchmarks/c_vs_zed/` (`650ee40`) contains 5 Dinic max-flow benchmarks (`graph/dinic_maxflow`, `graph_dinic_maxflow`, `graph_dinic_maxflow_layered`, `graph_dinic_scaling_flow`, `w96_dinic_maxflow`) and 1 Kruskal MST benchmark (`w97_kruskal_mst`), while **Prim MST** is absent from both repositories.
- **Recommendation**: Promote `w96_dinic_maxflow` (or `graph/dinic_maxflow`) and `w97_kruskal_mst` into `ZedPL/zed-benchmarks/benchmarks/` and add a symmetric C11 + Pure-Zed Prim MST benchmark (binary min-heap over CSR weighted undirected graph) to close the four-family graph suite.

### Finding P1-2: In-Loop Tuple Heap Boxing + RC Churn in `graph_tarjan_scc::tarjan_dfs`

- **Severity**: **P1 (Hot-Loop Allocation & RC Overhead)**
- **Files & Lines**:
  - `zed-benchmarks/benchmarks/graph_tarjan_scc/graph_tarjan_scc.zed:234-238` (4-tuple `(dw, w, nei, nlow)` returned from `if bitAnd(cur_ei, 1) == 0 { ... } else { ... }`)
  - `zed-benchmarks/benchmarks/graph_tarjan_scc/graph_tarjan_scc.zed:240-243, 272` (`if idx < arr.len { arr.set(idx, val) else #outOfBounds -> @sentinel arr } else { arr }`)
  - `zed-benchmarks/benchmarks/graph_tarjan_scc/graph_tarjan_scc.c:69-145` (C counterpart: 6 flat arrays `disc`, `low`, `on_stack`, `t_stack`, `call_v`, `call_e`, zero per-iteration heap allocations)
- **Disassembly Evidence (`zed$entry$tarjan_dfs`)**:
  - `s1_box_alloc: 4`, `s1_arr_get_checked: 14`, `s1_arr_set_checked_rc: 8`, `s1_rc_drop_tagged: 8`, `s1_rc_drop: 10` inside the single flat DFS loop.
- **Root Cause**:
  1. Destructuring `(dw, w, nei, nlow) = if ... { (0, w0, cur_ei + 1, cur_low) } else { ... }` at lines `234-238` is not scalarized by Low-ZIR SROA across the `if`/`else` join, emitting `s1_box_alloc` + `s1_rc_drop` inside the innermost edge-scan loop.
  2. Combining an explicit length check `if w < d.len` with an inner `else #outOfBounds -> @sentinel d` at lines `240-243, 272` keeps the old array binding `d` live across `s1_arr_set_checked_rc`, generating `8 s1_rc_drop_tagged` + `10 s1_rc_drop` calls.
  3. **Algorithmic asymmetry note**: Even though `graph_tarjan_scc.zed` eliminates C's `low[]` and `on_stack[]` arrays and bit-packs 2 edges per 64-bit word (`PackedEdge`, lines `230-238`), the 14 checked reads + 8 checked writes + 4 tuple boxes still leave Zed `1.36x` slower than C at `V=131,072` (`44.99 ms` vs `33.01 ms`).
- **Recommendation**:
  - **Compiler**: Scalar-replace non-escaping tuple joins in `if/else` expressions before Low-ZIR lowering, and elide `else #outOfBounds` wrapper tags when dominated by `idx >= 0 && idx < arr.len`.
  - **Benchmark**: Replace `if w < d.len { d.set(w, tm) else #outOfBounds -> @sentinel d } else { d }` with `if w < d.len { d.set(w, tm) } else { d }` (matching `hash_graph_shootout/zed/main.zed:93-95`, which eliminates `s1_rc_drop_tagged` completely).

### Finding P1-3: Systemic `s1_arr_set_checked_rc` + `s1_rc_drop_tagged` + `s1_arr_empty` Triplet from `else #outOfBounds -> @sentinel []`

- **Severity**: **P1 (Systemic RC & Code-Size Bloat across Tarjan, Dinic, and Kruskal)**
- **Files & Lines**:
  - `zedc/benchmarks/c_vs_zed/w97_kruskal_mst/bench.zed:72-74, 91-93, 103, 109, 119-120, 153` (`radix_pass`, `uf_find`, `build_edges`)
  - `zedc/benchmarks/c_vs_zed/w97_tarjan_scc_big/bench.zed` (`run_tarjan`, `build_graph`)
  - `zedc/benchmarks/c_vs_zed/graph/dinic_maxflow.zed:251, 321-324` (`dfs_blocking_flow`, `bfs_level_graph`, `add_*`)
  - `zedc/benchmarks/c_vs_zed/graph_dinic_maxflow/graph_dinic_maxflow.zed` (`dinic_dfs_phase`, `dinic_bfs`, `build_layered_512_8192`)
  - `zedc/benchmarks/c_vs_zed/graph_dinic_scaling_flow/graph_dinic_scaling_flow.zed` (`run_dfs_blocking_phase`, `bfs_level_graph`, `build_multiscale_network`)
- **Disassembly Evidence**:
  - `w97_kruskal_mst::radix_pass`: `16 s1_arr_set_checked_rc` + `16 s1_rc_drop_tagged` + `16 s1_arr_empty`
  - `w97_kruskal_mst::uf_find`: `2 s1_arr_set_checked_rc` + `2 s1_rc_drop_tagged` + `2 s1_arr_empty`
  - `w97_tarjan_scc_big::run_tarjan`: `20 s1_arr_set_checked_rc` + `20 s1_rc_drop_tagged` + `20 s1_arr_empty`
  - `graph/dinic_maxflow::dfs_blocking_flow`: `24 s1_arr_set_checked_rc` + `24 s1_rc_drop_tagged` + `24 s1_arr_empty`
  - `graph_dinic_scaling_flow::run_dfs_blocking_phase`: `26 s1_arr_set_checked_rc` + `22 s1_rc_drop_tagged` + `22 s1_arr_empty`
  - **Contrast with `w96_dinic_maxflow::solve_network` (`1.00x` C parity, `14.8 ms` vs `14.8 ms`) and `hash_graph_shootout::pagerank_step`**: Both guard `.set(...)` with `if idx >= 0 && idx < xs.len { xs.set(idx, v) } else { xs }` (zero `else #outOfBounds -> @sentinel []`), emitting **`0 s1_rc_drop_tagged`** and **`0 s1_arr_empty`** in their hot loops!
- **Root Cause**: Using `((arr.set(i, v)) else #outOfBounds -> @sentinel [])` forces `s1_v25` to materialize a tagged failure union, branch to a cold `s1_arr_empty` call inside the loop body, and drop the tagged wrapper via `s1_rc_drop_tagged` on every update.
- **Recommendation**: Hoist/sink cold `@sentinel []` fallbacks out of loop bodies and lower `arr.set(i, v)` directly to an inline RC=1 fast-path store when `arr` is uniquely owned (Perceus borrow/uniqueness proved) and `i` is bounds-checked.

### Finding P1-4: Missing Bounds-Check Elimination (BCE) & Inline Fast-Path `arr[i]` / `arr.set(i, v)` Drives `2.4x`–`3.85x` Slowdowns

- **Severity**: **P1 (Primary Performance Gap vs `-O3` C)**
- **Files & Lines**:
  - `zed-benchmarks/benchmarks/hash_graph_shootout/zed/main.zed:348-382` (`pagerank_step`: `12 s1_arr_get_checked`, `6 s1_arr_set_checked_rc`; `2.38x` slower than `c/main.c:268-287` at `N=65536`)
  - `zedc/benchmarks/c_vs_zed/graph/tarjan_scc_condensation.zed:217-305` (`run_tarjan`: `30 s1_arr_get_checked`, `38 s1_arr_set_checked_rc`, `12 s1_rc_drop`; **`3.85x`** slower than C)
  - `zedc/benchmarks/c_vs_zed/graph_scc_tarjan_condense/graph_scc_tarjan_condense.zed:183-195` (`run_tarjan_iterative`: `30 s1_arr_get_checked`, `40 s1_arr_set_checked_rc`, `16 s1_rc_drop`; **`3.39x`** slower than C)
  - `zedc/benchmarks/c_vs_zed/graph_pagerank_csr_spmv/graph_pagerank_csr_spmv.zed:234-274` (`pagerank_spmv_step`: `9 s1_arr_get_checked`, `1 s1_arr_set_checked_rc`; **`2.40x`** slower than C)
  - `zedc/benchmarks/c_vs_zed/w97_kruskal_mst/bench.zed:98-155` (`radix_pass` + `uf_find`: `22 s1_arr_get_checked`, `18 s1_arr_set_checked_rc`; **`1.91x`** slower than C)
- **Root Cause**:
  - Even in `hash_graph_shootout::pagerank_step` and `graph_pagerank_csr_spmv::pagerank_spmv_step` — where Perceus RC overhead is **zero** (`0 s1_rc_drop`, `0 s1_box_alloc` inside the inner loop) — every array read and write still executes a full ABI `call s1_arr_get_checked` or `call s1_arr_set_checked_rc` instead of an inlined `cmp len, idx; jae cold_oob; mov (%data,%idx,8), %reg` sequence.
  - In `tarjan_scc_condensation` (`3.85x`) and `graph_scc_tarjan_condense` (`3.39x`), calling `si`/`gi` across 7 mutable arrays (`disc`, `low`, `comp`, `on_stack`, `tarjan_stk`, `dfs_v`, `dfs_ei`) amplifies the call-frame + bounds-check overhead to `68`–`70` checked array calls per DFS function, plus `12`–`16` `s1_rc_drop` calls.
- **Recommendation**: Inline the `RC==1` + `0 <= idx < len` fast path for `s1_arr_get_checked` and `s1_arr_set_checked_rc` in x64 Low-ZIR codegen (branching to an out-of-line slow stub only on COW `RC > 1` or OOB), and wire induction-variable BCE for `while i < n` loops where `arr.len == n` is loop-invariant.

### Finding P2-1: `pagerank_csr::bicg_step` Materializes 20 `s1_arr_empty` + 6 `s1_box_alloc` Calls on Early-Exit Struct Literals

- **Severity**: **P2 (Unnecessary Struct/Array Allocation on Cold Return Paths)**
- **Files & Lines**:
  - `zedc/benchmarks/c_vs_zed/pagerank_csr/pagerank_csr.zed:342-384` (`bicg_step`, early returns at lines `345, 349, 356, 361, 366` omit fields `r`, `p`, `s`, `t`, which default to `[]`)
- **Disassembly Evidence (`zed$entry$bicg_step`)**:
  - `s1_arr_empty: 20`, `s1_box_alloc: 6`, `s1_rc_drop: 6` inside `bicg_step`, plus `s1_arr_empty: 24`, `s1_box_alloc: 8`, `s1_rc_drop: 13` in `run_bicgstab`.
- **Root Cause**: Each early `return BiCGState(it: ..., done: true, x: ..., v: ...)` invokes the default `[]` initializer for the 4 omitted `[f64]` fields (`4 * 5 = 20` `s1_arr_empty` calls) and heap-boxes `BiCGState` (`6 s1_box_alloc` calls, one per return path).

### Finding P2-2: Unhoisted Constant `HEX_DIGITS` Array Materialization in `u32_hex`

- **Severity**: **P2 (Redundant Constant-Cache Codegen)**
- **Files & Lines**:
  - `zedc/benchmarks/c_vs_zed/graph_pagerank_csr_spmv/graph_pagerank_csr_spmv.zed:82-93`
  - `zedc/benchmarks/c_vs_zed/graph_dinic_maxflow_layered/graph_dinic_maxflow_layered.zed:45-47` (`HEX_DIGITS` lookup in `u32_hex`)
- **Disassembly Evidence (`zed$entry$u32_hex` in both benchmarks)**:
  - `s1_heap_alloc: 8`, `s1_arr_from_words_rc: 8`, `s1_rodata: 128`, `s1_const_cache_get: 7`, `s1_const_cache_put: 8`, `s1_rc_drop: 30` — each of the 8 nibble lookups re-emits the entire 16-element `HEX_DIGITS` constant-init guard instead of loading `HEX_DIGITS` once per function.
- **Recommendation**: CSE/hoist `s1_const_cache_get` loads for immutable module constants within a function body.

---

## 3. Prioritized Remediation Roadmap

1. **P0 — Fix `graph_dijkstra` parity (`ZedPL/zed-benchmarks`)**: Sync default `N` to `100000` (`zed/main.zed:474`) and restore algorithmic parity (either binary min-heap in Zed or radix-4096 bucket queue in C).
2. **P1 — Close `ZedPL/zed-benchmarks` graph coverage**: Port `w96_dinic_maxflow` and `w97_kruskal_mst` from `zedc/benchmarks/c_vs_zed/` into `ZedPL/zed-benchmarks`, and add a symmetric Prim MST benchmark.
3. **P1 — Inline `RC==1` fast path for `s1_arr_get_checked` / `s1_arr_set_checked_rc` (`s1_v25` x64 backend)**: Eliminates the primary `1.36x`–`3.85x` call overhead across all 17 graph benchmarks without weakening bounds safety or Perceus COW semantics.
4. **P1 — Scalar-replace non-escaping tuple joins & sink `@sentinel []` OOB branches**: Removes `4 s1_box_alloc` in `graph_tarjan_scc::tarjan_dfs` and removes the `16`–`24` lockstep `s1_rc_drop_tagged` + `s1_arr_empty` triplets in Tarjan, Dinic, and Kruskal loops.
5. **P2 — CSE module-constant `s1_const_cache_get` loads**: Eliminates `8x` repeated `HEX_DIGITS` materialization in `u32_hex`.
