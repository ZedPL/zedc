# Audit: Graph Traversal & Shortest-Path Benchmarks (`w224_09_bench_graph_sp`)

Audit of BFS, DFS, Dijkstra, Bellman-Ford, Floyd-Warshall, and A* benchmarks in
`ZedPL/zed-benchmarks` for C11 parity, algorithmic fairness, CLI/sentinel fidelity,
Perceus RC uniqueness, and `s1_v25` x86-64 codegen loop allocations.

- **Compiler Audited:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`) linked
  via `ld.lld -static -nostdlib` against `libzed_rt_pure_full.a` + `z20a_start.o`
  (zero C shims, zero `libc`).
- **C11 Baseline:** `gcc -std=c11 -O3 -march=native -flto -ffp-contract=off`.
- **Leak & Strict Runtime Gate:** `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`,
  `0` leaks across all 6 audited Zed binaries).

## 1. Coverage Matrix & Executive Findings

| Algorithm | Benchmark in `ZedPL/zed-benchmarks` | C Parity | Hot-Loop `s1_box_alloc` | Severity |
| --- | --- | --- | --- | --- |
| **BFS** | `benchmarks/hash_graph_shootout/` (`run_csr_bfs`) | PASS (bit-exact, same CSR+queue) | `0` in BFS loop (`1` epilogue); `rh_insert`/`rh_delete` box 4-tuples | Medium (companion kernel) |
| **DFS** | `benchmarks/graph_tarjan_scc/` (`tarjan_dfs`) | ASYMMETRIC (packed 2-edge CSR + Barrett `mod 33` + no `low[]`/`on_stack[]`) | `0` inside `tarjan_dfs` loop; `3 * R` box allocs across root loop | Medium |
| **Dijkstra (1)** | `benchmarks/graph_dijkstra/` | **FAIL** (radix-4096 PQ vs C binary heap; default `N=5000` vs `100000`; `INF_DIST` `10^11` vs `10^18`) | `s1_box_alloc(5)` per L0 drain + `s1_arr_push_rc` in 4-edge relax loop | **High** |
| **Dijkstra (2)** | `benchmarks/dsa_shootout/` (`mergesort_dijkstra.zed`) | **PARTIAL** (same binary heap; min-`N` clamp `16` vs C `3`) | `0` `s1_box_alloc` (2-tuple ABI in registers) | Low |
| **Dijkstra (3)** | `benchmarks/multicore_scaling_16c/` (`par_dijkstra`) | **PARTIAL** (bit-exact; sequential `for` vs C `pthreads`) | **CRITICAL**: `s1_box_alloc(5)` per `heap_pop` + `s1_box_alloc(3)` per `heap_push` | **High** |
| **Bellman-Ford** | `benchmarks/graph_and_dp_suite/` (`run_bellman_ford`) | PASS (bit-exact `K=4` rounds; `MAX_N=1e6` cap vs C unbounded) | `0` in Bellman-Ford; companion `banded_row` allocates new `[int]` every row | Medium (companion kernel) |
| **Floyd-Warshall** | *(none in `ZedPL/zed-benchmarks`)* | **MISSING** | N/A | Coverage Gap |
| **A\*** | *(none in `ZedPL/zed-benchmarks`)* | **MISSING** (`astar_grid`/`astar_jps` exist only in `ZedPL/zedc`) | N/A | Coverage Gap |

## 2. Live Differential Parity & Timing Summary

All 6 Zed benchmarks compiled cleanly with `s1_v25 check` and `s1_v25 emit-obj`, linked
against `libzed_rt_pure_full.a`, and exited `rc=0` with `0` Perceus leaks under
`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.

| Benchmark & Input | Parity | C11 (`-O3 -flto`) | Pure-Zed (`s1_v25`) | Ratio |
| --- | --- | ---: | ---: | ---: |
| `graph_dijkstra` (`N=5000`) | EXACT | 4.95 ms | 4.26 ms | 0.86x |
| `graph_dijkstra` (`N=50000`) | EXACT | 40.89 ms | 41.27 ms | 1.01x |
| `graph_dijkstra` (default CLI, no args) | **DIVERGED** (`N=100000` vs `5000`) | 52.54 ms | 4.17 ms | 0.08x |
| `hash_graph_shootout` (`N=8192`) | EXACT | 6.20 ms | 19.74 ms | 3.19x |
| `hash_graph_shootout` (`N=32768`) | EXACT | 22.05 ms | 63.90 ms | 2.90x |
| `graph_and_dp_suite` (`N=8192`) | EXACT | 4.91 ms | 8.64 ms | 1.76x |
| `graph_and_dp_suite` (`N=65536`) | EXACT | 18.53 ms | 109.80 ms | 5.93x |
| `dsa_shootout dijkstra` (`N=4096`) | EXACT | 3.93 ms | 4.00 ms | 1.02x |
| `dsa_shootout dijkstra` (`N=16384`) | EXACT | 8.98 ms | 21.92 ms | 2.44x |
| `dsa_shootout dijkstra` (`N=5`) | **DIVERGED** (`n=5` vs `n=16`) | 2.16 ms | 1.50 ms | 0.70x |
| `graph_tarjan_scc` (`V=4096`) | EXACT | 4.76 ms | 1.40 ms | 0.29x |
| `graph_tarjan_scc` (`V=65536`) | EXACT | 17.25 ms | 32.21 ms | 1.87x |
| `par_dijkstra` (`--test`, `N=128`) | EXACT | 4.80 ms | 5.01 ms | 1.04x |
| `par_dijkstra` (`N=2048`, 1 thread) | EXACT | 11.95 ms | 39.36 ms | 3.29x |

## 3. Per-Benchmark Audit Findings (Exact File + Line Numbers & IR/x64)

### 3.1 `benchmarks/graph_dijkstra` (Dijkstra — High Severity)

- **Algorithmic Parity Violation (Radix-4096 PQ vs Binary Min-Heap):**
  - C (`benchmarks/graph_dijkstra/c/main.c:19-72`, `103-122`) implements a classic
    `O((V + E) log V)` binary min-heap (`MinHeap`, `heap_push`, `heap_pop`) over separate
    `int32_t *to` and `int32_t *wt` arrays (`c/main.c:80-81`).
  - Zed (`benchmarks/graph_dijkstra/zed/main.zed:4-6`, `218-427`) replaces the binary heap
    with a **4-level radix-4096 monotone bucket priority queue** (Cherkassky-Goldberg-Silverstein
    1999, `O(V + E)` amortized for edge weights `1..=1000`) plus packed 64-bit `EdgeWord`
    (`v * 1024 + weight`, `zed/main.zed:24, 185`). The `1.01x` timing at `N=50000` is an
    apples-to-oranges algorithm swap, not binary-heap parity.
- **Default CLI Divergence:**
  - C defaults to `N = 100000` (`benchmarks/graph_dijkstra/c/main.c:75`).
  - Zed defaults to `DEFAULT_N = 5000` (`benchmarks/graph_dijkstra/zed/main.zed:87, 474`).
    Running both binaries with no arguments emits completely different outputs
    (`vertices=100000 ... chk=2ae3ae7ad95ee2` vs `vertices=5000 ... chk=db61becafcf545`).
- **Unreachable Distance Sentinel Mismatch:**
  - C defines `INF_DIST = 10^18` (`benchmarks/graph_dijkstra/c/main.c:11`).
  - Zed defines `INF_DIST = 10^11` (`benchmarks/graph_dijkstra/zed/main.zed:39`).
    Both fold `dist[v]` unconditionally into `chk` (`c/main.c:136`, `zed/main.zed:438`),
    so parity holds only because the synthetic `u -> (u + 1) % n` cycle makes every vertex
    reachable. Any disconnected graph diverges on `chk`.
- **Loop Allocations & `s1_v25` x64 Disassembly (`2065` IR insts, `397` blocks):**
  - `zed$entry$dijk_drain_l0` (`zed/main.zed:298-364`, `1599` x64 insns) returns a 5-tuple
    `([Dist], [LinkIdx], [PoolWord], PoolCount, PoolCount)`, emitting `s1_box_alloc(5, 0x7)`
    (`2` callsites across fast/slow paths) on every L0 window drain called from
    `dijk_outer`'s outer loop (`zed/main.zed:389`).
  - Inside `dijk_drain_l0`'s inner 4-edge relaxation loop (`zed/main.zed:332-354`), line
    `349` executes `rp' = rp.push(v * LINK_SHIFT + (oh + 1))` -> `s1_arr_push_rc` (`2`
    callsites), dynamically growing the bucket pool inside the hot loop.
  - Hot-loop RC/bounds/BigInt overhead in `dijk_drain_l0`: `12` `s1_arr_get_checked`, `6`
    `s1_arr_set_checked_rc`, `49` `s1_int_drop`, `9` `s1_int_dup`, `13` `g_s1_bigint_active`
    checks, and `31` `s1_int_*_slow` callsites despite refined `VIdx`/`Dist`/`PoolWord` types.

### 3.2 `benchmarks/multicore_scaling_16c` (`par_dijkstra` — High Severity)

- **Critical Hot-Loop Tuple Boxing (`s1_box_alloc` on Every Heap Push & Pop):**
  - C (`benchmarks/multicore_scaling_16c/c/par_dijkstra.c:48-80`, `82-118`) pre-allocates
    `hnode`/`hdist` (`cap = n * 6 + 16`, lines `84-86`) and mutates them in place via
    pointers with **zero** heap allocations inside `while (hlen > 0)`.
  - Zed (`benchmarks/multicore_scaling_16c/zed/par_dijkstra.zed:123-199`, `202-250`) returns
    wide tuples (`>= 3` elements) from every heap helper, forcing `s1_v25` to heap-allocate
    a boxed tuple on **every single `heap_pop` and `heap_push`** inside `run_shard`'s hot
    `while hl > 0` loop (`par_dijkstra.zed:205-234`):
    - `zed$entry$heap_pop` (`par_dijkstra.zed:149-185`, `1615` insns): returns a 5-tuple
      `([int], [int], int, int, int)` -> `4` `s1_box_alloc(5, 0x3)` callsites (both empty
      and non-empty return paths, fast/slow clones), invoked every iteration at line `211`.
    - `zed$entry$heap_push` (`par_dijkstra.zed:123-146`, `1051` insns): returns a 3-tuple
      `([int], [int], int)` -> `2` `s1_box_alloc(3, 0x3)` callsites, invoked up to 4x per
      settled vertex from `run_shard` (`10` `zed$entry$heap_push` callsites in `run_shard`
      after `relax_edge` inlining).
    - `zed$entry$relax_edge` (`par_dijkstra.zed:188-199`, `344` insns): standalone symbol
      also allocates a 4-tuple via `s1_box_alloc` (`4` callsites) even on the `else` branch
      when `nd >= dv` (line `198`).
    - Result: `run_shard` (`2670` insns) carries `30` `s1_rc_drop` callsites to free the
      per-op boxed tuples, driving a `3.29x` single-thread slowdown (`39.36 ms` vs `11.95 ms`
      at `N=2048`).
- **Heap Pre-Allocation & Threading Asymmetry:**
  - Zed starts each shard heap empty (`heap_push([], [], 0, 0, 0)`, `par_dijkstra.zed:204`),
    triggering `s1_arr_push_rc` geometric reallocations inside `heap_push` (`lines 124-125`).
  - C spawns up to 16 `pthread` workers (`par_dijkstra.c:159-179`); Zed uses
    `for sid in make_shard_ids() { run_shard(sid, nodes) }` (`par_dijkstra.zed:261`), which
    `s1_v25` lowers to a single-threaded sequential loop (no thread-pool dispatch in ELF).

### 3.3 `benchmarks/dsa_shootout` (`mergesort_dijkstra.zed` — Low Severity)

- **Best-in-Class Dijkstra `s1_v25` ABI Pattern (`0` Hot-Loop `s1_box_alloc`):**
  - Both C (`benchmarks/dsa_shootout/c/dsa_shootout.c:247-364`) and Zed
    (`benchmarks/dsa_shootout/zed/mergesort_dijkstra.zed:133-268`) implement an identical
    binary min-heap Dijkstra with matching `INF_DIST = 10^11` (`dsa_common.h:18`,
    `mergesort_dijkstra.zed:19`).
  - Because `heap_push` (`line 174`) returns `[int]`, `heap_pop` (`line 194`) returns a
    2-tuple `([int], int)`, and `relax_edges` (`line 230`) returns a 2-tuple `([int], [int])`
    (all fitting in the 2-register `(rax, rdx)` return ABI), `s1_v25` emits **zero**
    `s1_box_alloc` calls in `heap_push`, `heap_pop`, `relax_edges`, and `run_dijkstra_core`.
  - Moreover, `s1_v25` constant-folds every `MD_C[#key]` lookup in the hot Dijkstra loops
    (`0` `s1_map_get` calls in `build_graph`, `relax_edges`, `run_dijkstra_core`).
- **Min-`N` Clamp Divergence:**
  - C clamps `n < 3` to `3` (`benchmarks/dsa_shootout/c/dsa_shootout.c:302-304`).
  - Zed defines `#minDijkN -> 3` (`mergesort_dijkstra.zed:9`) as dead code and instead clamps
    `n = if raw_n < 16 then 16 else raw_n` (`mergesort_dijkstra.zed:360`), diverging on all
    `3 <= N <= 15` (verified at `N=5`: C prints `n=5 edges=20`, Zed prints `n=16 edges=64`).
- **Remaining Codegen Cost (`2.44x` at `N=16384`):**
  - `heap_pop` (`641` insns), `heap_push` (`414` insns), and `relax_edges` (`850` insns)
    pay checked array + BigInt guard overhead (`s1_arr_get_checked`, `s1_arr_set_checked_rc`,
    `s1_int_dup`/`s1_int_drop`, `g_s1_bigint_active`), plus `s1_arr_push_rc` in `heap_push`
    (`line 175`) and `s1_arr_pop_checked` in `heap_pop` (`line 197`).

### 3.4 `benchmarks/hash_graph_shootout` (CSR BFS + Robin-Hood + PageRank — Medium)

- **BFS Parity & Allocation Profile (`run_csr_bfs`):**
  - C (`benchmarks/hash_graph_shootout/c/main.c:240-265`) and Zed
    (`benchmarks/hash_graph_shootout/zed/main.zed:298-345`) execute the exact same CSR BFS
    from vertex `0` with flat `dist` and `queue` arrays (`O(V + E)`).
  - `s1_v25` inlines `at_i` (`line 90`) and `set_i` (`line 93`) into `zed$entry$run_csr_bfs`
    (`1435` insns) and emits **zero** `s1_box_alloc` calls inside the BFS `while head < tail`
    and `while e < end` loops (`s1_box_alloc` at `0x747b` runs once at function return for
    the 3-tuple `(res.reach, res.max_d, res.sum_d)`).
  - Inner-loop overhead is strictly checked array + BigInt guards (`12` `s1_arr_get_checked`,
    `6` `s1_arr_set_checked_rc`, `29` `s1_int_drop`, `8` `s1_int_dup`, `15`
    `g_s1_bigint_active`).
- **Companion Kernel Loop-Allocation Defect (`rh_insert` / `rh_delete`):**
  - In the same binary, `rh_insert` (`zed/main.zed:98-144`) and `rh_delete`
    (`zed/main.zed:147-189`) return 4-tuples `([int], [int], [int], int)`, emitting
    `s1_box_alloc` (`2` callsites in `rh_insert`, `4` in `rh_delete`) on **every** insert
    (`n` times, `line 228`) and **every** delete (`n / 4` times, `line 246`) — `1.25 * N`
    heap tuple allocations vs `0` in C (`c/main.c:58-118`), driving the `2.90x–3.19x` suite
    slowdown.

### 3.5 `benchmarks/graph_tarjan_scc` (Iterative DFS — Medium)

- **Representation & Micro-Optimization Asymmetry vs C11:**
  - C (`benchmarks/graph_tarjan_scc/graph_tarjan_scc.c:69-88`, `110-158`) allocates 6
    separate arrays (`disc`, `low`, `on_stack`, `t_stack`, `call_v`, `call_e`), uses standard
    `% LOCAL_WINDOW` (`c:48`), and processes 1 edge per DFS iteration.
  - Zed (`benchmarks/graph_tarjan_scc/graph_tarjan_scc.zed:123-185`, `213-296`) packs 2
    edges per 64-bit `PackedEdge` word (`line 15`), eliminates `low[]` and `on_stack[]` via
    `FINISHED_DISC` (`line 45`) and scalar active-frame `cur_low`, uses Barrett reciprocal
    multiplication for `mod 33` (`BARRETT_33_MUL`, `lines 78-81, 134, 142`), and steps 2
    edges per iteration (`lines 230-238`). Outputs match bit-for-bit, but C is not given
    the same data-layout optimizations.
- **Loop Allocations & `s1_v25` Disassembly:**
  - **Positive:** `s1_v25` completely SROA-eliminates the inner 4-tuple `(dw, w, nei, nlow)`
    inside `tarjan_dfs` (`lines 234-238`): **0 `s1_box_alloc`** inside the inner DFS loop.
  - **Defect:** `run_tarjan_scc`'s outer `loop root` (`lines 300-329`) boxes a 5-tuple `st`
    argument (`line 318`, `s1_box_alloc`) before calling `tarjan_dfs`, and `tarjan_dfs`'s
    epilogue (`line 295`) boxes **two** tuples (`s1_box_alloc(5, 0)` for `DfsState` at
    `0x2ed5` + `s1_box_alloc(4, 0xf)` for `DfsOut` at `0x2f1e`) — `3 * R` heap allocations
    across `R` DFS roots (`0` in C).
  - `zed$entry$tarjan_dfs` (`2578` insns) still emits `76` `s1_int_drop`, `31` `s1_int_dup`,
    `14` `s1_arr_get_checked`, `8` `s1_arr_set_checked_rc`, and `47` `s1_int_*_slow`
    callsites despite refined `VIdx`/`DiscVal` annotations (`1.87x` vs C at `V=65536`).

### 3.6 `benchmarks/graph_and_dp_suite` (Bellman-Ford + DP — Medium)

- **Bellman-Ford Parity & Zero Loop Allocations (`run_bellman_ford`):**
  - C (`benchmarks/graph_and_dp_suite/c/graph_and_dp_suite.c:70-107`) and Zed
    (`benchmarks/graph_and_dp_suite/zed/graph_and_dp_suite.zed:96-130`) run identical `K=4`
    Bellman-Ford relaxation rounds over `~3N` implicit edges (`u+1`, `u+3`, `u-2`).
  - `s1_v25` inlines `relax_bf_edge`, `get_i`, and `set_i` into `zed$entry$run_bellman_ford`
    (`2633` insns) with **0 `s1_box_alloc`** and **0 `s1_arr_push_rc`** inside the 4-round
    relaxation loop. Cost is dominated by unrefined `int` BigInt/RC guards (`59`
    `s1_int_drop`, `23` `g_s1_bigint_active`, `48` `s1_int_*_slow`, `16`
    `s1_arr_get_checked`, `14` `s1_arr_set_checked_rc`).
- **Companion Kernel `O(N)` Loop-Allocation Defect (`banded_row`):**
  - C (`graph_and_dp_suite.c:141-174`) allocates two 17-element rows (`prev`, `curr`) once
    and swaps pointers across `i = 1..n` (`O(1)` allocations).
  - Zed's `run_banded_edit` (`graph_and_dp_suite.zed:184-202`) calls `banded_row`
    (`lines 163-181`) `n` times; `banded_row` allocates a fresh `curr: [int] = []`
    (`s1_arr_empty` + 17 `s1_arr_push_rc`) on **every row** (`O(N)` heap allocations),
    causing the suite ratio to degrade from `1.76x` at `N=8192` to `5.93x` at `N=65536`.
- **CLI Upper-Bound Clamping Difference:**
  - C (`graph_and_dp_suite.c:217`) clamps only `n < 8 -> 8`; Zed (`zed:30, 255`) also caps
    `n` at `MAX_N = 1000000`.

### 3.7 Missing Benchmarks: Floyd-Warshall & A*

- **Floyd-Warshall (`O(V^3)` All-Pairs Shortest Paths):** Zero implementations exist in
  `ZedPL/zed-benchmarks` (confirmed by repo-wide scan of `benchmarks/` and `manifest.json`).
  Adding a dense `V x V` flat-array Floyd-Warshall benchmark (`V = 256..512`, `int64_t` vs
  refined `[int]` with `RC=1` in-place `set`) will directly stress triple-nested loop
  bounds-check hoisting and `s1_int_*` unboxing.
- **A\* Heuristic Shortest-Path Search:** Zero implementations exist in
  `ZedPL/zed-benchmarks` (note: `ZedPL/zedc/benchmarks/c_vs_zed/astar_grid/` and
  `algorithms/astar_jps.c` exist in the compiler repo, but have not been ported to
  `ZedPL/zed-benchmarks`). Adding a 2D grid A* (Manhattan heuristic + binary min-heap) will
  test priority-queue + 2D flat-grid indexing parity without radix-bucket shortcuts.

## 4. Prioritized Remediation Roadmap

1. **Eliminate Per-Op Heap Tuple Boxing in `par_dijkstra` (`multicore_scaling_16c`):**
   Pack `(dist, node)` into a single 64-bit word (matching `dsa_shootout/zed/mergesort_dijkstra.zed:173-268`)
   so `heap_push` returns `[int]` and `heap_pop` returns a 2-tuple `([int], int)` in registers,
   eliminating all `O((V + E) log V)` `s1_box_alloc` calls. Pre-allocate heap capacity to
   match C (`par_dijkstra.c:84`).
2. **Restore Fair Algorithmic & CLI Parity in `graph_dijkstra`:**
   Either align `graph_dijkstra/zed/main.zed` to use the same binary min-heap as `c/main.c`
   (or add an explicit radix-4096 C11 counterpart), synchronize `DEFAULT_N` (`100000`), and
   synchronize `INF_DIST` (`10^18` or `10^11` in both C and Zed).
3. **Fix `dsa_shootout` Min-`N` Clamp & `graph_and_dp_suite` Ping-Pong Buffer:**
   Change `mergesort_dijkstra.zed:360` from `16` to `MD_C[#minDijkN]` (`3`) to match
   `dsa_shootout.c:302`. Refactor `banded_row` (`graph_and_dp_suite.zed:163-200`) to accept
   and overwrite a ping-pong `curr` buffer in place (`RC=1`) matching C (`c:141-174`).
4. **Compiler (`s1_v25`) Multi-Return & Refined-Int Unbox Opportunities:**
   - Extend `s1_v25` scalar-replacement / multi-return ABI (or sret stack-slot passing) for
     3..5-element tuples returned from local non-escaping helpers (`dijk_drain_l0`,
     `heap_pop`, `heap_push`, `rh_insert`, `rh_delete`, `tarjan_dfs`).
   - Elide `g_s1_bigint_active` / `s1_int_dup` / `s1_int_drop` and `s1_int_*_slow` stubs on
     statically bounded refined integer types (`VIdx`, `DiscVal`, `Dist`, `U31`, `U56`) in
     hot loops (`tarjan_dfs`, `dijk_drain_l0`, `run_bellman_ford`, `run_csr_bfs`).
5. **Close Coverage Gaps in `ZedPL/zed-benchmarks`:**
   Add C11 + Pure-Zed parity benchmarks for **Floyd-Warshall** (`V = 384`, dense flat
   `V * V` matrix) and **A\*** (2D grid with obstacles, Manhattan heuristic, binary heap).
