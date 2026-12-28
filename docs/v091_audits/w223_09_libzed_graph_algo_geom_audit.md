# Pre-v0.9.1 Audit: `libzed` `src/graph/`, `src/algo/`, and `src/geom/` (`w223_09`)

- **Scope**: `ZedPL/libzed` packages `src/graph/`, `src/algo/`, and `src/geom/` (`65` `.zed` files, `12,771` LOC)
- **Audited `libzed` Commit**: `6ba4047`
- **Checker Binary**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Audit Axes**: `s1_v25 check` compliance, termination & fuel guards, Perceus RC / allocation hotspots, and security / taint / numeric-safety boundaries.

---

## 1. Exact `s1_v25 check` Pass/Fail Summary

Every `.zed` file across `src/graph/`, `src/algo/`, and `src/geom/` was checked individually with `s1_v25 check <file>` (with `ZED_S1_VERIFY_LIVE_ZERO` unset during check):

| Package | Total `.zed` | Prod/Bench | Test Files | Total LOC | `s1_v25 check` PASS | `s1_v25 check` FAIL | Files w/ Warnings | `W_UNCALLED_TEST_FN` Warnings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/graph/` | 34 | 18 | 16 | 5,896 | 34 | 0 | 12 | 28 |
| `src/algo/` | 26 | 17 | 9 | 5,281 | 26 | 0 | 8 | 26 |
| `src/geom/` | 5 | 3 | 2 | 1,594 | 5 | 0 | 2 | 4 |
| **Total** | **65** | **38** | **27** | **12,771** | **65** | **0** | **22** | **58** |

- **Pass rate**: `65 / 65` (`100%`) `s1_v25 check` PASS (`0` errors, `0` failures).
- **Production & benchmark modules**: `38 / 38` pass with `0` warnings.
- **Test modules**: `22` files under `*/tests/*.zed` emit `58` non-fatal `W_UNCALLED_TEST_FN` advisories (zero-arg `test_*() -> bool` functions discovered automatically by `zedc test` rather than wrapped in explicit `test "..." { ... }` blocks).

---

## 2. Security, Taint, & Memory-Amplification Findings

### SEC-1 (HIGH) — Unvalidated C Identifier Injection in `cyclic_arena_c_header`
- **Location**: `src/graph/cyclic_arena_ffi.zed:475-485`
- **Detail**: `cyclic_arena_c_header(t: Utf8String) -> Utf8String` interpolates `t` verbatim into emitted C11 header code (`typedef struct <t>_arena ... static inline void <t>_free(<t>_arena_t *a)`) with zero validation that `t` matches `[A-Za-z_][A-Za-z0-9_]*`.
- **Impact**: Tainted or malformed type-name inputs containing newlines, `;`, `*/`, or preprocessor directives (`#include`) inject arbitrary C code into generated headers.
- **Remediation**: Validate `t` as a non-empty ASCII C identifier (`[A-Za-z_][A-Za-z0-9_]*`, rejecting C keywords) and return `Utf8String | #invalidIdentifier`.

### SEC-2 (HIGH) — `O(V * E)` and `O(V * str_bytes)` Memory-Amplification DoS on Untrusted `ZCG1` Arenas
- **Location**: `src/graph/cyclic_arena_ffi.zed:327-366`, `376`, `384`, `388-395`, `413-439`, `459`
- **Detail**: `decode_outs`, `decode_bls`, and `decode_str_slice` verify only that each node descriptor's slice `[off, off + len * 8)` or `[off, off + len)` lies within its section bounds `[lo, hi)`. Neither `decode_node_entry` nor `decode_body` enforces non-overlapping/sequential cursor progression or a running budget `sum(ol) <= edge_count` and `sum(str_len) <= str_bytes` before `kg_verify_invariants(g)` runs at line `459`.
- **Impact**: An untrusted `ZCG1` buffer with `live_count = V` and `edge_count = E` can alias every node's `outOff`/`outLen` to `[outOff, outOff + E*8)` (and every string field to `[strOff, strOff + strBytes)`), amplifying an `O(V + E)` wire buffer into `O(V * E)` `OutSlot` / `BacklinkSlot` allocations and `O(V * str_bytes)` UTF-8 decodes before invariant rejection.
- **Remediation**: Track running `out_cursor`, `bl_cursor`, and `decoded_edges` / `decoded_str_bytes` budgets inside `decode_body` (`413-439`) and fail closed with `#corruptArena` immediately on overlap or budget excess.

### SEC-3 (HIGH) — Silent 64-Bit-to-32-Bit Truncation in `push_le32` / `cyclic_arena_export`
- **Location**: `src/graph/cyclic_arena_ffi.zed:106-111`, `148-166`, `248-255`
- **Detail**: `push_le32(buf, v)` wraps negative values with `v + 2^32` and masks the low 32 bits without checking `-2147483648 <= v <= 2147483647`. Both wire header offsets (`out_off`, `bl_off`, `str_off`, `total_bytes`) and `GraphKey`/`GraphVal` `int` payloads are silently truncated on export.
- **Impact**: Large `int` keys/values or arenas exceeding `2 GiB` silently corrupt exported `ZCG1` payloads and fail round-trip fidelity.
- **Remediation**: Range-check `int` fields in `cyclic_arena_export` (or encode 64-bit `GraphKey`/`GraphVal` payloads in LE64) and fail closed with `#overflow` / `#oomGuard`.

### SEC-4 (MEDIUM) — Unchecked Primitive Rule Claims in `eg_verify_proof_cert`
- **Location**: `src/algo/egraph/kernels.zed:393-413` (specifically `400-401`)
- **Detail**: `eg_check_proof_step` accepts any step with `k == 1` (`Rule`) whenever `a >= 0 && b >= 0 && aux is int[1..=99]`, without checking that `(a, b)` is actually justified by rewrite rule `aux` over concrete e-node terms.
- **Impact**: The verifier checks proof-forest DAG structure (`Refl`/`Sym`/`Trans`), not soundness of primitive rewrite edges; an untrusted certificate can assert arbitrary `a == b` via a single `k = 1` step.
- **Remediation**: Document this trust boundary explicitly or bind `k == 1` steps against the e-node table / rewrite-rule witness checker.

### SEC-5 (MEDIUM) — Unbounded `O(V^2)` / `O(|G| * N)` Allocation Sizing & Integer Overflow
- **Locations**:
  - `src/graph/apsp.zed:28` (`sz = n * n`) and `206` (`sz = n * n`): no upper cap or overflow check on `n * n` before `fill_ints(sz, INF_DIST)` / `fill_bools(sz, false)`.
  - `src/algo/peg.zed:91`, `107`: `g.rule_count * (input.len + 1)` has no upper cap or overflow guard before `fill_ints(...)`.
  - `src/geom/bvh_rtree.zed:335-336`, `354`: `rtree_empty` only checks `max_entries < 4` with no upper cap; `rt_put` runs `while idx < n * n` (`354`), where extreme `max_entries` risks `n * n` overflow or quadratic DoS.
  - `src/algo/egraph/kernels.zed:304`, `337`: packed heap key `(base + c0 + c1) * stride + p` can overflow 64-bit signed `int` on deep exponential-cost DAGs (e.g., depth-60 `Add(x, x)` chain), wrapping negative and corrupting min-heap order and `packed mod stride`.
  - `src/graph/flow_match.zed:161`, `204` and `src/graph/shortest_path.zed:82`, `132`, `260`, `268` and `src/algo/fixpoint/kernels.zed:92`, `133`: unchecked `int` additions on weights/flows/heuristics near `INT64_MAX`.
  - `src/graph/centrality.zed:58`, `135`, `src/graph/centrality_flow.zed:187`, `src/geom/gjk_convex_hull.zed:197`: missing `is_fin` / range validation on `f64` parameters (`damping`, `tol`, `resolution`, `eps`); `sigma[w]` in `brandes_from_source:135` can overflow `f64` to `+Inf` on deep diamond graphs (`sv / sw -> NaN`).

---

## 3. Termination & Fuel Guard Audit

### TERM-1 (HIGH) — Unbounded Spatial-Tree Traversals & Self-Looping BVH Invariant Bypass
- **Location**: `src/geom/bvh_rtree.zed:255-270` (`bvh_scan`), `287-312` (`bvh_closest_ray_hit`), `317-332` (`bvh_validate_invariants`), `393-415` (`rtree_insert`), `449-464` (`rtree_query_aabb`), `469-489` (`rtree_validate_invariants`)
- **Detail**: None of the iterative BVH or R-Tree traversal loops carry a step/fuel guard (e.g., `steps < nodes.len`). Because `Bvh`, `BvhNode`, `RTree`, and `RTreeNode` expose public fields, a cyclic `Bvh` (e.g., node `0` with `count: 0, left: 0, right: 0` and a valid `bounds`) **passes** `bvh_validate_invariants` (`328-330`, since `aabb_contains_box(b, b)` is `true`) and then causes an infinite loop + unbounded stack growth in `bvh_query_aabb`, `bvh_query_ray`, and `bvh_closest_ray_hit`. Likewise, a cyclic `RTree` hangs `rtree_insert`, `rtree_query_aabb`, and `rtree_validate_invariants`.
- **Remediation**: Add explicit `steps < nodes.len * 2` fuel guards to all traversal loops and enforce strict parent-child index acyclicity (or visited-node counting) in `bvh_validate_invariants` and `rtree_validate_invariants`.

### TERM-2 (HIGH) — Missing Fuel Guard in Public `dominates_raw` & `compute_dominators_raw`
- **Location**: `src/algo/graph/dom.zed:17-36` (`dom_intersect`), `203-210` (`compute_dominators_raw`), `218-232` (`dominates_raw`)
- **Detail**: Public `dominates_raw(idom, a, b)` (`226-231`) guards self-loops (`p == cur`) but has no iteration cap (`steps < idom.len`). A 2-cycle `idom = [1, 0]` causes an infinite loop on `dominates_raw([1, 0], 2, 0)`. `compute_dominators_raw:206` (`while changed`) and `dom_intersect:21` also lack explicit iteration caps.
- **Remediation**: Add `steps < idom.len` in `dominates_raw` and `dom_intersect`, and `rounds <= n` in `compute_dominators_raw`.

### TERM-3 (HIGH) — Missing `cur >= 0` & Fuel Guard in `cycle_reconstruct`
- **Location**: `src/algo/graph/cycle.zed:87-93` (`cycle_reconstruct`)
- **Detail**: `while cur != start;` walks `cur' = get_int_in_bounds(parent, cur, -1);` without checking `cur >= 0` or `steps < parent.len`. If `parent` ever fails to reach `start`, `cur` sticks at `-1` forever with unbounded `path.push(-1)`.
- **Remediation**: Guard with `while cur >= 0 && cur != start && path.len <= parent.len;` (matching `src/graph/shortest_path.zed:39`).

### TERM-4 (MEDIUM) — `eg_next_pow2` Signed-Overflow Infinite Loop
- **Location**: `src/algo/egraph/kernels.zed:22-26`
- **Detail**: `while p < n; p' = p * 2;` has no upper bound on `p`. For `n > 2^62`, `p * 2` wraps to negative `int64`, where `p < n` remains `true` indefinitely.
- **Remediation**: Cap `p` (e.g., `while p < n && p < 4611686018427387904`) and clamp `max_nodes` in `eg_new`.

### TERM-5 (MEDIUM) — `utvpi_int_feasible_raw` Ignores `max_rounds` in `utvpi_sssp` Passes
- **Location**: `src/algo/fixpoint/kernels.zed:112-148` (`utvpi_sssp`), `154-181` (`utvpi_int_feasible_raw`)
- **Detail**: `utvpi_int_feasible_raw` passes `max_rounds` to `utvpi_bellman_ford_raw` (`156`), then runs `2 * (n div 2)` calls to `utvpi_sssp` (`167-168`), each looping `while round < n && changed` (`122`) without honoring `max_rounds`.
- **Remediation**: Thread remaining fuel budget through `utvpi_sssp` and return `#fuelExhausted` when exceeded.

### TERM-6 (MEDIUM) — Unbounded Loop Guards in Public/Core Graph & Wave Kernels
- **Locations**:
  - `src/algo/incremental/wave.zed:209-233` (`inc_run_wave_raw`, public): `while hn.len > 0` has no fuel cap; an out-of-bounds target `w >= seen_epoch.len` causes `inc_get_i(qse, w, 0)` to always read `0 != next_epoch` while `inc_set_i` is a no-op, permitting repeated re-enqueues on malformed CSR inputs.
  - `src/graph/flow_match.zed:108`, `181`, `192`, `351`, `414`: Dinic (`dinic_max_flow`, `dinic_augment_one`) and Hopcroft-Karp (`hopcroft_karp`, `hk_dfs_augment`) rely solely on graph invariants with no explicit phase/step fuel caps.
  - `src/graph/shortest_path.zed:237` (`astar`): `while !heap_is_empty(hp) && !found` has no step cap against inconsistent/adversarial heuristics.
  - `src/graph/traversal.zed:118` (`bfs_shortest_path`): `while cur != INVALID_IDX` omits the `steps <= n` guard present in `shortest_path.zed:39`.
  - `src/algo/graph/scc.zed:314` (`bourdoncle_wto_raw`): `while work_n.len > 0` has no explicit fuel cap (good: `src/algo/peg/vm.zed:230-231` and `src/geom/gjk_convex_hull.zed:304, 426` already have strong explicit fuel/iteration caps!).

---

## 4. Perceus RC & Allocation Hotspots

### RC-1 (HIGH) — `geom_popi` Uses `xs.slice(0, xs.len - 1)` Instead of `xs.pop()` (O(depth) Copy per Pop)
- **Location**: `src/geom/bvh_rtree_math.zed:44`; called in `src/geom/bvh_rtree.zed:226`, `269`, `293`, `456`, `463`, `485`
- **Detail**: `geom_popi(xs)` allocates a new array slice on every stack pop instead of `RC == 1` in-place `xs.pop()`. In `rtree_query_aabb` (`456`, `463`), `geom_popi(stk)` is even invoked **twice** when `!nd.is_leaf && !ok`. This contradicts the module header claim of `"zero-allocation slab ray queries"` (`bvh_rtree.zed:4`).
- **Remediation**: Replace `xs.slice(0, xs.len - 1)` with `match xs.pop() { (rest, _) -> rest, #empty -> [] }` (as done in `gjk_convex_hull.zed:37`) and pop `stk` once per iteration before branching.

### RC-2 (HIGH) — `O(H^2)` CoW-Clone of `hits` in `rtree_query_aabb`
- **Location**: `src/geom/bvh_rtree.zed:456`, `462`
- **Detail**: `hits` is passed into the inner loop (`initial .acc = if nd.is_leaf then hits else geom_popi(stk)` at `456`) while ALSO remaining live after the inner loop (`hits' = if ok && nd.is_leaf then m else hits` at `462`). Because `hits` has `RC >= 2` entering the inner loop, every `.push()` on a matching leaf CoW-clones the entire `hits` array, turning `H` hits into `O(H^2)` allocation.
- **Remediation**: Branch on `ok && nd.is_leaf` outside the inner loop so `hits` is moved with `RC == 1` only when mutating `hits`.

### RC-3 (HIGH) — `O(|G| * N * K)` CoW-Clone of `memo` in `peg_parse_left_rec`
- **Location**: `src/algo/peg.zed:108-112`, `126-139`
- **Detail**: `memo0` / `memo` is passed into `peg_parse_packrat_raw(..., memo)` while ALSO captured in the `#invalidRule` and `#cycleDetected` fallback arms (`109-110`, `136-137`). Keeping `memo` live across the call raises `RC > 1`, forcing a full `O(|G| * N)` CoW clone of the Packrat memo table on the first `peg_set` of every seed-growth iteration (violating the `O(|G| * N)` single-memo guarantee in `peg.zed:105`).
- **Remediation**: Return `[]` in the `#invalidRule`/`#cycleDetected` arms (which immediately set `active' = false` and terminate) so `memo` is uniquely owned (`RC == 1`) inside `peg_parse_packrat_raw`.

### RC-4 (HIGH) — Per-Source `O(V)` Scratch Reallocation in `betweenness_centrality` & `closeness_centrality`
- **Location**: `src/graph/centrality.zed:78-82`, `119`, `155`, `179`
- **Detail**: `brandes_from_source` allocates 4 fresh `O(V)` arrays (`dist`, `sigma`, `q`, `delta`) per source `s` (`4 * V` allocations, `O(V^2)` bytes); `closeness_centrality` invokes `bfs(g, u)` per vertex (`3 * V` allocations).
- **Remediation**: Pre-allocate reusable `dist`/`sigma`/`delta`/`q` buffers once in `betweenness_centrality` and reset only touched vertices via `q` in `O(|reachable|)`.

### RC-5 (MEDIUM) — Unnecessary Array Slices & Rebuilds Inside Hot Loops
- **Locations**:
  - `src/algo/graph/cycle.zed:33`: `cycle_find_smallest_start` calls `scc_slice_nodes(...)` (`comp_nodes.slice(lo, hi)`) on every vertex `u` solely to check `cnodes.len > 1`; replacing with `(comp_offsets[cid + 1] - comp_offsets[cid]) > 1` eliminates `O(V)` slice allocations.
  - `src/graph/scc_topo.zed:46`, `52`: `scc_condensation` allocates a `scc_slice_nodes` slice and a fresh `touched: [int]` per SCC instead of indexing `comp_nodes[lo..hi]` directly.
  - `src/algo/graph/scc.zed:244-250`: `wto_push_sccs` slices `comp_nodes` via `scc_slice_nodes` and immediately copies it again into `cg`.
  - `src/geom/gjk_convex_hull.zed:378-396`: `add_edge` rebuilds both `nu` and `nv` from scratch in `O(|E|)` on every twin-edge cancellation inside `epa_core:449-451` (`O(F * E)` allocations per EPA expansion).
  - `src/geom/bvh_rtree.zed:147-154`, `187-206`: `bvh_partition_sah` allocates fresh `ls`/`rs` arrays on every internal node split (`O(N log N)` pushes) instead of in-place partition on `ord`.
  - `src/graph/centrality_flow.zed:68` & `src/graph/community.zed:78`: `louvain_tally_neighbors` and `pick_best_label` allocate a fresh `touched: [int]` per vertex per pass.
  - `src/algo/egraph/kernels.zed:103` & `src/algo/egraph.zed:252-253`: `eg_rebuild_pass_raw` and `eg_saturate_bounded` allocate fresh `fill_ints` tables on every pass/round.

### RC-6 (MEDIUM) — Non-Destructured Tuple Indexing Holding Transient `RC > 1` References
- **Locations**:
  - `src/algo/diff_patch/kernels.zed:131-137` (`seeded = dp_seed_impact_bfs(...)`; `q = seeded[2]; .v = seeded[1]`)
  - `src/algo/graph/topo.zed:103-109` (`popped = heap_pop(hp); .h_acc = popped[0]`)
  - `src/graph/flow_match.zed:193-196`, `426-429` (`aug = dinic_augment_one(...)`, `res = hk_dfs_augment(...)`)
  - `src/graph/shortest_path.zed:65-68`, `165-169`, `190-194`, `238-241`
  - `src/graph/mst.zed:99-102`, `166-170`, `198-201`
  - `src/graph/scc_topo.zed:144-150`, `src/graph/heap.zed:97-102`, `src/graph/connectivity.zed:155-158`, `177-183`, `326-344`, `365-373`
  - `src/algo/fixpoint/kernels.zed:275`, `290-302`, `src/algo/incremental/wave.zed:180-182`, `217-229`, `src/algo/graph/dom.zed:167-180`, `207-209`, `src/algo/graph/scc.zed:123-128`, `320-355`
- **Detail**: Unlike `src/algo/egraph/kernels.zed:329` (which explicitly destructures `(par_off, par_nodes, r0s, r1s, rem0) = ...` to drop the tuple reference so mutable arrays maintain `RC == 1`), these loops bind the returned tuple to a local variable and project fields via `t[0]`, `t[1]`, etc. Whenever the tuple binding remains live across subsequent `.set`/`.push` calls, Perceus must preserve the tuple's reference and CoW-clone the array.
- **Remediation**: Destructure returned tuples immediately (`(a, b, ...) = call(...)`) before mutating any returned array.

---

## 5. Additional Correctness Note

- **`src/algo/egraph.zed:216-219` (`eg_apply_ring_rules`)**: Constant-map lookups index `cmap_has` and `cmap_vals` by raw child `c0`/`c1` rather than canonicalized `r0`/`r1` (`uf_find_root(g.uf, c0)`), which can miss newly merged constant classes within the same saturation sweep (`264-273`).

---

## 6. Hygiene & Verification Checklist

- `s1_v25 check` pass/fail: `65 / 65` PASS (`0` FAIL), `38 / 38` production/bench modules `0` warnings.
- `PortCaps = []` preserved across all audited pure library modules.
- Strict disjoint ownership: only `docs/v091_audits/w223_09_libzed_graph_algo_geom_audit.md` created in `zedc` (`0` `libzed` edits, `0` other `zedc` edits).
