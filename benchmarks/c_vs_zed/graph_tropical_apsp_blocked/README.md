# `graph_tropical_apsp_blocked` — Cache-Blocked Tropical Semiring `(min, +)` APSP

Cache-blocked 3-phase Floyd-Warshall / blocked Kleene-closure All-Pairs Shortest Paths (APSP) benchmark over deterministic dense strongly connected directed graphs in strict C99 and pure Zed (`PortCaps = []`).

## Algorithm

Each `192 x 192` dense distance matrix (`36,864` `int64` entries) is partitioned into a `6 x 6` grid of `32 x 32` L1 tiles (`8 KiB` per tile). For each pivot block `bk in 0..<6`:

1. **Phase 1 (Diagonal Pivot Closure):** Self-close `D[bk, bk] = D[bk, bk]*` via `(min, +)` relaxation (`k-i-j` order).
2. **Phase 2 (Pivot Row & Column Panels):** Update row panels `D[bk, bj]` (`bj != bk`) and column panels `D[bi, bk]` (`bi != bk`) against the closed diagonal tile (`k-i-j` order).
3. **Phase 3 (Trailing Min-Plus GEMM):** Update all off-diagonal tiles `D[bi, bj]` (`bi != bk`, `bj != bk`) via `D[bi, bj] = min(D[bi, bj], D[bi, bk] (+) D[bk, bj])` in unit-stride `i-k-j` order.

After closure, every graph is verified for zero diagonal, finite reachability, edge dominance (`D[i, j] <= W[i, j]`), and multi-pivot triangle inequality across 8 deterministic pivots. All `36,864` shortest-path entries and telemetry fields are folded into a split-32 64-bit FNV-1a checksum.

## Input Sizes & Workload Scales

- Graph size: `N = 192` nodes (`36,864` matrix entries per graph), tile size `B = 32` (`6 x 6` tiles), `7,077,888` tropical `(min, +)` ops per graph.
- Graph topology (deterministic LCG, `seed = 1337 + iter * 7919`): directed ring spine + reverse 3-hop chords, 12 dense 16-node clusters, and `12 * N = 2,304` cross-cluster bridges with strictly positive edge weights.
- Supported workload scales: `--scale 1` (`1x`, 1 graph, `7,077,888` ops) and `--scale 4` (`4x`, 4 graphs, `28,311,552` ops).

## Expected Output & Exact Checksums

Both C99 (`gcc -std=c99 -O3 -ffp-contract=off -march=native -lm`) and pure Zed (`PortCaps = []`, including strict zero-leak mode `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`) emit identical stdout:

- **`1x` (`--scale 1`):**
  ```text
  graph_tropical_apsp_blocked scale=1 n=192 block=32 graphs=1 edges=1517 ops=7077888 updates=211953 dist_sum=872672 diam=45 ok=1 checksum=c6287885d738cfaf
  ```
- **`4x` (`--scale 4`):**
  ```text
  graph_tropical_apsp_blocked scale=4 n=192 block=32 graphs=4 edges=6065 ops=28311552 updates=920148 dist_sum=3680356 diam=50 ok=1 checksum=34c13b26d37beea6
  ```
