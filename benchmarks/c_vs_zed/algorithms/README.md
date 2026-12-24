# C99 (`-O3`) vs Pure-Zed Algorithmic Benchmark Suite (Track 5)

Three deterministic, bit-for-bit parity-verified algorithmic benchmark pairs comparing C99 (`gcc -std=c99 -O3`) against pure-Zed native AOT (`emit-obj` + `rt_shim.c` with zero `-lm` and `ZED_S1_VERIFY_LIVE_ZERO=1` Perceus zero-leak verification):

1. **`graph_bench.c` + `graph_bench.zed`**
   - Binary-heap Dijkstra SSSP on deterministic sparse (`V=2000, E=14000`) and dense (`V=256, E=16640`) weighted directed graphs.
   - Iterative Tarjan SCC on a clustered directed graph (`V=2000`) verifying exact component count and squared-size checksum.
   - Dinic Max-Flow (`V=400`, layered capacitated network) with BFS level graph and DFS current-arc blocking flow.
2. **`btree_dbsp.c` + `btree_dbsp.zed`**
   - Order-16 B-Tree (`MAX_KEYS=15`, `MAX_CHILDREN=16`): 8,192 inserts, 8,192 point lookups, and 64 range scans (`[lo, lo+512]`), stressing Perceus `RC=1` in-place array reuse vs in-place C mutation.
   - Streaming DBSP incremental bilinear Z-set equi-join (`d(A |><| B) = dA |><| B + A' |><| dB`) over 256 streaming update waves (insertions `+1` and retractions `-1`), verified against full batch recomputation (`exact=1`).
3. **`fft_lu.c` + `fft_lu.zed`**
   - Iterative Cooley-Tukey radix-2 FFT for `N = 4096, 16384, 65536` with Parseval energy conservation check (`< 1e-11`).
   - Partial-pivoting LU decomposition and linear solve (`Ax = b`, `M = 128`) verifying infinity-norm residual `< 1e-11` (`~4.885e-15`).

## Build & Verify

Compile `rt_shim.o` (zero `-lm`, zero warnings):
```sh
gcc -O2 -Wall -Wextra -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
```

Compile and run a C99 reference binary:
```sh
gcc -std=c99 -O3 -Wall -Wextra -Werror benchmarks/c_vs_zed/algorithms/graph_bench.c -o /tmp/graph_bench_c
/tmp/graph_bench_c
```
(Add `-lm` for `fft_lu.c`.)

Compile and run the pure-Zed counterpart with Perceus zero-leak verification:
```sh
stage2_full emit-obj benchmarks/c_vs_zed/algorithms/graph_bench.zed /tmp/graph_bench.o
gcc -O2 /tmp/graph_bench.o /tmp/rt_shim.o /tmp/main_shim.c -o /tmp/graph_bench_zed
ZED_S1_VERIFY_LIVE_ZERO=1 /tmp/graph_bench_zed
```
