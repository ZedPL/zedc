# Dinic's Blocking-Flow Maximum Flow (`graph_dinic_maxflow`)

Deterministic Dinic's maximum-flow and residual S-T min-cut verification benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic pure Zed (`PortCaps = []`, `stage2_o3` native AOT) with 100% bit-exact deterministic output parity and strict Perceus zero-leak verification.

## Workload Architecture

Deterministic workload (fixed LCG schedule `seed0 = (135792468 + idx * 2654435761) & 0x7fffffff`, zero external inputs) parameterized by integer CLI `scale` (default `1`, `16` graph instances per scale unit):

- **512-Node, 8,192-Edge Layered Capacitated Residual Network**:
  - **Vertices (`N = 512`)**: Source `s = 0`, sink `t = 511`, and `15` intermediate layers of `34` nodes (`2 + 15 * 34 = 512`).
  - **Directed Edges (`M = 8,192`, `16,384` paired forward/reverse half-edges `(2*k, 2*k+1)`)**:
    - Source fan-out (`34` arcs) and sink fan-in (`34` arcs)
    - Intra-layer ring arcs (`15 * 34 = 510` arcs)
    - Forward adjacent-layer arcs (`L -> L+1`): 2 structured + 10 LCG-sampled per node (`14 * 34 * 12 = 5,712` arcs)
    - Skip-layer arcs (`L -> L+2`): 3 per node (`13 * 34 * 3 = 1,326` arcs)
    - Backward feedback arcs (`L -> L-1`): 1 per node (`14 * 34 = 476` arcs)
    - Long-range skip arcs (`L -> L+3`): `100` arcs
- **Phase 1 — BFS Level Graph**: Builds shortest-path residual level distances from `s` via an array-backed FIFO queue; terminates when `t` is unreachable.
- **Phase 2 — Iterative Current-Arc DFS Blocking Flow**: Maintains an explicit path stack (`stk_u`, `stk_e`, `stk_b`) and per-vertex current-arc pointer (`ptr`), pushing bottleneck flow along augmenting paths, retreating to the earliest saturated edge, and pruning dead-end vertices (`lvl[u] = -1`).
- **Phase 3 — Residual S-T Min-Cut & Flow Conservation Verification**: Re-runs BFS on the final residual graph to partition reachable `S` vs unreachable `T`, verifying non-negative capacities, zero residual forward capacity across `(S, T)`, zero reverse residual across `(T, S)`, exact flow conservation at every vertex, and `cut_cap == max_flow`.
- **Phase 4 — Deterministic Checksum**: Folds per-instance `max_flow`, `cut_cap`, `phases`, `paths`, `cut_edges`, `s_nodes`, `ok`, and strided residual capacities (`e += 8`) into a split-32 64-bit FNV-1a digest.

## Input Sizes & Exact Expected Output

| Scale | Instances | Total Nodes | Total Edges | Total Max Flow | Cut Check | BFS Phases | Aug Paths | Expected `fnv64` |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :--- |
| `1x` (default) | 16 | 8,192 | 131,072 | 52,116 | `16/16` | 52 | 16,833 | `dbe486776881ace5` |
| `8x` | 128 | 65,536 | 1,048,576 | 420,999 | `128/128` | 446 | 136,524 | `d72fd60c065215dd` |

Exact stdout lines:

```text
graph_dinic_maxflow scale=1 instances=16 nodes=8192 edges=131072 total_max_flow=52116 total_cut_cap=52116 min_cut_s_nodes=3585 cut_edges=551 cut_check=16/16 bfs_phases=52 aug_paths=16833 fnv64=dbe486776881ace5
graph_dinic_maxflow scale=8 instances=128 nodes=65536 edges=1048576 total_max_flow=420999 total_cut_cap=420999 min_cut_s_nodes=31746 cut_edges=4366 cut_check=128/128 bfs_phases=446 aug_paths=136524 fnv64=d72fd60c065215dd
```

## Measured Performance (7-Run Median)

| Scale | C99 (`gcc -O3 -ffp-contract=off -lm`) | Pure Zed (`stage2_o3` AOT) | Zed / C99 Ratio |
| :--- | ---: | ---: | ---: |
| `1x` | 13.49 ms | 40.10 ms | 2.97x |
| `8x` | 99.41 ms | 378.40 ms | 3.81x |

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    graph_dinic_maxflow.c -o /tmp/dinic_c -lm

# Pure Zed (stage2_o3)
/tmp/zedc fmt --check graph_dinic_maxflow.zed
/tmp/zedc check graph_dinic_maxflow.zed
/tmp/zedc emit-obj graph_dinic_maxflow.zed /tmp/dinic_zed.o
gcc -no-pie /tmp/dinic_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/dinic_zed

# Bit-exact parity + strict zero-leak verification (1x and 8x)
for s in 1 8; do
  /tmp/dinic_c "$s" > /tmp/c_out.txt
  /tmp/dinic_zed "$s" > /tmp/zed_out.txt
  diff -u /tmp/c_out.txt /tmp/zed_out.txt
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/dinic_zed "$s" > /tmp/zed_strict.txt
  diff -u /tmp/c_out.txt /tmp/zed_strict.txt
done
```
