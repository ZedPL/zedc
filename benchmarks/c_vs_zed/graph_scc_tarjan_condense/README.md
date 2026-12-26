# `graph_scc_tarjan_condense` — Iterative Tarjan SCC + Condensation DAG Topo-Sort (C99 vs Pure Zed)

Deterministic non-recursive iterative Tarjan Strongly Connected Components (SCC) and `O(N + M)` condensation DAG topological sort + longest weighted path DP benchmark over 16,384-node, 98,304-edge directed CSR graphs, comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with 100% bit-exact output parity and zero memory leaks under strict RC verification.

## Algorithm & Graph Workload
- **Deterministic CSR Graph (`N = 16,384`, `M = 98,304`)**:
  - Partitioned into `512` clusters of `32` vertices grouped into `32` macro-tiers (`16` clusters / `512` vertices per macro-tier), with non-uniform out-degrees `(8, 6, 6, 4)` averaging exactly `6.0` edges/node (`98,304` edges total) driven by a 31-bit LCG (`seed_i = (135792468 + i * 2654435761) & 0x7fffffff`).
  - Mixes 4 cluster archetypes (full 32-node cycle + dense intra-cluster edges, dual 16-node sub-cycles, sparse random intra-cluster edges, and singleton/bridge clusters) with forward inter-cluster DAG arcs (`span <= 24` clusters) and controlled intra-macro backward feedback arcs, yielding rich multi-cluster SCCs (up to `495` nodes) alongside thousands of singletons and deep condensation DAGs.
- **Iterative Tarjan SCC (Non-Recursive)**:
  - Explicit DFS call stacks (`dfs_node`, `dfs_edge`) and Tarjan component stack (`tstack`, `on_stack`, `disc`, `low`) execute in a single flat loop with zero recursion, partitioning all `16,384` vertices into exact SCCs (`comp_id`, `comp_size`, `max_scc`, `singletons`).
- **Condensation DAG Construction (`O(N + M)`)**:
  - Groups original vertices by `comp_id` via prefix-sum CSR component buckets (`comp_ptr`, `comp_nodes`) and deduplicates inter-component arcs in linear time using a per-component timestamp array (`seen[c2] != ci`), building `dag_row`, `dag_col`, and `in_deg` without hash tables.
- **Kahn's Topological Sort + Longest Weighted Path DP + Invariant Verification**:
  - Runs deterministic Kahn BFS over the condensation DAG, computing both maximum DAG edge depth (`dp_depth`) and maximum original-vertex weight along any directed path (`dp_nodes`).
  - Verifies `topo_cnt == num_scc`, `sum(comp_size) == N`, and `topo_pos[c] < topo_pos[c2]` for every condensation DAG edge, then folds all metrics plus sampled `comp_id`, `comp_size`, and `topo_order` entries into an overflow-free split-32 64-bit FNV-1a checksum.

## Workload Scales & Expected Checksums

| Scale | CLI Arg | Instances | Total Nodes | Total Edges | Total SCCs | `max_scc` | Condensation Edges | `dag_check` | Expected Checksum (`fnv64=`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | --- |
| `1x` (default) | `1` | 16 | 262,144 | 1,572,864 | 84,548 | 495 | 664,533 | `16/16` | `7120fdaec66baa3a` |
| `4x` | `4` | 64 | 1,048,576 | 6,291,456 | 338,565 | 495 | 2,655,661 | `64/64` | `a328d61e1f40f10d` |
| `8x` | `8` | 128 | 2,097,152 | 12,582,912 | 676,498 | 495 | 5,309,835 | `128/128` | `deb7b6643b3748d7` |

## Build & Verify
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/graph_scc_tarjan_condense/graph_scc_tarjan_condense.c \
    -o /tmp/tarjan_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/graph_scc_tarjan_condense/graph_scc_tarjan_condense.zed
/tmp/zedc check benchmarks/c_vs_zed/graph_scc_tarjan_condense/graph_scc_tarjan_condense.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/graph_scc_tarjan_condense/graph_scc_tarjan_condense.zed /tmp/tarjan_zed.o
gcc -no-pie /tmp/tarjan_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/tarjan_zed -lpthread -ldl -lm

# Bit-exact parity & strict zero-leak verification
/tmp/tarjan_c 1 > /tmp/c_1x.out
/tmp/tarjan_zed 1 > /tmp/zed_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/tarjan_zed 1 > /tmp/zed_strict_1x.out
diff -u /tmp/c_1x.out /tmp/zed_1x.out
diff -u /tmp/c_1x.out /tmp/zed_strict_1x.out

/tmp/tarjan_c 8 > /tmp/c_8x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/tarjan_zed 8 > /tmp/zed_strict_8x.out
diff -u /tmp/c_8x.out /tmp/zed_strict_8x.out
```

## Measured Performance (x86_64 Linux, median of 7 runs)

| Scale | Instances (`16,384` nodes / `98,304` edges each) | C99 (`-O3 -ffp-contract=off`) | Pure Zed (`stage2_o3`) | Ratio (Zed / C99) |
| --- | ---: | ---: | ---: | ---: |
| `1x` | 16 | 34.03 ms | 93.22 ms | 2.74x |
| `4x` | 64 | 133.06 ms | 371.17 ms | 2.79x |
| `8x` | 128 | 265.13 ms | 740.90 ms | 2.79x |
