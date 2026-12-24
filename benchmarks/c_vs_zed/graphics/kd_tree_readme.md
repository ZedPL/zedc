# 3D KD-Tree Build & Priority-Bounded k=8 Nearest-Neighbor Queries (`kd_tree`)

Deterministic C99 (`-O3 -march=native -ffp-contract=off`) vs. 100% Pure-Zed (`PortCaps = []`) spatial indexing benchmark implementing balanced median-split 3D KD-Tree construction and priority-bounded `k = 8` nearest-neighbor batch queries.

## Algorithm Description

1. **Deterministic 3D Point Cloud**:
   - Generates `N = 1024 * scale` 3D points in `[-100.0, 100.0]^3` using a 31-bit LCG (`s' = (s * 1103515245 + 12345) & 0x7fffffff`, `u = ((s >> 6) & 0xffff) / 65536.0`, seed `135792468`).
   - Coordinates are exact dyadic rationals in IEEE-754 binary64, eliminating rounding ambiguity across compilers.
2. **Median-Split 3D KD-Tree Construction**:
   - Builds a balanced point-storing KD-Tree (`node_count == N`, depth `ceil(log2(N + 1))`) iteratively with an explicit stack (`STACK_CAP = 64`) and cyclic split axes (`axis = depth % 3`).
   - Selects the exact median at each node via iterative Quickselect (`nth_element`) with median-of-3 pivot selection and a strict lexicographical `(coord, pt_id)` total order.
   - Stores node metadata in flat Structure-of-Arrays (SoA) buffers (`pt_id`, `nx`, `ny`, `nz`, `axis`, `left`, `right`) for cache-friendly traversal and Perceus `RC=1` in-place mutation.
3. **Priority-Bounded `k = 8` Nearest-Neighbor Queries**:
   - Generates `Q = 256 * scale` 3D query points in `[-100.0, 100.0]^3` (seed `987654321`).
   - Maintains a reusable fixed-size `K_NN = 8` binary max-heap (`hd2[8]`, `hid[8]`) initialized to `(1.0e30, 2147483647)` per query, ordered by `(d2, pt_id)`.
   - Traverses the KD-Tree iteratively with an explicit `(node_id, lower_bound_d2)` stack, visiting the near subtree first and pruning any far subtree whose splitting-plane squared distance exceeds the current 8th-best bound (`plane_d2 > hd2[0]` at push time and `lb > hd2[0]` at pop time).
   - Sorts the 8 nearest neighbors into canonical ascending `(d2, pt_id)` order after each query and updates:
     - `id_sum`: exact 64-bit sum of all `Q * 8` neighbor IDs.
     - `d2_chk_e6`: rounded scaled sum `round_i64(sum(d2) * 1.0e6)`.
     - `fnv64`: 64-bit FNV-1a digest (`offset = 0xcbf29ce484222325`, `prime = 0x100000001b3`) over every `(pt_id, round_i64(d2 * 1.0e6))` pair.

## Scaling Parameters (`1x` & `8x`)

| Scale | CLI Arg | Points (`n_pts`) | KD-Tree Nodes | Queries (`n_queries`) | `k` | Total Neighbor Results |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `1x` (default) | `1` | `1,024` | `1,024` | `256` | `8` | `2,048` |
| `8x` | `8` | `8,192` | `8,192` | `2,048` | `8` | `16,384` |

## Build & Verification

```sh
# 1. C99 reference (zero warnings, no -lm required)
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/graphics/kd_tree.c -o /tmp/kd_tree_c

# 2. Pure-Zed native AOT via emit-obj + rt_shim.c
zedc check benchmarks/c_vs_zed/graphics/kd_tree.zed
zedc emit-obj benchmarks/c_vs_zed/graphics/kd_tree.zed /tmp/kd_tree.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c \
    zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -O2 -no-pie /tmp/kd_tree.o /tmp/rt_shim.o /tmp/main_shim.c -o /tmp/kd_tree_zed -lm

# 3. Verify bit-exact parity and zero Perceus RC leaks at 1x and 8x
/tmp/kd_tree_c 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/kd_tree_zed 1
/tmp/kd_tree_c 8
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/kd_tree_zed 8
```

## Checksum & SHA-256 Parity Log

Both C99 and Pure-Zed (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, 0 RC leaks, 0 traps) produce bit-identical stdout, 64-bit FNV-1a digests, and SHA-256 hashes at both scales (additionally cross-checked against an exact brute-force `k = 8` oracle at `1x`):

### `1x` (`scale=1`: 1,024 pts, 256 queries, k=8)
```text
bench=kd_tree scale=1 n_pts=1024 nodes=1024 queries=256 k=8
result id_sum=1039366 d2_chk_e6=904370173421 fnv64=2b8758def9ca096d
```
- **C99 stdout SHA-256**: `7f01e056a03a68ecb1bee4ae97d155c9b645e480ef4d83570857872a6d747be3`
- **Pure-Zed stdout SHA-256**: `7f01e056a03a68ecb1bee4ae97d155c9b645e480ef4d83570857872a6d747be3`
- **Brute-Force Oracle (`1x`)**: `id_sum=1039366 d2_chk_e6=904370173421 fnv64=2b8758def9ca096d` (exact match)

### `8x` (`scale=8`: 8,192 pts, 2,048 queries, k=8)
```text
bench=kd_tree scale=8 n_pts=8192 nodes=8192 queries=2048 k=8
result id_sum=67427167 d2_chk_e6=1692215496758 fnv64=19ce453e793a9895
```
- **C99 stdout SHA-256**: `c44d63c148d7e2f47a1f3e814f2b6b1509914a56b36176f1d9505e04584ae9e2`
- **Pure-Zed stdout SHA-256**: `c44d63c148d7e2f47a1f3e814f2b6b1509914a56b36176f1d9505e04584ae9e2`
