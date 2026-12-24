# 2D Grid A* Pathfinding Benchmark (`astar_jps`)

Deterministic, bit-identical C99 (`-O3 -march=native -ffp-contract=off`) vs Pure-Zed (`PortCaps = []`) benchmark implementing 8-connected 2D grid A* shortest-path search with a binary min-heap open set, admissible integer octile heuristic, corner-cutting prevention, and multi-query batch pathfinding.

## Algorithm Overview

- **Deterministic Obstacle Maze (`build_maze`)**: Constructs a `W x W` 2D grid (`0` = walkable, `1` = wall) with a solid 1-cell outer border, interior room baffle walls spaced every 8 cells with guaranteed 2-cell doorways (`mod 7 < 2`) in every room wall segment, 1-cell room-perimeter corridors, and ~18% LCG-generated interior obstacles (`LCG: (s * 1103515245 + 12345) mod 2147483647`).
- **8-Connected Movement & Octile Heuristic**:
  - Cardinal step cost = `1000` (`1.000`), diagonal step cost = `1414` (`sqrt(2) ≈ 1.414`, strictly admissible).
  - Diagonal moves forbid corner-cutting: `(x, y) -> (x + dx, y + dy)` requires both `(x + dx, y)` and `(x, y + dy)` to be walkable.
  - Octile heuristic: `h(x, y, gx, gy) = 1000 * max(|x - gx|, |y - gy|) + 414 * min(|x - gx|, |y - gy|)`.
- **Binary Min-Heap with Total-Order Packed Keys**:
  - Open-set entries pack `(f << 36) | (h << 16) | node_id` into a single signed 64-bit integer (`< 2^61`), enforcing a strict total order (`f` ascending, then `h` ascending / `g` descending, then `node_id` ascending) with single-comparison sifts and Perceus `RC=1` in-place array updates in Pure-Zed.
- **64-Bit FNV-1a Path-Hash Checksum**:
  - Every query reconstructs the shortest path from `dst` back to `src`, feeding each visited `node_id` plus `(found, path_cost, path_steps, expanded)` into 64-bit FNV-1a (`offset = 0xcbf29ce484222325`, `prime = 0x100000001b3`). Pure-Zed computes exact 64-bit FNV-1a via overflow-free `(hi, lo)` 32-bit halves (`x * 435 + (x << 40) mod 2^64`).

## Input Parameters (`1x` and `8x` Scales)

CLI argument: `argv[1]` = scale factor (default `1`).

| Scale | CLI Arg | Grid Size | Cells (`N`) | Queries | Work Units (`N * Q`) | Scale Factor |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `1x` | `1` | `64 x 64` | `4,096` | `8` | `32,768` | `1.0x` |
| `8x` | `8` | `128 x 128` | `16,384` | `16` | `262,144` | `8.0x` |

Queries alternate across all four opposite-quadrant pairs (`TL->BR`, `BL->TR`, `TR->BL`, `BR->TL`) using deterministic LCG-selected room-perimeter endpoints, guaranteeing 100% reachability (`found == queries`).

## Build & Verification

```sh
# 1. C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/algorithms/astar_jps.c -o /tmp/astar_jps_c

# 2. Pure-Zed native AOT (emit-obj + rt_shim.c + argv entry shim)
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c \
    zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
zedc emit-obj benchmarks/c_vs_zed/algorithms/astar_jps.zed /tmp/astar_jps.o
gcc -O3 -march=native -no-pie -fno-strict-aliasing \
    /tmp/main_shim.c /tmp/rt_shim.o /tmp/astar_jps.o -o /tmp/astar_jps_zed -lm

# 3. Run & verify exact parity + Perceus zero-leak enforcement
/tmp/astar_jps_c 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/astar_jps_zed 1
/tmp/astar_jps_c 8
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/astar_jps_zed 8
```

## Parity & Verification Log

| Scale | Grid / Queries | Found | Path Cost | Path Steps | Expanded Nodes | 64-bit FNV-1a (`fnv64`) | Stdout SHA-256 (C99 == Pure-Zed) |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `1x` | `64x64` / `8` | `8/8` | `470788` | `412` | `4095` | `fd937f7677d565a6` | `6d9fbd72af55078f874e8f0698581152187ad95d764a02478de60bf8d7f85fc5` |
| `8x` | `128x128` / `16` | `16/16` | `1732962` | `1533` | `29656` | `fac303f7b56b3ba8` | `6c23f084b4d4299789365d80345d743621cbdca8e272ea7899d42e0104b749dc` |

- **Zero-leak / strict runtime**: Both `1x` and `8x` pass `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` with exit code `0`, `0` RC leaks, and `0` traps.
- **Core-0 median wall-clock (`taskset -c 0`, 7 samples, 2 warmups)**:
  - `1x`: C99 `2.901 ms` vs Pure-Zed `6.091 ms` (`2.10x`)
  - `8x`: C99 `5.973 ms` vs Pure-Zed `37.075 ms` (`6.21x`; Pure-Zed `1x -> 8x` scaling = `6.09x`)
- **Pure-Zed Hygiene**: `402` LOC (`<= 500`), max `110` cols (`<= 110`), max `56` LOC/fn (`<= 80`), `PortCaps = []`, `0` fmt drift.
