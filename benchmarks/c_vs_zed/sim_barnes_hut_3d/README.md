# `sim_barnes_hut_3d` — 3D Barnes-Hut Octree N-Body Gravity Simulation (C99 vs Pure Zed)

Deterministic 3D Barnes-Hut octree gravitational N-body simulation comparing strict C99 (`-O3 -ffp-contract=off -march=native`) against idiomatic Pure Zed (`PortCaps = []`) with 100% bit-exact output parity.

## Algorithm & Physics
- **Initial condition**: Deterministic dual-cluster 512-body grazing collision (two 256-body 3D Plummer-like clusters with rotational spin, LCG seed `20261226`).
- **Octree build**: Iterative flat-array 3D octree (`MAX_NODES = 4096`, `MAX_DEPTH = 24`) over the dynamic bounding cube at every timestep.
- **Center-of-mass aggregation**: Bottom-up monopole pass computing total mass and center of mass `(com_x, com_y, com_z)` for every internal node.
- **Force evaluation**: Explicit-stack Barnes-Hut MAC traversal with opening angle `theta = 0.5` (`theta^2 = 0.25`) and Plummer softening `eps^2 = 1e-4`.
- **Integration**: Symplectic Kick-Drift-Kick (KDK) leapfrog (`dt = 0.01`) across `10 * scale` steps.
- **Verification**: Split-32 unsigned 64-bit FNV-1a checksum over all 512 bodies' final quantized positions and velocities (`1e5`), final kinetic/potential energies (`1e6`), and cumulative octree node/visit/MAC counts.

## Workload Scales & Expected Checksums

| Scale | CLI Arg | Bodies | Steps | Total Octree Nodes | Total Visits | MAC Accepts | `drift_e6` | Expected Checksum (`checksum=`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `1x` (default) | `1` | 512 | 10 | 8,396 | 1,325,653 | 345,191 | 4 | `ebb1a42cecaf0a77` |
| `4x` | `4` | 512 | 40 | 31,521 | 4,923,803 | 1,319,320 | 17 | `9f1a072900984cc4` |

## Build & Verify
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/sim_barnes_hut_3d/sim_barnes_hut_3d.c -o /tmp/sim_bh3d_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/sim_barnes_hut_3d/sim_barnes_hut_3d.zed
/tmp/zedc check benchmarks/c_vs_zed/sim_barnes_hut_3d/sim_barnes_hut_3d.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/sim_barnes_hut_3d/sim_barnes_hut_3d.zed /tmp/sim_bh3d_zed.o
gcc -no-pie /tmp/sim_bh3d_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/sim_bh3d_zed -lpthread -ldl -lm

# Bit-exact parity & strict zero-leak verification
/tmp/sim_bh3d_c 1 > /tmp/c_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sim_bh3d_zed 1 > /tmp/zed_1x.out
diff -u /tmp/c_1x.out /tmp/zed_1x.out

/tmp/sim_bh3d_c 4 > /tmp/c_4x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sim_bh3d_zed 4 > /tmp/zed_4x.out
diff -u /tmp/c_4x.out /tmp/zed_4x.out
```
