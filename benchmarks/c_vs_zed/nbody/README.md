# C vs Zed Benchmark: Symplectic Velocity-Verlet N-Body Physics

Compares a C99 (`gcc -O3 -march=native`) reference implementation (`nbody.c`) against an algorithmically identical pure-Zed implementation (`nbody.zed`) compiled natively via `zedc` (`stage2_full emit-obj` + `rt_shim.c`).

## Workload Overview

Both implementations execute two gravitational orbital integrators using a symplectic **Velocity-Verlet** scheme (`dt = 0.005`, Plummer softening `eps^2 = 0.04`, `G = 1.0`, deterministic rational unit-circle orbital initial conditions around a central `M = 20.0` star):

1. **`nbody_direct` — 3D Direct `O(N^2)` Pairwise Integrator:** Computes all-pairs gravitational accelerations in 3D each timestep and verifies symplectic total mechanical energy conservation (`E0` vs `E1`) plus a quantized position checksum.
2. **`nbody_bh` — 2D Barnes-Hut Quadtree (`theta = 0.5`) Integrator:** Rebuilds a flat-array quadtree each timestep (max depth `16`), updates center-of-mass moments, evaluates multipole gravitational forces, and verifies total energy and position checksums.

## Parametric Scales

| Scale | Kernel | Bodies (`N`) | Steps | `e0` (`1e-5`) | `e1` (`1e-5`) | `drift` (`1e-5`) | Expected `pos_chk` |
| ----- | ------ | ------------ | ----- | ------------- | ------------- | ---------------- | ------------------ |
| `1` (`1x`) | `nbody_direct` | `48` | `40` | `-825736` | `-825735` | `0` | `1635990333` |
| `1` (`1x`) | `nbody_bh` | `64` | `40` | `-1001469` | `-1001473` | `4` | `361764520` |
| `8` (`8x`) | `nbody_direct` | `128` | `45` | `-1579992` | `-1579992` | `0` | `1962795099` |
| `8` (`8x`) | `nbody_bh` | `256` | `80` | `-2457643` | `-2457476` | `168` | `191027636` |

## Build & Run

```bash
# C99 reference
gcc -O3 -march=native -Wall -Wextra -Werror -std=c99 nbody.c -lm -o /tmp/nbody_c
/tmp/nbody_c 1
/tmp/nbody_c 8

# Pure Zed (with zero-leak verification)
/tmp/s2/stage2_full emit-obj nbody.zed /tmp/nbody_z.o
gcc -no-pie /tmp/nbody_z.o /tmp/s2/rt_shim.o /tmp/s2/main_shim.c -lpthread -o /tmp/nbody_z
ZED_S1_VERIFY_LIVE_ZERO=1 /tmp/nbody_z 1
ZED_S1_VERIFY_LIVE_ZERO=1 /tmp/nbody_z 8
```

## Compiler Optimization Targets

- **Unboxed contiguous `[f64]` arrays:** Eliminating persistent RRB-tree indexing (`get_f` / `s1_arr_get_unchecked`) and `s1_f64_to_bits` / `s1_f64_from_bits` shims inside the `O(N^2)` and quadtree inner loops.
- **Aggregate scalar replacement (SROA) & in-place buffer reuse:** `Force2` return structs and per-step `Bodies` / `QuadTree` rebuilds currently drive ~289.9 MB of transient heap allocations at `8x` (with 0 leaks).
- **Small-integer loop induction variables:** Removing `s1_int_dup` / `s1_int_drop` and `s1_int_cmp_slow` checks from tight `i`/`j` loops.
