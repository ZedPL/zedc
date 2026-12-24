# C vs Zed Benchmark: 2D Smoothed Particle Hydrodynamics (SPH) Fluid Simulation

Compares a C99 (`gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror`) reference implementation (`sph_fluid.c`) against an algorithmically identical 100% pure-Zed implementation (`sph_fluid.zed`, `PortCaps = []`, 479 LOC, max 108 cols, max 62 LOC/fn) compiled natively via `stage2_o3 emit-obj` + `rt_shim.c`.

## Algorithm Overview

Both implementations simulate a 2D dam-break fluid column inside a rigid rectangular tank using Smoothed Particle Hydrodynamics (SPH):

1. **Deterministic Dam-Break Lattice Initialization:** Places $N$ particles on a $\lfloor\sqrt{N}\rfloor \times \lceil N / \lfloor\sqrt{N}\rfloor \rceil$ grid with spacing $\Delta x = 0.04$, odd-row horizontal stagger $+0.002$, and zero initial velocity inside a tank of width $(2\cdot\text{cols} + 2)\Delta x$ and height $(\text{rows} + 8)\Delta x$.
2. **Uniform Spatial-Hash Grid Neighbor Search:** Rebuilds a flat linked-list spatial hash (`cell_head[n_cells]`, `next_p[N]`) with cell size equal to the smoothing radius $h = 0.08$ in $O(N + N_{\text{cells}})$ time and queries each particle's $3 \times 3$ cell neighborhood in deterministic order.
3. **2D Poly6 Density Kernel & Linear Equation of State:** Evaluates $\rho_i = \sum_j m \frac{4}{\pi h^8}(h^2 - r_{ij}^2)^3$ for $r_{ij} < h$ ($m = 1.6$, $\rho_0 = 1000.0$) and pressure $p_i = \max(0, k(\rho_i - \rho_0))$ with $k = 2000.0$.
4. **2D Spiky Pressure Gradient & Laplacian Viscosity Forces:** Computes repulsive pressure forces using $\nabla W_{\text{spiky}}(\mathbf{r}, h) = -\frac{30}{\pi h^5}(h - r)^2 \frac{\mathbf{r}}{r}$ and viscous damping forces using $\nabla^2 W_{\text{visc}}(r, h) = \frac{40}{\pi h^5}(h - r)$ ($\mu = 250.0$), plus vertical gravity $g_y = -9.81$.
5. **Leapfrog Integration (Kick-Drift-Kick):** Advances particles over `steps` timesteps ($\Delta t = 0.002$) with damped wall reflection ($\text{damp} = -0.5$) at tank boundaries.
6. **Bit-Exact 64-bit FNV-1a Checksum:** Hashes the IEEE-754 little-endian 64-bit bit patterns of final `(x[i], y[i], vx[i], vy[i])` for all $i \in [0, N)$ using 64-bit FNV-1a (`offset = 0xcbf29ce484222325`, `prime = 0x100000001b3`), plus quantized kinetic energy `ke_e6`.

## Parametric Scales

| Scale | CLI Arg | Particles (`N`) | Steps | Spatial Grid | Expected `fnv1a_64` | Expected `ke_e6` |
| ----- | ------- | --------------- | ----- | ------------ | ------------------- | ---------------- |
| `1x` | `1` (or `256 20`) | `256` | `20` | `18x13` (234 cells) | `dfbfa56ca92e7d59` | `46803112` |
| `8x` | `8` (or `2048 20`) | `2048` | `20` | `47x28` (1316 cells) | `ae9cb515cb8605d4` | `481591183` |

## Build & Run

```bash
# C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/simulation/sph_fluid.c -lm -o /tmp/sph_c
/tmp/sph_c 1
/tmp/sph_c 8

# Pure Zed (with zero-leak and strict runtime verification)
stage2_o3 emit-obj benchmarks/c_vs_zed/simulation/sph_fluid.zed /tmp/sph_z.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -O2 -no-pie -fno-strict-aliasing main_shim.c /tmp/rt_shim.o /tmp/sph_z.o -o /tmp/sph_z -lm
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sph_z 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sph_z 8
```

## Bit-Identical Checksum & SHA-256 Parity Log

Verified under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (0 RC leaks, 0 traps):

```text
=== 1x (256 particles x 20 steps) ===
bench=sph_fluid n=256 steps=20 grid=18x13
result fnv1a_64=dfbfa56ca92e7d59 ke_e6=46803112
C99 stdout SHA-256: 3c0ae3721a76714dc8a62d603b86b0918be9dae94a5600ccf47dc34df5a50ae1
Zed stdout SHA-256: 3c0ae3721a76714dc8a62d603b86b0918be9dae94a5600ccf47dc34df5a50ae1

=== 8x (2048 particles x 20 steps) ===
bench=sph_fluid n=2048 steps=20 grid=47x28
result fnv1a_64=ae9cb515cb8605d4 ke_e6=481591183
C99 stdout SHA-256: 28471e5ff35077a5ce07cc943d0bd5a8d7887ece699120a67e4762f880e09203
Zed stdout SHA-256: 28471e5ff35077a5ce07cc943d0bd5a8d7887ece699120a67e4762f880e09203
```

### Reference Timings (Median of 5 Runs)

| Implementation | `1x` (256 × 20) | `8x` (2048 × 20) | `8x / 1x` Scaling |
| -------------- | --------------- | ---------------- | ----------------- |
| C99 (`gcc -O3 -march=native -ffp-contract=off`) | `2.04 ms` | `9.56 ms` | `4.68x` |
| Pure Zed (`stage2_o3`, `VERIFY_LIVE_ZERO=1`) | `16.84 ms` | `223.36 ms` | `13.27x` |
