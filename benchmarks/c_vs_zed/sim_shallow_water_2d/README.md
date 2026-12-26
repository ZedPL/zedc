# `sim_shallow_water_2d` — 2D Shallow-Water Saint-Venant PDE Lax-Wendroff Solver

Deterministic 2D shallow-water (Saint-Venant) hyperbolic PDE benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact IEEE-754 `f64` wave-height checksum parity** and **strict zero-leak (`0` live allocations)** execution.

## Workload Overview

- **Governing Equations (2D Inviscid Shallow-Water Conservation Laws, Flat Bottom)**:
  $$\frac{\partial U}{\partial t} + \frac{\partial F(U)}{\partial x} + \frac{\partial G(U)}{\partial y} = 0$$
  where the conserved state vector is $U = (h, hu, hv)^T$ (water depth $h$ and $x/y$ momentum discharges $hu, hv$), gravity $g = 9.81$ ($\frac{1}{2}g = 4.905$), and fluxes are:
  - $F(U) = \left(hu,\; \frac{(hu)^2}{h} + \frac{1}{2}gh^2,\; \frac{(hu)(hv)}{h}\right)^T$
  - $G(U) = \left(hv,\; \frac{(hu)(hv)}{h},\; \frac{(hv)^2}{h} + \frac{1}{2}gh^2\right)^T$
- **Domain & Boundary Conditions**:
  - `64 × 64` interior grid (`4096` cells) padded with a 1-cell ghost halo (`66 × 66`, `4356` cells) enforcing reflective slip-wall boundary conditions on all four walls ($h_{\text{ghost}} = h_{\text{in}}$, normal momentum negated, tangential momentum mirrored).
  - Dual asymmetric smooth rational water-drop initial elevation on quiescent water ($h_0 = 1.0$, $hu = hv = 0.0$) generating two interacting circular gravity wave packets that reflect across all four walls.
- **Numerical Scheme (Two-Step Richtmyer / Lax-Wendroff Finite-Volume)**:
  - Spatial resolution $\Delta x = \Delta y = 1.0$, timestep $\Delta t = 0.05$ ($\lambda = \Delta t / (2\Delta x) = 0.025$, $\alpha = \Delta t / \Delta x = 0.05$, Courant number $\approx 0.20 < \frac{1}{2\sqrt{2}}$).
  - **Predictor**: Computes half-step states $U^{n+1/2}_{i+1/2, j}$ on all $65 \times 64$ $x$-interfaces and $U^{n+1/2}_{i, j+1/2}$ on all $64 \times 65$ $y$-interfaces.
  - **Corrector**: Updates all $64 \times 64$ interior cells conservatively from the flux divergence of the predicted half-step states, preserving total water mass to machine precision (`mass_e6 = 4133130062` across both 40 and 160 timesteps).
- **Post-Processing & Bit-Exact Checksum**:
  - Computes total water mass $\sum h$, total mechanical energy $\sum (\frac{1}{2} g h^2 + \frac{1}{2}((hu)^2 + (hv)^2)/h)$, min/max water depth, max local kinetic energy density, and chains every IEEE-754 `f64` bit pattern of `h[i, j]` across all `4096` interior cells into a 64-bit FNV-1a checksum (`fnv64`).

## Input Scales & Expected Checksums

| Scale | CLI Flag | Grid | Steps | `mass_e6` | `energy_e6` | `h_min_e6` | `h_max_e6` | Expected `fnv64` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1x` | `--scale 1` | `64 × 64` | `40` | `4133130062` | `20482573214` | `922174` | `1107495` | `a6f9710711e9dde2` |
| `4x` | `--scale 4` | `64 × 64` | `160` | `4133130062` | `20483623304` | `956290` | `1106305` | `05bb54afc7d988b6` |

Exact expected output lines:

```text
sim_shallow_water_2d scale=1 nx=64 ny=64 steps=40
result mass_e6=4133130062 energy_e6=20482573214 h_min_e6=922174 h_max_e6=1107495 max_ke_e6=74882 fnv64=a6f9710711e9dde2
```

```text
sim_shallow_water_2d scale=4 nx=64 ny=64 steps=160
result mass_e6=4133130062 energy_e6=20483623304 h_min_e6=956290 h_max_e6=1106305 max_ke_e6=29917 fnv64=05bb54afc7d988b6
```

## Reference Timings (x86_64 Linux, 7-run median)

| Scale | Steps | C99 (`-O3 -ffp-contract=off`) | Pure Zed (`stage2_o3`) | Zed / C99 | Parity |
| --- | --- | --- | --- | --- | --- |
| `1x` | `40` | `2.40 ms` | `7.94 ms` | `3.30x` | Bit-exact |
| `4x` | `160` | `7.20 ms` | `28.85 ms` | `4.01x` | Bit-exact |
| `16x` | `640` | `26.24 ms` | `113.76 ms` | `4.33x` | Bit-exact |

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off \
  benchmarks/c_vs_zed/sim_shallow_water_2d/sim_shallow_water_2d.c \
  -o /tmp/bench_sw_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/sim_shallow_water_2d/sim_shallow_water_2d.zed
/tmp/zedc check benchmarks/c_vs_zed/sim_shallow_water_2d/sim_shallow_water_2d.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/sim_shallow_water_2d/sim_shallow_water_2d.zed /tmp/bench_sw_zed.o
gcc -O3 -no-pie /tmp/bench_sw_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_sw_zed -lm -lpthread

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_sw_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_sw_zed --scale 1)
diff -u <(/tmp/bench_sw_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_sw_zed --scale 4)
```
