# `sim_mpm_snow_2d` — 2D MLS-MPM Snow Continuum Simulation (C99 vs Pure Zed)

Deterministic 2D Moving Least Squares Material Point Method (MLS-MPM) continuum physics simulation comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with 100% IEEE-754 bit-exact output parity and zero memory leaks under strict RC verification.

## Algorithm & Physics
- **Initial condition**: Two colliding elastic-plastic snowballs (`512` particles each, `1024` particles total) sampled deterministically in two radius-`0.12` disks centered at `(0.35, 0.60)` and `(0.65, 0.56)` with opposing velocities `(1.5, 0.1)` and `(-1.5, -0.1)` (LCG seeds `42` and `1337`).
- **Eulerian grid**: `32x32` Cartesian grid (`1024` nodes, `dx = 1/32`, `bound = 2`) with quadratic B-spline 3x3 interpolation weights.
- **P2G (Particle-to-Grid)**: Computes Padé `[3/3]` rational exponential snow hardening (`hardening = 10.0`, zero `libm` `exp` dependency), exact 2D polar decomposition `F = R * S`, Fixed Corotated first Piola-Kirchhoff stress, and scatters APIC affine momentum and stress to the 3x3 quadratic B-spline stencil.
- **Grid update**: Converts grid momentum to velocity, integrates gravity (`g_y = -9.8`, `dt = 0.0005`), and applies separating wall boundary conditions along the 2-cell border.
- **G2P (Grid-to-Particle)**: Gathers updated velocities and APIC affine `C` matrices across the 3x3 stencil, updates deformation gradients `F = (I + dt * C) * F`, projects singular values onto `[0.975, 1.0075]` via closed-form 2D SVD snow plasticity (updating plastic volume ratio `J_p`), and advects particles with boundary clamping.
- **Verification**: Quantizes all `1024` particles' final `(x, y, vx, vy)` at `1e6` into an overflow-free split-32 64-bit FNV-1a checksum alongside total kinetic energy (`ke_e6`), center of mass (`cx_e6`, `cy_e6`), and mean plastic determinant (`jp_e6`).

## Workload Scales & Expected Checksums

| Scale | CLI Arg | Grid | Particles | Steps | `ke_e6` | `cx_e6` | `cy_e6` | `jp_e6` | Expected Checksum (`chk=`) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `1x` (default) | `1` | `32x32` | 1,024 | 15 | `107163306` | `500753` | `579022` | `998397` | `1c5fe648cdc0fa91` |
| `4x` | `4` | `32x32` | 1,024 | 60 | `16534976` | `500753` | `574833` | `979403` | `62de6b4ad1b0a66b` |
| `8x` | `8` | `32x32` | 1,024 | 120 | `23047785` | `500753` | `561529` | `1038317` | `58f84e0bd47fbd9f` |

## Build & Verify
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/sim_mpm_snow_2d/sim_mpm_snow_2d.c -o /tmp/sim_mpm_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/sim_mpm_snow_2d/sim_mpm_snow_2d.zed
/tmp/zedc check benchmarks/c_vs_zed/sim_mpm_snow_2d/sim_mpm_snow_2d.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/sim_mpm_snow_2d/sim_mpm_snow_2d.zed /tmp/sim_mpm_zed.o
gcc -no-pie /tmp/sim_mpm_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/sim_mpm_zed -lpthread -ldl

# Bit-exact parity & strict zero-leak verification
/tmp/sim_mpm_c 1 > /tmp/c_1x.out
/tmp/sim_mpm_zed 1 > /tmp/zed_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sim_mpm_zed 1 > /tmp/zed_strict_1x.out
diff -u /tmp/c_1x.out /tmp/zed_1x.out
diff -u /tmp/c_1x.out /tmp/zed_strict_1x.out

/tmp/sim_mpm_c 8 > /tmp/c_8x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sim_mpm_zed 8 > /tmp/zed_strict_8x.out
diff -u /tmp/c_8x.out /tmp/zed_strict_8x.out
```

## Measured Performance (x86_64 Linux, median of 7 runs)

| Scale | Steps | C99 (`-O3 -ffp-contract=off`) | Pure Zed (`stage2_o3`) | Ratio (Zed / C99) |
| --- | ---: | ---: | ---: | ---: |
| `1x` | 15 | 6.28 ms | 10.60 ms | 1.69x |
| `8x` | 120 | 14.25 ms | 34.68 ms | 2.43x |
| `40x` | 600 | 63.79 ms | 164.91 ms | 2.59x |
