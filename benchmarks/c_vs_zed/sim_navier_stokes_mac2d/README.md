# `sim_navier_stokes_mac2d` — 2D Incompressible Navier-Stokes MAC Grid Solver (C99 vs Pure Zed)

Deterministic 48x48 2D incompressible lid-driven cavity Navier-Stokes fluid simulation on a Marker-and-Cell (MAC) staggered grid, comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with 100% IEEE-754 bit-exact output parity and zero memory leaks under strict RC verification.

## Algorithm & Discretization
- **Staggered MAC grid (`[0, 1]^2`, `N = 48`, `h = 1/48`)**:
  - Pressure `p` and divergence RHS `rhs` on `48 x 48 = 2,304` cell centers `((i + 0.5)h, (j + 0.5)h)`.
  - Horizontal velocity `u` on `49 x 48 = 2,352` vertical cell faces `(ih, (j + 0.5)h)` with no-penetration `u = 0` at `i = 0, 48`.
  - Vertical velocity `v` on `48 x 49 = 2,352` horizontal cell faces `((i + 0.5)h, jh)` with no-penetration `v = 0` at `j = 0, 48`.
- **Fluid parameters**: `Re = 100`, kinematic viscosity `nu = 0.01`, time step `dt = 0.005`, top-lid velocity `U_lid = 1.0`, explicit diffusion number `nu * dt / h^2 = 0.1152 < 0.25`.
- **Per-step projection pipeline (`steps = 10 * scale`)**:
  1. **Semi-Lagrangian advection**: Backtraces each interior `u`-face and `v`-face along the interpolated MAC velocity field and samples via clamped bilinear interpolation.
  2. **Explicit viscous diffusion**: 5-point Laplacian with ghost-cell no-slip wall boundary conditions (`u_bot = -u`, `v_left = -v`, `v_right = -v`) and moving top lid (`u_top = 2 * U_lid - u`).
  3. **MAC divergence**: Computes cell-centered discrete divergence scaled by `h / dt`.
  4. **Damped Jacobi pressure solve (`25` sweeps/step)**: Solves the discrete pressure Poisson system with homogeneous Neumann wall boundary conditions (`dp/dn = 0`) using damped Jacobi (`omega = 0.8`, Nyquist damping factor `0.6^25`), followed by zero-mean pressure gauge normalization.
  5. **Velocity projection**: Subtracts `(dt / h) * grad(p)` on all interior `u` and `v` faces to enforce incompressibility.
- **Verification**: Computes cell-centered kinetic energy (`ke_e9`), interior enstrophy (`ens_e6`), maximum cell divergence (`max_div_e6`), cavity centerline horizontal velocity (`umid_e6`), and an overflow-free split-32 64-bit FNV-1a checksum (`chk=`) over all quantized `(u, v, p)` values at `1e6`.

## Workload Scales & Expected Checksums

| Scale | CLI Arg | Grid | Steps | Jacobi/Step | `ke_e9` | `ens_e6` | `max_div_e6` | `umid_e6` | Expected Checksum (`chk=`) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `1x` (default) | `1` | `48x48` | 10 | 25 | `5680964` | `6036294` | `95921` | `-2185` | `156be930fdb7f8a0` |
| `4x` | `4` | `48x48` | 40 | 25 | `12063586` | `5307461` | `38989` | `-45258` | `b8b8cf925d68090b` |
| `8x` | `8` | `48x48` | 80 | 25 | `16296568` | `4928038` | `23863` | `-71937` | `9bca186c84da46c3` |
| `40x` | `40` | `48x48` | 400 | 25 | `27121305` | `4560014` | `607` | `-166491` | `0ecf7ad6b1f160f2` |

## Build & Verify
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/sim_navier_stokes_mac2d/sim_navier_stokes_mac2d.c -o /tmp/mac2d_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/sim_navier_stokes_mac2d/sim_navier_stokes_mac2d.zed
/tmp/zedc check benchmarks/c_vs_zed/sim_navier_stokes_mac2d/sim_navier_stokes_mac2d.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/sim_navier_stokes_mac2d/sim_navier_stokes_mac2d.zed /tmp/mac2d_zed.o
gcc -no-pie /tmp/mac2d_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/mac2d_zed -lpthread -ldl

# Bit-exact parity & strict zero-leak verification
/tmp/mac2d_c 1 > /tmp/c_1x.out
/tmp/mac2d_zed 1 > /tmp/zed_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mac2d_zed 1 > /tmp/zed_strict_1x.out
diff -u /tmp/c_1x.out /tmp/zed_1x.out
diff -u /tmp/c_1x.out /tmp/zed_strict_1x.out

/tmp/mac2d_c 8 > /tmp/c_8x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mac2d_zed 8 > /tmp/zed_strict_8x.out
diff -u /tmp/c_8x.out /tmp/zed_strict_8x.out
```

## Measured Performance (x86_64 Linux, median of 7 runs)

| Scale | Steps | C99 (`-O3 -ffp-contract=off`) | Pure Zed (`stage2_o3`) | Ratio (Zed / C99) |
| --- | ---: | ---: | ---: | ---: |
| `1x` | 10 | 1.51 ms | 4.48 ms | 2.96x |
| `8x` | 80 | 8.34 ms | 31.05 ms | 3.72x |
| `40x` | 400 | 39.68 ms | 152.78 ms | 3.85x |
