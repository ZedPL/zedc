# 3D XPBD Cloth Distance + Bending Constraint Physics Solver (`render_cloth_xpbd_3d`)

Deterministic 24x24 vertex 3D Extended Position-Based Dynamics (XPBD) cloth physics benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic pure Zed (`PortCaps = []`, `stage2_o3` native AOT) with 100% bit-exact position/velocity checksum parity and strict Perceus zero-leak verification.

## Workload Architecture

Deterministic self-contained 3D cloth simulation parameterized by integer CLI `scale` (default `1`, clamped to `[1, 64]`, `10` frames per scale unit, `4` substeps per frame):

- **24x24 3D Cloth Mesh (`576` vertices)**:
  - Uniform rest spacing `SPACING = 1 / 23` spanning `x, z in [-0.5, +0.5]` at initial height `y = 0.85` with a deterministic algebraic initial ripple (`0.012 * smooth_wave(...)`).
  - 4 pinned curtain anchors along the top edge (`iy == 0`, `ix in {0, 11, 12, 23}`, `inv_m = 0.0`); 572 dynamic particles (`inv_m = 1.0`).
- **3,218 Macklin et al. XPBD Constraints with Explicit Lagrange Multipliers**:
  - **Structural Distance Constraints (`1,104`)**: Horizontal (`552`) + vertical (`552`) 1-hop weave edges (`rest = 1 / 23`, compliance `alpha_tilde = 1e-6 / dt^2`).
  - **Shear Distance Constraints (`1,058`)**: Main (`529`) + anti-diagonal (`529`) 1-hop quad diagonals (`rest = sqrt(2) / 23`, compliance `alpha_tilde = 5e-5 / dt^2`).
  - **2-Hop Bending Constraints (`1,056`)**: Horizontal (`528`) + vertical (`528`) 2-hop curvature edges (`rest = 2 / 23`, compliance `alpha_tilde = 4e-3 / dt^2`).
- **Per-Substep XPBD Pipeline (`dt = 1 / 240 s`, `4` substeps/frame, `3` Gauss-Seidel iterations/substep)**:
  1. **Semi-Implicit Symplectic Prediction**: Integrates gravity (`g_y = -9.81`) and a spatially/temporally varying 3D algebraic wind field with aerodynamic damping (`0.9985`), then resets all `3,218` Lagrange multipliers (`lam_s`, `lam_sh`, `lam_b`) to `0.0`.
  2. **Gauss-Seidel XPBD Projection**: Iteratively projects structural, shear, and bending constraint groups using `dlam = (-C - alpha_tilde * lam) / (w_a + w_b + alpha_tilde)`.
  3. **3D Obstacle Collision Projection**: Projects penetrating dynamic vertices radially onto a rigid sphere (`center = (0.0, 0.25, 0.08)`, `R = 0.24`) and clamps against the floor plane (`y >= -0.45`).
  4. **Velocity Derivation & State Commit**: Updates `v = (p - x) / dt` and commits `x = p`.
- **Deterministic Position/Velocity Checksum & Diagnostics**:
  - Computes mean absolute constraint violations (`serr_e6`, `sherr_e6`, `berr_e6`), kinetic/potential energies (`ke_e4`, `pe_e4`), 3D center of mass (`com_e5`), collision counts, and a split-32 64-bit FNV-1a digest (`pos_fnv64`) over all 576 quantized vertex positions (`1e6`) and velocities (`1e4`).

## Input Sizes & Exact Expected Output

| Scale | Grid | Frames | Substeps | Constraints (`S / Sh / B`) | Sphere Hits | Expected `pos_fnv64` |
| :--- | :---: | ---: | ---: | :---: | ---: | :--- |
| `1x` (default) | `24x24` | 10 | 40 | `1104 / 1058 / 1056` | 0 | `ea0c3b74d771d0e7` |
| `8x` | `24x24` | 80 | 320 | `1104 / 1058 / 1056` | 23,927 | `4657c058cbaef901` |

Exact stdout lines:

```text
render_cloth_xpbd_3d scale=1 grid=24x24 frames=10 substeps=40 struct_c=1104 shear_c=1058 bend_c=1056
result sphere_hits=0 floor_hits=0 com_e5=(-515,73153,235) ke_e4=5323198 pe_e4=97113690 serr_e6=454 sherr_e6=1001 berr_e6=899 pos_fnv64=ea0c3b74d771d0e7

render_cloth_xpbd_3d scale=8 grid=24x24 frames=80 substeps=320 struct_c=1104 shear_c=1058 bend_c=1056
result sphere_hits=23927 floor_hits=0 com_e5=(979,33641,-43234) ke_e4=1372611 pe_e4=74787321 serr_e6=350 sherr_e6=931 berr_e6=1056 pos_fnv64=4657c058cbaef901
```

## Measured Performance (7-Run Median)

| Scale | C99 (`gcc -O3 -ffp-contract=off -lm`) | Pure Zed (`stage2_o3` AOT) | Zed / C99 Ratio |
| :--- | ---: | ---: | ---: |
| `1x` | 6.22 ms | 24.90 ms | 4.00x |
| `8x` | 44.67 ms | 188.39 ms | 4.22x |

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    render_cloth_xpbd_3d.c -o /tmp/cloth_c -lm

# Pure Zed (stage2_o3)
/tmp/zedc fmt --check render_cloth_xpbd_3d.zed
/tmp/zedc check render_cloth_xpbd_3d.zed
/tmp/zedc emit-obj render_cloth_xpbd_3d.zed /tmp/cloth_zed.o
gcc -O3 -no-pie /tmp/cloth_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/cloth_zed -lm

# Bit-exact parity + strict zero-leak verification (1x and 8x)
for s in 1 8; do
  /tmp/cloth_c "$s" > /tmp/c_out.txt
  /tmp/cloth_zed "$s" > /tmp/zed_out.txt
  diff -u /tmp/c_out.txt /tmp/zed_out.txt
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/cloth_zed "$s" > /tmp/zed_strict.txt
  diff -u /tmp/c_out.txt /tmp/zed_strict.txt
done
```
