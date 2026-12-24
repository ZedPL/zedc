# 3D Marching Cubes Isosurface Extraction (`b_marching_cubes`)

C99 (`marching_cubes.c`) vs. 100% Pure-Zed (`marching_cubes.zed`, `PortCaps = []`) benchmark performing 3D Marching Cubes isosurface extraction over a combined Gyroid TPMS + 3-Metaball scalar field.

## Algorithm Description

1. **Scalar Field Evaluation (`(N + 1)^3` Grid over `[-3.0, 3.0]^3`)**
   - Grid spacing `h = 6.0 / N` with vertex coordinates `(-3.0 + ix * h, -3.0 + iy * h, -3.0 + iz * h)`.
   - Combined Gyroid triply-periodic minimal surface (`k = 1.6`), three smooth metaballs (`eps = 0.25`), and a quadratic bounding envelope:
     ```
     g(x, y, z) = sin(1.6x) cos(1.6y) + sin(1.6y) cos(1.6z) + sin(1.6z) cos(1.6x)
     m(x, y, z) = 0.95 / (||(x,y,z) - (-0.9,-0.7,-0.5)||^2 + 0.25)
                + 0.85 / (||(x,y,z) - ( 1.1, 0.8,-0.4)||^2 + 0.25)
                + 0.90 / (||(x,y,z) - (-0.2, 0.5, 1.0)||^2 + 0.25)
     f(x, y, z) = 0.45 * g(x, y, z) + m(x, y, z) - 0.12 * (x^2 + y^2 + z^2)
     ```
   - Iso-surface threshold: `ISO_LEVEL = 0.25`.
   - Both implementations use identical pure-arithmetic range-reduced degree-13 Horner `sin_mc`/`cos_mc` and 32-iteration Newton-Raphson `sqrt_mc` so there is zero `libm` ULP divergence and no `-lm` dependency in C99.

2. **Watertight 256-Entry Marching Cubes Lookup Table (`build_tri_table`)**
   - Generates all 256 8-bit cube-index triangulations (0 to 5 triangles per cube) via consistent outward-oriented face-boundary cycle extraction (separating `1`-corners on ambiguous faces for guaranteed watertightness across shared faces).
   - Packs each case into a single positive 64-bit integer: bits `0..59` store up to 15 four-bit edge indices (`0..11`), and bits `60..62` store the triangle count (`0..5`).

3. **Cube Classification, Edge Interpolation & Triangle Metrics**
   - Classifies each of the `N^3` cubes into an 8-bit `cube_index` (`v_k < ISO_LEVEL`) and skips empty/full cubes (`0` and `255`).
   - Performs an `O(1)` lookup in `tri_table[cube_index]`, linearly interpolates active edge vertices `p0, p1, p2`, accumulates triangle count and total surface area (`0.5 * ||(p1 - p0) x (p2 - p0)||`), and computes each triangle's centroid `(cx, cy, cz)` and unit normal `(nx, ny, nz)`.

4. **Bit-Exact IEEE-754 64-Bit FNV-1a Checksum**
   - Streams the 8 little-endian IEEE-754 `f64` bytes of `cx, cy, cz, nx, ny, nz` for every emitted triangle into 64-bit FNV-1a (`offset = 0xcbf29ce484222325`, `prime = 0x100000001b3`).
   - Pure-Zed computes exact IEEE-754 `(hi32, lo32)` bits and 64-bit FNV-1a arithmetic using split 32-bit halves so all integer values remain strictly within the signed 64-bit fast path (zero BigInt promotions, zero heap allocations).

## Input Parameters (`1x` and `8x` Scales)

| Scale | CLI Argument | Grid Resolution | Cubes (`N^3`) | Grid Vertices (`(N+1)^3`) | Active Cubes | Triangles | Surface Area (`area_e6`) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| `1x` | `1` (or `24` / default) | `24 x 24 x 24` | `13,824` | `15,625` | `1,545` | `3,084` | `64273284` (`64.273284`) |
| `8x` | `8` (or `48`) | `48 x 48 x 48` | `110,592` | `117,649` | `6,244` | `12,480` | `64742072` (`64.742072`) |

## Build & Verification Commands

```bash
# C99 Reference (zero warnings, no -lm required)
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/graphics/marching_cubes.c -o /tmp/mc_c

# Pure-Zed Native (stage2_o3 emit-obj + rt_shim.c + CLI entry shim)
zedc emit-obj benchmarks/c_vs_zed/graphics/marching_cubes.zed /tmp/mc_zed.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -O2 -Wall -Wextra -c /tmp/mc_entry.c -o /tmp/mc_entry.o
gcc -no-pie /tmp/mc_entry.o /tmp/rt_shim.o /tmp/mc_zed.o -o /tmp/mc_zed -lm

# Strict zero-leak, zero-trap verification
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mc_zed 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mc_zed 8
```

## Bit-Identical Checksum Parity Log

### `1x` Scale (`24x24x24`)
```text
bench=marching_cubes grid=24x24x24 cubes=13824 active=1545 tris=3084
result area_e6=64273284 fnv64=6464026bab7d65d0
```
- **C99 stdout SHA-256**: `40f04a937b54b2f253fde4fbce2f4f46e872834e026584254d3a18d58f94dd41`
- **Pure-Zed stdout SHA-256**: `40f04a937b54b2f253fde4fbce2f4f46e872834e026584254d3a18d58f94dd41`
- **64-bit FNV-1a**: `6464026bab7d65d0` (exact match, 0 RC leaks, 0 traps)

### `8x` Scale (`48x48x48`)
```text
bench=marching_cubes grid=48x48x48 cubes=110592 active=6244 tris=12480
result area_e6=64742072 fnv64=a0c0b03ed7d9324c
```
- **C99 stdout SHA-256**: `3e993a67536171e5a333ec3a7244d9960a1c66cf02ad9e449840d27d67c3a6c7`
- **Pure-Zed stdout SHA-256**: `3e993a67536171e5a333ec3a7244d9960a1c66cf02ad9e449840d27d67c3a6c7`
- **64-bit FNV-1a**: `a0c0b03ed7d9324c` (exact match, 0 RC leaks, 0 traps)
