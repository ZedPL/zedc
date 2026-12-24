# 3D Signed-Distance-Field (SDF) Raymarching Rendering Engine (`sdf_raymarch`)

Deterministic C99 (`gcc -std=c99 -O3 -march=native -ffp-contract=off`) vs. 100% Pure-Zed (`PortCaps = []`) 3D Signed-Distance-Field (SDF) raymarching rendering engine benchmark.

## Algorithm & Rendering Pipeline

1. **Multi-Primitive 3D SDF Scene & Smooth-Min CSG Union (`scene_sdf`, `scene_mat`)**
   - **Infinite Ground Plane (`mat = 1`)**: `d_plane = y + 1.0` with a procedural checkerboard albedo (`0.85` tile frequency) using deterministic integer floor (`floor_i`) and positive-offset parity masking.
   - **Central Smooth-Min CSG Sculpture (`mat = 2, 3, 4`)**:
     - Core coral sphere at `(0.0, 0.12, 0.0)`, radius `0.78`.
     - 30°-tilted gold torus centered at `(0.0, 0.12, 0.0)` (major radius `1.02`, tube radius `0.23`, fixed `cos(30°)/sin(30°)` rotation).
     - Upper teal satellite sphere at `(0.68, 0.72, 0.35)`, radius `0.40`.
     - Combined via nested 1-Lipschitz quadratic polynomial smooth-min CSG union:
       `smin(a, b, k) = min(a, b) - h^2 * k * 0.25`, `h = max(k - |a - b|, 0) / k` (`k = 0.26` and `k = 0.22`).
   - **Chamfered Rounded Box (`mat = 5`)**: Cobalt monolith centered at `(-1.55, -0.38, 0.25)` with half-extents `(0.52, 0.52, 0.52)` and corner radius `0.10`, resting flush on `y = -1.0`.
   - **Standalone Glossy Sphere (`mat = 6`)**: Emerald metallic sphere at `(1.50, -0.42, -0.15)`, radius `0.58`, resting flush on `y = -1.0`.

2. **Orbital Camera & 64-Step Sphere Tracing (`render_frame`)**
   - Renders `N` deterministic `64 x 64` views orbiting `(0.0, -0.15, 0.0)` at radius `4.35`, azimuth `theta = 1.25 + frame * (pi / 4)`, and undulating elevation `1.45 + 0.25 * sin(2 * theta)`.
   - Uses identical range-reduced degree-13 Horner `sin_det`/`cos_det` helpers and hardware IEEE-754 `sqrtsd` (`sqrt`) in both C99 and Pure-Zed, with zero `libm` transcendental calls (`sin`, `cos`, `pow`, `exp`, `floor`).
   - Sphere-traces each primary ray up to `MAX_STEPS = 64` steps (`T_MIN = 0.001`, `T_MAX = 36.0`, `HIT_EPS = 0.0005`), writing packed 24-bit RGB8 pixels into a single reusable `4096`-element flat framebuffer (`fb`) mutated in place via Perceus `RC=1` `.set(...)`.

3. **Normals, Soft Shadows, Ambient Occlusion & Physically-Inspired Shading (`shade_hit`)**
   - **4-Tap Tetrahedron Finite-Difference Normal**: Evaluates `scene_sdf` at the four regular-tetrahedron offsets `h = 0.0005` around the hit point and normalizes with hardware `sqrtsd`.
   - **16-Step Penumbra Soft Shadows (`soft_shadow`)**: Marches up to 16 steps from the normal-offset hit point along the normalized key-sun direction `(0.62, 0.78, 0.42)`, tracking `min(res, 10 * d / t)` with clamped step lengths `[0.03, 0.65]`.
   - **5-Tap Ambient Occlusion (`calc_ao`)**: Samples 5 exponentially weighted offsets along the surface normal (`hr = 0.02 + 0.14 * i`, decay `0.72`).
   - **Phong + Schlick Fresnel Specular & Atmospheric Fog**: Combines warm Lambertian sun diffuse, `pow32` Phong reflection highlights (via repeated squaring), Schlick Fresnel (`pow5`) rim & reflection boosts, hemisphere sky ambient + ground bounce modulated by AO, rational atmospheric distance fog, and gamma-2.0 (`sqrt`) RGB8 quantization.

4. **Deterministic RGB8 Checksum & Binary PPM (`P6`) 64-Bit FNV-1a Digest (`digest_frame`)**
   - Streams each rendered frame's exact 13-byte ASCII PPM header (`"P6\n64 64\n255\n"`) followed by its `64 * 64 * 3 = 12,288` raw RGB8 bytes into a 64-bit FNV-1a digest (`offset = 0xcbf29ce484222325`, `prime = 0x100000001b3`) using split-32-bit fast-path integer arithmetic in Pure-Zed.
   - Simultaneously accumulates exact integer channel sums (`rgb_sum`) and a rolling modular RGB checksum (`rgb_chk = (rgb_chk * 131 + packed_rgb) mod 2147483647`).

## Scaling Parameters (`1x` and `8x`)

| Scale | CLI Arg | Frames | Resolution | Total Pixels | Surface Hits | Sphere-Trace Steps | Raw PPM Bytes |
| :--- | :---: | ---: | :---: | ---: | ---: | ---: | ---: |
| `1x` (default) | `1` | `1` | `64 x 64` | `4,096` | `2,849` | `80,434` | `12,301` |
| `8x` | `8` | `8` | `64 x 64` | `32,768` | `22,280` | `637,193` | `98,408` |

Per-material hit distribution confirms all 6 SDF primitives are actively rendered at both scales:
- `1x`: plane=`2,063`, core sphere=`124`, tilted torus=`195`, satellite sphere=`66`, rounded box=`250`, glossy sphere=`151`.
- `8x`: plane=`15,629`, core sphere=`1,193`, tilted torus=`1,602`, satellite sphere=`446`, rounded box=`2,348`, glossy sphere=`1,062`.

## Build & Verification Commands

```bash
# 1. C99 Reference (zero warnings, strict IEEE-754 contraction disabled)
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/graphics/sdf_raymarch.c -lm -o /tmp/sdf_raymarch_c

# 2. Pure-Zed Native AOT (fmt check + typecheck + stage2_full build + runtime link)
/tmp/stage2_full fmt --check benchmarks/c_vs_zed/graphics/sdf_raymarch.zed
/tmp/stage2_full check benchmarks/c_vs_zed/graphics/sdf_raymarch.zed
/tmp/stage2_full build -o /tmp/sdf_raymarch_z.o benchmarks/c_vs_zed/graphics/sdf_raymarch.zed
gcc -O2 -no-pie /tmp/sdf_raymarch_z.o /tmp/rt_shim_v11.o /tmp/main_shim_p6.o \
    -lm -lpthread -o /tmp/sdf_raymarch_z

# 3. Verify bit-identical SHA-256 parity and zero Perceus RC leaks / traps
/tmp/sdf_raymarch_c 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sdf_raymarch_z 1
/tmp/sdf_raymarch_c 8
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/sdf_raymarch_z 8
```

## Bit-Identical Checksum & SHA-256 Parity Log

Both C99 and Pure-Zed (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, 0 RC leaks, 0 traps) produce bit-identical stdout, RGB8 summaries, and binary PPM (`P6`) 64-bit FNV-1a digests (also cross-verified directly against raw emitted PPM bytes in Python):

### `1x` Scale (`frames=1`, `64x64`, `4,096` pixels)
```text
bench=sdf_raymarch frames=1 res=64x64 pixels=4096 hits=2849 steps=80434
result rgb_sum=688066,748162,808907 rgb_chk=192004187 ppm_fnv64=b5e0113063fa189a
```
- **C99 stdout SHA-256**: `e0f23365150243eb08cd650dd1853e7e7178258c0e170fdd1677bb40f5265c40`
- **Pure-Zed stdout SHA-256**: `e0f23365150243eb08cd650dd1853e7e7178258c0e170fdd1677bb40f5265c40`
- **Binary PPM (`P6`) 64-bit FNV-1a**: `b5e0113063fa189a` (exact match across C99, Pure-Zed, and independent raw-PPM verifier)

### `8x` Scale (`frames=8`, `64x64`, `32,768` pixels)
```text
bench=sdf_raymarch frames=8 res=64x64 pixels=32768 hits=22280 steps=637193
result rgb_sum=5325090,5793218,6337450 rgb_chk=1322708850 ppm_fnv64=63feb19b2ad2b20d
```
- **C99 stdout SHA-256**: `c15185af699ae8c9b744741822509c2435ed3cde042baf32cc8de56df254ea99`
- **Pure-Zed stdout SHA-256**: `c15185af699ae8c9b744741822509c2435ed3cde042baf32cc8de56df254ea99`
- **Binary PPM (`P6`) 64-bit FNV-1a**: `63feb19b2ad2b20d` (exact match across C99, Pure-Zed, and independent raw-PPM verifier)

## Performance & Codegen Summary

- **Zero Hot-Loop Heap Allocations**: All SDF primitives, sphere tracing, tetrahedron normals, 16-step soft shadows, 5-tap AO, and Phong+Fresnel shading operate exclusively on straight-line scalar `f64`/`int` values with 70 inline hardware `sqrtsd` instructions and zero `s1_box_alloc` or `s1_f64_*` runtime calls inside the pixel loop.
- **In-Place Framebuffer Reuse**: A single `4096`-word `[int]` framebuffer is allocated once per run and updated in place across all frames.
- **Measured Wall-Clock Parity (25 runs, median / min)**:
  - `1x`: C99 `6.50 ms` (`5.75 ms` min) vs. Pure-Zed `6.94 ms` (`6.03 ms` min) — **1.07x**
  - `8x`: C99 `43.36 ms` (`41.11 ms` min) vs. Pure-Zed `44.64 ms` (`42.43 ms` min) — **1.03x**
