# `render_shadow_map_pcf` — Soft Shadow-Map Rasterizer + 5x5 PCF Kernel Filter

Deterministic 3D shadow-map rasterizer and soft-shadow renderer comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -march=native -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact RGB framebuffer checksum parity** and **zero runtime leaks**.

## Workload Overview

- **Occluder Mesh (`128` Triangles)**:
  - `16` yaw-rotated 3D octahedra arranged in a `4 × 4` gallery (`16 × 8 = 128` faces) stored in Structure-of-Arrays (`TriMesh`) form above the receiver surface.
- **Receiver Grid (`128 × 128 = 16,384` Pixels)**:
  - Gently undulating checkered surface (`wy = 0.18 * sin(wx) * cos(wz)` via deterministic polynomial `sincos_turns`) with exact analytic unit normals stored in Structure-of-Arrays (`RecvGrid`) form.
- **Depth-Buffer Shadow-Map Rasterizer (`256 × 256` Depth Buffer)**:
  - Animates an orthographic directional light along an orbital trajectory (`8 * scale` frames), projects all `128` occluder triangles into light-space shadow-map coordinates, and performs barycentric edge-function rasterization with depth buffering (`z < depth[idx]`).
- **5×5 Binomial PCF Soft-Shadow Shading Pass (`25` Taps / Pixel)**:
  - Projects every `128 × 128` receiver point into light space, applies slope-scaled depth bias (`0.0025 + 0.0065 * (1 - N·L)`), and evaluates a `5 × 5` binomial Percentage-Closer Filtering kernel (`[1, 4, 6, 4, 1] ⊗ [1, 4, 6, 4, 1]`, sum `256.0`) to produce smooth penumbras.
  - Combines soft shadow visibility with Lambertian diffuse, hemisphere ambient, Blinn-Phong specular (`(N·H)^16` via repeated squaring), ACES filmic tone mapping, gamma-2.0 (`sqrt`) quantization, and a 64-bit FNV-1a RGB framebuffer checksum.

## Input Scales & Expected Checksums

| Scale | CLI Flag | Frames | Tris | Shadow Map | Receiver | Depth Writes | Lit Taps | Penumbra Px | Shadowed Px | RGB Sum | Expected `fnv64` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1x` | `--scale 1` | `8` | `128` | `256×256` | `128×128` | `58388` | `2731372` | `21750` | `11970` | `75232406` | `699af77e780db391` |
| `4x` | `--scale 4` | `32` | `128` | `256×256` | `128×128` | `243633` | `10799697` | `89507` | `51260` | `300831000` | `62a0986f43856f29` |

Exact expected output lines:

```text
render_shadow_map_pcf scale=1 frames=8 tris=128 smap=256x256 recv=128x128 pcf=5x5 depth_writes=58388 lit_taps=2731372 penumbra_px=21750 shadowed_px=11970 rgb_sum=75232406 fnv64=699af77e780db391
render_shadow_map_pcf scale=4 frames=32 tris=128 smap=256x256 recv=128x128 pcf=5x5 depth_writes=243633 lit_taps=10799697 penumbra_px=89507 shadowed_px=51260 rgb_sum=300831000 fnv64=62a0986f43856f29
```

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/render_shadow_map_pcf/render_shadow_map_pcf.c \
  -o /tmp/bench_shadow_pcf_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/render_shadow_map_pcf/render_shadow_map_pcf.zed
/tmp/zedc check --deny-warnings --dot-assign benchmarks/c_vs_zed/render_shadow_map_pcf/render_shadow_map_pcf.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/render_shadow_map_pcf/render_shadow_map_pcf.zed /tmp/bench_shadow_pcf_zed.o
gcc -no-pie -O2 /tmp/bench_shadow_pcf_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_shadow_pcf_zed -lpthread -ldl -lm

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_shadow_pcf_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_shadow_pcf_zed --scale 1)
diff -u <(/tmp/bench_shadow_pcf_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_shadow_pcf_zed --scale 4)
```
