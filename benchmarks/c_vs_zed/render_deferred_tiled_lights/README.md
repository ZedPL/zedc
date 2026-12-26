# `render_deferred_tiled_lights` — Tiled Deferred Shading (`256x256`, `16x16` Tiles, `128` Point Lights)

Deterministic 3D tiled deferred renderer comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -march=native -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact RGB framebuffer checksum parity** and **zero runtime leaks**.

## Workload Overview

- **G-Buffer Pass (`256 × 256 = 65,536` pixels)**:
  - Deterministic ray-cast into a 3D gallery scene (checkered studio floor, back wall, and `16` metallic/dielectric PBR spheres in a `4 × 4` grid).
  - Writes structure-of-arrays G-buffer channels: world position (`px, py, pz`), unit normal (`nx, ny, nz`), albedo RGB (`ar, ag, ab`), roughness, and metallic.
- **Screen-Tile AABB & Light Culling Pass (`16 × 16` screen tiles = `256` tiles, `128` point lights)**:
  - Builds a tight world-space AABB `[min, max]` per `16 × 16` pixel tile from the G-buffer positions.
  - Animates `128` point lights across `4` concentric orbital rings using deterministic polynomial `sincos_turns` and culls each light against every tile's AABB via exact closest-point sphere-vs-AABB squared distance testing (`~88%` tile-light culling reduction).
- **Tiled Blinn-Phong PBR Shading Pass**:
  - Shades every pixel using only its tile's culled light list with energy-conserving Blinn-Phong specular (`(shininess + 8) / (8π)` via exact repeated-squaring exponents `{8, 16, 32, 64}`), Schlick Fresnel (`F0 = lerp(0.04, albedo, metallic)`), smooth windowed inverse-square attenuation, hemisphere ambient, ACES filmic tone mapping, gamma-2.0 (`sqrt`) encoding, and a 64-bit FNV-1a RGB framebuffer checksum.

## Input Scales & Expected Checksums

| Scale | CLI Flag | Resolution | Tile | Tiles | Lights | Culled Tile-Lights | Max Tile Lights | Light Evals | RGB Sum | Expected `fnv64` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1x` | `--scale 1` | `256 × 256` | `16 × 16` | `256` | `128` | `3884` | `73` | `314913` | `13298846` | `d6c4747a5469b6ed` |
| `4x` | `--scale 4` | `256 × 256` | `16 × 16` | `256` | `128` | `15414` | `75` | `1210343` | `50643021` | `0de4801ff73d4f58` |

Exact expected output lines:

```text
render_deferred_tiled_lights scale=1 width=256 height=256 tile=16 tiles=256 lights=128 culled_tile_lights=3884 max_tile_lights=73 light_evals=314913 rgb_sum=13298846 fnv64=d6c4747a5469b6ed
render_deferred_tiled_lights scale=4 width=256 height=256 tile=16 tiles=256 lights=128 culled_tile_lights=15414 max_tile_lights=75 light_evals=1210343 rgb_sum=50643021 fnv64=0de4801ff73d4f58
```

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/render_deferred_tiled_lights/render_deferred_tiled_lights.c \
  -o /tmp/bench_tiled_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/render_deferred_tiled_lights/render_deferred_tiled_lights.zed
/tmp/zedc check --deny-warnings --dot-assign benchmarks/c_vs_zed/render_deferred_tiled_lights/render_deferred_tiled_lights.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/render_deferred_tiled_lights/render_deferred_tiled_lights.zed /tmp/bench_tiled_zed.o
gcc -no-pie -O2 /tmp/bench_tiled_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_tiled_zed -lpthread -ldl -lm

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_tiled_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_tiled_zed --scale 1)
diff -u <(/tmp/bench_tiled_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_tiled_zed --scale 4)
```
