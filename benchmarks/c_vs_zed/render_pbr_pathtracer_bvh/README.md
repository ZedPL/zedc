# `render_pbr_pathtracer_bvh` — Cook-Torrance PBR Path Tracer + 8-Bin SAH BVH

Deterministic 3D Monte Carlo path tracer comparing strict C99 (`gcc -O3 -ffp-contract=off -march=native -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact RGB framebuffer checksum parity**.

## Workload Overview

- **Exact 256-Triangle Studio Scene**:
  - Studio room enclosure + overhead area light: `12` triangles (`6` quads)
  - Polished gold geodesic icosahedron (1-level subdivided): `80` triangles
  - Brushed copper geodesic icosahedron (1-level subdivided): `80` triangles
  - Glossy cobalt octahedral crystal (1-level subdivided): `32` triangles
  - Four rotated pedestals / satin chrome monolith / terracotta block: `48` triangles (`4 × 12`)
  - Floating brushed silver tetrahedron: `4` triangles
  - **Total**: `256` triangles (`173` SAH BVH nodes)
- **Acceleration Structure**: Iterative 8-bin Surface Area Heuristic (SAH) BVH builder (`MAX_LEAF = 4`, `C_TRAV = 1.0`, `C_ISECT = 1.5`) with near-child-first slab-AABB traversal and Möller-Trumbore ray-triangle intersection.
- **Physically-Based Shading & Transport**:
  - Cook-Torrance microfacet GGX BRDF (Trowbridge-Reitz NDF, separable Smith-GGX masking-shadowing, Schlick Fresnel)
  - Next-Event Estimation (NEE) toward the overhead area light with BVH shadow rays
  - Deterministic `xorshift64*` (Vigna 2014) sampling (implemented with exact 64-bit unsigned arithmetic in C99 and split 32-bit halves in pure Zed)
  - GGX microfacet / cosine-weighted hemisphere importance sampling with deterministic polynomial `sincos_turns`, up to 4 bounces with Russian roulette
  - ACES filmic tone mapping, gamma-2.0 (`sqrt`) encoding, and 64-bit FNV-1a RGB framebuffer checksum

## Input Scales & Expected Checksums

| Scale | CLI Flag | Resolution | SPP | Triangles | BVH Nodes | Total Rays | Shadow Rays | RGB Sum | Expected `fnv64` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1x` | `--scale 1` | `64 × 48` | `4` | `256` | `173` | `30943` | `3793` | `306023` | `121e8c6e0623202c` |
| `4x` | `--scale 4` | `64 × 48` | `16` | `256` | `173` | `123547` | `15126` | `338566` | `3510a038d74be535` |

Exact expected output lines:

```text
render_pbr_pathtracer_bvh scale=1 tris=256 bvh_nodes=173 width=64 height=48 spp=4 rays=30943 hits=28218 shadow_rays=3793 nodes_visited=434356 tris_tested=286708 rgb_sum=306023 fnv64=121e8c6e0623202c
render_pbr_pathtracer_bvh scale=4 tris=256 bvh_nodes=173 width=64 height=48 spp=16 rays=123547 hits=112506 shadow_rays=15126 nodes_visited=1733310 tris_tested=1144980 rgb_sum=338566 fnv64=3510a038d74be535
```

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native \
  benchmarks/c_vs_zed/render_pbr_pathtracer_bvh/render_pbr_pathtracer_bvh.c \
  -o /tmp/bench_pbr_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/render_pbr_pathtracer_bvh/render_pbr_pathtracer_bvh.zed
/tmp/zedc check benchmarks/c_vs_zed/render_pbr_pathtracer_bvh/render_pbr_pathtracer_bvh.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/render_pbr_pathtracer_bvh/render_pbr_pathtracer_bvh.zed /tmp/bench_pbr_zed.o
gcc -O3 /tmp/bench_pbr_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_pbr_zed -lm -lpthread

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_pbr_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_pbr_zed --scale 1)
diff -u <(/tmp/bench_pbr_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_pbr_zed --scale 4)
```
