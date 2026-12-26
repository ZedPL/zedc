# `render_voxel_dda_octree` — 3D Voxel Grid Amanatides-Woo DDA Raymarcher + Octree Skipping & Voxel AO

Deterministic 3D procedural voxel terrain raymarcher comparing strict C99 (`gcc -std=c99 -O3 -march=native -ffp-contract=off -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact RGB framebuffer checksum parity** and **zero memory leaks** (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`).

## Workload Overview

- **`64 × 64 × 64` Procedural Voxel Terrain (`262,144` voxels, `84,848` solid)**:
  - 3-octave integer-hashed smoothstep 2D value-noise heightfield with a carved diagonal river valley (`water_y = 12`)
  - 6 material classes: bedrock (`1`), limestone cliff (`2`), mossy grass topsoil (`3`), sandy riverbed/shore (`4`), glossy water (`5`), and sandstone/terracotta structures (`6`)
  - Architectural overhangs & cavities for crisp shadows and ambient occlusion: spanning valley stone arch, crenellated terraced watchtower with recessed windows, and hollow western monolith
- **Two-Level Octree Brick Skipping + Amanatides-Woo 3D DDA**:
  - Coarse `16 × 16 × 16` (`4 × 4 × 4` voxel bricks, `1,571` occupied out of `4,096`) occupancy grid built in one pass
  - Coarse Amanatides-Woo 3D DDA skips empty `4³` bricks in `O(1)` (`octree_skips`), entering fine `64³` Amanatides-Woo 3D DDA only inside occupied bricks (`dda_steps`)
  - Identical two-level traversal used for both primary rays (`128 × 128` image) and directional sun shadow rays (with backface shadow culling)
- **Shading, Voxel AO & Checksum**:
  - Smooth 4-corner bilinear voxel Ambient Occlusion (12-neighbor face-corner occlusion per hit)
  - Lambertian directional sunlight with hard DDA shadow rays, hemisphere sky ambient modulated by AO, Blinn-Phong specular highlights (`pow8` via squaring) on water, and distance atmospheric fog
  - Reinhard tone mapping (`c / (1 + c)`), gamma-2.0 (`sqrt`) encoding, RGB `[0..255]` quantization, and 64-bit FNV-1a framebuffer checksum

## Input Scales & Expected Checksums

| Scale | CLI Flag | Resolution | SPP | Solid Voxels | Occupied Bricks | Primary Rays | Hits | Shadow Rays | Shadow Hits | DDA Steps | Octree Skips | Mean AO (`×1e6`) | RGB Sum | Expected `fnv64` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1x` | `--scale 1` | `128 × 128` | `1` | `84848` | `1571` | `16384` | `9070` | `6485` | `789` | `87172` | `233223` | `906452` | `7070023` | `1f9b937ff32a2db8` |
| `4x` | `--scale 4` | `128 × 128` | `4` | `84848` | `1571` | `65536` | `36252` | `25893` | `3133` | `348973` | `932276` | `905908` | `7090353` | `92891bba42b37058` |

Exact expected output lines:

```text
render_voxel_dda_octree scale=1 grid=64 width=128 height=128 solids=84848 occ_bricks=1571 rays=16384 hits=9070 shadow_rays=6485 shadow_hits=789 dda_steps=87172 octree_skips=233223 mean_ao_e6=906452 rgb_sum=7070023 fnv64=1f9b937ff32a2db8
render_voxel_dda_octree scale=4 grid=64 width=128 height=128 solids=84848 occ_bricks=1571 rays=65536 hits=36252 shadow_rays=25893 shadow_hits=3133 dda_steps=348973 octree_skips=932276 mean_ao_e6=905908 rgb_sum=7090353 fnv64=92891bba42b37058
```

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/render_voxel_dda_octree/render_voxel_dda_octree.c \
  -o /tmp/bench_voxel_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/render_voxel_dda_octree/render_voxel_dda_octree.zed
/tmp/zedc check benchmarks/c_vs_zed/render_voxel_dda_octree/render_voxel_dda_octree.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/render_voxel_dda_octree/render_voxel_dda_octree.zed /tmp/bench_voxel_zed.o
gcc -no-pie /tmp/bench_voxel_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_voxel_zed -lpthread -ldl -lm

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_voxel_c --scale 1) <(/tmp/bench_voxel_zed --scale 1)
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_voxel_zed --scale 1
```
