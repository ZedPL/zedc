# C vs Zed Benchmark: 3D Whitted Software Raytracer

Compares a C99 (`gcc -O3 -march=native`) reference implementation (`raytracer.c`) against an algorithmically identical pure-Zed implementation (`raytracer.zed`) compiled natively via `zedc` (`stage2_full emit-obj` + `rt_shim.c`).

## Workload Overview

- **Scene:** 6 spheres (matte diffuse, mirror reflective, dielectric glass with IOR `1.5`, glossy specular) over a procedural checkered ground plane (`y = -1.0`).
- **Acceleration:** 2-cluster AABB BVH with ray-slab culling before per-sphere intersection.
- **Lighting & Transport:** Hard shadow rays, Lambertian diffuse shading, Blinn-Phong specular (`pow16` via repeated squaring), recursive Whitted reflection and Snell/Schlick-Fresnel glass refraction up to `MAX_DEPTH = 4`.
- **Anti-Aliasing:** Deterministic seeded LCG (`state = (state * 1103515245 + 12345) mod 2147483648`) sub-pixel jitter.
- **Verification:** Exact deterministic rolling RGB checksum (`checksum = (checksum * 131 + packed_rgb) mod 2147483647`) and exact ray count across C and Zed.

## Parametric Scales

| Scale | Resolution | Samples / Pixel | Primary Samples | Total Traced Rays | Expected Checksum |
| ----- | ---------- | --------------- | --------------- | ----------------- | ----------------- |
| `1` (`1x`) | `64 x 48` | `2` | `6,144` | `13,563` | `1998117333` |
| `8` (`8x`) | `128 x 96` | `4` | `49,152` | `108,340` | `324870901` |

## Build & Run

```bash
# C99 reference
gcc -O3 -march=native -Wall -Wextra -Werror -std=c99 raytracer.c -lm -o /tmp/raytracer_c
/tmp/raytracer_c 1
/tmp/raytracer_c 8

# Pure Zed (with zero-leak verification)
/tmp/s2/stage2_full emit-obj raytracer.zed /tmp/raytracer_z.o
gcc -no-pie /tmp/raytracer_z.o /tmp/s2/rt_shim.o /tmp/s2/main_shim.c -lpthread -o /tmp/raytracer_z
ZED_S1_VERIFY_LIVE_ZERO=1 /tmp/raytracer_z 1
ZED_S1_VERIFY_LIVE_ZERO=1 /tmp/raytracer_z 8
```

## Compiler Optimization Targets

- **Aggregate scalar replacement (SROA) & inlining:** `Vec3`, `HitRec`, and `TraceOut` are currently heap-boxed (`s1_box_alloc` / `s1_rc_drop`), generating ~80.9 MB of transient heap allocations at `8x` (with 0 leaks).
- **Inline `f64` bit-casts:** Replacing out-of-line `s1_f64_to_bits` / `s1_f64_from_bits` calls with `movq %xmm, %rax` / `movq %rax, %xmm`.
- **Small-integer range analysis:** Eliding `s1_int_dup` / `s1_int_drop` and slow-path BigInt checks on bounded pixel/sample loop counters.
