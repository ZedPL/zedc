/*
 * 3D Signed Distance Field (SDF) CSG Scene Raymarcher with Soft Penumbra Shadows,
 * 5-Tap Ambient Occlusion, and Tetrahedral Finite-Difference Normal Shading.
 *
 * Deterministic bit-exact C99 reference for
 * benchmarks/c_vs_zed/render_signed_distance_csg_ao/render_signed_distance_csg_ao.zed.
 * Uses strict IEEE-754 double arithmetic and hardware sqrt() only (no libm transcendentals).
 * Compile with: gcc -std=c99 -O3 -ffp-contract=off -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double d;
    int mat;
} SdfHit;

typedef struct {
    int hit;
    double t;
    int mat;
    int steps;
} MarchOut;

typedef struct {
    double sh;
    int steps;
} ShadowOut;

typedef struct {
    double ao;
    int samples;
} AoOut;

typedef struct {
    Vec3 col;
    int hit;
    int mat;
    int steps;
    int sh_steps;
    int ao_samples;
} PixelOut;

static double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static double fmin2(double a, double b) {
    return a < b ? a : b;
}

static double fmax2(double a, double b) {
    return a > b ? a : b;
}

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static double clamp01(double x) {
    return clamp_d(x, 0.0, 1.0);
}

static int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return (double)t > x ? t - 1 : t;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = { x, y, z };
    return r;
}

static Vec3 v3_add(Vec3 a, Vec3 b) {
    return v3(a.x + b.x, a.y + b.y, a.z + b.z);
}

static Vec3 v3_sub(Vec3 a, Vec3 b) {
    return v3(a.x - b.x, a.y - b.y, a.z - b.z);
}

static Vec3 v3_mul(Vec3 a, Vec3 b) {
    return v3(a.x * b.x, a.y * b.y, a.z * b.z);
}

static Vec3 v3_scale(Vec3 a, double s) {
    return v3(a.x * s, a.y * s, a.z * s);
}

static double v3_dot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static double v3_len(Vec3 a) {
    return sqrt(v3_dot(a, a));
}

static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static Vec3 v3_norm(Vec3 a) {
    double l2 = v3_dot(a, a);
    if (l2 <= 1.0e-18) {
        return v3(0.0, 1.0, 0.0);
    }
    return v3_scale(a, 1.0 / sqrt(l2));
}

static Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(
        a.x + (b.x - a.x) * t,
        a.y + (b.y - a.y) * t,
        a.z + (b.z - a.z) * t
    );
}

static double pow_spec(double x, int exp_n) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    if (exp_n <= 8) return x8;
    double x16 = x8 * x8;
    if (exp_n <= 16) return x16;
    return x16 * x16;
}

/* --- SDF Primitives --- */

static double sd_sphere(Vec3 p, double r) {
    return v3_len(p) - r;
}

static double sd_round_box(Vec3 p, Vec3 b, double r) {
    double qx = fabs_d(p.x) - b.x;
    double qy = fabs_d(p.y) - b.y;
    double qz = fabs_d(p.z) - b.z;
    double ox = fmax2(qx, 0.0);
    double oy = fmax2(qy, 0.0);
    double oz = fmax2(qz, 0.0);
    double out_d = sqrt(ox * ox + oy * oy + oz * oz);
    double in_d = fmin2(fmax2(qx, fmax2(qy, qz)), 0.0);
    return out_d + in_d - r;
}

static double sd_torus(Vec3 p, double tx, double ty) {
    double qx = sqrt(p.x * p.x + p.z * p.z) - tx;
    return sqrt(qx * qx + p.y * p.y) - ty;
}

static double sd_cylinder_y(Vec3 p, double h, double r) {
    double dx = sqrt(p.x * p.x + p.z * p.z) - r;
    double dy = fabs_d(p.y) - h;
    double ox = fmax2(dx, 0.0);
    double oy = fmax2(dy, 0.0);
    return fmin2(fmax2(dx, dy), 0.0) + sqrt(ox * ox + oy * oy);
}

static double sd_capsule(Vec3 p, Vec3 a, Vec3 b, double r) {
    Vec3 pa = v3_sub(p, a);
    Vec3 ba = v3_sub(b, a);
    double h = clamp01(v3_dot(pa, ba) / v3_dot(ba, ba));
    return v3_len(v3_sub(pa, v3_scale(ba, h))) - r;
}

static double sd_octahedron(Vec3 p, double s) {
    double m = fabs_d(p.x) + fabs_d(p.y) + fabs_d(p.z) - s;
    return m * 0.5773502691896257;
}

/* --- CSG Operators --- */

static double smin_d(double a, double b, double k) {
    double h = clamp01(0.5 + 0.5 * (b - a) / k);
    return b + (a - b) * h - k * h * (1.0 - h);
}

static SdfHit op_union(SdfHit a, SdfHit b) {
    return a.d < b.d ? a : b;
}

static SdfHit op_smin(SdfHit a, SdfHit b, double k) {
    double d = smin_d(a.d, b.d, k);
    int mat = a.d < b.d ? a.mat : b.mat;
    SdfHit r = { d, mat };
    return r;
}

/* --- CSG Scene --- */

static SdfHit map_scene(Vec3 p) {
    /* Mat 1: Ground plane at y = -1.0 */
    SdfHit res = { p.y + 1.0, 1 };

    /* Mat 5: Stepped circular pedestal smoothly blended under central sculpture */
    double ped_base = sd_cylinder_y(v3(p.x, p.y + 0.88, p.z), 0.12, 1.15);
    double ped_top = sd_cylinder_y(v3(p.x, p.y + 0.72, p.z), 0.08, 0.86);
    double ped_d = smin_d(ped_base, ped_top, 0.08);
    SdfHit ped_hit = { ped_d, 5 };
    res = op_union(res, ped_hit);

    /* Mat 2: Central CSG sculpture — rounded box ∩ sphere - 3 orthogonal cylinders */
    Vec3 cp = v3(p.x, p.y - 0.12, p.z);
    double box_d = sd_round_box(cp, v3(0.62, 0.62, 0.62), 0.07);
    double sph_d = sd_sphere(cp, 0.86);
    double hull_d = fmax2(box_d, sph_d);
    double cx = sd_cylinder_y(v3(cp.y, cp.x, cp.z), 1.10, 0.34);
    double cy = sd_cylinder_y(cp, 1.10, 0.34);
    double cz = sd_cylinder_y(v3(cp.x, cp.z, cp.y), 1.10, 0.34);
    double bore_d = fmin2(cx, fmin2(cy, cz));
    double carved_d = fmax2(hull_d, -bore_d);
    SdfHit carved_hit = { carved_d, 2 };
    res = op_smin(res, carved_hit, 0.06);

    /* Mat 3: Floating octahedron core + tilted torus halo + twin satellites */
    double core_d = sd_octahedron(cp, 0.36);
    /* Tilt torus around Z by fixed cos=0.8944271909999159, sin=0.4472135954999579 */
    double c0 = 0.8944271909999159;
    double s0 = 0.4472135954999579;
    Vec3 tp = v3(cp.x * c0 - cp.y * s0, cp.x * s0 + cp.y * c0, cp.z);
    double torus_d = sd_torus(tp, 1.16, 0.095);
    double sat1_d = sd_sphere(v3_sub(cp, v3(1.04, 0.52, 0.25)), 0.19);
    double sat2_d = sd_sphere(v3_sub(cp, v3(-1.04, -0.52, -0.25)), 0.19);
    double ring_d = smin_d(torus_d, fmin2(sat1_d, sat2_d), 0.14);
    SdfHit accent_hit = { fmin2(core_d, ring_d), 3 };
    res = op_union(res, accent_hit);

    /* Mat 4: Four symmetric corner pillars + overhead diagonal capsule struts */
    Vec3 qp = v3(fabs_d(p.x) - 2.15, p.y, fabs_d(p.z) - 2.15);
    double shaft_d = sd_cylinder_y(v3(qp.x, qp.y - 0.15, qp.z), 1.15, 0.22);
    double cap_d = sd_torus(v3(qp.x, qp.y - 1.24, qp.z), 0.26, 0.065);
    double plinth_d = sd_round_box(v3(qp.x, qp.y + 0.90, qp.z), v3(0.30, 0.10, 0.30), 0.03);
    double pillar_d = fmin2(smin_d(shaft_d, cap_d, 0.05), plinth_d);
    double strut_d = sd_capsule(
        v3(fabs_d(p.x), p.y, fabs_d(p.z)),
        v3(2.15, 1.22, 2.15),
        v3(2.15, 1.56, 0.0),
        0.075
    );
    SdfHit arch_hit = { fmin2(pillar_d, strut_d), 4 };
    res = op_union(res, arch_hit);

    return res;
}

static double map_dist(Vec3 p) {
    return map_scene(p).d;
}

static MarchOut raymarch(Vec3 ro, Vec3 rd) {
    double t = 0.002;
    int hit = 0;
    int mat = 0;
    int steps = 0;
    for (int i = 0; i < 112; i++) {
        steps = i + 1;
        SdfHit h = map_scene(v3_add(ro, v3_scale(rd, t)));
        if (h.d < 0.00045 * t + 0.00025) {
            hit = 1;
            mat = h.mat;
            break;
        }
        t += h.d;
        if (t > 24.0) {
            break;
        }
    }
    MarchOut out = { hit, t, mat, steps };
    return out;
}

/* Tetrahedral 4-tap finite-difference surface normal */
static Vec3 calc_normal(Vec3 p) {
    double e = 0.00075;
    double d1 = map_dist(v3(p.x + e, p.y - e, p.z - e));
    double d2 = map_dist(v3(p.x - e, p.y - e, p.z + e));
    double d3 = map_dist(v3(p.x - e, p.y + e, p.z - e));
    double d4 = map_dist(v3(p.x + e, p.y + e, p.z + e));
    return v3_norm(v3(
        d1 - d2 - d3 + d4,
        -d1 - d2 + d3 + d4,
        -d1 + d2 - d3 + d4
    ));
}

/* Improved penumbra soft shadow raymarch */
static ShadowOut calc_soft_shadow(Vec3 ro, Vec3 rd, double tmin, double tmax, double k) {
    double res = 1.0;
    double t = tmin;
    double ph = 1.0e10;
    int steps = 0;
    for (int i = 0; i < 40; i++) {
        steps = i + 1;
        double h = map_dist(v3_add(ro, v3_scale(rd, t)));
        if (h < 0.0005) {
            res = 0.0;
            break;
        }
        double y = h * h / (2.0 * ph);
        double d2 = h * h - y * y;
        double dd = d2 > 0.0 ? sqrt(d2) : 0.0;
        double denom = fmax2(0.0001, t - y);
        res = fmin2(res, k * dd / denom);
        ph = h;
        t += clamp_d(h, 0.015, 0.35);
        if (t >= tmax) {
            break;
        }
    }
    ShadowOut out = { clamp01(res), steps };
    return out;
}

/* 5-tap normal-offset ambient occlusion */
static AoOut calc_ao(Vec3 p, Vec3 n) {
    double occ = 0.0;
    double sca = 1.0;
    for (int i = 0; i < 5; i++) {
        double h = 0.025 + 0.135 * (double)i;
        double d = map_dist(v3_add(p, v3_scale(n, h)));
        occ += (h - d) * sca;
        sca *= 0.62;
    }
    AoOut out = { clamp01(1.0 - 2.4 * occ), 5 };
    return out;
}

static Vec3 material_albedo(int mat, Vec3 p) {
    if (mat == 1) {
        int64_t cx = floor_i(p.x * 1.25);
        int64_t cz = floor_i(p.z * 1.25);
        int checker = (int)((cx + cz) & 1);
        double r2 = p.x * p.x + p.z * p.z;
        double ring = r2 > 1.8 && r2 < 2.15 ? 0.10 : 0.0;
        return checker == 0
            ? v3(0.46 + ring, 0.44 + ring, 0.41 + ring)
            : v3(0.24 + ring, 0.25 + ring, 0.28 + ring);
    }
    if (mat == 2) return v3(0.82, 0.34, 0.22);
    if (mat == 3) return v3(0.92, 0.74, 0.30);
    if (mat == 4) return v3(0.72, 0.75, 0.78);
    return v3(0.32, 0.46, 0.62);
}

static PixelOut shade_ray(Vec3 ro, Vec3 rd) {
    MarchOut m = raymarch(ro, rd);
    Vec3 sky = v3_lerp(v3(0.62, 0.74, 0.88), v3(0.16, 0.28, 0.48), clamp01(rd.y * 0.9 + 0.25));
    if (m.hit == 0) {
        Vec3 mapped = v3(
            sqrt(clamp01(sky.x / (1.0 + sky.x))),
            sqrt(clamp01(sky.y / (1.0 + sky.y))),
            sqrt(clamp01(sky.z / (1.0 + sky.z)))
        );
        PixelOut out = { mapped, 0, 0, m.steps, 0, 0 };
        return out;
    }

    Vec3 pos = v3_add(ro, v3_scale(rd, m.t));
    Vec3 nor = calc_normal(pos);
    Vec3 alb = material_albedo(m.mat, pos);
    AoOut ao_r = calc_ao(pos, nor);
    Vec3 sh_orig = v3_add(pos, v3_scale(nor, 0.004));

    /* Key sun light */
    Vec3 l1 = v3_norm(v3(0.62, 0.84, 0.48));
    ShadowOut sh1 = calc_soft_shadow(sh_orig, l1, 0.02, 12.0, 12.0);
    double dif1 = clamp01(v3_dot(nor, l1)) * sh1.sh;
    Vec3 h1 = v3_norm(v3_sub(l1, rd));
    int spec_exp = (m.mat == 3) ? 32 : ((m.mat == 2) ? 16 : 8);
    double spec_k = (m.mat == 3) ? 0.55 : ((m.mat == 2) ? 0.28 : 0.14);
    double sp1 = pow_spec(clamp01(v3_dot(nor, h1)), spec_exp) * dif1 * spec_k;

    /* Cool fill/rim light */
    Vec3 l2 = v3_norm(v3(-0.72, 0.44, -0.54));
    ShadowOut sh2 = calc_soft_shadow(sh_orig, l2, 0.02, 10.0, 8.0);
    double dif2 = clamp01(v3_dot(nor, l2)) * sh2.sh;

    /* Hemisphere ambient + Fresnel rim */
    double hemi = clamp01(0.5 + 0.5 * nor.y);
    double fres = pow_spec(clamp01(1.0 + v3_dot(nor, rd)), 8) * 0.22 * ao_r.ao;

    Vec3 lit = v3_mul(alb, v3_add(
        v3_scale(v3(1.45, 1.32, 1.15), dif1),
        v3_add(
            v3_scale(v3(0.38, 0.48, 0.68), dif2),
            v3_scale(v3_lerp(v3(0.16, 0.14, 0.13), v3(0.32, 0.42, 0.56), hemi), ao_r.ao)
        )
    ));
    Vec3 col = v3_add(lit, v3_add(v3_scale(v3(1.0, 0.94, 0.85), sp1), v3_scale(v3(0.55, 0.68, 0.86), fres)));

    /* Distance fog + Reinhard tone map + sqrt gamma */
    double fog = clamp01((m.t - 3.5) / 20.5);
    double fog2 = fog * fog;
    Vec3 fogged = v3_lerp(col, sky, fog2);
    Vec3 mapped = v3(
        sqrt(clamp01(fogged.x / (1.0 + fogged.x))),
        sqrt(clamp01(fogged.y / (1.0 + fogged.y))),
        sqrt(clamp01(fogged.z / (1.0 + fogged.z)))
    );

    PixelOut out = { mapped, 1, m.mat, m.steps, sh1.steps + sh2.steps, ao_r.samples };
    return out;
}

static uint64_t fnv_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 255u)) * 1099511628211ULL;
}

static int64_t to_q(double x, double scale_f) {
    return (int64_t)(x * scale_f + 0.5);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int width = 160;
    int height = 120 * scale;
    int pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double aspect = (double)width / (double)height;

    Vec3 cam_pos = v3(2.85, 1.55, 4.15);
    Vec3 cam_tgt = v3(0.0, 0.14, 0.0);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    int64_t hits = 0;
    int64_t march_steps = 0;
    int64_t sh_steps = 0;
    int64_t ao_samples = 0;
    int64_t r_sum = 0;
    int64_t g_sum = 0;
    int64_t b_sum = 0;
    uint64_t fnv = 14695981039346656037ULL;

    for (int idx = 0; idx < pixels; idx++) {
        int py = idx / width;
        int px = idx - py * width;
        double u = (2.0 * (((double)px + 0.5) * inv_w) - 1.0) * aspect;
        double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
        Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 2.05)));
        PixelOut po = shade_ray(cam_pos, rd);

        int64_t rq = to_q(po.col.x, 255.0);
        int64_t gq = to_q(po.col.y, 255.0);
        int64_t bq = to_q(po.col.z, 255.0);
        fnv = fnv_byte(fnv, (uint32_t)rq);
        fnv = fnv_byte(fnv, (uint32_t)gq);
        fnv = fnv_byte(fnv, (uint32_t)bq);
        fnv = fnv_byte(fnv, (uint32_t)(po.mat * 32 + (po.steps & 31)));

        hits += po.hit;
        march_steps += po.steps;
        sh_steps += po.sh_steps;
        ao_samples += po.ao_samples;
        r_sum += to_q(po.col.x, 10000.0);
        g_sum += to_q(po.col.y, 10000.0);
        b_sum += to_q(po.col.z, 10000.0);
    }

    int ok = (hits > 0 && hits < pixels && march_steps >= pixels && sh_steps > 0 &&
              ao_samples == hits * 5 && r_sum > 0 && g_sum > 0 && b_sum > 0) ? 1 : 0;

    printf(
        "render_signed_distance_csg_ao scale=%d width=%d height=%d pixels=%d "
        "hits=%lld march_steps=%lld sh_steps=%lld ao_samples=%lld "
        "r_sum=%lld g_sum=%lld b_sum=%lld ok=%d checksum=%016llx\n",
        scale, width, height, pixels,
        (long long)hits, (long long)march_steps, (long long)sh_steps, (long long)ao_samples,
        (long long)r_sum, (long long)g_sum, (long long)b_sum, ok, (unsigned long long)fnv
    );
    return ok == 1 ? 0 : 1;
}
