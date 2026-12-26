/*
 * 3D CSG Signed Distance Field Sphere-Tracer with Soft Penumbra Shadows,
 * Multi-Sample Ambient Occlusion, and Triplanar Procedural Shading (C99).
 *
 * Bit-exact counterpart of:
 *   benchmarks/c_vs_zed/render_signed_dist_csg_ao/render_signed_dist_csg_ao.zed
 * Strict IEEE-754 double + hardware sqrt only (zero libm transcendentals).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

typedef struct { double x; double y; double z; } Vec3;
typedef struct { double d; int64_t mat; } SdfHit;
typedef struct { int64_t hit; double t; int64_t mat; int64_t steps; } MarchOut;
typedef struct { double sh; int64_t steps; } ShadowOut;
typedef struct { double ao; int64_t steps; } AoOut;
typedef struct { Vec3 alb; double rough; double metal; double bump; } SurfSample;
typedef struct { Vec3 col; int64_t hit; int64_t steps; int64_t sh_steps; int64_t ao_steps; } PixelOut;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) { return x < lo ? lo : (x > hi ? hi : x); }
static inline double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }
static inline int64_t floor_i(double x) { int64_t t = (int64_t)x; return ((double)t > x) ? (t - 1) : t; }
static inline Vec3 v3(double x, double y, double z) { Vec3 r = {x, y, z}; return r; }
static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline double v3_len(Vec3 a) { return sqrt(v3_dot(a, a)); }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 v3_norm(Vec3 a) {
    double l2 = v3_dot(a, a);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static inline Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}

static inline double pow5(double x) { double x2 = x * x; return x2 * x2 * x; }

static inline double pow_spec(double x, int64_t n) {
    double x2 = x * x, x4 = x2 * x2, x8 = x4 * x4;
    if (n <= 8) return x8;
    double x16 = x8 * x8;
    return (n <= 16) ? x16 : (x16 * x16);
}

/* Fixed-seed deterministic xorshift32 PRNG */
static inline uint32_t rng_next(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline double rng_f01(uint32_t s) { return (double)s * (1.0 / 4294967296.0); }

/* 2D integer lattice hash + 3-octave value noise (zero transcendentals) */
static inline double hash2_f01(int64_t ix, int64_t iy) {
    uint32_t h = ((uint32_t)ix * 374761393u) ^ ((uint32_t)iy * 668265263u);
    h = (h ^ (h >> 13)) * 1274126177u;
    h = h ^ (h >> 16);
    return (double)h * (1.0 / 4294967296.0);
}

static double vnoise2(double x, double y) {
    int64_t ix = floor_i(x), iy = floor_i(y);
    double fx = x - (double)ix, fy = y - (double)iy;
    double ux = fx * fx * (3.0 - 2.0 * fx), uy = fy * fy * (3.0 - 2.0 * fy);
    double a = hash2_f01(ix, iy), b = hash2_f01(ix + 1, iy);
    double c = hash2_f01(ix, iy + 1), d = hash2_f01(ix + 1, iy + 1);
    double ab = a + (b - a) * ux, cd = c + (d - c) * ux;
    return ab + (cd - ab) * uy;
}

static double fbm2(double x, double y) {
    double n0 = vnoise2(x, y);
    double x1 = x * 1.97 - y * 0.35 + 11.3, y1 = x * 0.35 + y * 1.97 + 7.1;
    double n1 = vnoise2(x1, y1);
    double x2 = x1 * 2.03 + y1 * 0.29 - 5.7, y2 = -x1 * 0.29 + y1 * 2.03 + 13.9;
    double n2 = vnoise2(x2, y2);
    return n0 * 0.5714285714285714 + n1 * 0.2857142857142857 + n2 * 0.14285714285714285;
}

/* CSG primitives and smooth polynomial blending operators */
static inline double sd_sphere(Vec3 p, Vec3 c, double r) { return v3_len(v3_sub(p, c)) - r; }

static inline double sd_round_box(Vec3 p, Vec3 c, Vec3 b, double rad) {
    double qx = fabs_d(p.x - c.x) - b.x, qy = fabs_d(p.y - c.y) - b.y, qz = fabs_d(p.z - c.z) - b.z;
    double ox = fmax2(qx, 0.0), oy = fmax2(qy, 0.0), oz = fmax2(qz, 0.0);
    return sqrt(ox * ox + oy * oy + oz * oz) + fmin2(fmax2(qx, fmax2(qy, qz)), 0.0) - rad;
}

static inline double sd_capsule(Vec3 p, Vec3 a, Vec3 b, double r) {
    Vec3 pa = v3_sub(p, a), ba = v3_sub(b, a);
    double h = clamp01(v3_dot(pa, ba) / v3_dot(ba, ba));
    return v3_len(v3_sub(pa, v3_scale(ba, h))) - r;
}

static inline double sd_cyl_y(Vec3 p, Vec3 c, double r, double half_h) {
    double dx = p.x - c.x, dz = p.z - c.z;
    double dr = sqrt(dx * dx + dz * dz) - r, dy = fabs_d(p.y - c.y) - half_h;
    double ox = fmax2(dr, 0.0), oy = fmax2(dy, 0.0);
    return fmin2(fmax2(dr, dy), 0.0) + sqrt(ox * ox + oy * oy);
}

static inline double sd_cyl_z(Vec3 p, double cx, double cy, double r) {
    double dx = p.x - cx, dy = p.y - cy;
    return sqrt(dx * dx + dy * dy) - r;
}

static inline double sd_torus_tilted(Vec3 p, Vec3 c, double r_maj, double r_min) {
    double dx = p.x - c.x, dy = p.y - c.y, dz = p.z - c.z;
    double ry = dy * 0.8 - dz * 0.6, rz = dy * 0.6 + dz * 0.8;
    double rx2 = dx * 0.96 - ry * 0.28, ry2 = dx * 0.28 + ry * 0.96;
    double qx = sqrt(rx2 * rx2 + rz * rz) - r_maj;
    return sqrt(qx * qx + ry2 * ry2) - r_min;
}

static inline double sd_octahedron(Vec3 p, Vec3 c, double s) {
    return (fabs_d(p.x - c.x) + fabs_d(p.y - c.y) + fabs_d(p.z - c.z) - s) * 0.5773502691896257;
}

static inline double smin_poly(double a, double b, double k) {
    double h = fmax2(k - fabs_d(a - b), 0.0) / k;
    return fmin2(a, b) - h * h * k * 0.25;
}

static inline double smax_poly(double a, double b, double k) { return -smin_poly(-a, -b, k); }

/* Complete 3D CSG Monument Scene SDF */
static SdfHit scene_sdf(Vec3 p) {
    double plinth = sd_round_box(p, v3(0.0, -0.94, 0.0), v3(1.58, 0.16, 1.24), 0.05);
    double body = sd_round_box(p, v3(0.0, 0.14, 0.0), v3(0.88, 0.96, 0.48), 0.07);
    double mono = smin_poly(plinth, body, 0.14);
    double arch_cut = sd_cyl_z(p, 0.0, 0.08, 0.52);
    double alcove_cut = sd_sphere(p, v3(0.0, 0.48, 0.34), 0.44);
    Vec3 sym_p = v3(fabs_d(p.x), p.y, p.z);
    double flute_cut = sd_capsule(sym_p, v3(0.92, -0.58, 0.0), v3(0.92, 0.84, 0.0), 0.14);
    double d_stone = smax_poly(-arch_cut, mono, 0.08);
    d_stone = smax_poly(-alcove_cut, d_stone, 0.07);
    d_stone = smax_poly(-flute_cut, d_stone, 0.05);

    double ring = sd_torus_tilted(p, v3(0.0, 0.16, 0.06), 0.76, 0.068);
    double pil_shaft = sd_cyl_y(sym_p, v3(1.42, -0.14, 0.26), 0.13, 0.92);
    double pil_cap = sd_sphere(sym_p, v3(1.42, 0.84, 0.26), 0.19);
    double d_bronze = fmin2(ring, smin_poly(pil_shaft, pil_cap, 0.09));

    double oct = sd_octahedron(p, v3(0.0, 0.16, 0.06), 0.56);
    double core_sph = sd_sphere(p, v3(0.0, 0.16, 0.06), 0.38);
    double d_jade = fmax2(oct, core_sph);

    double d = p.y + 1.15;
    int64_t mat = 4;
    if (d_stone < d) { d = d_stone; mat = 1; }
    if (d_bronze < d) { d = d_bronze; mat = 2; }
    if (d_jade < d) { d = d_jade; mat = 3; }
    SdfHit out = {d, mat};
    return out;
}

static inline double scene_dist(Vec3 p) { return scene_sdf(p).d; }

/* 4-tap Inigo Quilez tetrahedral surface normal */
static Vec3 calc_normal(Vec3 p) {
    double e = 0.0005;
    double d0 = scene_dist(v3(p.x + e, p.y - e, p.z - e));
    double d1 = scene_dist(v3(p.x - e, p.y - e, p.z + e));
    double d2 = scene_dist(v3(p.x - e, p.y + e, p.z - e));
    double d3 = scene_dist(v3(p.x + e, p.y + e, p.z + e));
    return v3_norm(v3(d0 - d1 - d2 + d3, -d0 - d1 + d2 + d3, -d0 + d1 - d2 + d3));
}

/* Primary sphere-tracer with distance-scaled epsilon */
static MarchOut sphere_trace(Vec3 ro, Vec3 rd) {
    double t = 0.02;
    int64_t steps = 0;
    for (int64_t i = 0; i < 112; i++) {
        steps++;
        SdfHit h = scene_sdf(v3_add(ro, v3_scale(rd, t)));
        if (h.d < 0.00025 * (1.0 + 0.08 * t)) {
            MarchOut out = {1, t, h.mat, steps};
            return out;
        }
        t += h.d;
        if (t > 36.0) break;
    }
    MarchOut miss = {0, t, 0, steps};
    return miss;
}

/* Improved soft penumbra shadow raymarcher (Aaltonen / IQ triangulation) */
static ShadowOut soft_shadow(Vec3 ro, Vec3 rd, double t_min, double t_max, double k, int64_t max_st) {
    double res = 1.0, ph = 1.0e10, t = t_min;
    int64_t steps = 0;
    for (int64_t i = 0; i < max_st; i++) {
        steps++;
        double h = scene_dist(v3_add(ro, v3_scale(rd, t)));
        if (h < 0.0002) { ShadowOut blocked = {0.0, steps}; return blocked; }
        double y = (h * h) / (2.0 * ph);
        double d2 = h * h - y * y;
        double d = d2 > 0.0 ? sqrt(d2) : 0.0;
        res = fmin2(res, (k * d) / fmax2(0.0001, t - y));
        ph = h;
        t += clamp_d(h, 0.015, 0.65);
        if (res < 0.002 || t > t_max) break;
    }
    double r = clamp01(res);
    ShadowOut out = {r * r * (3.0 - 2.0 * r), steps};
    return out;
}

/* Multi-sample SDF + tilted hemisphere ambient occlusion (12 taps) */
static AoOut calc_ao(Vec3 pos, Vec3 nrm, double phase_t) {
    Vec3 up = fabs_d(nrm.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 t1 = v3_norm(v3_cross(up, nrm));
    Vec3 t2 = v3_cross(nrm, t1);
    double t2_sq = phase_t * phase_t, inv_d = 1.0 / (1.0 + t2_sq);
    double ca = (1.0 - t2_sq) * inv_d, sa = (2.0 * phase_t) * inv_d;

    double occ = 0.0, sca = 1.0;
    for (int64_t i = 0; i < 6; i++) {
        double h = 0.028 + 0.115 * (double)i;
        double d = scene_dist(v3_add(pos, v3_scale(nrm, h)));
        occ += fmax2(0.0, h - d) * sca;
        sca *= 0.62;
    }
    double ox[6] = {1.0, 0.5, -0.5, -1.0, -0.5, 0.5};
    double oy[6] = {0.0, 0.8660254037844386, 0.8660254037844386, 0.0, -0.8660254037844386, -0.8660254037844386};
    double hemi_occ = 0.0;
    for (int64_t j = 0; j < 6; j++) {
        double rx = ox[j] * ca - oy[j] * sa, ry = ox[j] * sa + oy[j] * ca;
        Vec3 tang = v3_add(v3_scale(t1, rx * 0.69), v3_scale(t2, ry * 0.69));
        Vec3 dir = v3_norm(v3_add(v3_scale(nrm, 0.72), tang));
        double h = 0.16 + 0.07 * (double)(j & 1);
        double d = scene_dist(v3_add(pos, v3_scale(dir, h)));
        hemi_occ += fmax2(0.0, (h - d) / h);
    }
    AoOut out = {clamp01(1.0 - 1.55 * occ - 0.12 * hemi_occ), 12};
    return out;
}

/* 2D procedural material evaluator for triplanar projection */
static double mat_pattern2d(double u, double v, int64_t mat) {
    if (mat == 1) {
        double n = fbm2(u * 2.4, v * 2.4);
        double sv = v * 3.0 + n * 0.55;
        double strata = fabs_d(2.0 * (sv - (double)floor_i(sv)) - 1.0);
        double bx = fabs_d(u * 1.8 - (double)floor_i(u * 1.8) - 0.5);
        double by = fabs_d(v * 2.2 - (double)floor_i(v * 2.2) - 0.5);
        double mortar = (bx > 0.465 || by > 0.465) ? 0.35 : 1.0;
        return clamp01((0.45 * n + 0.55 * strata) * mortar);
    }
    if (mat == 2) {
        double fine = fbm2(u * 8.5, v * 1.6);
        double wear = vnoise2(u * 2.2 + 3.1, v * 2.2 - 1.7);
        return clamp01(0.65 * fine + 0.35 * wear);
    }
    if (mat == 3) {
        double n = fbm2(u * 4.2, v * 4.2);
        double ridge = 1.0 - fabs_d(2.0 * n - 1.0);
        return clamp01(ridge * ridge);
    }
    double n = fbm2(u * 1.9, v * 1.9);
    double gx = fabs_d(u * 1.25 - (double)floor_i(u * 1.25) - 0.5);
    double gy = fabs_d(v * 1.25 - (double)floor_i(v * 1.25) - 0.5);
    double grout = (gx > 0.47 || gy > 0.47) ? 0.25 : 1.0;
    return clamp01((0.35 + 0.65 * n) * grout);
}

static inline Vec3 triplanar_weights(Vec3 nrm) {
    double ax = fabs_d(nrm.x), ay = fabs_d(nrm.y), az = fabs_d(nrm.z);
    double wx = ax * ax * ax * ax, wy = ay * ay * ay * ay, wz = az * az * az * az;
    double inv = 1.0 / (wx + wy + wz + 1.0e-12);
    return v3(wx * inv, wy * inv, wz * inv);
}

static double triplanar_val(Vec3 p, Vec3 w, int64_t mat) {
    return mat_pattern2d(p.y, p.z, mat) * w.x
         + mat_pattern2d(p.x, p.z, mat) * w.y
         + mat_pattern2d(p.x, p.y, mat) * w.z;
}

static SurfSample eval_triplanar_surface(Vec3 p, Vec3 nrm, int64_t mat, double ao) {
    Vec3 w = triplanar_weights(nrm);
    double h0 = triplanar_val(p, w, mat);
    Vec3 alb;
    double rough, metal;
    if (mat == 1) {
        alb = v3_lerp(v3(0.46, 0.42, 0.36), v3(0.84, 0.79, 0.70), h0);
        rough = 0.72 - 0.18 * h0; metal = 0.04;
    } else if (mat == 2) {
        Vec3 bronze = v3_lerp(v3(0.56, 0.38, 0.19), v3(0.88, 0.67, 0.36), h0);
        alb = v3_lerp(v3(0.24, 0.48, 0.42), bronze, clamp01(0.35 + 0.65 * ao));
        rough = 0.32 + 0.22 * (1.0 - h0); metal = 0.85;
    } else if (mat == 3) {
        alb = v3_lerp(v3(0.08, 0.34, 0.31), v3(0.34, 0.82, 0.68), h0);
        rough = 0.18 + 0.14 * (1.0 - h0); metal = 0.15;
    } else {
        alb = v3_lerp(v3(0.16, 0.18, 0.21), v3(0.38, 0.41, 0.45), h0);
        rough = 0.68 - 0.15 * h0; metal = 0.05;
    }
    SurfSample out = {alb, rough, metal, h0};
    return out;
}

static Vec3 perturb_triplanar_normal(Vec3 p, Vec3 nrm, int64_t mat, double h0, double strength) {
    Vec3 w = triplanar_weights(nrm);
    double eps = 0.005;
    double gx = (triplanar_val(v3(p.x + eps, p.y, p.z), w, mat) - h0) / eps;
    double gy = (triplanar_val(v3(p.x, p.y + eps, p.z), w, mat) - h0) / eps;
    double gz = (triplanar_val(v3(p.x, p.y, p.z + eps), w, mat) - h0) / eps;
    Vec3 grad = v3(gx, gy, gz);
    Vec3 tgrad = v3_sub(grad, v3_scale(nrm, v3_dot(grad, nrm)));
    return v3_norm(v3_sub(nrm, v3_scale(tgrad, strength)));
}

static inline double aces_tonemap(double x) {
    return clamp01((x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14));
}

static Vec3 sky_color(Vec3 rd) {
    return v3_lerp(v3(0.66, 0.74, 0.84), v3(0.18, 0.34, 0.62), clamp01(0.5 * rd.y + 0.5));
}

static PixelOut shade_ray(Vec3 ro, Vec3 rd, double ao_phase) {
    MarchOut m = sphere_trace(ro, rd);
    if (m.hit == 0) {
        Vec3 sky = sky_color(rd);
        Vec3 mapped = v3(sqrt(aces_tonemap(sky.x)), sqrt(aces_tonemap(sky.y)), sqrt(aces_tonemap(sky.z)));
        PixelOut miss = {mapped, 0, m.steps, 0, 0};
        return miss;
    }
    Vec3 pos = v3_add(ro, v3_scale(rd, m.t));
    Vec3 nrm = calc_normal(pos);
    Vec3 view = v3_scale(rd, -1.0);
    AoOut ao_r = calc_ao(pos, nrm, ao_phase);
    SurfSample surf = eval_triplanar_surface(pos, nrm, m.mat, ao_r.ao);
    Vec3 sn = perturb_triplanar_normal(pos, nrm, m.mat, surf.bump, (m.mat == 3) ? 0.035 : 0.055);
    Vec3 sun_dir = v3_norm(v3(0.68, 0.72, 0.54));
    Vec3 rim_dir = v3_norm(v3(-0.62, 0.52, -0.45));
    Vec3 bias_pos = v3_add(pos, v3_scale(nrm, 0.004));
    ShadowOut sh_key = soft_shadow(bias_pos, sun_dir, 0.03, 14.0, 14.0, 44);
    ShadowOut sh_rim = soft_shadow(bias_pos, rim_dir, 0.04, 10.0, 8.0, 28);

    double ndotl_k = fmax2(0.0, v3_dot(sn, sun_dir));
    double ndotl_r = fmax2(0.0, v3_dot(sn, rim_dir));
    double ndotv = fmax2(0.0, v3_dot(sn, view));
    Vec3 half_k = v3_norm(v3_add(sun_dir, view));
    double ndoth_k = fmax2(0.0, v3_dot(sn, half_k));
    int64_t shin = (surf.rough < 0.35) ? 32 : ((surf.rough < 0.55) ? 16 : 8);
    double spec_k = pow_spec(ndoth_k, shin) * (1.2 - surf.rough);
    double f0 = 0.04 + 0.76 * surf.metal;
    double fres = f0 + (1.0 - f0) * pow5(1.0 - ndotv);
    Vec3 spec_tint = v3_lerp(v3(1.0, 0.96, 0.90), surf.alb, surf.metal);
    Vec3 key_col = v3(1.55, 1.38, 1.12), rim_col = v3(0.42, 0.58, 0.85);
    double diff_scale = 1.0 - 0.65 * surf.metal;
    Vec3 diff_k = v3_scale(v3_mul(surf.alb, key_col), ndotl_k * sh_key.sh * diff_scale);
    Vec3 diff_r = v3_scale(v3_mul(surf.alb, rim_col), ndotl_r * sh_rim.sh * diff_scale);
    Vec3 spec_c = v3_scale(v3_mul(spec_tint, key_col), spec_k * fres * sh_key.sh);
    Vec3 amb_light = v3_lerp(v3(0.14, 0.12, 0.10), v3(0.32, 0.42, 0.58), clamp01(0.5 + 0.5 * sn.y));
    Vec3 amb_c = v3_scale(v3_mul(surf.alb, amb_light), ao_r.ao);
    Vec3 rim_glow = (m.mat == 3) ? v3_scale(v3(0.10, 0.38, 0.32), fres * ao_r.ao) : v3(0.0, 0.0, 0.0);
    Vec3 lin = v3_add(v3_add(diff_k, diff_r), v3_add(v3_add(spec_c, amb_c), rim_glow));
    Vec3 fogged = v3_lerp(sky_color(rd), lin, 1.0 / (1.0 + 0.0085 * m.t * m.t));
    Vec3 mapped = v3(sqrt(aces_tonemap(fogged.x)), sqrt(aces_tonemap(fogged.y)), sqrt(aces_tonemap(fogged.z)));
    PixelOut out = {mapped, 1, m.steps, sh_key.steps + sh_rim.steps, ao_r.steps};
    return out;
}

static inline void fnv_byte(uint32_t *hi, uint32_t *lo, uint32_t b) {
    uint64_t xlo = (uint64_t)(*lo ^ (b & 255u));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + (plo >> 32) + ((xlo & 16777215ULL) << 8)) & 0xffffffffULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(plo & 0xffffffffULL);
}

static inline int64_t to_q(double x, double scale_f) { return (int64_t)(x * scale_f + 0.5); }

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        int64_t next = acc * 10 + (int64_t)(s[i] - '0');
        if (next > 1000000) return def_val;
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t width = 192, height = 144 * scale, pixels = width * height;
    double inv_w = 1.0 / (double)width, inv_h = 1.0 / (double)height, aspect = 4.0 / 3.0;
    Vec3 cam_pos = v3(0.45, 0.92, 3.85), cam_tgt = v3(0.0, 0.06, 0.02);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    uint32_t rng = 2654435769u, fhi = 3421674724u, flo = 2216829733u;
    int64_t hits = 0, march_steps = 0, sh_steps = 0, ao_steps = 0, r_sum = 0, g_sum = 0, b_sum = 0;
    for (int64_t idx = 0; idx < pixels; idx++) {
        int64_t py = idx / width, px = idx - py * width;
        rng = rng_next(rng); double jx = (rng_f01(rng) - 0.5) * 0.5;
        rng = rng_next(rng); double jy = (rng_f01(rng) - 0.5) * 0.5;
        rng = rng_next(rng); double ao_phase = rng_f01(rng) * 2.0 - 1.0;
        double v = 1.0 - 2.0 * (((double)py + 0.5 + jy) * inv_h);
        double u = (2.0 * (((double)px + 0.5 + jx) * inv_w) - 1.0) * aspect;
        Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 2.10)));
        PixelOut po = shade_ray(cam_pos, rd, ao_phase);
        fnv_byte(&fhi, &flo, (uint32_t)to_q(po.col.x, 255.0));
        fnv_byte(&fhi, &flo, (uint32_t)to_q(po.col.y, 255.0));
        fnv_byte(&fhi, &flo, (uint32_t)to_q(po.col.z, 255.0));
        fnv_byte(&fhi, &flo, (uint32_t)(po.hit + (po.steps & 15) * 2));
        hits += po.hit; march_steps += po.steps; sh_steps += po.sh_steps; ao_steps += po.ao_steps;
        r_sum += to_q(po.col.x, 10000.0); g_sum += to_q(po.col.y, 10000.0); b_sum += to_q(po.col.z, 10000.0);
    }
    printf("render_signed_dist_csg_ao scale=%lld width=%lld height=%lld pixels=%lld "
           "hits=%lld march_steps=%lld sh_steps=%lld ao_steps=%lld "
           "r_sum=%lld g_sum=%lld b_sum=%lld fnv64=%08x%08x\n",
           (long long)scale, (long long)width, (long long)height, (long long)pixels,
           (long long)hits, (long long)march_steps, (long long)sh_steps, (long long)ao_steps,
           (long long)r_sum, (long long)g_sum, (long long)b_sum, fhi, flo);
    return 0;
}
