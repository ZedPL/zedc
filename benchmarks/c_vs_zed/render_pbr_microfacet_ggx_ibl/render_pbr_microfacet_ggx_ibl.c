/*
 * Physically-Based Cook-Torrance GGX Microfacet BRDF Renderer with Schlick Fresnel and Split-Sum IBL.
 *
 * Deterministic bit-exact C99 counterpart of
 * benchmarks/c_vs_zed/render_pbr_microfacet_ggx_ibl/render_pbr_microfacet_ggx_ibl.zed.
 * Uses strict IEEE-754 double arithmetic + hardware sqrt only (zero libm transcendentals).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define PI_D      3.14159265358979323846
#define INV_PI_D  0.31830988618379067154
#define HALF_PI_D 1.57079632679489661923

#define LUT_DIM   32
#define IRR_DIM   16
#define ENV_DIM   32
#define ENV_MIPS  5
#define BRDF_SPP  64
#define IRR_SPP   96
#define ENV_SPP   48
#define NUM_SPH   12

typedef struct { double x, y, z; } Vec3;
typedef struct { double x, y; } Vec2;
typedef struct {
    int hit;
    double t;
    Vec3 pos;
    Vec3 nrm;
    Vec3 alb;
    double rough;
    double metal;
} HitInfo;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }
static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return ((double)t > x) ? (t - 1) : t;
}

static inline Vec3 v3(double x, double y, double z) { Vec3 r = {x, y, z}; return r; }
static inline Vec2 v2(double x, double y) { Vec2 r = {x, y}; return r; }
static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 v3_norm(Vec3 a) {
    double l2 = v3_dot(a, a);
    return l2 <= 1.0e-18 ? v3(0.0, 1.0, 0.0) : v3_scale(a, 1.0 / sqrt(l2));
}
static inline Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}
static inline Vec3 v3_reflect(Vec3 i, Vec3 n) {
    return v3_sub(i, v3_scale(n, 2.0 * v3_dot(i, n)));
}

static inline Vec2 sincos_oct(double x) {
    double x2 = x * x;
    double s = x * (1.0 + x2 * (-0.16666666666666666
        + x2 * (0.008333333333333333
        + x2 * (-0.0001984126984126984
        + x2 * (2.755731922398589e-6 - x2 * 2.505210838544172e-8)))));
    double c = 1.0 + x2 * (-0.5
        + x2 * (0.041666666666666664
        + x2 * (-0.001388888888888889
        + x2 * (2.48015873015873e-5
        + x2 * (-2.755731922398589e-7 + x2 * 2.08767569878681e-9)))));
    return v2(s, c);
}

static inline Vec2 sincos_unit(double t) {
    double u = t - (double)floor_i(t);
    double qf = u * 4.0;
    int64_t q = floor_i(qf);
    double f = qf - (double)q;
    Vec2 sc = (f <= 0.5) ? sincos_oct(f * HALF_PI_D) : sincos_oct((1.0 - f) * HALF_PI_D);
    double s = (f <= 0.5) ? sc.x : sc.y;
    double c = (f <= 0.5) ? sc.y : sc.x;
    if (q == 0) return v2(s, c);
    if (q == 1) return v2(c, -s);
    if (q == 2) return v2(-s, -c);
    return v2(-c, s);
}

static inline double vdc_radical_inv(uint32_t bits) {
    uint32_t b = (bits << 16) | (bits >> 16);
    b = ((b & 0x00ff00ffu) << 8) | ((b & 0xff00ff00u) >> 8);
    b = ((b & 0x0f0f0f0fu) << 4) | ((b & 0xf0f0f0f0u) >> 4);
    b = ((b & 0x33333333u) << 2) | ((b & 0xccccccccu) >> 2);
    b = ((b & 0x55555555u) << 1) | ((b & 0xaaaaaaaau) >> 1);
    return (double)b * 2.3283064365386963e-10;
}

static inline Vec2 oct_encode(Vec3 v) {
    double l1 = fabs_d(v.x) + fabs_d(v.y) + fabs_d(v.z);
    double inv = (l1 > 1.0e-18) ? (1.0 / l1) : 1.0;
    double ox = v.x * inv;
    double oy = v.y * inv;
    if (v.z < 0.0) {
        double nx = (1.0 - fabs_d(oy)) * (ox >= 0.0 ? 1.0 : -1.0);
        double ny = (1.0 - fabs_d(ox)) * (oy >= 0.0 ? 1.0 : -1.0);
        ox = nx;
        oy = ny;
    }
    return v2(ox * 0.5 + 0.5, oy * 0.5 + 0.5);
}

static inline Vec3 oct_decode(double u, double v) {
    double ox = u * 2.0 - 1.0;
    double oy = v * 2.0 - 1.0;
    double oz = 1.0 - fabs_d(ox) - fabs_d(oy);
    if (oz < 0.0) {
        double nx = (1.0 - fabs_d(oy)) * (ox >= 0.0 ? 1.0 : -1.0);
        double ny = (1.0 - fabs_d(ox)) * (oy >= 0.0 ? 1.0 : -1.0);
        ox = nx;
        oy = ny;
    }
    return v3_norm(v3(ox, oy, oz));
}

static inline Vec3 importance_sample_ggx(double u1, double u2, double rough, Vec3 n) {
    double a = rough * rough;
    double a2 = a * a;
    Vec2 sc = sincos_unit(u1);
    double cos_t = sqrt(fmax2(0.0, (1.0 - u2) / (1.0 + (a2 - 1.0) * u2)));
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
    double hx = sc.y * sin_t;
    double hy = sc.x * sin_t;
    double hz = cos_t;
    Vec3 up = (fabs_d(n.z) < 0.999) ? v3(0.0, 0.0, 1.0) : v3(1.0, 0.0, 0.0);
    Vec3 tx = v3_norm(v3_cross(up, n));
    Vec3 ty = v3_cross(n, tx);
    return v3_norm(v3_add(v3_add(v3_scale(tx, hx), v3_scale(ty, hy)), v3_scale(n, hz)));
}

static inline double pow5_d(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static inline double g_schlick_ggx(double ndotx, double k) {
    return ndotx / (ndotx * (1.0 - k) + k);
}

static inline double g_smith_ibl(double ndotv, double ndotl, double rough) {
    double k = (rough * rough) * 0.5;
    return g_schlick_ggx(ndotv, k) * g_schlick_ggx(ndotl, k);
}

static inline double g_smith_dir(double ndotv, double ndotl, double rough) {
    double r1 = rough + 1.0;
    double k = (r1 * r1) * 0.125;
    return g_schlick_ggx(ndotv, k) * g_schlick_ggx(ndotl, k);
}

static inline double distribution_ggx(double ndoth, double rough) {
    double a = rough * rough;
    double a2 = a * a;
    double denom = ndoth * ndoth * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * denom * denom + 1.0e-12);
}

static inline Vec3 fresnel_schlick(double cos_t, Vec3 f0) {
    double f = pow5_d(clamp01(1.0 - cos_t));
    return v3(f0.x + (1.0 - f0.x) * f, f0.y + (1.0 - f0.y) * f, f0.z + (1.0 - f0.z) * f);
}

static inline Vec3 fresnel_schlick_rough(double cos_t, Vec3 f0, double rough) {
    double f = pow5_d(clamp01(1.0 - cos_t));
    double mr = 1.0 - rough;
    double rx = fmax2(mr, f0.x);
    double ry = fmax2(mr, f0.y);
    double rz = fmax2(mr, f0.z);
    return v3(f0.x + (rx - f0.x) * f, f0.y + (ry - f0.y) * f, f0.z + (rz - f0.z) * f);
}

static Vec2 integrate_brdf(double ndotv, double rough) {
    Vec3 v = v3(sqrt(fmax2(0.0, 1.0 - ndotv * ndotv)), 0.0, ndotv);
    Vec3 n = v3(0.0, 0.0, 1.0);
    double acc_a = 0.0;
    double acc_b = 0.0;
    for (int i = 0; i < BRDF_SPP; i++) {
        double u1 = (double)i * (1.0 / (double)BRDF_SPP);
        double u2 = vdc_radical_inv((uint32_t)i);
        Vec3 h = importance_sample_ggx(u1, u2, rough, n);
        Vec3 l = v3_norm(v3_sub(v3_scale(h, 2.0 * v3_dot(v, h)), v));
        double ndotl = fmax2(l.z, 0.0);
        double ndoth = fmax2(h.z, 0.0);
        double vdoth = fmax2(v3_dot(v, h), 0.0);
        if (ndotl > 0.0) {
            double g = g_smith_ibl(ndotv, ndotl, rough);
            double g_vis = (g * vdoth) / (ndoth * ndotv + 1.0e-12);
            double fc = pow5_d(1.0 - vdoth);
            acc_a += (1.0 - fc) * g_vis;
            acc_b += fc * g_vis;
        }
    }
    double inv = 1.0 / (double)BRDF_SPP;
    return v2(acc_a * inv, acc_b * inv);
}

static Vec3 eval_env_hdr(Vec3 d) {
    Vec3 dn = v3_norm(d);
    double up = clamp01(dn.y * 0.5 + 0.5);
    Vec3 sky = v3_lerp(v3(0.38, 0.34, 0.30), v3(0.16, 0.36, 0.78), up);
    double gnd = clamp01(-dn.y * 2.4);
    Vec3 base = v3_lerp(sky, v3(0.14, 0.12, 0.10), gnd);

    Vec3 sun_dir = v3_norm(v3(0.58, 0.64, 0.50));
    double sd = fmax2(v3_dot(dn, sun_dir), 0.0);
    double sd4 = sd * sd * sd * sd;
    double sd16 = sd4 * sd4 * sd4 * sd4;
    double sun_core = (sd > 0.985) ? 14.0 : 0.0;
    Vec3 sun = v3_scale(v3(1.15, 0.92, 0.68), sun_core + 2.8 * sd16 + 0.35 * sd4);

    Vec3 fill_dir = v3_norm(v3(-0.62, 0.52, 0.58));
    double fd = fmax2(v3_dot(dn, fill_dir), 0.0);
    double fd8 = fd * fd * fd * fd;
    fd8 = fd8 * fd8;
    Vec3 fill = v3_scale(v3(0.60, 0.84, 1.25), 2.4 * fd8);

    Vec3 rim_dir = v3_norm(v3(0.12, 0.38, -0.92));
    double rd = fmax2(v3_dot(dn, rim_dir), 0.0);
    double rd8 = rd * rd * rd * rd;
    rd8 = rd8 * rd8;
    Vec3 rim = v3_scale(v3(1.30, 0.72, 0.34), 3.6 * rd8);

    return v3_add(v3_add(base, sun), v3_add(fill, rim));
}

static Vec3 convolve_irradiance(Vec3 n) {
    Vec3 up = (fabs_d(n.z) < 0.999) ? v3(0.0, 0.0, 1.0) : v3(1.0, 0.0, 0.0);
    Vec3 tx = v3_norm(v3_cross(up, n));
    Vec3 ty = v3_cross(n, tx);
    Vec3 acc = v3(0.0, 0.0, 0.0);
    for (int i = 0; i < IRR_SPP; i++) {
        double u1 = (double)i * (1.0 / (double)IRR_SPP);
        double u2 = vdc_radical_inv((uint32_t)i);
        Vec2 sc = sincos_unit(u1);
        double r = sqrt(u2);
        double z = sqrt(fmax2(0.0, 1.0 - u2));
        Vec3 sample_dir = v3_norm(v3_add(
            v3_add(v3_scale(tx, r * sc.y), v3_scale(ty, r * sc.x)),
            v3_scale(n, z)));
        acc = v3_add(acc, eval_env_hdr(sample_dir));
    }
    return v3_scale(acc, 1.0 / (double)IRR_SPP);
}

static Vec3 prefilter_env_texel(Vec3 n, double rough) {
    if (rough <= 0.001) return eval_env_hdr(n);
    Vec3 acc = v3(0.0, 0.0, 0.0);
    double tw = 0.0;
    for (int i = 0; i < ENV_SPP; i++) {
        double u1 = (double)i * (1.0 / (double)ENV_SPP);
        double u2 = vdc_radical_inv((uint32_t)i);
        Vec3 h = importance_sample_ggx(u1, u2, rough, n);
        Vec3 l = v3_norm(v3_sub(v3_scale(h, 2.0 * v3_dot(n, h)), n));
        double ndotl = fmax2(v3_dot(n, l), 0.0);
        if (ndotl > 0.0) {
            acc = v3_add(acc, v3_scale(eval_env_hdr(l), ndotl));
            tw += ndotl;
        }
    }
    return (tw > 1.0e-12) ? v3_scale(acc, 1.0 / tw) : eval_env_hdr(n);
}

static Vec2 sample_brdf_lut(const double *la, const double *lb, double ndotv, double rough) {
    double fx = clamp01(ndotv) * (double)(LUT_DIM - 1);
    double fy = clamp01(rough) * (double)(LUT_DIM - 1);
    int64_t x0 = floor_i(fx);
    int64_t y0 = floor_i(fy);
    int64_t x1 = (x0 + 1 < LUT_DIM) ? (x0 + 1) : (LUT_DIM - 1);
    int64_t y1 = (y0 + 1 < LUT_DIM) ? (y0 + 1) : (LUT_DIM - 1);
    double tx = fx - (double)x0;
    double ty = fy - (double)y0;
    int64_t i00 = y0 * LUT_DIM + x0;
    int64_t i10 = y0 * LUT_DIM + x1;
    int64_t i01 = y1 * LUT_DIM + x0;
    int64_t i11 = y1 * LUT_DIM + x1;
    double a0 = la[i00] + (la[i10] - la[i00]) * tx;
    double a1 = la[i01] + (la[i11] - la[i01]) * tx;
    double b0 = lb[i00] + (lb[i10] - lb[i00]) * tx;
    double b1 = lb[i01] + (lb[i11] - lb[i01]) * tx;
    return v2(a0 + (a1 - a0) * ty, b0 + (b1 - b0) * ty);
}

static Vec3 sample_oct_rgb(const double *rr, const double *gg, const double *bb,
                           int64_t base, int64_t dim, Vec3 d) {
    Vec2 uv = oct_encode(v3_norm(d));
    double fx = clamp01(uv.x) * (double)(dim - 1);
    double fy = clamp01(uv.y) * (double)(dim - 1);
    int64_t x0 = floor_i(fx);
    int64_t y0 = floor_i(fy);
    int64_t x1 = (x0 + 1 < dim) ? (x0 + 1) : (dim - 1);
    int64_t y1 = (y0 + 1 < dim) ? (y0 + 1) : (dim - 1);
    double tx = fx - (double)x0;
    double ty = fy - (double)y0;
    int64_t i00 = base + y0 * dim + x0;
    int64_t i10 = base + y0 * dim + x1;
    int64_t i01 = base + y1 * dim + x0;
    int64_t i11 = base + y1 * dim + x1;
    double r0 = rr[i00] + (rr[i10] - rr[i00]) * tx;
    double r1 = rr[i01] + (rr[i11] - rr[i01]) * tx;
    double g0 = gg[i00] + (gg[i10] - gg[i00]) * tx;
    double g1 = gg[i01] + (gg[i11] - gg[i01]) * tx;
    double b0 = bb[i00] + (bb[i10] - bb[i00]) * tx;
    double b1 = bb[i01] + (bb[i11] - bb[i01]) * tx;
    return v3(r0 + (r1 - r0) * ty, g0 + (g1 - g0) * ty, b0 + (b1 - b0) * ty);
}

static Vec3 sample_prefiltered(const double *er, const double *eg, const double *eb,
                               Vec3 r_dir, double rough) {
    double fm = clamp01(rough) * (double)(ENV_MIPS - 1);
    int64_t m0 = floor_i(fm);
    int64_t m1 = (m0 + 1 < ENV_MIPS) ? (m0 + 1) : (ENV_MIPS - 1);
    double tm = fm - (double)m0;
    int64_t stride = ENV_DIM * ENV_DIM;
    Vec3 c0 = sample_oct_rgb(er, eg, eb, m0 * stride, ENV_DIM, r_dir);
    Vec3 c1 = sample_oct_rgb(er, eg, eb, m1 * stride, ENV_DIM, r_dir);
    return v3_lerp(c0, c1, tm);
}

static inline Vec3 sphere_center(int64_t idx) {
    int64_t row = idx / 4;
    int64_t col = idx - row * 4;
    double cx = ((double)col - 1.5) * 1.12;
    double cy = (1.0 - (double)row) * 0.98 + 0.18;
    double cz = -0.35 * (double)row - 0.15 * fabs_d((double)col - 1.5);
    return v3(cx, cy, cz);
}

static inline double sphere_rough(int64_t col) {
    if (col == 0) return 0.08;
    if (col == 1) return 0.28;
    if (col == 2) return 0.56;
    return 0.88;
}

static inline double sphere_metal(int64_t row) {
    if (row == 0) return 1.0;
    if (row == 1) return 0.5;
    return 0.0;
}

static inline Vec3 sphere_albedo(int64_t idx) {
    if (idx == 0) return v3(1.00, 0.77, 0.34);
    if (idx == 1) return v3(0.95, 0.64, 0.54);
    if (idx == 2) return v3(0.91, 0.92, 0.92);
    if (idx == 3) return v3(0.62, 0.60, 0.58);
    if (idx == 4) return v3(0.22, 0.45, 0.85);
    if (idx == 5) return v3(0.16, 0.72, 0.46);
    if (idx == 6) return v3(0.86, 0.18, 0.22);
    if (idx == 7) return v3(0.76, 0.52, 0.26);
    if (idx == 8) return v3(0.90, 0.88, 0.84);
    if (idx == 9) return v3(0.78, 0.36, 0.22);
    if (idx == 10) return v3(0.24, 0.62, 0.52);
    return v3(0.10, 0.11, 0.14);
}

static HitInfo intersect_scene(Vec3 ro, Vec3 rd) {
    HitInfo best;
    best.hit = 0;
    best.t = 1.0e9;
    best.pos = v3(0.0, 0.0, 0.0);
    best.nrm = v3(0.0, 1.0, 0.0);
    best.alb = v3(0.0, 0.0, 0.0);
    best.rough = 0.5;
    best.metal = 0.0;

    for (int64_t i = 0; i < NUM_SPH; i++) {
        Vec3 c = sphere_center(i);
        Vec3 oc = v3_sub(ro, c);
        double b = v3_dot(oc, rd);
        double cc = v3_dot(oc, oc) - 0.1764;
        double disc = b * b - cc;
        if (disc > 0.0) {
            double t = -b - sqrt(disc);
            if (t > 1.0e-4 && t < best.t) {
                Vec3 p = v3_add(ro, v3_scale(rd, t));
                int64_t row = i / 4;
                int64_t col = i - row * 4;
                best.hit = 1;
                best.t = t;
                best.pos = p;
                best.nrm = v3_norm(v3_sub(p, c));
                best.alb = sphere_albedo(i);
                best.rough = sphere_rough(col);
                best.metal = sphere_metal(row);
            }
        }
    }

    if (rd.y < -1.0e-6) {
        double tp = (-1.22 - ro.y) / rd.y;
        if (tp > 1.0e-4 && tp < best.t) {
            Vec3 p = v3_add(ro, v3_scale(rd, tp));
            int64_t gx = floor_i(p.x * 1.25);
            int64_t gz = floor_i(p.z * 1.25);
            int64_t chk = (gx + gz) & 1;
            best.hit = 1;
            best.t = tp;
            best.pos = p;
            best.nrm = v3(0.0, 1.0, 0.0);
            best.alb = chk ? v3(0.56, 0.54, 0.50) : v3(0.24, 0.25, 0.28);
            best.rough = chk ? 0.34 : 0.62;
            best.metal = 0.0;
        }
    }
    return best;
}

static double shadow_vis(Vec3 p, Vec3 ldir, double max_t) {
    for (int64_t i = 0; i < NUM_SPH; i++) {
        Vec3 c = sphere_center(i);
        Vec3 oc = v3_sub(p, c);
        double b = v3_dot(oc, ldir);
        double cc = v3_dot(oc, oc) - 0.1764;
        double disc = b * b - cc;
        if (disc > 0.0) {
            double t = -b - sqrt(disc);
            if (t > 1.0e-3 && t < max_t) return 0.0;
        }
    }
    return 1.0;
}

static Vec3 eval_direct_light(Vec3 pos, Vec3 n, Vec3 v, Vec3 alb, double rough, double metal,
                              Vec3 f0, Vec3 lpos, Vec3 lcol) {
    Vec3 to_l = v3_sub(lpos, pos);
    double d2 = v3_dot(to_l, to_l);
    double dist = sqrt(d2);
    Vec3 l = v3_scale(to_l, 1.0 / dist);
    double ndotl = fmax2(v3_dot(n, l), 0.0);
    if (ndotl <= 0.0) return v3(0.0, 0.0, 0.0);
    double vis = shadow_vis(v3_add(pos, v3_scale(n, 1.0e-3)), l, dist - 1.0e-2);
    if (vis <= 0.0) return v3(0.0, 0.0, 0.0);
    Vec3 h = v3_norm(v3_add(v, l));
    double ndotv = fmax2(v3_dot(n, v), 1.0e-4);
    double ndoth = fmax2(v3_dot(n, h), 0.0);
    double hdotv = fmax2(v3_dot(h, v), 0.0);
    double ndf = distribution_ggx(ndoth, rough);
    double g = g_smith_dir(ndotv, ndotl, rough);
    Vec3 f = fresnel_schlick(hdotv, f0);
    double spec_den = 4.0 * ndotv * ndotl + 1.0e-7;
    Vec3 spec = v3_scale(f, (ndf * g) / spec_den);
    Vec3 kd = v3_scale(v3(1.0 - f.x, 1.0 - f.y, 1.0 - f.z), 1.0 - metal);
    Vec3 diff = v3_scale(v3_mul(kd, alb), INV_PI_D);
    Vec3 rad = v3_scale(lcol, 1.0 / (d2 + 1.0));
    return v3_scale(v3_mul(v3_add(diff, spec), rad), ndotl * vis);
}

static inline double aces_tonemap(double x) {
    double a = x * (2.51 * x + 0.03);
    double b = x * (2.43 * x + 0.59) + 0.14;
    return clamp01(a / b);
}

static inline Vec3 aces_gamma(Vec3 c) {
    return v3(sqrt(aces_tonemap(c.x)), sqrt(aces_tonemap(c.y)), sqrt(aces_tonemap(c.z)));
}

static inline uint32_t rng_next(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline void fnv_byte(uint32_t *hi, uint32_t *lo, uint32_t b) {
    uint64_t xlo = (uint64_t)(*lo ^ (b & 255u));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + (plo >> 32)
        + ((xlo & 16777215ULL) << 8)) & 0xffffffffULL;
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
    int64_t lut_n = LUT_DIM * LUT_DIM;
    int64_t irr_n = IRR_DIM * IRR_DIM;
    int64_t env_n = ENV_MIPS * ENV_DIM * ENV_DIM;

    double *brdf_a = (double *)malloc((size_t)lut_n * sizeof(double));
    double *brdf_b = (double *)malloc((size_t)lut_n * sizeof(double));
    double *irr_r = (double *)malloc((size_t)irr_n * sizeof(double));
    double *irr_g = (double *)malloc((size_t)irr_n * sizeof(double));
    double *irr_b = (double *)malloc((size_t)irr_n * sizeof(double));
    double *env_r = (double *)malloc((size_t)env_n * sizeof(double));
    double *env_g = (double *)malloc((size_t)env_n * sizeof(double));
    double *env_b = (double *)malloc((size_t)env_n * sizeof(double));

    int64_t lut_sum = 0;
    for (int64_t idx = 0; idx < lut_n; idx++) {
        int64_t y = idx / LUT_DIM;
        int64_t x = idx - y * LUT_DIM;
        double ndotv = ((double)x + 0.5) * (1.0 / (double)LUT_DIM);
        double rough = ((double)y + 0.5) * (1.0 / (double)LUT_DIM);
        Vec2 ab = integrate_brdf(ndotv, rough);
        brdf_a[idx] = ab.x;
        brdf_b[idx] = ab.y;
        lut_sum += to_q(ab.x, 10000.0) + to_q(ab.y, 10000.0);
    }

    int64_t ibl_sum = 0;
    for (int64_t idx = 0; idx < irr_n; idx++) {
        int64_t y = idx / IRR_DIM;
        int64_t x = idx - y * IRR_DIM;
        Vec3 n = oct_decode(((double)x + 0.5) * (1.0 / (double)IRR_DIM),
                            ((double)y + 0.5) * (1.0 / (double)IRR_DIM));
        Vec3 c = convolve_irradiance(n);
        irr_r[idx] = c.x;
        irr_g[idx] = c.y;
        irr_b[idx] = c.z;
        ibl_sum += to_q(c.x + c.y + c.z, 1000.0);
    }

    int64_t mip_stride = ENV_DIM * ENV_DIM;
    for (int64_t idx = 0; idx < env_n; idx++) {
        int64_t m = idx / mip_stride;
        int64_t rem = idx - m * mip_stride;
        int64_t y = rem / ENV_DIM;
        int64_t x = rem - y * ENV_DIM;
        Vec3 n = oct_decode(((double)x + 0.5) * (1.0 / (double)ENV_DIM),
                            ((double)y + 0.5) * (1.0 / (double)ENV_DIM));
        double rough = (double)m * (1.0 / (double)(ENV_MIPS - 1));
        Vec3 c = prefilter_env_texel(n, rough);
        env_r[idx] = c.x;
        env_g[idx] = c.y;
        env_b[idx] = c.z;
        ibl_sum += to_q(c.x + c.y + c.z, 100.0);
    }

    int64_t width = 512;
    int64_t height = 384 * scale;
    int64_t pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    Vec3 cam_pos = v3(0.0, 0.45, 5.20);
    Vec3 cw = v3_norm(v3_sub(v3(0.0, 0.05, -0.30), cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    uint32_t rng = 2654435769u, fhi = 3421674724u, flo = 2216829733u;
    int64_t hits = 0, r_sum = 0, g_sum = 0, b_sum = 0;
    for (int64_t idx = 0; idx < pixels; idx++) {
        int64_t py = idx / width;
        int64_t px = idx - py * width;
        rng = rng_next(rng);
        double jx = ((double)rng * 2.3283064365386963e-10 - 0.5) * 0.5;
        rng = rng_next(rng);
        double jy = ((double)rng * 2.3283064365386963e-10 - 0.5) * 0.5;
        double v_ndc = 1.0 - 2.0 * (((double)py + 0.5 + jy) * inv_h);
        double u_ndc = (2.0 * (((double)px + 0.5 + jx) * inv_w) - 1.0) * (4.0 / 3.0);
        Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u_ndc), v3_scale(cv, v_ndc)),
                                 v3_scale(cw, 1.85)));
        HitInfo hi = intersect_scene(cam_pos, rd);
        Vec3 lin;
        if (!hi.hit) {
            lin = eval_env_hdr(rd);
        } else {
            hits++;
            Vec3 v_dir = v3_scale(rd, -1.0);
            double ndotv = fmax2(v3_dot(hi.nrm, v_dir), 1.0e-4);
            Vec3 r_dir = v3_reflect(rd, hi.nrm);
            Vec3 f0 = v3_lerp(v3(0.04, 0.04, 0.04), hi.alb, hi.metal);
            Vec3 l0 = eval_direct_light(hi.pos, hi.nrm, v_dir, hi.alb, hi.rough, hi.metal, f0,
                                        v3(4.8, 6.2, 4.5), v3(48.0, 42.0, 34.0));
            Vec3 l1 = eval_direct_light(hi.pos, hi.nrm, v_dir, hi.alb, hi.rough, hi.metal, f0,
                                        v3(-5.2, 3.6, 3.8), v3(16.0, 22.0, 32.0));
            Vec3 l2 = eval_direct_light(hi.pos, hi.nrm, v_dir, hi.alb, hi.rough, hi.metal, f0,
                                        v3(0.8, 3.2, -5.5), v3(28.0, 18.0, 10.0));
            Vec3 f_ibl = fresnel_schlick_rough(ndotv, f0, hi.rough);
            Vec3 kd_ibl = v3_scale(v3(1.0 - f_ibl.x, 1.0 - f_ibl.y, 1.0 - f_ibl.z),
                                   1.0 - hi.metal);
            Vec3 irr = sample_oct_rgb(irr_r, irr_g, irr_b, 0, IRR_DIM, hi.nrm);
            Vec3 diff_ibl = v3_mul(v3_mul(kd_ibl, hi.alb), irr);
            Vec3 prefilt = sample_prefiltered(env_r, env_g, env_b, r_dir, hi.rough);
            Vec2 brdf = sample_brdf_lut(brdf_a, brdf_b, ndotv, hi.rough);
            Vec3 spec_ibl = v3_mul(prefilt, v3(f_ibl.x * brdf.x + brdf.y,
                                               f_ibl.y * brdf.x + brdf.y,
                                               f_ibl.z * brdf.x + brdf.y));
            double ao = clamp_d(0.45 + 0.55 * clamp01((hi.pos.y + 1.22) * 0.75 + 0.35), 0.35, 1.0);
            Vec3 amb = v3_scale(v3_add(diff_ibl, spec_ibl), ao);
            lin = v3_add(v3_add(l0, l1), v3_add(l2, amb));
        }
        Vec3 col = aces_gamma(lin);
        fnv_byte(&fhi, &flo, (uint32_t)to_q(col.x, 255.0));
        fnv_byte(&fhi, &flo, (uint32_t)to_q(col.y, 255.0));
        fnv_byte(&fhi, &flo, (uint32_t)to_q(col.z, 255.0));
        fnv_byte(&fhi, &flo, (uint32_t)hi.hit);
        r_sum += to_q(col.x, 10000.0);
        g_sum += to_q(col.y, 10000.0);
        b_sum += to_q(col.z, 10000.0);
    }

    printf("render_pbr_microfacet_ggx_ibl scale=%lld width=%lld height=%lld pixels=%lld "
           "hits=%lld lut_sum=%lld ibl_sum=%lld r_sum=%lld g_sum=%lld b_sum=%lld fnv64=%08x%08x\n",
           (long long)scale, (long long)width, (long long)height, (long long)pixels,
           (long long)hits, (long long)lut_sum, (long long)ibl_sum,
           (long long)r_sum, (long long)g_sum, (long long)b_sum, fhi, flo);

    free(brdf_a); free(brdf_b);
    free(irr_r); free(irr_g); free(irr_b);
    free(env_r); free(env_g); free(env_b);
    return 0;
}
