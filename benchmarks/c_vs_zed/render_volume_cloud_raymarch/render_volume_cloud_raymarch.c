/*
 * 3D Perlin-Worley Procedural Volumetric Cloud Raymarcher
 * with Beer-Lambert Transmittance and Dual-Lobe Henyey-Greenstein Phase.
 *
 * Deterministic bit-exact C99 counterpart of
 * benchmarks/c_vs_zed/render_volume_cloud_raymarch/render_volume_cloud_raymarch.zed.
 * Uses strict IEEE-754 f64 arithmetic + hardware sqrt only (zero libm transcendentals).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define BASE_W 96
#define BASE_H 64
#define MARCH_STEPS 44
#define LIGHT_STEPS 6

#define CLOUD_MIN_X -14.0
#define CLOUD_MAX_X 14.0
#define CLOUD_MIN_Y 1.5
#define CLOUD_MAX_Y 5.5
#define CLOUD_MIN_Z -14.0
#define CLOUD_MAX_Z 14.0

#define SIGMA_EXT 2.25
#define HG_G1 0.72
#define HG_G2 -0.28
#define LN2_VAL 0.69314718055994530942
#define INV_LN2 1.44269504088896340736
#define INV_FOUR_PI 0.07957747154594766788

typedef struct { double x; double y; double z; } Vec3;
typedef struct { int hit; double t0; double t1; } SlabHit;
typedef struct { double trans; int steps; } LightSample;
typedef struct { Vec3 col; double trans; int msteps; int dhits; int lsteps; int exit_flag; } RayResult;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }

static double lerp_d(double a, double b, double t) { return a + (b - a) * t; }

static double remap_d(double v, double lo0, double hi0, double lo1, double hi1) {
    double denom = hi0 - lo0;
    if (denom <= 1.0e-12) return lo1;
    return lo1 + ((v - lo0) / denom) * (hi1 - lo1);
}

static int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return (double)t > x ? t - 1 : t;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 v3_norm(Vec3 a) {
    double l2 = v3_dot(a, a);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    return v3_scale(a, 1.0 / sqrt(l2));
}

/* Deterministic range-reduced exp(-x) for x >= 0 (zero libm calls). */
static double exp_neg(double x) {
    if (x <= 0.0) return 1.0;
    if (x >= 40.0) return 0.0;
    int64_t k = (int64_t)(x * INV_LN2);
    double r = x - (double)k * LN2_VAL;
    double p9 = 1.0 - r * (1.0 / 9.0);
    double p8 = 1.0 - r * (1.0 / 8.0) * p9;
    double p7 = 1.0 - r * (1.0 / 7.0) * p8;
    double p6 = 1.0 - r * (1.0 / 6.0) * p7;
    double p5 = 1.0 - r * (1.0 / 5.0) * p6;
    double p4 = 1.0 - r * (1.0 / 4.0) * p5;
    double p3 = 1.0 - r * (1.0 / 3.0) * p4;
    double p2 = 1.0 - r * 0.5 * p3;
    double v = 1.0 - r * p2;
    for (int64_t i = 0; i < k; ++i) {
        v = v * 0.5;
    }
    return v;
}

static uint32_t rng_next(uint32_t s) {
    uint32_t x = s ^ (s << 13);
    x = x ^ (x >> 17);
    x = x ^ (x << 5);
    return x;
}

static uint32_t hash3_u32(int64_t ix, int64_t iy, int64_t iz) {
    uint32_t ux = (uint32_t)(ix + 32768);
    uint32_t uy = (uint32_t)(iy + 32768);
    uint32_t uz = (uint32_t)(iz + 32768);
    uint32_t h = (ux * 374761393u) ^ (uy * 668265263u) ^ (uz * 2147483647u);
    h = (h ^ (h >> 13)) * 1274126177u;
    return h ^ (h >> 16);
}

static double fade5(double t) {
    return t * t * t * (t * (t * 6.0 - 15.0) + 10.0);
}

static double grad3(uint32_t h, double x, double y, double z) {
    uint32_t g = h & 15u;
    double u = g < 8u ? x : y;
    double v = g < 4u ? y : ((g == 12u || g == 14u) ? x : z);
    double su = (g & 1u) == 0u ? u : -u;
    double sv = (g & 2u) == 0u ? v : -v;
    return su + sv;
}

static double perlin3(double x, double y, double z) {
    int64_t ix = floor_i(x);
    int64_t iy = floor_i(y);
    int64_t iz = floor_i(z);
    double fx = x - (double)ix;
    double fy = y - (double)iy;
    double fz = z - (double)iz;
    double u = fade5(fx);
    double v = fade5(fy);
    double w = fade5(fz);

    double n000 = grad3(hash3_u32(ix, iy, iz), fx, fy, fz);
    double n100 = grad3(hash3_u32(ix + 1, iy, iz), fx - 1.0, fy, fz);
    double n010 = grad3(hash3_u32(ix, iy + 1, iz), fx, fy - 1.0, fz);
    double n110 = grad3(hash3_u32(ix + 1, iy + 1, iz), fx - 1.0, fy - 1.0, fz);
    double n001 = grad3(hash3_u32(ix, iy, iz + 1), fx, fy, fz - 1.0);
    double n101 = grad3(hash3_u32(ix + 1, iy, iz + 1), fx - 1.0, fy, fz - 1.0);
    double n011 = grad3(hash3_u32(ix, iy + 1, iz + 1), fx, fy - 1.0, fz - 1.0);
    double n111 = grad3(hash3_u32(ix + 1, iy + 1, iz + 1), fx - 1.0, fy - 1.0, fz - 1.0);

    double nx00 = lerp_d(n000, n100, u);
    double nx10 = lerp_d(n010, n110, u);
    double nx01 = lerp_d(n001, n101, u);
    double nx11 = lerp_d(n011, n111, u);
    double nxy0 = lerp_d(nx00, nx10, v);
    double nxy1 = lerp_d(nx01, nx11, v);
    return clamp01(lerp_d(nxy0, nxy1, w) * 0.5 + 0.5);
}

static double perlin_fbm3(Vec3 p) {
    double n0 = perlin3(p.x, p.y, p.z);
    double n1 = perlin3(p.x * 2.02 + 11.3, p.y * 2.02 - 5.7, p.z * 2.02 + 7.1);
    double n2 = perlin3(p.x * 4.05 - 3.9, p.y * 4.05 + 9.2, p.z * 4.05 - 13.4);
    return (n0 * 0.5714285714285714) + (n1 * 0.2857142857142857) + (n2 * 0.14285714285714285);
}

/* Inverted 3D cellular Worley noise (1 - F1) over 3x3x3 neighborhood. */
static double worley3_inv(double x, double y, double z) {
    int64_t ix = floor_i(x);
    int64_t iy = floor_i(y);
    int64_t iz = floor_i(z);
    double fx = x - (double)ix;
    double fy = y - (double)iy;
    double fz = z - (double)iz;
    double min_d2 = 9.0;
    const double inv1024 = 1.0 / 1024.0;
    for (int64_t dz = -1; dz <= 1; ++dz) {
        for (int64_t dy = -1; dy <= 1; ++dy) {
            for (int64_t dx = -1; dx <= 1; ++dx) {
                uint32_t h = hash3_u32(ix + dx, iy + dy, iz + dz);
                double ox = 0.15 + 0.70 * ((double)(h & 1023u) * inv1024);
                double oy = 0.15 + 0.70 * ((double)((h >> 10) & 1023u) * inv1024);
                double oz = 0.15 + 0.70 * ((double)((h >> 20) & 1023u) * inv1024);
                double vx = (double)dx + ox - fx;
                double vy = (double)dy + oy - fy;
                double vz = (double)dz + oz - fz;
                double d2 = vx * vx + vy * vy + vz * vz;
                if (d2 < min_d2) min_d2 = d2;
            }
        }
    }
    return 1.0 - clamp01(sqrt(min_d2));
}

static double worley_fbm3(Vec3 p) {
    double w0 = worley3_inv(p.x, p.y, p.z);
    double w1 = worley3_inv(p.x * 2.0 + 4.7, p.y * 2.0 + 2.3, p.z * 2.0 - 6.1);
    return w0 * 0.68 + w1 * 0.32;
}

static double height_gradient(double h, double ctype) {
    double bot = clamp01(remap_d(h, 0.0, 0.16, 0.0, 1.0));
    double top_end = lerp_d(0.62, 0.96, ctype);
    double top_start = top_end - 0.28;
    double top = clamp01(remap_d(h, top_start, top_end, 1.0, 0.0));
    return bot * top;
}

/* Procedural 3D Perlin-Worley cloud density with weather map and detail erosion. */
static double sample_cloud_density(Vec3 p, int high_detail) {
    if (p.y <= CLOUD_MIN_Y || p.y >= CLOUD_MAX_Y) return 0.0;
    double h = (p.y - CLOUD_MIN_Y) / (CLOUD_MAX_Y - CLOUD_MIN_Y);

    double radial2 = (p.x * p.x + p.z * p.z) * (1.0 / (14.0 * 14.0));
    if (radial2 >= 1.0) return 0.0;
    double edge_fade = clamp01((1.0 - radial2) * 2.2);

    /* Low-frequency weather coverage and cloud-type map. */
    double cov_raw = perlin3(p.x * 0.11 + 2.4, 0.35, p.z * 0.11 - 1.7);
    double coverage = clamp01(remap_d(cov_raw, 0.28, 0.84, 0.0, 1.0)) * edge_fade;
    if (coverage <= 0.01) return 0.0;
    double ctype = perlin3(p.x * 0.08 - 5.1, 1.25, p.z * 0.08 + 3.9);
    double hgrad = height_gradient(h, ctype);
    if (hgrad <= 0.005) return 0.0;

    /* Wind-sheared Perlin-Worley base shape. */
    Vec3 q = v3(p.x * 0.28 + h * 0.45, p.y * 0.34, p.z * 0.28 - h * 0.25);
    double pfbm = perlin_fbm3(q);
    double wbase = worley3_inv(q.x * 1.15, q.y * 1.15, q.z * 1.15);
    double pw = clamp01(remap_d(pfbm, -(1.0 - wbase) * 0.85, 1.0, 0.0, 1.0));
    double base = clamp01(remap_d(pw * hgrad, 1.0 - coverage * 0.88, 1.0, 0.0, 1.0));
    if (base <= 0.002) return 0.0;

    if (high_detail == 0) {
        return base * 0.72;
    }

    /* High-frequency Worley billowy detail erosion on active cloud voxels. */
    Vec3 dq = v3(p.x * 0.92 - h * 0.35, p.y * 0.92, p.z * 0.92 + h * 0.30);
    double wdet = worley_fbm3(dq);
    double erode_mod = lerp_d(wdet, 1.0 - wdet, clamp01(h * 1.6));
    double dens = clamp01(remap_d(base, erode_mod * 0.26, 1.0, 0.0, 1.0));
    return dens * 0.85;
}

static double hg_phase(double cos_t, double g) {
    double g2 = g * g;
    double denom = 1.0 + g2 - 2.0 * g * cos_t;
    double s = sqrt(denom > 1.0e-12 ? denom : 1.0e-12);
    return (1.0 - g2) * INV_FOUR_PI / (denom * s);
}

static double dual_hg_phase(double cos_t) {
    return 0.70 * hg_phase(cos_t, HG_G1) + 0.30 * hg_phase(cos_t, HG_G2);
}

static SlabHit intersect_slab(Vec3 ro, Vec3 rd) {
    SlabHit miss = {0, 0.0, 0.0};
    double tmin = 0.0;
    double tmax = 1.0e9;

    double inv_x = (rd.x > 1.0e-12 || rd.x < -1.0e-12) ? (1.0 / rd.x) : 1.0e12;
    double tx0 = (CLOUD_MIN_X - ro.x) * inv_x;
    double tx1 = (CLOUD_MAX_X - ro.x) * inv_x;
    tmin = fmax2(tmin, fmin2(tx0, tx1));
    tmax = fmin2(tmax, fmax2(tx0, tx1));

    double inv_y = (rd.y > 1.0e-12 || rd.y < -1.0e-12) ? (1.0 / rd.y) : 1.0e12;
    double ty0 = (CLOUD_MIN_Y - ro.y) * inv_y;
    double ty1 = (CLOUD_MAX_Y - ro.y) * inv_y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));

    double inv_z = (rd.z > 1.0e-12 || rd.z < -1.0e-12) ? (1.0 / rd.z) : 1.0e12;
    double tz0 = (CLOUD_MIN_Z - ro.z) * inv_z;
    double tz1 = (CLOUD_MAX_Z - ro.z) * inv_z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));

    if (tmax <= tmin) return miss;
    SlabHit hit = {1, tmin, tmax};
    return hit;
}

/* Exponential-step sun shadow march with Beer-Lambert + powder multi-scatter. */
static LightSample march_sun_light(Vec3 pos, Vec3 sun_dir) {
    double tau = 0.0;
    double step_len = 0.24;
    double dist = 0.14;
    int steps = 0;
    for (int i = 0; i < LIGHT_STEPS; ++i) {
        Vec3 sp = v3_add(pos, v3_scale(sun_dir, dist));
        if (sp.y >= CLOUD_MAX_Y || sp.y <= CLOUD_MIN_Y) break;
        double d = sample_cloud_density(sp, 0);
        tau += d * step_len;
        dist += step_len;
        step_len *= 1.38;
        steps += 1;
    }
    double beer = exp_neg(tau * SIGMA_EXT);
    double multi = exp_neg(tau * SIGMA_EXT * 0.25);
    double powder = 1.0 - 0.65 * exp_neg(tau * 2.0 * SIGMA_EXT);
    double energy = (0.72 * beer + 0.28 * multi) * (0.55 + 0.90 * powder);
    LightSample out = {energy, steps};
    return out;
}

static Vec3 sky_radiance(Vec3 rd, Vec3 sun_dir) {
    double t = clamp01(rd.y * 1.15 + 0.12);
    Vec3 zenith = v3(0.11, 0.27, 0.62);
    Vec3 horizon = v3(0.66, 0.78, 0.92);
    Vec3 col = v3(
        lerp_d(horizon.x, zenith.x, t),
        lerp_d(horizon.y, zenith.y, t),
        lerp_d(horizon.z, zenith.z, t)
    );
    double cos_s = fmax2(v3_dot(rd, sun_dir), 0.0);
    double c2 = cos_s * cos_s;
    double c4 = c2 * c2;
    double c16 = c4 * c4 * c4 * c4;
    double glow = c4 * 0.24 + c16 * 1.10;
    return v3_add(col, v3(1.0 * glow, 0.84 * glow, 0.56 * glow));
}

static double aces_channel(double x) {
    double a = x * (2.51 * x + 0.03);
    double b = x * (2.43 * x + 0.59) + 0.14;
    return clamp01(a / b);
}

static RayResult trace_cloud_ray(Vec3 ro, Vec3 rd, Vec3 sun_dir, double jitter) {
    Vec3 sky = sky_radiance(rd, sun_dir);
    SlabHit slab = intersect_slab(ro, rd);
    if (slab.hit == 0) {
        Vec3 tm = v3(sqrt(aces_channel(sky.x)), sqrt(aces_channel(sky.y)), sqrt(aces_channel(sky.z)));
        RayResult miss = {tm, 1.0, 0, 0, 0, 0};
        return miss;
    }

    double t_span = slab.t1 - slab.t0;
    double ds = t_span / (double)MARCH_STEPS;
    double phase = dual_hg_phase(v3_dot(rd, sun_dir));
    Vec3 sun_col = v3(3.15, 2.75, 2.20);
    Vec3 amb_top = v3(0.36, 0.48, 0.68);
    Vec3 amb_bot = v3(0.16, 0.20, 0.28);

    Vec3 accum = v3(0.0, 0.0, 0.0);
    double trans = 1.0;
    int msteps = 0;
    int dhits = 0;
    int lsteps = 0;
    int exit_flag = 0;

    for (int i = 0; i < MARCH_STEPS; ++i) {
        if (trans < 0.005) {
            exit_flag = 1;
            break;
        }
        double t = slab.t0 + ((double)i + jitter) * ds;
        Vec3 pos = v3_add(ro, v3_scale(rd, t));
        double dens = sample_cloud_density(pos, 1);
        msteps += 1;
        if (dens > 0.002) {
            dhits += 1;
            LightSample ls = march_sun_light(pos, sun_dir);
            lsteps += ls.steps;
            double h = clamp01((pos.y - CLOUD_MIN_Y) / (CLOUD_MAX_Y - CLOUD_MIN_Y));
            Vec3 amb = v3(
                lerp_d(amb_bot.x, amb_top.x, h),
                lerp_d(amb_bot.y, amb_top.y, h),
                lerp_d(amb_bot.z, amb_top.z, h)
            );
            double scatter_f = ls.trans * (0.35 + 2.40 * phase);
            Vec3 direct = v3_scale(sun_col, scatter_f);
            Vec3 lum = v3_add(direct, amb);
            double sigma_t = dens * SIGMA_EXT;
            double step_t = exp_neg(sigma_t * ds);
            double integ = (1.0 - step_t) / SIGMA_EXT;
            accum = v3_add(accum, v3_scale(lum, trans * dens * integ * SIGMA_EXT));
            trans *= step_t;
        }
    }

    Vec3 lin = v3_add(accum, v3_scale(sky, trans));
    Vec3 out_col = v3(
        sqrt(aces_channel(lin.x)),
        sqrt(aces_channel(lin.y)),
        sqrt(aces_channel(lin.z))
    );
    RayResult res = {out_col, trans, msteps, dhits, lsteps, exit_flag};
    return res;
}

static uint64_t fnv_byte(uint64_t h, uint64_t b) {
    return (h ^ (b & 255ull)) * 1099511628211ull;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t to_q(double x, double scale_f) {
    return (int64_t)(x * scale_f + 0.5);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t width = BASE_W;
    int64_t height = BASE_H * scale;
    int64_t pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;

    Vec3 cam_pos = v3(0.0, 0.35, 9.2);
    Vec3 target = v3(0.4, 3.25, -2.0);
    Vec3 cw = v3_norm(v3_sub(target, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);
    Vec3 sun_dir = v3_norm(v3(0.58, 0.44, -0.68));

    uint32_t rng = 305419896u;
    uint64_t fnv = 14695981039346656037ull;
    int64_t total_msteps = 0;
    int64_t total_dhits = 0;
    int64_t total_lsteps = 0;
    int64_t total_exits = 0;
    int64_t r_sum = 0;
    int64_t g_sum = 0;
    int64_t b_sum = 0;
    int64_t trans_sum = 0;

    for (int64_t idx = 0; idx < pixels; ++idx) {
        int64_t py = idx / width;
        int64_t px = idx - py * width;
        rng = rng_next(rng);
        double jit = (double)rng * (1.0 / 4294967296.0);
        double u = (2.0 * (((double)px + 0.5) * inv_w) - 1.0) * 1.5;
        double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
        Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 1.55)));
        RayResult rr = trace_cloud_ray(cam_pos, rd, sun_dir, jit);

        int64_t rq = to_q(rr.col.x, 255.0);
        int64_t gq = to_q(rr.col.y, 255.0);
        int64_t bq = to_q(rr.col.z, 255.0);
        fnv = fnv_byte(fnv, (uint64_t)rq);
        fnv = fnv_byte(fnv, (uint64_t)gq);
        fnv = fnv_byte(fnv, (uint64_t)bq);
        fnv = fnv_byte(fnv, (uint64_t)(rr.exit_flag + (rr.dhits & 15) * 2));

        total_msteps += rr.msteps;
        total_dhits += rr.dhits;
        total_lsteps += rr.lsteps;
        total_exits += rr.exit_flag;
        r_sum += to_q(rr.col.x, 10000.0);
        g_sum += to_q(rr.col.y, 10000.0);
        b_sum += to_q(rr.col.z, 10000.0);
        trans_sum += to_q(rr.trans, 10000.0);
    }

    printf(
        "render_volume_cloud_raymarch scale=%lld width=%lld height=%lld pixels=%lld "
        "march_steps=%lld density_hits=%lld light_steps=%lld early_exits=%lld "
        "r_sum=%lld g_sum=%lld b_sum=%lld trans_sum=%lld fnv64=%016llx\n",
        (long long)scale,
        (long long)width,
        (long long)height,
        (long long)pixels,
        (long long)total_msteps,
        (long long)total_dhits,
        (long long)total_lsteps,
        (long long)total_exits,
        (long long)r_sum,
        (long long)g_sum,
        (long long)b_sum,
        (long long)trans_sum,
        (unsigned long long)fnv
    );
    return 0;
}
