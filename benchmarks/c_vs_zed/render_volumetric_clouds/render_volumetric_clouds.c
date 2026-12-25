/* Deterministic 3D Volumetric Cloud Raymarcher (Value + Worley fBm, Dual-Lobe Henyey-Greenstein,
 * Beer-Lambert Light Marching, Frostbite Energy-Conserving Integration, ACES -> FNV-1a 64-bit).
 * C99 reference implementation matching render_volumetric_clouds.zed bit-for-bit.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define IMG_W 48
#define IMG_H 32
#define MARCH_STEPS 32
#define LIGHT_STEPS 6
#define CLOUD_MIN_X -6.0
#define CLOUD_MAX_X 6.0
#define CLOUD_MIN_Y 1.5
#define CLOUD_MAX_Y 4.5
#define CLOUD_MIN_Z -6.0
#define CLOUD_MAX_Z 6.0
#define SIGMA_T 2.85
#define LN2_VAL 0.69314718055994530942
#define INV_LN2 1.44269504088896340736
#define INV_FOUR_PI 0.07957747154594766788
#define M30_MASK 1073741823ULL
#define M32_MASK 4294967295ULL
#define LAT_BIAS 32768

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    int64_t rays;
    int64_t march_steps;
    int64_t density_hits;
    int64_t light_steps;
    int64_t early_exits;
} Counters;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double lerp_d(double a, double b, double t) { return a + (b - a) * t; }

static inline double smoothstep_d(double e0, double e1, double x) {
    double t = clamp_d((x - e0) / (e1 - e0), 0.0, 1.0);
    return t * t * (3.0 - 2.0 * t);
}

static inline double remap_d(double v, double lo0, double hi0, double lo1, double hi1) {
    return lo1 + ((v - lo0) / (hi0 - lo0)) * (hi1 - lo1);
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static inline double sinv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline int floor_i(double x) {
    int t = (int)x;
    return (double)t > x ? t - 1 : t;
}

/* Deterministic IEEE-754 exp(-x) for x >= 0 via base-2 range reduction + degree-9 Horner. */
static double exp_neg(double x) {
    if (x <= 0.0) return 1.0;
    if (x >= 40.0) return 0.0;
    int k = (int)(x * INV_LN2);
    double r = x - (double)k * LN2_VAL;
    double p = 1.0 - r * (1.0 / 9.0);
    p = 1.0 - r * (1.0 / 8.0) * p;
    p = 1.0 - r * (1.0 / 7.0) * p;
    p = 1.0 - r * (1.0 / 6.0) * p;
    p = 1.0 - r * (1.0 / 5.0) * p;
    p = 1.0 - r * (1.0 / 4.0) * p;
    p = 1.0 - r * (1.0 / 3.0) * p;
    p = 1.0 - r * 0.5 * p;
    p = 1.0 - r * p;
    for (int i = 0; i < k; i++) p *= 0.5;
    return p;
}

/* 30-bit spatial hash for 3D lattice coordinates + channel salt. */
static uint64_t hash3_u30(int ix, int iy, int iz, int salt) {
    uint64_t ux = (uint64_t)(ix + LAT_BIAS) & 65535ULL;
    uint64_t uy = (uint64_t)(iy + LAT_BIAS) & 65535ULL;
    uint64_t uz = (uint64_t)(iz + LAT_BIAS) & 65535ULL;
    uint64_t us = (uint64_t)(salt + LAT_BIAS) & 65535ULL;
    uint64_t h0 = ((ux * 374761393ULL) ^ (uy * 668265263ULL) ^ (uz * 2147483647ULL) ^
                   (us * 1597334677ULL)) &
                  M30_MASK;
    uint64_t h1 = ((h0 ^ (h0 >> 13)) * 1274126177ULL) & M30_MASK;
    return ((h1 ^ (h1 >> 16)) * 2654435761ULL) & M30_MASK;
}

static inline double hash3_f(int ix, int iy, int iz, int salt) {
    return (double)hash3_u30(ix, iy, iz, salt) * (1.0 / 1073741824.0);
}

static inline double fade5(double t) { return t * t * t * (t * (t * 6.0 - 15.0) + 10.0); }

/* 3D trilinear quintic value noise in [0, 1]. */
static double value_noise3(Vec3 p) {
    int ix = floor_i(p.x);
    int iy = floor_i(p.y);
    int iz = floor_i(p.z);
    double fx = fade5(p.x - (double)ix);
    double fy = fade5(p.y - (double)iy);
    double fz = fade5(p.z - (double)iz);
    double c000 = hash3_f(ix, iy, iz, 0);
    double c100 = hash3_f(ix + 1, iy, iz, 0);
    double c010 = hash3_f(ix, iy + 1, iz, 0);
    double c110 = hash3_f(ix + 1, iy + 1, iz, 0);
    double c001 = hash3_f(ix, iy, iz + 1, 0);
    double c101 = hash3_f(ix + 1, iy, iz + 1, 0);
    double c011 = hash3_f(ix, iy + 1, iz + 1, 0);
    double c111 = hash3_f(ix + 1, iy + 1, iz + 1, 0);
    double x00 = lerp_d(c000, c100, fx);
    double x10 = lerp_d(c010, c110, fx);
    double x01 = lerp_d(c001, c101, fx);
    double x11 = lerp_d(c011, c111, fx);
    return lerp_d(lerp_d(x00, x10, fy), lerp_d(x01, x11, fy), fz);
}

/* 4-octave 3D Value fBm normalized to [0, 1]. */
static double value_fbm3(Vec3 p) {
    double sum = 0.0;
    double amp = 0.5;
    double norm = 0.0;
    Vec3 q = p;
    for (int oct = 0; oct < 4; oct++) {
        sum += amp * value_noise3(q);
        norm += amp;
        q = v3(q.x * 2.03 + 1.7, q.y * 2.03 + 9.2, q.z * 2.03 + 4.3);
        amp *= 0.5;
    }
    return sum / norm;
}

/* 3D Worley (cellular) billowy noise: 1.0 - min_dist in [0, 1]. */
static double worley3(Vec3 p) {
    int ix = floor_i(p.x);
    int iy = floor_i(p.y);
    int iz = floor_i(p.z);
    double fx = p.x - (double)ix;
    double fy = p.y - (double)iy;
    double fz = p.z - (double)iz;
    double min_d2 = 9.0;
    for (int cell = 0; cell < 27; cell++) {
        int dz = cell / 9 - 1;
        int rem = cell - (dz + 1) * 9;
        int dy = rem / 3 - 1;
        int dx = rem - (dy + 1) * 3 - 1;
        int cx = ix + dx;
        int cy = iy + dy;
        int cz = iz + dz;
        double jx = (double)dx + hash3_f(cx, cy, cz, 11) - fx;
        double jy = (double)dy + hash3_f(cx, cy, cz, 23) - fy;
        double jz = (double)dz + hash3_f(cx, cy, cz, 37) - fz;
        double d2 = jx * jx + jy * jy + jz * jz;
        if (d2 < min_d2) min_d2 = d2;
    }
    return 1.0 - clamp_d(sqrt(min_d2), 0.0, 1.0);
}

/* 3-octave 3D Worley fBm for cumulus billows and detail erosion. */
static double worley_fbm3(Vec3 p) {
    double w0 = worley3(p);
    double w1 = worley3(vmul(p, 2.0));
    double w2 = worley3(vmul(p, 4.0));
    return w0 * 0.625 + w1 * 0.25 + w2 * 0.125;
}

/* Volumetric cloud density at world position p. detail=1 applies high-frequency Worley erosion. */
static double cloud_density(Vec3 p, int detail) {
    if (p.x < CLOUD_MIN_X || p.x > CLOUD_MAX_X || p.y < CLOUD_MIN_Y || p.y > CLOUD_MAX_Y ||
        p.z < CLOUD_MIN_Z || p.z > CLOUD_MAX_Z) {
        return 0.0;
    }
    double h = (p.y - CLOUD_MIN_Y) / (CLOUD_MAX_Y - CLOUD_MIN_Y);
    double height_grad = smoothstep_d(0.0, 0.18, h) * (1.0 - smoothstep_d(0.65, 1.0, h));
    double rx = p.x / CLOUD_MAX_X;
    double rz = p.z / CLOUD_MAX_Z;
    double rad = sqrt(rx * rx + rz * rz);
    double radial_fade = 1.0 - smoothstep_d(0.55, 1.0, rad);
    Vec3 wind = v3(p.x * 0.38 + h * 0.35 + 1.2, p.y * 0.42 - 0.5, p.z * 0.38 + 2.4);
    double vfbm = value_fbm3(wind);
    double wbase = worley_fbm3(vmul(wind, 0.85));
    double base_shape = remap_d(vfbm, -(1.0 - wbase), 1.0, 0.0, 1.0);
    double coverage = 0.50 + 0.18 * radial_fade;
    double base_d = clamp_d(remap_d(base_shape * height_grad, 1.0 - coverage, 1.0, 0.0, 1.0), 0.0, 1.0);
    base_d *= radial_fade;
    if (detail == 0 || base_d <= 0.001) return base_d;
    double wdet = worley_fbm3(v3(p.x * 1.45 + 3.1, p.y * 1.45 + 1.7, p.z * 1.45 - 2.3));
    double erode = 0.28 * (1.0 - wdet) * (0.35 + 0.65 * (1.0 - h));
    return clamp_d(remap_d(base_d, erode, 1.0, 0.0, 1.0), 0.0, 1.0);
}

/* Single-lobe Henyey-Greenstein phase function. */
static inline double hg_phase(double cos_theta, double g) {
    double g2 = g * g;
    double denom = 1.0 + g2 - 2.0 * g * cos_theta;
    return (1.0 - g2) * INV_FOUR_PI / (denom * sqrt(denom));
}

/* Dual-lobe Henyey-Greenstein phase (forward silver lining + backward scatter). */
static inline double dual_hg_phase(double cos_theta) {
    return 0.72 * hg_phase(cos_theta, 0.74) + 0.28 * hg_phase(cos_theta, -0.32);
}

/* Beer-Lambert light marching toward sun with multi-scattering + powder approximation. */
static double march_sun_light(Vec3 p, Vec3 sun_dir, Counters *cnt) {
    double tau = 0.0;
    double step_len = 0.22;
    double dist = 0.12;
    for (int i = 0; i < LIGHT_STEPS; i++) {
        Vec3 sp = vadd(p, vmul(sun_dir, dist));
        double d = cloud_density(sp, 0);
        tau += d * step_len;
        dist += step_len;
        step_len *= 1.38;
        cnt->light_steps++;
    }
    double beer1 = exp_neg(tau * SIGMA_T);
    double beer2 = 0.45 * exp_neg(tau * SIGMA_T * 0.25);
    double powder = 1.0 - 0.65 * exp_neg(tau * 2.0);
    return fmax2(beer1, beer2) * (0.35 + 0.65 * powder);
}

/* Slab ray-AABB intersection for the cloud volume. */
static int intersect_cloud_box(Vec3 ro, Vec3 rd, double *t_out0, double *t_out1) {
    Vec3 id = v3(sinv(rd.x), sinv(rd.y), sinv(rd.z));
    double x0 = (CLOUD_MIN_X - ro.x) * id.x;
    double x1 = (CLOUD_MAX_X - ro.x) * id.x;
    double y0 = (CLOUD_MIN_Y - ro.y) * id.y;
    double y1 = (CLOUD_MAX_Y - ro.y) * id.y;
    double z0 = (CLOUD_MIN_Z - ro.z) * id.z;
    double z1 = (CLOUD_MAX_Z - ro.z) * id.z;
    double tmin = fmax2(fmax2(0.0, fmin2(x0, x1)), fmax2(fmin2(y0, y1), fmin2(z0, z1)));
    double tmax = fmin2(fmin2(x0 > x1 ? x0 : x1, y0 > y1 ? y0 : y1), z0 > z1 ? z0 : z1);
    if (tmax <= tmin) return 0;
    *t_out0 = tmin;
    *t_out1 = tmax;
    return 1;
}

/* Helper for exact x^4 without libm pow(). */
static inline double pow_4(double x) {
    double x2 = x * x;
    return x2 * x2;
}

/* Atmospheric Rayleigh + Mie sky background + solar disk. */
static Vec3 sky_background(Vec3 rd, Vec3 sun_dir) {
    double up = clamp_d(rd.y, 0.0, 1.0);
    double horizon = pow_4(1.0 - up);
    Vec3 zenith = v3(0.14, 0.34, 0.72);
    Vec3 horiz = v3(0.68, 0.79, 0.92);
    Vec3 base = v3(lerp_d(zenith.x, horiz.x, horizon), lerp_d(zenith.y, horiz.y, horizon),
                   lerp_d(zenith.z, horiz.z, horizon));
    double cs = fmax2(0.0, vdot(rd, sun_dir));
    double cs2 = cs * cs;
    double cs8 = cs2 * cs2 * (cs2 * cs2);
    double cs64 = cs8 * cs8 * (cs8 * cs8) * (cs8 * cs8) * (cs8 * cs8);
    Vec3 glow = vmul(v3(1.0, 0.82, 0.56), 0.35 * cs8 + 2.4 * cs64);
    return vadd(base, glow);
}


/* Primary volumetric raymarch through the cloud slab. */
static Vec3 trace_cloud_ray(Vec3 ro, Vec3 rd, Vec3 sun_dir, double jitter, Counters *cnt,
                            double *trans_out) {
    cnt->rays++;
    Vec3 sky = sky_background(rd, sun_dir);
    double t0 = 0.0, t1 = 0.0;
    if (!intersect_cloud_box(ro, rd, &t0, &t1)) {
        *trans_out = 1.0;
        return sky;
    }
    double dt = (t1 - t0) / (double)MARCH_STEPS;
    double cos_theta = vdot(rd, sun_dir);
    double phase = dual_hg_phase(cos_theta);
    Vec3 sun_col = v3(3.6, 3.15, 2.55);
    Vec3 rad = v3(0.0, 0.0, 0.0);
    double trans = 1.0;
    for (int step = 0; step < MARCH_STEPS; step++) {
        if (trans < 0.01) {
            cnt->early_exits++;
            break;
        }
        cnt->march_steps++;
        double t = t0 + ((double)step + jitter) * dt;
        Vec3 pos = vadd(ro, vmul(rd, t));
        double dens = cloud_density(pos, 1);
        if (dens > 0.001) {
            cnt->density_hits++;
            double light_e = march_sun_light(pos, sun_dir, cnt);
            double h = clamp_d((pos.y - CLOUD_MIN_Y) / (CLOUD_MAX_Y - CLOUD_MIN_Y), 0.0, 1.0);
            Vec3 amb = v3(lerp_d(0.22, 0.52, h), lerp_d(0.28, 0.62, h), lerp_d(0.40, 0.78, h));
            double direct_w = light_e * phase;
            Vec3 scat = v3(sun_col.x * direct_w + amb.x, sun_col.y * direct_w + amb.y,
                           sun_col.z * direct_w + amb.z);
            double step_t = exp_neg(dens * SIGMA_T * dt);
            double weight = trans * (1.0 - step_t);
            rad = vadd(rad, vmul(scat, weight));
            trans *= step_t;
        }
    }
    *trans_out = trans;
    return vadd(rad, vmul(sky, trans));
}

/* ACES filmic tone map + sqrt gamma -> 8-bit integer [0, 255]. */
static int to_u8(double x) {
    double c = fmax2(0.0, x);
    double mapped = clamp_d((c * (2.51 * c + 0.03)) / (c * (2.43 * c + 0.59) + 0.14), 0.0, 1.0);
    int v = (int)(sqrt(mapped) * 255.0 + 0.5);
    return v < 0 ? 0 : (v > 255 ? 255 : v);
}

/* Exact 64-bit FNV-1a byte update using 32-bit split arithmetic (matches Pure-Zed bit-for-bit). */
static void fnv_b(uint32_t *hi, uint32_t *lo, int b) {
    uint64_t xlo = (uint64_t)(*lo) ^ (uint64_t)(b & 255);
    uint64_t nlo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + xlo * 256ULL + (nlo >> 32)) & M32_MASK;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(nlo & M32_MASK);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int64_t acc = 0;
    if (s[0] == '\0') return 1;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    Vec3 cam_o = v3(0.0, 0.35, -7.8);
    Vec3 cam_target = v3(0.0, 2.75, 0.0);
    Vec3 cw = vnorm(vsub(cam_target, cam_o));
    Vec3 cu = vnorm(vcross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = vcross(cu, cw);
    Vec3 sun_dir = vnorm(v3(0.58, 0.46, 0.67));
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_s = 1.0 / (double)scale;
    double aspect = (double)IMG_W / (double)IMG_H;
    Counters cnt = {0, 0, 0, 0, 0};
    double lum_sum = 0.0;
    double trans_sum = 0.0;
    uint32_t h_hi = 3421674724U, h_lo = 2216829733U;
    for (int pix = 0; pix < IMG_W * IMG_H; pix++) {
        int py = pix / IMG_W;
        int px = pix - py * IMG_W;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        double t_acc = 0.0;
        for (int s = 0; s < scale; s++) {
            double jx = hash3_f(px, py, s, 51);
            double jy = hash3_f(px, py, s, 67);
            double jt = hash3_f(px, py, s, 83);
            double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
            double vv = 1.0 - 2.0 * (((double)py + jy) * inv_h);
            Vec3 rd = vnorm(vadd(vadd(vmul(cu, u), vmul(cv, vv)), vmul(cw, 1.55)));
            double tr = 1.0;
            acc = vadd(acc, trace_cloud_ray(cam_o, rd, sun_dir, jt, &cnt, &tr));
            t_acc += tr;
        }
        int r8 = to_u8(acc.x * inv_s);
        int g8 = to_u8(acc.y * inv_s);
        int b8 = to_u8(acc.z * inv_s);
        lum_sum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
        trans_sum += t_acc * inv_s;
        fnv_b(&h_hi, &h_lo, r8);
        fnv_b(&h_hi, &h_lo, g8);
        fnv_b(&h_hi, &h_lo, b8);
    }
    double inv_pix = 1.0 / (double)(IMG_W * IMG_H);
    int64_t mean_lum_e6 = (int64_t)(lum_sum * inv_pix * 1.0e6 + 0.5);
    int64_t mean_trans_e6 = (int64_t)(trans_sum * inv_pix * 1.0e6 + 0.5);
    printf("render_volumetric_clouds scale=%d width=%d height=%d spp=%d march_steps=%d light_steps=%d\n",
           scale, IMG_W, IMG_H, scale, MARCH_STEPS, LIGHT_STEPS);
    printf("result rays=%lld march_steps=%lld density_hits=%lld light_steps=%lld "
           "early_exits=%lld mean_lum_e6=%lld mean_trans_e6=%lld fnv64=%08x%08x\n",
           (long long)cnt.rays, (long long)cnt.march_steps, (long long)cnt.density_hits,
           (long long)cnt.light_steps, (long long)cnt.early_exits, (long long)mean_lum_e6,
           (long long)mean_trans_e6, h_hi, h_lo);
    return 0;
}
