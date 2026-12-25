/*
 * 3D FBM Volumetric Cloud Raymarcher Benchmark (C99 Reference)
 *
 * Features:
 *   - 3D Fractional Brownian Motion (FBM) with 3x3 octave rotation + detail erosion
 *   - Beer-Lambert extinction with energy-conserving step integration & powder effect
 *   - Dual-lobe Henyey-Greenstein scattering phase function
 *   - Exponential-step light-march shadowing with multi-scattering approximation
 *   - Deterministic xorshift64 PRNG for sub-pixel jitter & ray-start dithering
 *   - ACES filmic tone mapping and FNV-1a 64-bit framebuffer checksum
 *
 * Usage: render_volumetric_cloud [scale]  (default scale = 1)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#define IMG_W        64
#define IMG_H        40
#define MARCH_STEPS  40
#define LIGHT_STEPS  6

#define CLOUD_MIN_X  (-8.0)
#define CLOUD_MAX_X  (8.0)
#define CLOUD_MIN_Y  (1.2)
#define CLOUD_MAX_Y  (4.4)
#define CLOUD_MIN_Z  (-8.0)
#define CLOUD_MAX_Z  (8.0)

#define SIGMA_T      2.40
#define LN2_VAL      0.69314718055994530942
#define INV_LN2      1.44269504088896340736
#define INV_FOUR_PI  0.07957747154594766788

#define M30_MASK     1073741823u
#define LAT_BIAS     32768

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Pair;

typedef struct {
    int64_t rays;
    int64_t march_steps;
    int64_t density_hits;
    int64_t light_steps;
    int64_t early_exits;
    double lum_sum;
    double trans_sum;
    U64Pair hash;
} FrameResult;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static double lerp_d(double a, double b, double t) {
    return a + (b - a) * t;
}

static double smoothstep_d(double e0, double e1, double x) {
    double t = clamp_d((x - e0) / (e1 - e0), 0.0, 1.0);
    return t * t * (3.0 - 2.0 * t);
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = { x, y, z };
    return r;
}

static Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static Vec3 vnorm(Vec3 a) {
    double len = sqrt(vdot(a, a));
    if (len <= 1.0e-12) return v3(0.0, 0.0, 0.0);
    return vmul(a, 1.0 / len);
}

static double safe_inv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) {
        return d < 0.0 ? -1.0e12 : 1.0e12;
    }
    return 1.0 / d;
}

static int floor_i(double x) {
    int t = (int)x;
    return ((double)t > x) ? (t - 1) : t;
}

/* Range-reduced Horner polynomial for exp(-x), x >= 0; bit-exact with Zed. */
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
    for (int i = 0; i < k; ++i) {
        p = p * 0.5;
    }
    return p;
}

/* Deterministic xorshift64 using two 32-bit limbs (zero 64-bit mul). */
static U64Pair xorshift64_step(U64Pair s) {
    /* x ^= x << 13 */
    uint32_t h1 = s.hi ^ ((s.hi << 13) | (s.lo >> 19));
    uint32_t l1 = s.lo ^ (s.lo << 13);
    /* x ^= x >> 7 */
    uint32_t h2 = h1 ^ (h1 >> 7);
    uint32_t l2 = l1 ^ ((l1 >> 7) | (h1 << 25));
    /* x ^= x << 17 */
    uint32_t h3 = h2 ^ ((h2 << 17) | (l2 >> 15));
    uint32_t l3 = l2 ^ (l2 << 17);
    U64Pair out = { h3, l3 };
    return out;
}

static double rng_u01(U64Pair s) {
    uint32_t v = (s.hi ^ s.lo) & M30_MASK;
    return (double)v * (1.0 / 1073741824.0);
}

/* Deterministic 30-bit integer lattice hash. */
static double hash3_unit(int ix, int iy, int iz) {
    uint32_t ux = (uint32_t)(ix + LAT_BIAS) & 65535u;
    uint32_t uy = (uint32_t)(iy + LAT_BIAS) & 65535u;
    uint32_t uz = (uint32_t)(iz + LAT_BIAS) & 65535u;
    uint32_t h = ((ux * 374761393u) ^ (uy * 668265263u) ^ (uz * 2147483647u)) & M30_MASK;
    h = (h ^ (h >> 13)) & M30_MASK;
    h = (uint32_t)(((uint64_t)h * 668265263u) & M30_MASK);
    h = (h ^ (h >> 16)) & M30_MASK;
    return (double)h * (1.0 / 1073741824.0);
}

/* 3D smooth value noise with quintic Hermite interpolation. */
static double value_noise3(Vec3 p) {
    int ix = floor_i(p.x);
    int iy = floor_i(p.y);
    int iz = floor_i(p.z);
    double fx = p.x - (double)ix;
    double fy = p.y - (double)iy;
    double fz = p.z - (double)iz;
    double ux = fx * fx * fx * (fx * (fx * 6.0 - 15.0) + 10.0);
    double uy = fy * fy * fy * (fy * (fy * 6.0 - 15.0) + 10.0);
    double uz = fz * fz * fz * (fz * (fz * 6.0 - 15.0) + 10.0);

    double c000 = hash3_unit(ix, iy, iz);
    double c100 = hash3_unit(ix + 1, iy, iz);
    double c010 = hash3_unit(ix, iy + 1, iz);
    double c110 = hash3_unit(ix + 1, iy + 1, iz);
    double c001 = hash3_unit(ix, iy, iz + 1);
    double c101 = hash3_unit(ix + 1, iy, iz + 1);
    double c011 = hash3_unit(ix, iy + 1, iz + 1);
    double c111 = hash3_unit(ix + 1, iy + 1, iz + 1);

    double x00 = lerp_d(c000, c100, ux);
    double x10 = lerp_d(c010, c110, ux);
    double x01 = lerp_d(c001, c101, ux);
    double x11 = lerp_d(c011, c111, ux);
    double y0 = lerp_d(x00, x10, uy);
    double y1 = lerp_d(x01, x11, uy);
    return lerp_d(y0, y1, uz);
}

/* Orthonormal 3x3 octave rotation + lacunarity 2.02 to suppress grid artifacts. */
static Vec3 rotate_octave(Vec3 p) {
    double nx = 0.00 * p.x + 0.80 * p.y + 0.60 * p.z;
    double ny = -0.80 * p.x + 0.36 * p.y - 0.48 * p.z;
    double nz = -0.60 * p.x - 0.48 * p.y + 0.64 * p.z;
    return v3(nx * 2.02, ny * 2.02, nz * 2.02);
}

/* 4-octave 3D FBM. */
static double fbm4(Vec3 p) {
    double sum = 0.0;
    double amp = 0.5;
    Vec3 q = p;
    for (int i = 0; i < 4; ++i) {
        sum += amp * value_noise3(q);
        q = rotate_octave(q);
        amp *= 0.5;
    }
    return sum;
}

/* 2-octave high-frequency detail FBM for wispy cloud erosion. */
static double fbm2(Vec3 p) {
    double s0 = 0.6666666666666666 * value_noise3(p);
    Vec3 q = rotate_octave(p);
    double s1 = 0.3333333333333333 * value_noise3(q);
    return s0 + s1;
}

/* Cloud density field at world-space point p. */
static double sample_cloud_density(Vec3 p) {
    if (p.x < CLOUD_MIN_X || p.x > CLOUD_MAX_X ||
        p.y < CLOUD_MIN_Y || p.y > CLOUD_MAX_Y ||
        p.z < CLOUD_MIN_Z || p.z > CLOUD_MAX_Z) {
        return 0.0;
    }

    /* Cumulus height gradient: flat base, rounded billowing top. */
    double h = (p.y - CLOUD_MIN_Y) / (CLOUD_MAX_Y - CLOUD_MIN_Y);
    double h_bot = smoothstep_d(0.0, 0.18, h);
    double h_top = 1.0 - smoothstep_d(0.58, 1.0, h);
    double height_grad = h_bot * h_top;

    /* Radial coverage envelope so cloud mass sits cleanly in view. */
    double rx = p.x / CLOUD_MAX_X;
    double rz = (p.z + 1.5) / CLOUD_MAX_Z;
    double r2 = rx * rx + rz * rz;
    double coverage = 1.0 - smoothstep_d(0.32, 1.05, r2);
    double env = height_grad * coverage;
    if (env <= 0.002) return 0.0;

    /* Base 4-octave FBM shape. */
    Vec3 base_p = v3(p.x * 0.34 + 1.3, p.y * 0.42 - 0.7, p.z * 0.34 + 2.1);
    double base_n = fbm4(base_p);
    double shape = base_n * env - 0.24;
    if (shape <= 0.0) return 0.0;

    /* High-frequency wispy erosion. */
    Vec3 det_p = v3(p.x * 1.15 - 3.2, p.y * 1.25 + 1.7, p.z * 1.15 + 0.9);
    double detail = fbm2(det_p);
    double eroded = shape - (1.0 - detail) * 0.16 * (1.0 - h * 0.45);
    if (eroded <= 0.0) return 0.0;

    return clamp_d(eroded * 2.65, 0.0, 1.0);
}

/* Henyey-Greenstein phase function P(cos_theta, g). */
static double hg_phase(double cos_t, double g) {
    double g2 = g * g;
    double denom = 1.0 + g2 - 2.0 * g * cos_t;
    if (denom < 1.0e-6) denom = 1.0e-6;
    return INV_FOUR_PI * (1.0 - g2) / (denom * sqrt(denom));
}

/* Dual-lobe Henyey-Greenstein scattering phase. */
static double dual_hg_phase(double cos_t) {
    return 0.75 * hg_phase(cos_t, 0.72) + 0.25 * hg_phase(cos_t, -0.25);
}

/* Ray-AABB intersection returning (t_near, t_far) via pointers; returns 1 on hit. */
static int intersect_cloud_box(Vec3 ro, Vec3 rd, double *out_near, double *out_far) {
    double ix = safe_inv(rd.x);
    double iy = safe_inv(rd.y);
    double iz = safe_inv(rd.z);

    double tx0 = (CLOUD_MIN_X - ro.x) * ix;
    double tx1 = (CLOUD_MAX_X - ro.x) * ix;
    double txmin = fmin2(tx0, tx1);
    double txmax = fmax2(tx0, tx1);

    double ty0 = (CLOUD_MIN_Y - ro.y) * iy;
    double ty1 = (CLOUD_MAX_Y - ro.y) * iy;
    double tymin = fmin2(ty0, ty1);
    double tymax = fmax2(ty0, ty1);

    double tz0 = (CLOUD_MIN_Z - ro.z) * iz;
    double tz1 = (CLOUD_MAX_Z - ro.z) * iz;
    double tzmin = fmin2(tz0, tz1);
    double tzmax = fmax2(tz0, tz1);

    double t_near = fmax2(fmax2(txmin, tymin), fmax2(tzmin, 0.0));
    double t_far = fmin2(fmin2(txmax, tymax), tzmax);
    if (t_far <= t_near) return 0;
    *out_near = t_near;
    *out_far = t_far;
    return 1;
}

/* Exponential-step light march toward sun for self-shadowing. */
static double light_march(Vec3 pos, Vec3 sun_dir, int64_t *light_steps_acc) {
    double tau = 0.0;
    double step = 0.24;
    double dist = 0.12;
    for (int j = 0; j < LIGHT_STEPS; ++j) {
        Vec3 lp = vadd(pos, vmul(sun_dir, dist));
        double ld = sample_cloud_density(lp);
        tau += ld * step;
        *light_steps_acc += 1;
        dist += step;
        step *= 1.38;
    }
    /* Beer-Lambert + multi-scattering octave approximation. */
    double direct = exp_neg(tau * SIGMA_T);
    double multi = exp_neg(tau * SIGMA_T * 0.25);
    return 0.70 * direct + 0.30 * multi;
}

/* Atmospheric sky gradient + sun glow. */
static Vec3 sky_color(Vec3 rd, Vec3 sun_dir) {
    double t = clamp_d(rd.y * 0.85 + 0.25, 0.0, 1.0);
    Vec3 horizon = v3(0.68, 0.78, 0.90);
    Vec3 zenith = v3(0.16, 0.36, 0.68);
    Vec3 col = v3(
        lerp_d(horizon.x, zenith.x, t),
        lerp_d(horizon.y, zenith.y, t),
        lerp_d(horizon.z, zenith.z, t)
    );
    double sun_cos = fmax2(vdot(rd, sun_dir), 0.0);
    double s2 = sun_cos * sun_cos;
    double s4 = s2 * s2;
    double s8 = s4 * s4;
    double halo = s8 * 0.35 + (s8 * s8) * (s8 * s8) * 1.40;
    return vadd(col, vmul(v3(1.00, 0.92, 0.78), halo));
}

/* ACES filmic tone map + sqrt gamma -> 8-bit integer [0..255]. */
static int tone_u8(double v) {
    double x = fmax2(v, 0.0);
    double num = x * (2.51 * x + 0.03);
    double den = x * (2.43 * x + 0.59) + 0.14;
    double mapped = clamp_d(num / den, 0.0, 1.0);
    double gamma = sqrt(mapped);
    int q = (int)(gamma * 255.0 + 0.5);
    if (q < 0) return 0;
    if (q > 255) return 255;
    return q;
}

/* FNV-1a 64-bit byte update using 32-bit limbs (100% bit-exact with Zed). */
static U64Pair fnv1a_byte(U64Pair h, int byte_val) {
    uint32_t lo = h.lo ^ (uint32_t)(byte_val & 255);
    uint32_t hi = h.hi;
    /* Multiply 64-bit (hi, lo) by FNV prime 0x00000100000001B3 = (256 << 32) + 435. */
    uint32_t lo_l = lo & 65535u;
    uint32_t lo_h = lo >> 16;
    uint32_t p0 = lo_l * 435u;
    uint32_t p1 = lo_h * 435u + (p0 >> 16);
    uint32_t new_lo = (p0 & 65535u) | ((p1 & 65535u) << 16);
    uint32_t carry = p1 >> 16;
    uint32_t hi_l = hi & 65535u;
    uint32_t hi_h = hi >> 16;
    uint32_t q0 = hi_l * 435u + ((lo & 255u) << 8) + carry;
    uint32_t q1 = hi_h * 435u + ((lo >> 8) & 65535u) + (q0 >> 16);
    uint32_t new_hi = (q0 & 65535u) | ((q1 & 65535u) << 16);
    U64Pair out = { new_hi, new_lo };
    return out;
}

static FrameResult render_frame(int scale) {
    Vec3 cam_pos = v3(0.0, 0.6, -7.8);
    Vec3 cam_target = v3(0.0, 2.55, 0.0);
    Vec3 world_up = v3(0.0, 1.0, 0.0);
    Vec3 fwd = vnorm(vsub(cam_target, cam_pos));
    Vec3 right = vnorm(vcross(fwd, world_up));
    Vec3 up = vcross(right, fwd);
    Vec3 sun_dir = vnorm(v3(0.55, 0.62, 0.56));
    Vec3 sun_col = v3(2.85, 2.52, 2.15);
    Vec3 amb_bot = v3(0.24, 0.30, 0.42);
    Vec3 amb_top = v3(0.52, 0.68, 0.92);

    double aspect = (double)IMG_W / (double)IMG_H;
    double tan_half_fov = 0.52;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_s = 1.0 / (double)scale;

    FrameResult res;
    res.rays = 0;
    res.march_steps = 0;
    res.density_hits = 0;
    res.light_steps = 0;
    res.early_exits = 0;
    res.lum_sum = 0.0;
    res.trans_sum = 0.0;
    /* FNV-1a 64-bit offset basis 0xcbf29ce484222325 */
    res.hash.hi = 0xcbf29ce4u;
    res.hash.lo = 0x84222325u;

    for (int py = 0; py < IMG_H; ++py) {
        for (int px = 0; px < IMG_W; ++px) {
            Vec3 pix_col = v3(0.0, 0.0, 0.0);
            double pix_trans = 0.0;
            uint32_t seed_lo = (uint32_t)(py * IMG_W + px + 1) * 2654435761u;
            uint32_t seed_hi = (uint32_t)(px * 73856093u) ^ (uint32_t)(py * 19349663u) ^ 0x9e3779b9u;
            U64Pair rng = { seed_hi | 1u, seed_lo | 1u };

            for (int s = 0; s < scale; ++s) {
                rng = xorshift64_step(rng);
                double jx = rng_u01(rng);
                rng = xorshift64_step(rng);
                double jy = rng_u01(rng);
                rng = xorshift64_step(rng);
                double jt = rng_u01(rng);

                double u = (((double)px + jx) * inv_w * 2.0 - 1.0) * aspect * tan_half_fov;
                double v = (1.0 - ((double)py + jy) * inv_h * 2.0) * tan_half_fov;
                Vec3 rd = vnorm(vadd(vadd(fwd, vmul(right, u)), vmul(up, v)));
                res.rays += 1;

                double t_near = 0.0;
                double t_far = 0.0;
                Vec3 rad = v3(0.0, 0.0, 0.0);
                double trans = 1.0;

                if (intersect_cloud_box(cam_pos, rd, &t_near, &t_far)) {
                    double dt = (t_far - t_near) / (double)MARCH_STEPS;
                    double cos_t = vdot(rd, sun_dir);
                    double phase = dual_hg_phase(cos_t);
                    double t = t_near + jt * dt;

                    for (int k = 0; k < MARCH_STEPS; ++k) {
                        if (trans < 0.005) {
                            res.early_exits += 1;
                            break;
                        }
                        res.march_steps += 1;
                        Vec3 pos = vadd(cam_pos, vmul(rd, t));
                        double dens = sample_cloud_density(pos);
                        if (dens > 0.001) {
                            res.density_hits += 1;
                            double sun_t = light_march(pos, sun_dir, &res.light_steps);
                            double powder = 1.0 - exp_neg(dens * dt * 2.0) * 0.55;
                            double hf = clamp_d(
                                (pos.y - CLOUD_MIN_Y) / (CLOUD_MAX_Y - CLOUD_MIN_Y),
                                0.0,
                                1.0
                            );
                            Vec3 amb = v3(
                                lerp_d(amb_bot.x, amb_top.x, hf),
                                lerp_d(amb_bot.y, amb_top.y, hf),
                                lerp_d(amb_bot.z, amb_top.z, hf)
                            );
                            Vec3 lum = vadd(vmul(sun_col, sun_t * phase * powder), vmul(amb, 0.45));
                            double sigma = dens * SIGMA_T;
                            double step_t = exp_neg(sigma * dt);
                            double integ = (1.0 - step_t) / SIGMA_T;
                            rad = vadd(rad, vmul(lum, trans * dens * integ * SIGMA_T));
                            trans *= step_t;
                        }
                        t += dt;
                    }
                }

                Vec3 bg = sky_color(rd, sun_dir);
                Vec3 sample_col = vadd(rad, vmul(bg, trans));
                pix_col = vadd(pix_col, sample_col);
                pix_trans += trans;
            }

            int r8 = tone_u8(pix_col.x * inv_s);
            int g8 = tone_u8(pix_col.y * inv_s);
            int b8 = tone_u8(pix_col.z * inv_s);
            res.lum_sum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
            res.trans_sum += pix_trans * inv_s;
            res.hash = fnv1a_byte(fnv1a_byte(fnv1a_byte(res.hash, r8), g8), b8);
        }
    }
    return res;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9) return 1;
        if (acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    FrameResult res = render_frame(scale);
    double inv_pix = 1.0 / (double)(IMG_W * IMG_H);
    int64_t mean_lum_e6 = (int64_t)(res.lum_sum * inv_pix * 1.0e6 + 0.5);
    int64_t mean_trans_e6 = (int64_t)(res.trans_sum * inv_pix * 1.0e6 + 0.5);
    printf(
        "render_volumetric_cloud scale=%d width=%d height=%d spp=%d march_steps=%d light_steps=%d\n",
        scale, IMG_W, IMG_H, scale, MARCH_STEPS, LIGHT_STEPS
    );
    printf(
        "result rays=%lld march_steps=%lld density_hits=%lld light_steps=%lld early_exits=%lld "
        "mean_lum_e6=%lld mean_trans_e6=%lld fnv64=%08x%08x\n",
        (long long)res.rays,
        (long long)res.march_steps,
        (long long)res.density_hits,
        (long long)res.light_steps,
        (long long)res.early_exits,
        (long long)mean_lum_e6,
        (long long)mean_trans_e6,
        res.hash.hi,
        res.hash.lo
    );
    return 0;
}
