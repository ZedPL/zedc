/*
 * Tiled Deferred Shading Light-Frustum AABB Culling + Blinn-Phong/GGX Accumulation (C99).
 *
 * Deterministic workload (fixed Xorshift64 seeds, zero external inputs, scale=1..8):
 *   - 256x256 G-buffer synthesis (65,536 pixels, 16x16 tiles = 256 tiles) from an analytic
 *     view-space architectural gallery: tiled floor, side/back walls, 12 PBR spheres, and
 *     4 axis-aligned pedestals with varying albedo, roughness, metallic, and clearcoat.
 *   - 128 dynamic point lights with deterministic Xorshift64 parameters and orbital motion
 *     across `BASE_FRAMES * scale` frames.
 *   - Pass 1 (Tile Frustum AABB Light Culling): per-tile depth min/max reduction over 16x16
 *     pixels, 8-corner view-space tile frustum AABB construction, and sphere-vs-AABB light
 *     culling into compact per-tile light lists.
 *   - Pass 2 (Deferred Multi-Light Shading): per-pixel hemisphere ambient + GGX microfacet
 *     BRDF (Trowbridge-Reitz NDF, Smith-GGX masking-shadowing, Fresnel Schlick) + Lambertian
 *     diffuse + Blinn-Phong clearcoat specular lobe (NdotH^32) with smooth windowed falloff.
 *   - Pass 3 (Resolve): temporal frame average, ACES filmic tone mapping, gamma quantization,
 *     and 64-bit FNV-1a RGB checksum.
 *
 * Bit-exact parity with Pure Zed (`render_deferred_tile_light_cull.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FB_W 256
#define FB_H 256
#define PIXELS (FB_W * FB_H)
#define TILE_SIZE 16
#define TILES_X (FB_W / TILE_SIZE)
#define TILES_Y (FB_H / TILE_SIZE)
#define NUM_TILES (TILES_X * TILES_Y)
#define NUM_LIGHTS 128
#define BASE_FRAMES 2

#define NUM_SPHERES 12
#define NUM_BOXES 4

#define INF_D 1.0e30
#define Z_NEAR 0.5
#define Z_FAR 40.0
#define TAN_HALF_FOV 0.65

#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923
#define QUARTER_PI_D 0.78539816339744830962
#define INV_PI_D 0.31830988618379067154

#define FNV_HI 3421674724ULL
#define FNV_LO 2216829733ULL
#define U32_MASK 4294967295ULL

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint32_t hi, lo;
} Rng64;

typedef struct {
    uint32_t hi, lo;
} Hash64;

typedef struct {
    double cx, cy, cz, r;
    double ar, ag, ab;
    double rough, metal, coat;
} Sphere;

typedef struct {
    double min_x, min_y, min_z;
    double max_x, max_y, max_z;
    double ar, ag, ab;
    double rough, metal, coat;
} Box;

typedef struct {
    double bx, by, bz;
    double ox, oy, oz;
    double freq, phase;
    double radius;
    double cr, cg, cb;
} LightBase;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vscale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 vnorm(Vec3 a) {
    double l2 = vdot(a, a);
    if (l2 <= 1.0e-24) return v3(0.0, 1.0, 0.0);
    return vscale(a, 1.0 / sqrt(l2));
}

static inline double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline Rng64 xorshift64_step(Rng64 s) {
    uint32_t sh_hi1 = ((s.hi & 524287U) << 13) | (s.lo >> 19);
    uint32_t sh_lo1 = (s.lo & 524287U) << 13;
    uint32_t hi1 = s.hi ^ sh_hi1;
    uint32_t lo1 = s.lo ^ sh_lo1;
    uint32_t sh_hi2 = hi1 >> 7;
    uint32_t sh_lo2 = (lo1 >> 7) | ((hi1 & 127U) << 25);
    uint32_t hi2 = hi1 ^ sh_hi2;
    uint32_t lo2 = lo1 ^ sh_lo2;
    uint32_t sh_hi3 = ((hi2 & 32767U) << 17) | (lo2 >> 15);
    uint32_t sh_lo3 = (lo2 & 32767U) << 17;
    Rng64 r = {hi2 ^ sh_hi3, lo2 ^ sh_lo3};
    return r;
}

static inline double rng_to_f64(Rng64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline Rng64 rng_seed(int idx) {
    uint64_t p = (uint64_t)(idx + 1);
    uint32_t hi0 = (uint32_t)((2654435769ULL ^ ((p * 2654435761ULL) & U32_MASK)) & U32_MASK);
    uint32_t lo0 = (uint32_t)((2246822507ULL ^ ((p * 3266489917ULL) & U32_MASK)) & U32_MASK);
    if (hi0 == 0 && lo0 == 0) lo0 = 1;
    Rng64 r = {hi0, lo0};
    return xorshift64_step(xorshift64_step(r));
}

static inline void sincos_turns(double u_in, double *out_s, double *out_c) {
    int64_t fl = (int64_t)floor(u_in);
    double u = u_in - (double)fl;
    if (u < 0.0) u += 1.0;
    double x, csign, ssign;
    if (u < 0.25) {
        x = u * TWO_PI_D;
        csign = 1.0;
        ssign = 1.0;
    } else if (u < 0.5) {
        x = (0.5 - u) * TWO_PI_D;
        csign = -1.0;
        ssign = 1.0;
    } else if (u < 0.75) {
        x = (u - 0.5) * TWO_PI_D;
        csign = -1.0;
        ssign = -1.0;
    } else {
        x = (1.0 - u) * TWO_PI_D;
        csign = 1.0;
        ssign = -1.0;
    }
    int swap = x > QUARTER_PI_D;
    double y = swap ? (HALF_PI_D - x) : x;
    double y2 = y * y;
    double pc = 1.0 + y2 * (-0.5 + y2 * (0.041666666666666664
        + y2 * (-0.001388888888888889 + y2 * (2.48015873015873e-5
        + y2 * (-2.7557319223985893e-7 + y2 * 2.08767569878681e-9)))));
    double ps = y * (1.0 + y2 * (-0.16666666666666666 + y2 * (0.008333333333333333
        + y2 * (-0.0001984126984126984 + y2 * (2.755731922398589e-6
        + y2 * (-2.505210838544172e-8 + y2 * 1.6059043836821613e-10))))));
    double c = swap ? ps : pc;
    double s = swap ? pc : ps;
    *out_s = ssign * s;
    *out_c = csign * c;
}

static inline Hash64 fnv_byte(Hash64 h, int b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t xhi = (uint64_t)h.hi;
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & U32_MASK;
    Hash64 r = {(uint32_t)nhi, (uint32_t)(plo & U32_MASK)};
    return r;
}

static inline int quantize_chan(double c) {
    double x = fmax2(0.0, c);
    double tm = x * (2.51 * x + 0.03) / (x * (2.43 * x + 0.59) + 0.14);
    double g = sqrt(fclamp(tm, 0.0, 1.0));
    int iv = (int)(g * 255.0 + 0.5);
    if (iv < 0) return 0;
    if (iv > 255) return 255;
    return iv;
}

static void build_scene(Sphere spheres[NUM_SPHERES], Box boxes[NUM_BOXES]) {
    const Sphere sp_init[NUM_SPHERES] = {
        { -3.8, -1.10, -7.2,  1.10, 0.88, 0.68, 0.24, 0.18, 0.92, 0.45 },
        { -1.4, -1.25, -6.0,  0.95, 0.18, 0.46, 0.86, 0.14, 0.12, 0.85 },
        {  1.3, -1.00, -6.6,  1.20, 0.84, 0.24, 0.20, 0.26, 0.08, 0.70 },
        {  3.9, -1.20, -7.8,  1.00, 0.78, 0.82, 0.88, 0.12, 0.96, 0.30 },
        { -4.6, -0.80, -11.4, 1.40, 0.22, 0.72, 0.48, 0.34, 0.15, 0.55 },
        { -1.8, -0.60, -10.2, 1.60, 0.85, 0.46, 0.26, 0.22, 0.88, 0.40 },
        {  1.9, -0.85, -10.8, 1.35, 0.62, 0.34, 0.82, 0.28, 0.20, 0.75 },
        {  4.8, -0.95, -12.0, 1.25, 0.90, 0.84, 0.68, 0.40, 0.05, 0.25 },
        { -2.8,  1.45, -8.8,  0.85, 0.92, 0.34, 0.56, 0.16, 0.65, 0.80 },
        {  0.0,  1.75, -8.2,  0.90, 0.28, 0.78, 0.88, 0.15, 0.72, 0.90 },
        {  2.9,  1.40, -9.2,  0.85, 0.86, 0.76, 0.28, 0.20, 0.82, 0.60 },
        {  0.0, -0.20, -14.2, 2.00, 0.74, 0.76, 0.80, 0.32, 0.50, 0.50 },
    };
    for (int i = 0; i < NUM_SPHERES; i++) spheres[i] = sp_init[i];

    const Box bx_init[NUM_BOXES] = {
        { -6.4, -2.2, -9.6,  -5.2,  2.4, -8.4,  0.66, 0.62, 0.58, 0.52, 0.05, 0.20 },
        {  5.2, -2.2, -9.6,   6.4,  2.4, -8.4,  0.66, 0.62, 0.58, 0.52, 0.05, 0.20 },
        { -6.4, -2.2, -15.6, -5.2,  2.8, -14.4, 0.56, 0.60, 0.68, 0.44, 0.12, 0.35 },
        {  5.2, -2.2, -15.6,  6.4,  2.8, -14.4, 0.56, 0.60, 0.68, 0.44, 0.12, 0.35 },
    };
    for (int i = 0; i < NUM_BOXES; i++) boxes[i] = bx_init[i];
}

static void build_lights(LightBase lights[NUM_LIGHTS]) {
    for (int i = 0; i < NUM_LIGHTS; i++) {
        Rng64 r = rng_seed(1000 + i * 17);
        r = xorshift64_step(r); double u0 = rng_to_f64(r);
        r = xorshift64_step(r); double u1 = rng_to_f64(r);
        r = xorshift64_step(r); double u2 = rng_to_f64(r);
        r = xorshift64_step(r); double u3 = rng_to_f64(r);
        r = xorshift64_step(r); double u4 = rng_to_f64(r);
        r = xorshift64_step(r); double u5 = rng_to_f64(r);
        r = xorshift64_step(r); double u6 = rng_to_f64(r);
        r = xorshift64_step(r); double u7 = rng_to_f64(r);

        LightBase lb;
        lb.bx = -7.2 + u0 * 14.4;
        lb.by = -1.6 + u1 * 5.2;
        lb.bz = -3.8 - u2 * 13.6;
        lb.ox = 0.45 + u3 * 1.15;
        lb.oy = 0.25 + u4 * 0.70;
        lb.oz = 0.40 + u5 * 1.10;
        lb.freq = 0.11 + (double)(i % 7) * 0.035;
        lb.phase = u6;
        lb.radius = 2.4 + u7 * 2.8;

        int pal = i % 6;
        double inten = 1.85 + 0.35 * u3;
        if (pal == 0) {
            lb.cr = 1.00 * inten; lb.cg = 0.62 * inten; lb.cb = 0.34 * inten;
        } else if (pal == 1) {
            lb.cr = 0.36 * inten; lb.cg = 0.74 * inten; lb.cb = 1.00 * inten;
        } else if (pal == 2) {
            lb.cr = 0.42 * inten; lb.cg = 0.96 * inten; lb.cb = 0.62 * inten;
        } else if (pal == 3) {
            lb.cr = 0.96 * inten; lb.cg = 0.38 * inten; lb.cb = 0.74 * inten;
        } else if (pal == 4) {
            lb.cr = 0.98 * inten; lb.cg = 0.90 * inten; lb.cb = 0.48 * inten;
        } else {
            lb.cr = 0.68 * inten; lb.cg = 0.52 * inten; lb.cb = 1.00 * inten;
        }
        lights[i] = lb;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (*p - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int frames = BASE_FRAMES * scale;

    Sphere spheres[NUM_SPHERES];
    Box boxes[NUM_BOXES];
    LightBase lbase[NUM_LIGHTS];
    build_scene(spheres, boxes);
    build_lights(lbase);

    double *g_px = (double *)calloc(PIXELS, sizeof(double));
    double *g_py = (double *)calloc(PIXELS, sizeof(double));
    double *g_pz = (double *)calloc(PIXELS, sizeof(double));
    double *g_nx = (double *)calloc(PIXELS, sizeof(double));
    double *g_ny = (double *)calloc(PIXELS, sizeof(double));
    double *g_nz = (double *)calloc(PIXELS, sizeof(double));
    double *g_ar = (double *)calloc(PIXELS, sizeof(double));
    double *g_ag = (double *)calloc(PIXELS, sizeof(double));
    double *g_ab = (double *)calloc(PIXELS, sizeof(double));
    double *g_rough = (double *)calloc(PIXELS, sizeof(double));
    double *g_metal = (double *)calloc(PIXELS, sizeof(double));
    double *g_coat = (double *)calloc(PIXELS, sizeof(double));
    int *g_hit = (int *)calloc(PIXELS, sizeof(int));

    double *fb_r = (double *)calloc(PIXELS, sizeof(double));
    double *fb_g = (double *)calloc(PIXELS, sizeof(double));
    double *fb_b = (double *)calloc(PIXELS, sizeof(double));

    double l_px[NUM_LIGHTS], l_py[NUM_LIGHTS], l_pz[NUM_LIGHTS];
    int tile_counts[NUM_TILES];
    int *tile_lights = (int *)calloc(NUM_TILES * NUM_LIGHTS, sizeof(int));

    /* G-buffer synthesis over 256x256 framebuffer */
    double inv_w = 1.0 / (double)FB_W;
    double inv_h = 1.0 / (double)FB_H;
    int64_t gbuf_hits = 0;

    for (int py = 0; py < FB_H; py++) {
        double ndc_y = 1.0 - 2.0 * ((double)py + 0.5) * inv_h;
        for (int px = 0; px < FB_W; px++) {
            double ndc_x = 2.0 * ((double)px + 0.5) * inv_w - 1.0;
            Vec3 rd = vnorm(v3(ndc_x * TAN_HALF_FOV, ndc_y * TAN_HALF_FOV, -1.0));
            double inv_rx = safe_inv(rd.x);
            double inv_ry = safe_inv(rd.y);
            double inv_rz = safe_inv(rd.z);

            double best_t = INF_D;
            Vec3 best_n = v3(0.0, 1.0, 0.0);
            double ar = 0.0, ag = 0.0, ab = 0.0;
            double rough = 0.5, metal = 0.0, coat = 0.0;
            int hit = 0;

            /* Floor plane y = -2.2 */
            if (rd.y < -1.0e-6) {
                double t = -2.2 / rd.y;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hx = rd.x * t;
                    double hz = rd.z * t;
                    if (hx >= -8.5 && hx <= 8.5 && hz >= -18.5 && hz <= -0.5) {
                        best_t = t;
                        int cx = (int)floor(hx * 0.85);
                        int cz = (int)floor(hz * 0.85);
                        int chk = ((cx + cz) & 1) != 0;
                        ar = chk ? 0.62 : 0.24;
                        ag = chk ? 0.60 : 0.26;
                        ab = chk ? 0.58 : 0.30;
                        rough = chk ? 0.36 : 0.22;
                        metal = 0.04;
                        coat = chk ? 0.25 : 0.55;
                        best_n = v3(0.0, 1.0, 0.0);
                        hit = 1;
                    }
                }
            }

            /* Back wall z = -18.5 */
            if (rd.z < -1.0e-6) {
                double t = -18.5 / rd.z;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hx = rd.x * t;
                    double hy = rd.y * t;
                    if (hx >= -8.5 && hx <= 8.5 && hy >= -2.2 && hy <= 6.2) {
                        best_t = t;
                        ar = 0.42; ag = 0.44; ab = 0.50;
                        rough = 0.64; metal = 0.06; coat = 0.15;
                        best_n = v3(0.0, 0.0, 1.0);
                        hit = 1;
                    }
                }
            }

            /* Left wall x = -8.5 */
            if (rd.x < -1.0e-6) {
                double t = -8.5 / rd.x;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hy = rd.y * t;
                    double hz = rd.z * t;
                    if (hy >= -2.2 && hy <= 6.2 && hz >= -18.5 && hz <= -0.5) {
                        best_t = t;
                        ar = 0.54; ag = 0.30; ab = 0.28;
                        rough = 0.58; metal = 0.04; coat = 0.18;
                        best_n = v3(1.0, 0.0, 0.0);
                        hit = 1;
                    }
                }
            }

            /* Right wall x = 8.5 */
            if (rd.x > 1.0e-6) {
                double t = 8.5 / rd.x;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hy = rd.y * t;
                    double hz = rd.z * t;
                    if (hy >= -2.2 && hy <= 6.2 && hz >= -18.5 && hz <= -0.5) {
                        best_t = t;
                        ar = 0.28; ag = 0.42; ab = 0.56;
                        rough = 0.58; metal = 0.04; coat = 0.18;
                        best_n = v3(-1.0, 0.0, 0.0);
                        hit = 1;
                    }
                }
            }

            /* 12 PBR spheres */
            for (int si = 0; si < NUM_SPHERES; si++) {
                double ocx = -spheres[si].cx;
                double ocy = -spheres[si].cy;
                double ocz = -spheres[si].cz;
                double b = ocx * rd.x + ocy * rd.y + ocz * rd.z;
                double c = ocx * ocx + ocy * ocy + ocz * ocz - spheres[si].r * spheres[si].r;
                double disc = b * b - c;
                if (disc > 0.0) {
                    double sq = sqrt(disc);
                    double t = -b - sq;
                    if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                        best_t = t;
                        Vec3 hp = vscale(rd, t);
                        best_n = vnorm(v3(hp.x - spheres[si].cx, hp.y - spheres[si].cy,
                                          hp.z - spheres[si].cz));
                        ar = spheres[si].ar;
                        ag = spheres[si].ag;
                        ab = spheres[si].ab;
                        rough = spheres[si].rough;
                        metal = spheres[si].metal;
                        coat = spheres[si].coat;
                        hit = 1;
                    }
                }
            }

            /* 4 AABB pedestals */
            for (int bi = 0; bi < NUM_BOXES; bi++) {
                double tx1 = boxes[bi].min_x * inv_rx;
                double tx2 = boxes[bi].max_x * inv_rx;
                double tmin_x = fmin2(tx1, tx2);
                double tmax_x = fmax2(tx1, tx2);

                double ty1 = boxes[bi].min_y * inv_ry;
                double ty2 = boxes[bi].max_y * inv_ry;
                double tmin_y = fmin2(ty1, ty2);
                double tmax_y = fmax2(ty1, ty2);

                double tz1 = boxes[bi].min_z * inv_rz;
                double tz2 = boxes[bi].max_z * inv_rz;
                double tmin_z = fmin2(tz1, tz2);
                double tmax_z = fmax2(tz1, tz2);

                double t_enter = fmax2(tmin_x, fmax2(tmin_y, tmin_z));
                double t_exit = fmin2(tmax_x, fmin2(tmax_y, tmax_z));
                if (t_exit >= t_enter && t_enter > Z_NEAR && t_enter < Z_FAR && t_enter < best_t) {
                    best_t = t_enter;
                    if (t_enter == tmin_x) {
                        best_n = v3(rd.x < 0.0 ? 1.0 : -1.0, 0.0, 0.0);
                    } else if (t_enter == tmin_y) {
                        best_n = v3(0.0, rd.y < 0.0 ? 1.0 : -1.0, 0.0);
                    } else {
                        best_n = v3(0.0, 0.0, rd.z < 0.0 ? 1.0 : -1.0);
                    }
                    ar = boxes[bi].ar;
                    ag = boxes[bi].ag;
                    ab = boxes[bi].ab;
                    rough = boxes[bi].rough;
                    metal = boxes[bi].metal;
                    coat = boxes[bi].coat;
                    hit = 1;
                }
            }

            int idx = py * FB_W + px;
            g_hit[idx] = hit;
            if (hit) {
                gbuf_hits++;
                g_px[idx] = rd.x * best_t;
                g_py[idx] = rd.y * best_t;
                g_pz[idx] = rd.z * best_t;
                g_nx[idx] = best_n.x;
                g_ny[idx] = best_n.y;
                g_nz[idx] = best_n.z;
                g_ar[idx] = ar;
                g_ag[idx] = ag;
                g_ab[idx] = ab;
                g_rough[idx] = rough;
                g_metal[idx] = metal;
                g_coat[idx] = coat;
            }
        }
    }

    int64_t cull_tests = 0;
    int64_t cull_passed = 0;
    int max_tile_lights = 0;
    int64_t shaded_evals = 0;

    for (int f = 0; f < frames; f++) {
        double tf = (double)f * 0.25;
        for (int li = 0; li < NUM_LIGHTS; li++) {
            double s1, c1, s2, c2;
            sincos_turns(lbase[li].phase + tf * lbase[li].freq, &s1, &c1);
            sincos_turns(lbase[li].phase * 1.37 + tf * lbase[li].freq * 0.73, &s2, &c2);
            l_px[li] = lbase[li].bx + lbase[li].ox * c1;
            l_py[li] = lbase[li].by + lbase[li].oy * s2;
            l_pz[li] = lbase[li].bz + lbase[li].oz * s1;
        }

        /* Pass 1: 16x16 tile depth-bounds & view-space frustum AABB light culling */
        for (int ty = 0; ty < TILES_Y; ty++) {
            int y0 = ty * TILE_SIZE;
            double ndc_y_top = 1.0 - 2.0 * (double)y0 * inv_h;
            double ndc_y_bot = 1.0 - 2.0 * (double)(y0 + TILE_SIZE) * inv_h;
            double vy_top = ndc_y_top * TAN_HALF_FOV;
            double vy_bot = ndc_y_bot * TAN_HALF_FOV;

            for (int tx = 0; tx < TILES_X; tx++) {
                int x0 = tx * TILE_SIZE;
                double ndc_x_left = 2.0 * (double)x0 * inv_w - 1.0;
                double ndc_x_right = 2.0 * (double)(x0 + TILE_SIZE) * inv_w - 1.0;
                double vx_left = ndc_x_left * TAN_HALF_FOV;
                double vx_right = ndc_x_right * TAN_HALF_FOV;

                double min_d = Z_FAR;
                double max_d = Z_NEAR;
                int any_hit = 0;
                for (int ly = 0; ly < TILE_SIZE; ly++) {
                    int row = (y0 + ly) * FB_W + x0;
                    for (int lx = 0; lx < TILE_SIZE; lx++) {
                        int idx = row + lx;
                        if (g_hit[idx]) {
                            double d = -g_pz[idx];
                            if (d < min_d) min_d = d;
                            if (d > max_d) max_d = d;
                            any_hit = 1;
                        }
                    }
                }

                int tid = ty * TILES_X + tx;
                int cnt = 0;
                if (any_hit) {
                    double xl_n = vx_left * min_d;
                    double xr_n = vx_right * min_d;
                    double xl_f = vx_left * max_d;
                    double xr_f = vx_right * max_d;
                    double bmin_x = fmin2(fmin2(xl_n, xr_n), fmin2(xl_f, xr_f));
                    double bmax_x = fmax2(fmax2(xl_n, xr_n), fmax2(xl_f, xr_f));

                    double yb_n = vy_bot * min_d;
                    double yt_n = vy_top * min_d;
                    double yb_f = vy_bot * max_d;
                    double yt_f = vy_top * max_d;
                    double bmin_y = fmin2(fmin2(yb_n, yt_n), fmin2(yb_f, yt_f));
                    double bmax_y = fmax2(fmax2(yb_n, yt_n), fmax2(yb_f, yt_f));

                    double bmin_z = -max_d;
                    double bmax_z = -min_d;

                    int base = tid * NUM_LIGHTS;
                    for (int li = 0; li < NUM_LIGHTS; li++) {
                        cull_tests++;
                        double cx = fclamp(l_px[li], bmin_x, bmax_x) - l_px[li];
                        double cy = fclamp(l_py[li], bmin_y, bmax_y) - l_py[li];
                        double cz = fclamp(l_pz[li], bmin_z, bmax_z) - l_pz[li];
                        double d2 = cx * cx + cy * cy + cz * cz;
                        double r = lbase[li].radius;
                        if (d2 <= r * r) {
                            tile_lights[base + cnt] = li;
                            cnt++;
                        }
                    }
                }
                tile_counts[tid] = cnt;
                cull_passed += (int64_t)cnt;
                if (cnt > max_tile_lights) max_tile_lights = cnt;
            }
        }

        /* Pass 2: Screen-space deferred multi-light accumulation (GGX + Blinn-Phong) */
        for (int ty = 0; ty < TILES_Y; ty++) {
            int y0 = ty * TILE_SIZE;
            for (int tx = 0; tx < TILES_X; tx++) {
                int x0 = tx * TILE_SIZE;
                int tid = ty * TILES_X + tx;
                int cnt = tile_counts[tid];
                int base = tid * NUM_LIGHTS;

                for (int ly = 0; ly < TILE_SIZE; ly++) {
                    int py = y0 + ly;
                    double sky_t = 1.0 - ((double)py + 0.5) * inv_h;
                    int row = py * FB_W + x0;
                    for (int lx = 0; lx < TILE_SIZE; lx++) {
                        int idx = row + lx;
                        if (!g_hit[idx]) {
                            fb_r[idx] += 0.04 + 0.08 * sky_t;
                            fb_g[idx] += 0.06 + 0.12 * sky_t;
                            fb_b[idx] += 0.12 + 0.22 * sky_t;
                            continue;
                        }

                        Vec3 pos = v3(g_px[idx], g_py[idx], g_pz[idx]);
                        Vec3 n = v3(g_nx[idx], g_ny[idx], g_nz[idx]);
                        double ar = g_ar[idx], ag = g_ag[idx], ab = g_ab[idx];
                        double rough = g_rough[idx];
                        double metal = g_metal[idx];
                        double coat = g_coat[idx];

                        Vec3 v = vnorm(vscale(pos, -1.0));
                        double ndotv = fmax2(vdot(n, v), 1.0e-4);

                        double a = rough * rough;
                        double a2 = a * a;
                        double k_g = (rough + 1.0) * (rough + 1.0) * 0.125;
                        double g1_v = ndotv / (ndotv * (1.0 - k_g) + k_g);

                        double f0_r = 0.04 + (ar - 0.04) * metal;
                        double f0_g = 0.04 + (ag - 0.04) * metal;
                        double f0_b = 0.04 + (ab - 0.04) * metal;

                        /* Hemisphere ambient term */
                        double hemi = 0.5 * (n.y + 1.0);
                        double rad_r = ar * (0.03 + 0.05 * hemi);
                        double rad_g = ag * (0.035 + 0.055 * hemi);
                        double rad_b = ab * (0.045 + 0.07 * hemi);

                        for (int k = 0; k < cnt; k++) {
                            int li = tile_lights[base + k];
                            double ldx = l_px[li] - pos.x;
                            double ldy = l_py[li] - pos.y;
                            double ldz = l_pz[li] - pos.z;
                            double dist2 = ldx * ldx + ldy * ldy + ldz * ldz;
                            double rad_l = lbase[li].radius;
                            if (dist2 >= rad_l * rad_l || dist2 <= 1.0e-12) continue;

                            double dist = sqrt(dist2);
                            double inv_dist = 1.0 / dist;
                            Vec3 l = v3(ldx * inv_dist, ldy * inv_dist, ldz * inv_dist);
                            double ndotl = vdot(n, l);
                            if (ndotl <= 0.0) continue;

                            shaded_evals++;

                            double ratio = dist / rad_l;
                            double r2 = ratio * ratio;
                            double r4 = r2 * r2;
                            double win = fmax2(0.0, 1.0 - r4);
                            double atten = (win * win) / (dist2 + 0.35);

                            Vec3 h = vnorm(vadd(v, l));
                            double ndoth = fmax2(vdot(n, h), 0.0);
                            double vdoth = fmax2(vdot(v, h), 0.0);

                            /* GGX microfacet specular (Trowbridge-Reitz D + Smith G + Schlick F) */
                            double denom_d = ndoth * ndoth * (a2 - 1.0) + 1.0;
                            double d_ggx = a2 / (PI_D * denom_d * denom_d + 1.0e-12);
                            double g1_l = ndotl / (ndotl * (1.0 - k_g) + k_g);
                            double g_vis = (d_ggx * g1_v * g1_l) / (4.0 * ndotv * ndotl + 1.0e-7);

                            double om = 1.0 - vdoth;
                            double om2 = om * om;
                            double om5 = om2 * om2 * om;
                            double fr = f0_r + (1.0 - f0_r) * om5;
                            double fg = f0_g + (1.0 - f0_g) * om5;
                            double fb = f0_b + (1.0 - f0_b) * om5;

                            double diff_s = (1.0 - metal) * INV_PI_D;
                            double dr = (1.0 - fr) * diff_s * ar;
                            double dg = (1.0 - fg) * diff_s * ag;
                            double db = (1.0 - fb) * diff_s * ab;

                            /* Blinn-Phong clearcoat specular lobe (NdotH^32) */
                            double bp2 = ndoth * ndoth;
                            double bp4 = bp2 * bp2;
                            double bp8 = bp4 * bp4;
                            double bp16 = bp8 * bp8;
                            double bp32 = bp16 * bp16;
                            double spec_bp = coat * 0.28 * bp32;

                            double w = atten * ndotl;
                            rad_r += (dr + g_vis * fr + spec_bp) * lbase[li].cr * w;
                            rad_g += (dg + g_vis * fg + spec_bp) * lbase[li].cg * w;
                            rad_b += (db + g_vis * fb + spec_bp) * lbase[li].cb * w;
                        }

                        fb_r[idx] += rad_r;
                        fb_g[idx] += rad_g;
                        fb_b[idx] += rad_b;
                    }
                }
            }
        }
    }

    /* Pass 3: Resolve average radiance, ACES tone map, and 64-bit FNV-1a checksum */
    double inv_frames = 1.0 / (double)frames;
    int64_t rgb_sum = 0;
    Hash64 hh = {(uint32_t)FNV_HI, (uint32_t)FNV_LO};

    for (int pix = 0; pix < PIXELS; pix++) {
        int ri = quantize_chan(fb_r[pix] * inv_frames);
        int gi = quantize_chan(fb_g[pix] * inv_frames);
        int bi = quantize_chan(fb_b[pix] * inv_frames);
        rgb_sum += (int64_t)(ri + gi + bi);
        hh = fnv_byte(fnv_byte(fnv_byte(hh, ri), gi), bi);
    }

    printf("render_deferred_tile_light_cull scale=%d width=%d height=%d tile_size=%d "
           "tiles=%d lights=%d frames=%d gbuf_hits=%lld cull_tests=%lld cull_passed=%lld "
           "max_tile_lights=%d shaded_evals=%lld rgb_sum=%lld checksum=%08x%08x\n",
           scale, FB_W, FB_H, TILE_SIZE, NUM_TILES, NUM_LIGHTS, frames,
           (long long)gbuf_hits, (long long)cull_tests, (long long)cull_passed,
           max_tile_lights, (long long)shaded_evals, (long long)rgb_sum, hh.hi, hh.lo);

    free(g_px); free(g_py); free(g_pz);
    free(g_nx); free(g_ny); free(g_nz);
    free(g_ar); free(g_ag); free(g_ab);
    free(g_rough); free(g_metal); free(g_coat);
    free(g_hit);
    free(fb_r); free(fb_g); free(fb_b);
    free(tile_lights);
    return 0;
}
