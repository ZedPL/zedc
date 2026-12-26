/*
 * Clustered GGX Microfacet PBR Deferred Shading Kernel (C99).
 *
 * Deterministic workload (fixed Xorshift64 seeds, zero external inputs, scale=1..8):
 *   - 256x256 G-buffer synthesis (65,536 pixels) from an analytic view-space PBR gallery:
 *     checkerboard floor, side/back walls, 10 metallic/dielectric spheres, and 4 pedestals.
 *   - 128x128 orthographic directional shadow map rasterized against the same analytic scene.
 *   - 16x16x8 = 2,048 3D view-space frustum clusters (froxels) with geometric depth slices.
 *   - 128 dynamic point lights with deterministic Xorshift64 parameters and orbital motion
 *     across `BASE_FRAMES * scale` frames.
 *   - Pass 1 (3D Cluster Light Assignment): sphere-vs-AABB culling of 128 animated lights
 *     against all 2,048 froxels into compact per-cluster light lists (cap 32/cluster).
 *   - Pass 2 (Clustered Deferred PBR Shading): per-pixel hemisphere ambient + directional
 *     key light with 3x3 PCF shadow tap + clustered point lights using full Cook-Torrance
 *     GGX microfacet BRDF (Trowbridge-Reitz NDF, Smith Schlick-GGX geometry, Fresnel-Schlick
 *     reflectance, and energy-conserving Lambertian diffuse).
 *   - Pass 3 (Resolve): temporal frame average, ACES filmic tone mapping, gamma quantization,
 *     and 64-bit FNV-1a RGB checksum.
 *
 * Bit-exact parity with Pure Zed (`render_pbr_deferred_cluster.zed`).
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
#define CLUSTER_X 16
#define CLUSTER_Y 16
#define CLUSTER_Z 8
#define NUM_CLUSTERS (CLUSTER_X * CLUSTER_Y * CLUSTER_Z)
#define MAX_CLUSTER_LIGHTS 32
#define NUM_LIGHTS 128
#define SHADOW_RES 128
#define SHADOW_PIXELS (SHADOW_RES * SHADOW_RES)
#define BASE_FRAMES 2

#define NUM_SPHERES 10
#define NUM_BOXES 4

#define INF_D 1.0e30
#define Z_NEAR 0.5
#define Z_FAR 40.0
#define TAN_HALF_FOV 0.65

#define SHADOW_EXTENT 11.0
#define SHADOW_DIST 24.0

#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923
#define QUARTER_PI_D 0.78539816339744830962
#define INV_PI_D 0.31830988618379067154

#define FNV_HI 0xcbf29ce4u
#define FNV_LO 0x84222325u

static const double CLUSTER_Z_BOUNDS[CLUSTER_Z + 1] = {
    0.5, 0.864463, 1.494592, 2.584040, 4.467614, 7.724174, 13.354524, 23.088985, 40.0
};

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
    double rough, metal;
} Sphere;

typedef struct {
    double min_x, min_y, min_z;
    double max_x, max_y, max_z;
    double ar, ag, ab;
    double rough, metal;
} Box;

typedef struct {
    double bx, by, bz;
    double ox, oy, oz;
    double freq, phase;
    double radius;
    double cr, cg, cb;
} LightBase;

typedef struct {
    double min_x, min_y, min_z;
    double max_x, max_y, max_z;
} ClusterAabb;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }

static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return ((double)t > x) ? (t - 1) : t;
}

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
    uint32_t sh_hi1 = ((s.hi & 0x7ffffu) << 13) | (s.lo >> 19);
    uint32_t sh_lo1 = (s.lo & 0x7ffffu) << 13;
    uint32_t hi1 = s.hi ^ sh_hi1;
    uint32_t lo1 = s.lo ^ sh_lo1;

    uint32_t sh_hi2 = hi1 >> 7;
    uint32_t sh_lo2 = (lo1 >> 7) | ((hi1 & 0x7fu) << 25);
    uint32_t hi2 = hi1 ^ sh_hi2;
    uint32_t lo2 = lo1 ^ sh_lo2;

    uint32_t sh_hi3 = ((hi2 & 0x7fffu) << 17) | (lo2 >> 15);
    uint32_t sh_lo3 = (lo2 & 0x7fffu) << 17;
    Rng64 out = {hi2 ^ sh_hi3, lo2 ^ sh_lo3};
    return out;
}

static inline double rng_to_f64(Rng64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline Rng64 rng_seed(int idx) {
    uint64_t p = (uint64_t)(idx + 1);
    uint32_t hi0 = (uint32_t)(0x9e3779b9u ^ (uint32_t)((p * 2654435761ull) & 0xffffffffull));
    uint32_t lo0 = (uint32_t)(0x85ebca6bu ^ (uint32_t)((p * 3266489917ull) & 0xffffffffull));
    if (hi0 == 0u && lo0 == 0u) lo0 = 1u;
    Rng64 s = {hi0, lo0};
    return xorshift64_step(xorshift64_step(s));
}

static inline void sincos_turns(double u_in, double *s_out, double *c_out) {
    int64_t fl = floor_i(u_in);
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

    int swap = (x > QUARTER_PI_D);
    double y = swap ? (HALF_PI_D - x) : x;
    double y2 = y * y;
    double pc = 1.0 + y2 * (-0.5 + y2 * (0.041666666666666664 +
                y2 * (-0.001388888888888889 + y2 * (2.48015873015873e-5 +
                y2 * (-2.7557319223985893e-7 + y2 * 2.08767569878681e-9)))));
    double ps = y * (1.0 + y2 * (-0.16666666666666666 + y2 * (0.008333333333333333 +
                y2 * (-0.0001984126984126984 + y2 * (2.755731922398589e-6 +
                y2 * (-2.505210838544172e-8 + y2 * 1.6059043836821613e-10))))));

    double c = swap ? ps : pc;
    double s = swap ? pc : ps;
    *s_out = ssign * s;
    *c_out = csign * c;
}

static inline Hash64 fnv_byte(Hash64 h, int b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 0xff));
    uint64_t xhi = (uint64_t)h.hi;
    uint64_t plo = xlo * 435ull;
    uint64_t nhi = (xhi * 435ull + xlo * 256ull + (plo >> 32)) & 0xffffffffull;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xffffffffull)};
    return out;
}

static inline int quantize_chan(double c) {
    double x = fmax2(0.0, c);
    double tm = (x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14);
    double g = sqrt(fclamp(tm, 0.0, 1.0));
    int iv = (int)(g * 255.0 + 0.5);
    if (iv < 0) iv = 0;
    if (iv > 255) iv = 255;
    return iv;
}

static inline int find_z_slice(double z_pos) {
    int cz = 0;
    while (cz < CLUSTER_Z - 1 && z_pos >= CLUSTER_Z_BOUNDS[cz + 1]) {
        cz++;
    }
    return cz;
}

static void build_scene(Sphere spheres[NUM_SPHERES], Box boxes[NUM_BOXES]) {
    const Sphere sp[NUM_SPHERES] = {
        {-3.6, -1.20, -6.8, 1.05, 0.90, 0.72, 0.25, 0.16, 0.94},
        {-1.3, -1.30, -5.8, 0.92, 0.16, 0.48, 0.88, 0.14, 0.10},
        { 1.4, -1.05, -6.5, 1.15, 0.86, 0.22, 0.18, 0.28, 0.06},
        { 3.8, -1.25, -7.4, 0.98, 0.22, 0.78, 0.44, 0.22, 0.82},
        {-4.6, -0.75, -10.8, 1.35, 0.84, 0.84, 0.88, 0.10, 0.96},
        {-1.8, -0.95, -10.0, 1.12, 0.76, 0.42, 0.20, 0.42, 0.15},
        { 1.7, -0.90, -10.6, 1.18, 0.30, 0.34, 0.82, 0.32, 0.62},
        { 4.5, -0.80, -11.4, 1.30, 0.88, 0.56, 0.72, 0.20, 0.40},
        {-2.6,  1.25, -14.2, 1.25, 0.92, 0.80, 0.42, 0.18, 0.88},
        { 2.5,  1.20, -14.6, 1.28, 0.36, 0.74, 0.86, 0.15, 0.90}
    };
    const Box bx[NUM_BOXES] = {
        {-5.8, -2.40, -12.4, -4.4, -0.20, -10.8, 0.62, 0.58, 0.52, 0.56, 0.08},
        { 4.4, -2.40, -12.6,  5.8, -0.25, -11.0, 0.54, 0.58, 0.64, 0.48, 0.12},
        {-1.2, -2.40, -14.4,  1.2, -0.80, -12.6, 0.72, 0.66, 0.56, 0.38, 0.28},
        {-2.0, -2.40,  -8.4,  2.0, -1.95,  -7.2, 0.44, 0.46, 0.50, 0.34, 0.36}
    };
    memcpy(spheres, sp, sizeof(sp));
    memcpy(boxes, bx, sizeof(bx));
}

static void build_lights(LightBase lights[NUM_LIGHTS]) {
    for (int i = 0; i < NUM_LIGHTS; i++) {
        Rng64 s = rng_seed(i + 17);
        double u1 = rng_to_f64(s); s = xorshift64_step(s);
        double u2 = rng_to_f64(s); s = xorshift64_step(s);
        double u3 = rng_to_f64(s); s = xorshift64_step(s);
        double u4 = rng_to_f64(s); s = xorshift64_step(s);
        double u5 = rng_to_f64(s); s = xorshift64_step(s);
        double u6 = rng_to_f64(s); s = xorshift64_step(s);
        double u7 = rng_to_f64(s);

        lights[i].bx = -7.6 + 15.2 * u1;
        lights[i].by = -1.7 + 4.4 * u2;
        lights[i].bz = -3.0 - 14.2 * u3;
        lights[i].ox = 0.35 + 1.15 * u4;
        lights[i].oy = 0.20 + 0.70 * u5;
        lights[i].oz = 0.35 + 1.05 * u6;
        lights[i].freq = 0.35 + 0.25 * (double)(i % 7);
        lights[i].phase = u7;
        lights[i].radius = 2.6 + 3.4 * (0.5 * (u4 + u6));

        int pal = i % 6;
        double intensity = 1.6 + 1.9 * u5;
        if (pal == 0) {
            lights[i].cr = 1.00 * intensity;
            lights[i].cg = 0.62 * intensity;
            lights[i].cb = 0.28 * intensity;
        } else if (pal == 1) {
            lights[i].cr = 0.30 * intensity;
            lights[i].cg = 0.72 * intensity;
            lights[i].cb = 1.00 * intensity;
        } else if (pal == 2) {
            lights[i].cr = 0.96 * intensity;
            lights[i].cg = 0.32 * intensity;
            lights[i].cb = 0.66 * intensity;
        } else if (pal == 3) {
            lights[i].cr = 0.36 * intensity;
            lights[i].cg = 0.96 * intensity;
            lights[i].cb = 0.56 * intensity;
        } else if (pal == 4) {
            lights[i].cr = 0.98 * intensity;
            lights[i].cg = 0.88 * intensity;
            lights[i].cb = 0.42 * intensity;
        } else {
            lights[i].cr = 0.74 * intensity;
            lights[i].cg = 0.54 * intensity;
            lights[i].cb = 1.00 * intensity;
        }
    }
}

static inline double ray_scene_depth(
    Vec3 ro, Vec3 rd, const Sphere spheres[NUM_SPHERES], const Box boxes[NUM_BOXES]
) {
    double best_t = INF_D;
    double inv_x = safe_inv(rd.x);
    double inv_y = safe_inv(rd.y);
    double inv_z = safe_inv(rd.z);

    /* Floor plane y = -2.4 */
    if (rd.y < -1.0e-7) {
        double t = (-2.4 - ro.y) / rd.y;
        if (t > 0.01 && t < best_t) {
            double hx = ro.x + rd.x * t;
            double hz = ro.z + rd.z * t;
            if (hx >= -9.0 && hx <= 9.0 && hz <= -1.0 && hz >= -19.0) {
                best_t = t;
            }
        }
    }

    /* Back wall z = -18.0 */
    if (rd.z < -1.0e-7) {
        double t = (-18.0 - ro.z) / rd.z;
        if (t > 0.01 && t < best_t) {
            double hx = ro.x + rd.x * t;
            double hy = ro.y + rd.y * t;
            if (hx >= -9.0 && hx <= 9.0 && hy >= -2.4 && hy <= 6.5) {
                best_t = t;
            }
        }
    }

    /* Spheres */
    for (int i = 0; i < NUM_SPHERES; i++) {
        double ocx = ro.x - spheres[i].cx;
        double ocy = ro.y - spheres[i].cy;
        double ocz = ro.z - spheres[i].cz;
        double b = ocx * rd.x + ocy * rd.y + ocz * rd.z;
        double c = ocx * ocx + ocy * ocy + ocz * ocz - spheres[i].r * spheres[i].r;
        double disc = b * b - c;
        if (disc > 0.0) {
            double t = -b - sqrt(disc);
            if (t > 0.01 && t < best_t) {
                best_t = t;
            }
        }
    }

    /* Boxes */
    for (int i = 0; i < NUM_BOXES; i++) {
        double tx1 = (boxes[i].min_x - ro.x) * inv_x;
        double tx2 = (boxes[i].max_x - ro.x) * inv_x;
        double tmin = fmin2(tx1, tx2);
        double tmax = fmax2(tx1, tx2);

        double ty1 = (boxes[i].min_y - ro.y) * inv_y;
        double ty2 = (boxes[i].max_y - ro.y) * inv_y;
        tmin = fmax2(tmin, fmin2(ty1, ty2));
        tmax = fmin2(tmax, fmax2(ty1, ty2));

        double tz1 = (boxes[i].min_z - ro.z) * inv_z;
        double tz2 = (boxes[i].max_z - ro.z) * inv_z;
        tmin = fmax2(tmin, fmin2(tz1, tz2));
        tmax = fmin2(tmax, fmax2(tz1, tz2));

        if (tmax >= tmin && tmin > 0.01 && tmin < best_t) {
            best_t = tmin;
        }
    }

    return best_t;
}

static inline Vec3 eval_ggx_brdf(
    double ndotv, double ndotl, double ndoth, double hdotv,
    double ar, double ag, double ab,
    double alpha2, double k_smith, double metal,
    double f0r, double f0g, double f0b
) {
    /* GGX / Trowbridge-Reitz Normal Distribution Function */
    double denom_d = ndoth * ndoth * (alpha2 - 1.0) + 1.0;
    double ndf = alpha2 / (PI_D * denom_d * denom_d);

    /* Smith Schlick-GGX Geometry Function */
    double g1v = ndotv / (ndotv * (1.0 - k_smith) + k_smith);
    double g1l = ndotl / (ndotl * (1.0 - k_smith) + k_smith);
    double geom = g1v * g1l;

    /* Fresnel-Schlick Reflectance */
    double om = 1.0 - hdotv;
    double om2 = om * om;
    double om5 = om2 * om2 * om;
    double fr = f0r + (1.0 - f0r) * om5;
    double fg = f0g + (1.0 - f0g) * om5;
    double fb = f0b + (1.0 - f0b) * om5;

    /* Cook-Torrance Specular + Energy-Conserving Lambertian Diffuse */
    double spec_scale = (ndf * geom) / fmax2(4.0 * ndotv * ndotl, 1.0e-6);
    double inv_m = 1.0 - metal;
    double dr = (1.0 - fr) * inv_m * ar * INV_PI_D;
    double dg = (1.0 - fg) * inv_m * ag * INV_PI_D;
    double db = (1.0 - fb) * inv_m * ab * INV_PI_D;

    return v3(dr + spec_scale * fr, dg + spec_scale * fg, db + spec_scale * fb);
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

    /* Directional key light basis for orthographic shadow map */
    Vec3 sun_dir = vnorm(v3(0.42, 0.78, 0.46));
    Vec3 sun_right = vnorm(v3(sun_dir.z, 0.0, -sun_dir.x));
    Vec3 sun_up = vnorm(v3(
        sun_dir.y * sun_right.z - sun_dir.z * sun_right.y,
        sun_dir.z * sun_right.x - sun_dir.x * sun_right.z,
        sun_dir.x * sun_right.y - sun_dir.y * sun_right.x
    ));
    Vec3 sun_focus = v3(0.0, -0.5, -9.5);
    Vec3 sun_origin = vadd(sun_focus, vscale(sun_dir, SHADOW_DIST));
    Vec3 sun_ray_dir = vscale(sun_dir, -1.0);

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
    int *g_hit = (int *)calloc(PIXELS, sizeof(int));

    double *shadow_map = (double *)calloc(SHADOW_PIXELS, sizeof(double));
    ClusterAabb *clusters = (ClusterAabb *)calloc(NUM_CLUSTERS, sizeof(ClusterAabb));

    double *fb_r = (double *)calloc(PIXELS, sizeof(double));
    double *fb_g = (double *)calloc(PIXELS, sizeof(double));
    double *fb_b = (double *)calloc(PIXELS, sizeof(double));

    double l_px[NUM_LIGHTS];
    double l_py[NUM_LIGHTS];
    double l_pz[NUM_LIGHTS];
    int cluster_counts[NUM_CLUSTERS];
    int *cluster_lights = (int *)calloc((size_t)NUM_CLUSTERS * MAX_CLUSTER_LIGHTS, sizeof(int));

    /* Pass 0a: Rasterize 128x128 orthographic directional shadow map */
    double inv_sres = 1.0 / (double)SHADOW_RES;
    for (int sv = 0; sv < SHADOW_RES; sv++) {
        double v_coord = (2.0 * (((double)sv + 0.5) * inv_sres) - 1.0) * SHADOW_EXTENT;
        for (int su = 0; su < SHADOW_RES; su++) {
            double u_coord = (2.0 * (((double)su + 0.5) * inv_sres) - 1.0) * SHADOW_EXTENT;
            Vec3 ro = vadd(vadd(sun_origin, vscale(sun_right, u_coord)), vscale(sun_up, v_coord));
            shadow_map[sv * SHADOW_RES + su] = ray_scene_depth(ro, sun_ray_dir, spheres, boxes);
        }
    }

    /* Pass 0b: Synthesize 256x256 G-buffer */
    int64_t gbuf_hits = 0;
    double inv_w = 1.0 / (double)FB_W;
    double inv_h = 1.0 / (double)FB_H;

    for (int py = 0; py < FB_H; py++) {
        double ndc_y = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
        for (int px = 0; px < FB_W; px++) {
            double ndc_x = 2.0 * (((double)px + 0.5) * inv_w) - 1.0;
            Vec3 rd = vnorm(v3(ndc_x * TAN_HALF_FOV, ndc_y * TAN_HALF_FOV, -1.0));
            double inv_x = safe_inv(rd.x);
            double inv_y = safe_inv(rd.y);
            double inv_z = safe_inv(rd.z);

            double best_t = INF_D;
            Vec3 bn = v3(0.0, 1.0, 0.0);
            double bar = 0.0, bag = 0.0, bab = 0.0;
            double brough = 0.5, bmetal = 0.0;
            int hit = 0;

            /* Floor plane y = -2.4 */
            if (rd.y < -1.0e-7) {
                double t = -2.4 / rd.y;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hx = rd.x * t;
                    double hz = rd.z * t;
                    if (hx >= -8.5 && hx <= 8.5 && hz <= -1.0 && hz >= -18.0) {
                        int cx = (int)floor_i(hx * 0.75);
                        int cz = (int)floor_i(hz * 0.75);
                        int odd = (cx + cz) & 1;
                        best_t = t;
                        bn = v3(0.0, 1.0, 0.0);
                        bar = odd ? 0.56 : 0.20;
                        bag = odd ? 0.54 : 0.22;
                        bab = odd ? 0.50 : 0.26;
                        brough = odd ? 0.32 : 0.58;
                        bmetal = odd ? 0.06 : 0.14;
                        hit = 1;
                    }
                }
            }

            /* Back wall z = -18.0 */
            if (rd.z < -1.0e-7) {
                double t = -18.0 / rd.z;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hx = rd.x * t;
                    double hy = rd.y * t;
                    if (hx >= -8.5 && hx <= 8.5 && hy >= -2.4 && hy <= 6.0) {
                        best_t = t;
                        bn = v3(0.0, 0.0, 1.0);
                        bar = 0.36;
                        bag = 0.38;
                        bab = 0.44;
                        brough = 0.66;
                        bmetal = 0.05;
                        hit = 1;
                    }
                }
            }

            /* Left wall x = -8.5 */
            if (rd.x < -1.0e-7) {
                double t = -8.5 / rd.x;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hy = rd.y * t;
                    double hz = rd.z * t;
                    if (hy >= -2.4 && hy <= 6.0 && hz <= -1.0 && hz >= -18.0) {
                        best_t = t;
                        bn = v3(1.0, 0.0, 0.0);
                        bar = 0.54;
                        bag = 0.24;
                        bab = 0.22;
                        brough = 0.62;
                        bmetal = 0.04;
                        hit = 1;
                    }
                }
            }

            /* Right wall x = 8.5 */
            if (rd.x > 1.0e-7) {
                double t = 8.5 / rd.x;
                if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                    double hy = rd.y * t;
                    double hz = rd.z * t;
                    if (hy >= -2.4 && hy <= 6.0 && hz <= -1.0 && hz >= -18.0) {
                        best_t = t;
                        bn = v3(-1.0, 0.0, 0.0);
                        bar = 0.22;
                        bag = 0.42;
                        bab = 0.56;
                        brough = 0.62;
                        bmetal = 0.04;
                        hit = 1;
                    }
                }
            }

            /* Spheres */
            for (int i = 0; i < NUM_SPHERES; i++) {
                double ocx = -spheres[i].cx;
                double ocy = -spheres[i].cy;
                double ocz = -spheres[i].cz;
                double b = ocx * rd.x + ocy * rd.y + ocz * rd.z;
                double c = ocx * ocx + ocy * ocy + ocz * ocz - spheres[i].r * spheres[i].r;
                double disc = b * b - c;
                if (disc > 0.0) {
                    double t = -b - sqrt(disc);
                    if (t > Z_NEAR && t < Z_FAR && t < best_t) {
                        best_t = t;
                        double hx = rd.x * t;
                        double hy = rd.y * t;
                        double hz = rd.z * t;
                        bn = vnorm(v3(hx - spheres[i].cx, hy - spheres[i].cy, hz - spheres[i].cz));
                        bar = spheres[i].ar;
                        bag = spheres[i].ag;
                        bab = spheres[i].ab;
                        brough = spheres[i].rough;
                        bmetal = spheres[i].metal;
                        hit = 1;
                    }
                }
            }

            /* Axis-aligned boxes */
            for (int i = 0; i < NUM_BOXES; i++) {
                double tx1 = boxes[i].min_x * inv_x;
                double tx2 = boxes[i].max_x * inv_x;
                double tmin_x = fmin2(tx1, tx2);
                double tmax_x = fmax2(tx1, tx2);

                double ty1 = boxes[i].min_y * inv_y;
                double ty2 = boxes[i].max_y * inv_y;
                double tmin_y = fmin2(ty1, ty2);
                double tmax_y = fmax2(ty1, ty2);

                double tz1 = boxes[i].min_z * inv_z;
                double tz2 = boxes[i].max_z * inv_z;
                double tmin_z = fmin2(tz1, tz2);
                double tmax_z = fmax2(tz1, tz2);

                double tmin = fmax2(fmax2(tmin_x, tmin_y), tmin_z);
                double tmax = fmin2(fmin2(tmax_x, tmax_y), tmax_z);
                if (tmax >= tmin && tmin > Z_NEAR && tmin < Z_FAR && tmin < best_t) {
                    best_t = tmin;
                    if (tmin == tmin_x) {
                        bn = v3(rd.x > 0.0 ? -1.0 : 1.0, 0.0, 0.0);
                    } else if (tmin == tmin_y) {
                        bn = v3(0.0, rd.y > 0.0 ? -1.0 : 1.0, 0.0);
                    } else {
                        bn = v3(0.0, 0.0, rd.z > 0.0 ? -1.0 : 1.0);
                    }
                    bar = boxes[i].ar;
                    bag = boxes[i].ag;
                    bab = boxes[i].ab;
                    brough = boxes[i].rough;
                    bmetal = boxes[i].metal;
                    hit = 1;
                }
            }

            int idx = py * FB_W + px;
            if (hit) {
                g_px[idx] = rd.x * best_t;
                g_py[idx] = rd.y * best_t;
                g_pz[idx] = rd.z * best_t;
                g_nx[idx] = bn.x;
                g_ny[idx] = bn.y;
                g_nz[idx] = bn.z;
                g_ar[idx] = bar;
                g_ag[idx] = bag;
                g_ab[idx] = bab;
                g_rough[idx] = brough;
                g_metal[idx] = bmetal;
                g_hit[idx] = 1;
                gbuf_hits++;
            }
        }
    }

    /* Pass 0c: Precompute 16x16x8 = 2,048 view-space froxel cluster AABBs */
    for (int cz = 0; cz < CLUSTER_Z; cz++) {
        double z_near_slice = CLUSTER_Z_BOUNDS[cz];
        double z_far_slice = CLUSTER_Z_BOUNDS[cz + 1];
        for (int cy = 0; cy < CLUSTER_Y; cy++) {
            int y0 = cy * TILE_SIZE;
            int y1 = y0 + TILE_SIZE;
            double ny_top = (1.0 - 2.0 * ((double)y0 * inv_h)) * TAN_HALF_FOV;
            double ny_bot = (1.0 - 2.0 * ((double)y1 * inv_h)) * TAN_HALF_FOV;
            for (int cx = 0; cx < CLUSTER_X; cx++) {
                int x0 = cx * TILE_SIZE;
                int x1 = x0 + TILE_SIZE;
                double nx0 = (2.0 * ((double)x0 * inv_w) - 1.0) * TAN_HALF_FOV;
                double nx1 = (2.0 * ((double)x1 * inv_w) - 1.0) * TAN_HALF_FOV;

                double min_x = fmin2(fmin2(nx0 * z_near_slice, nx1 * z_near_slice),
                                     fmin2(nx0 * z_far_slice, nx1 * z_far_slice));
                double max_x = fmax2(fmax2(nx0 * z_near_slice, nx1 * z_near_slice),
                                     fmax2(nx0 * z_far_slice, nx1 * z_far_slice));
                double min_y = fmin2(fmin2(ny_bot * z_near_slice, ny_top * z_near_slice),
                                     fmin2(ny_bot * z_far_slice, ny_top * z_far_slice));
                double max_y = fmax2(fmax2(ny_bot * z_near_slice, ny_top * z_near_slice),
                                     fmax2(ny_bot * z_far_slice, ny_top * z_far_slice));

                int cid = (cz * CLUSTER_Y + cy) * CLUSTER_X + cx;
                clusters[cid].min_x = min_x;
                clusters[cid].max_x = max_x;
                clusters[cid].min_y = min_y;
                clusters[cid].max_y = max_y;
                clusters[cid].min_z = -z_far_slice;
                clusters[cid].max_z = -z_near_slice;
            }
        }
    }

    int64_t cluster_tests = 0;
    int64_t cluster_assigned = 0;
    int max_cluster_lights = 0;
    int64_t pcf_taps = 0;
    int64_t shaded_evals = 0;

    for (int f = 0; f < frames; f++) {
        double tf = (double)f * 0.25;
        for (int i = 0; i < NUM_LIGHTS; i++) {
            double s1, c1, s2, c2;
            sincos_turns(lbase[i].phase + tf * lbase[i].freq, &s1, &c1);
            sincos_turns(lbase[i].phase * 1.7 + tf * (lbase[i].freq * 0.65), &s2, &c2);
            l_px[i] = lbase[i].bx + lbase[i].ox * c1;
            l_py[i] = lbase[i].by + lbase[i].oy * s2;
            l_pz[i] = lbase[i].bz + lbase[i].oz * s1;
        }

        /* Pass 1: 3D Cluster Froxel Light Assignment */
        for (int cid = 0; cid < NUM_CLUSTERS; cid++) {
            double cmin_x = clusters[cid].min_x;
            double cmax_x = clusters[cid].max_x;
            double cmin_y = clusters[cid].min_y;
            double cmax_y = clusters[cid].max_y;
            double cmin_z = clusters[cid].min_z;
            double cmax_z = clusters[cid].max_z;
            int base = cid * MAX_CLUSTER_LIGHTS;
            int cnt = 0;

            for (int li = 0; li < NUM_LIGHTS; li++) {
                cluster_tests++;
                double lx = l_px[li];
                double ly = l_py[li];
                double lz = l_pz[li];
                double rx = fclamp(lx, cmin_x, cmax_x) - lx;
                double ry = fclamp(ly, cmin_y, cmax_y) - ly;
                double rz = fclamp(lz, cmin_z, cmax_z) - lz;
                double d2 = rx * rx + ry * ry + rz * rz;
                double lr = lbase[li].radius;
                if (d2 <= lr * lr) {
                    if (cnt < MAX_CLUSTER_LIGHTS) {
                        cluster_lights[base + cnt] = li;
                        cnt++;
                        cluster_assigned++;
                    }
                }
            }
            cluster_counts[cid] = cnt;
            if (cnt > max_cluster_lights) max_cluster_lights = cnt;
        }

        /* Pass 2: Clustered Deferred PBR Shading + 3x3 PCF Shadow Tap */
        for (int py = 0; py < FB_H; py++) {
            int cy = py / TILE_SIZE;
            for (int px = 0; px < FB_W; px++) {
                int idx = py * FB_W + px;
                if (!g_hit[idx]) {
                    double tsky = 0.5 * (1.0 - (double)py * inv_h);
                    fb_r[idx] += 0.04 + 0.08 * tsky;
                    fb_g[idx] += 0.05 + 0.11 * tsky;
                    fb_b[idx] += 0.09 + 0.18 * tsky;
                    continue;
                }

                double ppx = g_px[idx];
                double ppy = g_py[idx];
                double ppz = g_pz[idx];
                double nx = g_nx[idx];
                double ny = g_ny[idx];
                double nz = g_nz[idx];
                double ar = g_ar[idx];
                double ag = g_ag[idx];
                double ab = g_ab[idx];
                double rough = fclamp(g_rough[idx], 0.04, 1.0);
                double metal = g_metal[idx];

                Vec3 vvec = vnorm(v3(-ppx, -ppy, -ppz));
                double ndotv = fmax2(nx * vvec.x + ny * vvec.y + nz * vvec.z, 1.0e-4);

                double alpha = rough * rough;
                double alpha2 = alpha * alpha;
                double rp1 = rough + 1.0;
                double k_smith = (rp1 * rp1) * 0.125;

                double f0r = 0.04 + (ar - 0.04) * metal;
                double f0g = 0.04 + (ag - 0.04) * metal;
                double f0b = 0.04 + (ab - 0.04) * metal;

                /* Hemisphere ambient */
                double hemi = 0.5 + 0.5 * ny;
                double rad_r = ar * (0.04 + 0.07 * hemi);
                double rad_g = ag * (0.045 + 0.075 * hemi);
                double rad_b = ab * (0.06 + 0.09 * hemi);

                /* Directional key light with 3x3 PCF shadow tap */
                double ndotl_sun = nx * sun_dir.x + ny * sun_dir.y + nz * sun_dir.z;
                if (ndotl_sun > 1.0e-5) {
                    Vec3 rel = vsub(v3(ppx, ppy, ppz), sun_origin);
                    double lu = vdot(rel, sun_right);
                    double lv = vdot(rel, sun_up);
                    double ldepth = vdot(rel, sun_ray_dir);
                    double u_norm = 0.5 * (lu / SHADOW_EXTENT + 1.0);
                    double v_norm = 0.5 * (lv / SHADOW_EXTENT + 1.0);
                    int su_c = (int)floor_i(u_norm * (double)SHADOW_RES);
                    int sv_c = (int)floor_i(v_norm * (double)SHADOW_RES);
                    double bias = 0.035 + 0.025 * (1.0 - ndotl_sun);

                    int lit_taps = 0;
                    for (int dy = -1; dy <= 1; dy++) {
                        int sv = sv_c + dy;
                        if (sv < 0) sv = 0;
                        if (sv >= SHADOW_RES) sv = SHADOW_RES - 1;
                        int row_off = sv * SHADOW_RES;
                        for (int dx = -1; dx <= 1; dx++) {
                            int su = su_c + dx;
                            if (su < 0) su = 0;
                            if (su >= SHADOW_RES) su = SHADOW_RES - 1;
                            if (ldepth - bias <= shadow_map[row_off + su]) {
                                lit_taps++;
                            }
                            pcf_taps++;
                        }
                    }

                    double shadow_vis = (double)lit_taps * (1.0 / 9.0);
                    if (shadow_vis > 0.0) {
                        Vec3 hvec = vnorm(vadd(vvec, sun_dir));
                        double ndoth = fmax2(nx * hvec.x + ny * hvec.y + nz * hvec.z, 0.0);
                        double hdotv = fmax2(vdot(hvec, vvec), 0.0);
                        Vec3 brdf = eval_ggx_brdf(
                            ndotv, ndotl_sun, ndoth, hdotv,
                            ar, ag, ab, alpha2, k_smith, metal, f0r, f0g, f0b
                        );
                        double w_sun = shadow_vis * ndotl_sun;
                        rad_r += brdf.x * 1.45 * w_sun;
                        rad_g += brdf.y * 1.38 * w_sun;
                        rad_b += brdf.z * 1.24 * w_sun;
                        shaded_evals++;
                    }
                }

                /* Clustered point lights */
                int cx = px / TILE_SIZE;
                int cz = find_z_slice(-ppz);
                int cid = (cz * CLUSTER_Y + cy) * CLUSTER_X + cx;
                int lcnt = cluster_counts[cid];
                int lbase_off = cid * MAX_CLUSTER_LIGHTS;

                for (int k = 0; k < lcnt; k++) {
                    int li = cluster_lights[lbase_off + k];
                    double dx = l_px[li] - ppx;
                    double dy = l_py[li] - ppy;
                    double dz = l_pz[li] - ppz;
                    double d2 = dx * dx + dy * dy + dz * dz;
                    double lr = lbase[li].radius;
                    if (d2 >= lr * lr || d2 <= 1.0e-12) continue;

                    double dist = sqrt(d2);
                    double inv_d = 1.0 / dist;
                    double lx = dx * inv_d;
                    double ly = dy * inv_d;
                    double lz = dz * inv_d;
                    double ndotl = nx * lx + ny * ly + nz * lz;
                    if (ndotl <= 1.0e-5) continue;

                    double ratio = dist / lr;
                    double r2 = ratio * ratio;
                    double r4 = r2 * r2;
                    double win = fmax2(0.0, 1.0 - r4);
                    double atten = (win * win) / (d2 + 1.0);

                    Vec3 hvec = vnorm(v3(vvec.x + lx, vvec.y + ly, vvec.z + lz));
                    double ndoth = fmax2(nx * hvec.x + ny * hvec.y + nz * hvec.z, 0.0);
                    double hdotv = fmax2(hvec.x * vvec.x + hvec.y * vvec.y + hvec.z * vvec.z, 0.0);

                    Vec3 brdf = eval_ggx_brdf(
                        ndotv, ndotl, ndoth, hdotv,
                        ar, ag, ab, alpha2, k_smith, metal, f0r, f0g, f0b
                    );

                    double w = atten * ndotl;
                    rad_r += brdf.x * lbase[li].cr * w;
                    rad_g += brdf.y * lbase[li].cg * w;
                    rad_b += brdf.z * lbase[li].cb * w;
                    shaded_evals++;
                }

                fb_r[idx] += rad_r;
                fb_g[idx] += rad_g;
                fb_b[idx] += rad_b;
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

    printf("render_pbr_deferred_cluster scale=%d width=%d height=%d clusters=%d lights=%d "
           "shadow_res=%d frames=%d gbuf_hits=%lld cluster_tests=%lld cluster_assigned=%lld "
           "max_cluster_lights=%d pcf_taps=%lld shaded_evals=%lld rgb_sum=%lld "
           "checksum=%08x%08x\n",
           scale, FB_W, FB_H, NUM_CLUSTERS, NUM_LIGHTS, SHADOW_RES, frames,
           (long long)gbuf_hits, (long long)cluster_tests, (long long)cluster_assigned,
           max_cluster_lights, (long long)pcf_taps, (long long)shaded_evals,
           (long long)rgb_sum, hh.hi, hh.lo);

    free(g_px); free(g_py); free(g_pz);
    free(g_nx); free(g_ny); free(g_nz);
    free(g_ar); free(g_ag); free(g_ab);
    free(g_rough); free(g_metal); free(g_hit);
    free(shadow_map); free(clusters);
    free(fb_r); free(fb_g); free(fb_b);
    free(cluster_lights);
    return 0;
}
