/*
 * Tiled Deferred Shading Benchmark (256x256, 16x16 Screen Tiles, 128 Point Lights).
 *
 * Strict C99 reference compiled with:
 *   gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
 *       render_deferred_tiled_lights.c -o bench_c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_W = 256,
    IMG_H = 256,
    TILE_SZ = 16,
    TILES_X = IMG_W / TILE_SZ,
    TILES_Y = IMG_H / TILE_SZ,
    NUM_TILES = TILES_X * TILES_Y,
    NUM_PIXELS = IMG_W * IMG_H,
    NUM_LIGHTS = 128,
    NUM_SPHERES = 16
};

static const double INF_D = 1.0e30;
static const double PI_D = 3.14159265358979323846;
static const double TWO_PI_D = 6.28318530717958647692;
static const double HALF_PI_D = 1.57079632679489661923;
static const double QUARTER_PI_D = 0.78539816339744830962;
static const double INV_PI_D = 0.31830988618379067154;

typedef struct { double x, y, z; } Vec3;

typedef struct {
    double cx[NUM_SPHERES], cy[NUM_SPHERES], cz[NUM_SPHERES], rad[NUM_SPHERES];
    double ar[NUM_SPHERES], ag[NUM_SPHERES], ab[NUM_SPHERES];
    double rough[NUM_SPHERES], metal[NUM_SPHERES];
} SphereScene;

typedef struct {
    double px[NUM_LIGHTS], py[NUM_LIGHTS], pz[NUM_LIGHTS], rad[NUM_LIGHTS];
    double cr[NUM_LIGHTS], cg[NUM_LIGHTS], cb[NUM_LIGHTS], inten[NUM_LIGHTS];
} LightSet;

typedef struct {
    double px[NUM_PIXELS], py[NUM_PIXELS], pz[NUM_PIXELS];
    double nx[NUM_PIXELS], ny[NUM_PIXELS], nz[NUM_PIXELS];
    double ar[NUM_PIXELS], ag[NUM_PIXELS], ab[NUM_PIXELS];
    double rough[NUM_PIXELS], metal[NUM_PIXELS];
} GBuffer;

typedef struct {
    int32_t counts[NUM_TILES];
    int32_t indices[NUM_TILES * NUM_LIGHTS];
    int64_t total_culled;
    int32_t max_tile_lights;
} TileLists;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 vnorm(Vec3 a) {
    double l2 = a.x * a.x + a.y * a.y + a.z * a.z;
    if (l2 <= 1.0e-24) {
        return v3(0.0, 1.0, 0.0);
    }
    double inv = 1.0 / sqrt(l2);
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static void sincos_turns(double u, double *out_s, double *out_c) {
    double t = u * TWO_PI_D;
    int64_t q = (int64_t)((t + QUARTER_PI_D) / HALF_PI_D);
    double r = t - (double)q * HALF_PI_D;
    double r2 = r * r;
    double s = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 +
                r2 * (-1.0 / 5040.0 + r2 * (1.0 / 362880.0)))));
    double c = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 +
                r2 * (-1.0 / 720.0 + r2 * (1.0 / 40320.0))));
    int64_t qm = q & 3;
    if (qm == 0) {
        *out_s = s;
        *out_c = c;
    } else if (qm == 1) {
        *out_s = c;
        *out_c = -s;
    } else if (qm == 2) {
        *out_s = -s;
        *out_c = -c;
    } else {
        *out_s = -c;
        *out_c = s;
    }
}

static uint64_t fnv64_byte(uint64_t h, int32_t b) {
    h ^= (uint64_t)(b & 255);
    return h * 0x100000001b3ULL;
}

static double aces_tonemap(double x) {
    double v = fmax2(x, 0.0);
    double num = v * (2.51 * v + 0.03);
    double den = v * (2.43 * v + 0.59) + 0.14;
    return fclamp(num / den, 0.0, 1.0);
}

static int32_t quantize_chan(double c) {
    double g = sqrt(aces_tonemap(c));
    int32_t q = (int32_t)(g * 255.0 + 0.5);
    return q < 0 ? 0 : (q > 255 ? 255 : q);
}

static double pow_shininess(double x, int32_t exp_code) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    if (exp_code == 0) { return x8; }
    double x16 = x8 * x8;
    if (exp_code == 1) { return x16; }
    double x32 = x16 * x16;
    return exp_code == 2 ? x32 : x32 * x32;
}

static void build_spheres(SphereScene *sc) {
    for (int32_t i = 0; i < NUM_SPHERES; i++) {
        int32_t gx = i % 4;
        int32_t gz = i / 4;
        double rad = 0.42 + 0.08 * (double)((i * 5 + 1) % 3);
        sc->cx[i] = ((double)gx - 1.5) * 1.45;
        sc->cy[i] = rad + 0.18 * (double)((gx + gz) % 2);
        sc->cz[i] = ((double)gz - 1.5) * 1.45 - 0.35;
        sc->rad[i] = rad;
        sc->ar[i] = 0.22 + 0.68 * (double)((i * 7 + 2) % 5) * 0.25;
        sc->ag[i] = 0.20 + 0.65 * (double)((i * 3 + 1) % 5) * 0.25;
        sc->ab[i] = 0.24 + 0.66 * (double)((i * 11 + 3) % 5) * 0.25;
        sc->rough[i] = 0.12 + 0.24 * (double)(i % 4);
        sc->metal[i] = ((i & 1) == 0) ? 0.85 : 0.10;
    }
}

static void build_lights(LightSet *ls, int32_t frame) {
    double phase = (double)frame * 0.0625;
    for (int32_t i = 0; i < NUM_LIGHTS; i++) {
        double s = 0.0, c = 0.0;
        sincos_turns((double)i / (double)NUM_LIGHTS + phase, &s, &c);
        double ring_r = 1.25 + (double)(i & 3) * 1.05;
        ls->px[i] = c * ring_r;
        ls->py[i] = 0.65 + (double)((i * 7) % 11) * 0.22;
        ls->pz[i] = s * ring_r - 0.35;
        ls->rad[i] = 1.45 + (double)(i % 5) * 0.22;
        ls->cr[i] = 0.35 + 0.65 * (double)((i * 13 + 3) % 7) / 6.0;
        ls->cg[i] = 0.35 + 0.65 * (double)((i * 17 + 5) % 7) / 6.0;
        ls->cb[i] = 0.35 + 0.65 * (double)((i * 19 + 1) % 7) / 6.0;
        ls->inten[i] = 0.95 + (double)(i % 4) * 0.25;
    }
}

static void trace_gbuffer_pixel(const SphereScene *sc, Vec3 cam, Vec3 rd, GBuffer *gb, int32_t idx) {
    double best_t = INF_D;
    Vec3 best_n = v3(0.0, 1.0, 0.0);
    double ar = 0.16, ag = 0.18, ab = 0.22, rough = 0.85, metal = 0.05;

    if (rd.y < -1.0e-6) {
        double tf = -cam.y / rd.y;
        if (tf > 0.01 && tf < best_t) {
            best_t = tf;
            int32_t cx = (int32_t)floor((cam.x + rd.x * tf) * 1.25);
            int32_t cz = (int32_t)floor((cam.z + rd.z * tf) * 1.25);
            int32_t chk = (cx + cz) & 1;
            best_n = v3(0.0, 1.0, 0.0);
            ar = chk == 0 ? 0.48 : 0.24;
            ag = chk == 0 ? 0.49 : 0.26;
            ab = chk == 0 ? 0.52 : 0.30;
            rough = chk == 0 ? 0.35 : 0.68;
            metal = 0.08;
        }
    }
    if (rd.z < -1.0e-6) {
        double tw = (-4.2 - cam.z) / rd.z;
        if (tw > 0.01 && tw < best_t) {
            best_t = tw;
            best_n = v3(0.0, 0.0, 1.0);
            ar = 0.34;
            ag = 0.36;
            ab = 0.42;
            rough = 0.62;
            metal = 0.12;
        }
    }
    for (int32_t i = 0; i < NUM_SPHERES; i++) {
        double ocx = cam.x - sc->cx[i];
        double ocy = cam.y - sc->cy[i];
        double ocz = cam.z - sc->cz[i];
        double b = ocx * rd.x + ocy * rd.y + ocz * rd.z;
        double c = ocx * ocx + ocy * ocy + ocz * ocz - sc->rad[i] * sc->rad[i];
        double disc = b * b - c;
        if (disc > 0.0) {
            double t = -b - sqrt(disc);
            if (t > 0.01 && t < best_t) {
                best_t = t;
                double inv_r = 1.0 / sc->rad[i];
                best_n = v3((cam.x + rd.x * t - sc->cx[i]) * inv_r,
                            (cam.y + rd.y * t - sc->cy[i]) * inv_r,
                            (cam.z + rd.z * t - sc->cz[i]) * inv_r);
                ar = sc->ar[i];
                ag = sc->ag[i];
                ab = sc->ab[i];
                rough = sc->rough[i];
                metal = sc->metal[i];
            }
        }
    }
    double t_final = best_t < 25.0 ? best_t : 25.0;
    gb->px[idx] = cam.x + rd.x * t_final;
    gb->py[idx] = cam.y + rd.y * t_final;
    gb->pz[idx] = cam.z + rd.z * t_final;
    gb->nx[idx] = best_n.x;
    gb->ny[idx] = best_n.y;
    gb->nz[idx] = best_n.z;
    gb->ar[idx] = ar;
    gb->ag[idx] = ag;
    gb->ab[idx] = ab;
    gb->rough[idx] = rough;
    gb->metal[idx] = metal;
}

static void render_gbuffer(const SphereScene *sc, GBuffer *gb) {
    Vec3 cam = v3(0.0, 2.85, 5.45);
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    for (int32_t py = 0; py < IMG_H; py++) {
        double v = 1.0 - 2.0 * ((double)py + 0.5) * inv_h;
        for (int32_t px = 0; px < IMG_W; px++) {
            double u = 2.0 * ((double)px + 0.5) * inv_w - 1.0;
            Vec3 rd = vnorm(v3(u * 1.12, v * 1.12 - 0.44, -1.65));
            trace_gbuffer_pixel(sc, cam, rd, gb, py * IMG_W + px);
        }
    }
}

static void cull_tile_lights(const GBuffer *gb, const LightSet *ls, TileLists *tl) {
    int64_t total = 0;
    int32_t max_cnt = 0;
    for (int32_t tid = 0; tid < NUM_TILES; tid++) {
        int32_t y0 = (tid / TILES_X) * TILE_SZ;
        int32_t x0 = (tid % TILES_X) * TILE_SZ;
        double mn_x = INF_D, mn_y = INF_D, mn_z = INF_D;
        double mx_x = -INF_D, mx_y = -INF_D, mx_z = -INF_D;
        for (int32_t dy = 0; dy < TILE_SZ; dy++) {
            int32_t row = (y0 + dy) * IMG_W + x0;
            for (int32_t dx = 0; dx < TILE_SZ; dx++) {
                int32_t idx = row + dx;
                mn_x = fmin2(mn_x, gb->px[idx]);
                mn_y = fmin2(mn_y, gb->py[idx]);
                mn_z = fmin2(mn_z, gb->pz[idx]);
                mx_x = fmax2(mx_x, gb->px[idx]);
                mx_y = fmax2(mx_y, gb->py[idx]);
                mx_z = fmax2(mx_z, gb->pz[idx]);
            }
        }
        int32_t base = tid * NUM_LIGHTS;
        int32_t cnt = 0;
        for (int32_t li = 0; li < NUM_LIGHTS; li++) {
            double lx = ls->px[li], ly = ls->py[li], lz = ls->pz[li];
            double ddx = lx - fclamp(lx, mn_x, mx_x);
            double ddy = ly - fclamp(ly, mn_y, mx_y);
            double ddz = lz - fclamp(lz, mn_z, mx_z);
            double r = ls->rad[li];
            if (ddx * ddx + ddy * ddy + ddz * ddz <= r * r) {
                tl->indices[base + cnt] = li;
                cnt++;
            }
        }
        tl->counts[tid] = cnt;
        total += (int64_t)cnt;
        if (cnt > max_cnt) { max_cnt = cnt; }
    }
    tl->total_culled = total;
    tl->max_tile_lights = max_cnt;
}

static void shade_pixel(const GBuffer *gb, const LightSet *ls, const TileLists *tl, Vec3 cam,
                        int32_t idx, int32_t base, int32_t cnt, int32_t *out_rgb, int64_t *evals) {
    double ppx = gb->px[idx], ppy = gb->py[idx], ppz = gb->pz[idx];
    double nx = gb->nx[idx], ny = gb->ny[idx], nz = gb->nz[idx];
    double ar = gb->ar[idx], ag = gb->ag[idx], ab = gb->ab[idx];
    double rough = gb->rough[idx], metal = gb->metal[idx];

    Vec3 vv = vnorm(v3(cam.x - ppx, cam.y - ppy, cam.z - ppz));
    double one_m = 1.0 - metal;
    double f0r = 0.04 * one_m + ar * metal;
    double f0g = 0.04 * one_m + ag * metal;
    double f0b = 0.04 * one_m + ab * metal;
    double kdr = ar * one_m * INV_PI_D;
    double kdg = ag * one_m * INV_PI_D;
    double kdb = ab * one_m * INV_PI_D;

    int32_t exp_code = rough < 0.25 ? 3 : (rough < 0.45 ? 2 : (rough < 0.65 ? 1 : 0));
    double shin = exp_code == 3 ? 64.0 : (exp_code == 2 ? 32.0 : (exp_code == 1 ? 16.0 : 8.0));
    double spec_norm = (shin + 8.0) / (8.0 * PI_D);
    double hemi = 0.04 + 0.03 * (ny * 0.5 + 0.5);
    double acc_r = ar * hemi, acc_g = ag * hemi, acc_b = ab * hemi;

    for (int32_t s = 0; s < cnt; s++) {
        int32_t li = tl->indices[base + s];
        double ldx = ls->px[li] - ppx, ldy = ls->py[li] - ppy, ldz = ls->pz[li] - ppz;
        double d2 = ldx * ldx + ldy * ldy + ldz * ldz;
        double r2 = ls->rad[li] * ls->rad[li];
        if (d2 < r2 && d2 > 1.0e-12) {
            double inv_d = 1.0 / sqrt(d2);
            double lx = ldx * inv_d, ly = ldy * inv_d, lz = ldz * inv_d;
            double ndotl = nx * lx + ny * ly + nz * lz;
            if (ndotl > 0.0) {
                (*evals)++;
                double u = d2 / r2;
                double att = ls->inten[li] * (1.0 - u) * (1.0 - u) / (d2 + 0.12);
                Vec3 hv = vnorm(v3(lx + vv.x, ly + vv.y, lz + vv.z));
                double ndoth = fmax2(nx * hv.x + ny * hv.y + nz * hv.z, 0.0);
                double omv = 1.0 - fclamp(vv.x * hv.x + vv.y * hv.y + vv.z * hv.z, 0.0, 1.0);
                double omv2 = omv * omv;
                double omv5 = omv2 * omv2 * omv;
                double fr = f0r + (1.0 - f0r) * omv5;
                double fg = f0g + (1.0 - f0g) * omv5;
                double fb = f0b + (1.0 - f0b) * omv5;
                double sp = spec_norm * pow_shininess(ndoth, exp_code);
                double scale_l = att * ndotl;
                acc_r += ((1.0 - fr) * kdr + fr * sp) * ls->cr[li] * scale_l;
                acc_g += ((1.0 - fg) * kdg + fg * sp) * ls->cg[li] * scale_l;
                acc_b += ((1.0 - fb) * kdb + fb * sp) * ls->cb[li] * scale_l;
            }
        }
    }
    out_rgb[0] = quantize_chan(acc_r);
    out_rgb[1] = quantize_chan(acc_g);
    out_rgb[2] = quantize_chan(acc_b);
}

static void shade_frame(const GBuffer *gb, const LightSet *ls, const TileLists *tl,
                        uint64_t *io_hash, int64_t *io_rgb_sum, int64_t *io_evals) {
    Vec3 cam = v3(0.0, 2.85, 5.45);
    uint64_t h = *io_hash;
    int64_t rsum = *io_rgb_sum;
    int64_t evals = *io_evals;
    for (int32_t idx = 0; idx < NUM_PIXELS; idx++) {
        int32_t tid = ((idx / IMG_W) / TILE_SZ) * TILES_X + ((idx % IMG_W) / TILE_SZ);
        int32_t rgb[3] = {0, 0, 0};
        shade_pixel(gb, ls, tl, cam, idx, tid * NUM_LIGHTS, tl->counts[tid], rgb, &evals);
        rsum += (int64_t)(rgb[0] + rgb[1] + rgb[2]);
        h = fnv64_byte(fnv64_byte(fnv64_byte(h, rgb[0]), rgb[1]), rgb[2]);
    }
    *io_hash = h;
    *io_rgb_sum = rsum;
    *io_evals = evals;
}

static int32_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') { return 1; }
    int64_t acc = 0;
    for (int32_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') { return 1; }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) { return 1; }
    }
    return acc >= 1 ? (int32_t)acc : 1;
}

static int32_t parse_cli_scale(int argc, char **argv) {
    int32_t sc = 1;
    for (int32_t i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1]);
            i++;
        } else if (i == 1) {
            sc = parse_pos_int(argv[i]);
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int32_t scale = parse_cli_scale(argc, argv);
    SphereScene *sc = (SphereScene *)calloc(1, sizeof(SphereScene));
    LightSet *ls = (LightSet *)calloc(1, sizeof(LightSet));
    GBuffer *gb = (GBuffer *)calloc(1, sizeof(GBuffer));
    TileLists *tl = (TileLists *)calloc(1, sizeof(TileLists));
    if (sc == NULL || ls == NULL || gb == NULL || tl == NULL) {
        free(sc); free(ls); free(gb); free(tl);
        return 1;
    }
    build_spheres(sc);
    render_gbuffer(sc, gb);

    uint64_t h = 0xcbf29ce484222325ULL;
    int64_t rsum = 0, evals = 0, total_culled = 0;
    int32_t max_tile = 0;
    for (int32_t f = 0; f < scale; f++) {
        build_lights(ls, f);
        cull_tile_lights(gb, ls, tl);
        total_culled += tl->total_culled;
        if (tl->max_tile_lights > max_tile) { max_tile = tl->max_tile_lights; }
        shade_frame(gb, ls, tl, &h, &rsum, &evals);
    }

    printf("render_deferred_tiled_lights scale=%d width=%d height=%d tile=%d tiles=%d lights=%d "
           "culled_tile_lights=%lld max_tile_lights=%d light_evals=%lld rgb_sum=%lld "
           "fnv64=%016llx\n",
           scale, IMG_W, IMG_H, TILE_SZ, NUM_TILES, NUM_LIGHTS,
           (long long)total_culled, max_tile, (long long)evals, (long long)rsum,
           (unsigned long long)h);

    free(sc); free(ls); free(gb); free(tl);
    return 0;
}
