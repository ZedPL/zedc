/* Soft Shadow-Map Rasterizer + 5x5 PCF Kernel Filter Benchmark (C99 Reference).
 *
 * Deterministic 3D shadow-map rasterizer for 128 occluder triangles (16 rotated
 * octahedra in a 4x4 gallery) into a 256x256 depth buffer, followed by a 5x5
 * binomial Percentage-Closer Filtering (PCF) soft-shadow pass over a 128x128
 * undulating receiver grid with ACES tone mapping and 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_OCTA = 16,
    NUM_TRIS = 128,
    SMAP_W = 256,
    SMAP_H = 256,
    SMAP_PIXELS = 65536,
    RECV_W = 128,
    RECV_H = 128,
    RECV_PIXELS = 16384,
    PCF_SIZE = 5,
    PCF_RAD = 2,
    PCF_WT_TOTAL = 256,
    BASE_FRAMES = 8,
    MAX_SCALE = 1000000
};

static const double TWO_PI_D = 6.28318530717958647692;
static const double HALF_PI_D = 1.57079632679489661923;
static const double QUARTER_PI_D = 0.78539816339744830962;
static const double ORTHO_HALF = 5.5;
static const double RECV_HALF = 4.8;
static const double Z_NEAR = 0.5;
static const double INV_Z_SPAN = 1.0 / 17.5;
static const double PCF_WT_SUM_D = 256.0;
static const double MIN_AREA_EPS = 1.0e-9;

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double ax[NUM_TRIS];
    double ay[NUM_TRIS];
    double az[NUM_TRIS];
    double bx[NUM_TRIS];
    double by[NUM_TRIS];
    double bz[NUM_TRIS];
    double cx[NUM_TRIS];
    double cy[NUM_TRIS];
    double cz[NUM_TRIS];
} TriMesh;

typedef struct {
    double px[RECV_PIXELS];
    double py[RECV_PIXELS];
    double pz[RECV_PIXELS];
    double nx[RECV_PIXELS];
    double ny[RECV_PIXELS];
    double nz[RECV_PIXELS];
    double ar[RECV_PIXELS];
    double ag[RECV_PIXELS];
    double ab[RECV_PIXELS];
} RecvGrid;

typedef struct {
    Vec3 pos;
    Vec3 rx;
    Vec3 ry;
    Vec3 fwd;
    Vec3 to_light;
} LightView;

typedef struct {
    uint64_t hash;
    int64_t rgb_sum;
    int64_t lit_taps;
    int64_t penumbra_px;
    int64_t shadowed_px;
} ShadeStats;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static int64_t iclamp(int64_t x, int64_t lo, int64_t hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return (double)t > x ? t - 1 : t;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }

static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 vnorm(Vec3 a) {
    double l2 = vdot(a, a);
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

static uint64_t fnv64_byte(uint64_t h, int64_t b) {
    return (h ^ (uint64_t)(b & 255)) * UINT64_C(1099511628211);
}

static double aces_tonemap(double x) {
    double v = fmax2(x, 0.0);
    return fclamp(v * (2.51 * v + 0.03) / (v * (2.43 * v + 0.59) + 0.14), 0.0, 1.0);
}

static int64_t quantize_chan(double c) {
    int64_t q = (int64_t)(sqrt(aces_tonemap(c)) * 255.0 + 0.5);
    return iclamp(q, 0, 255);
}

static int64_t pcf_weight_1d(int64_t k) {
    if (k == 0 || k == 4) {
        return 1;
    }
    if (k == 1 || k == 3) {
        return 4;
    }
    return 6;
}

static void set_tri(TriMesh *m, int64_t idx, Vec3 a, Vec3 b, Vec3 c) {
    m->ax[idx] = a.x;
    m->ay[idx] = a.y;
    m->az[idx] = a.z;
    m->bx[idx] = b.x;
    m->by[idx] = b.y;
    m->bz[idx] = b.z;
    m->cx[idx] = c.x;
    m->cy[idx] = c.y;
    m->cz[idx] = c.z;
}

static void build_occluder_mesh(TriMesh *m) {
    for (int64_t k = 0; k < NUM_OCTA; k++) {
        int64_t gx = k % 4;
        int64_t gz = k / 4;
        double cx = ((double)gx - 1.5) * 1.95;
        double cz = ((double)gz - 1.5) * 1.95;
        double cy = 1.35 + 0.35 * (double)((k * 5 + 1) % 4);
        double rx = 0.52 + 0.10 * (double)(k % 3);
        double ry = 0.62 + 0.12 * (double)((k * 3 + 2) % 3);
        double sy = 0.0;
        double cyaw = 0.0;
        sincos_turns((double)k * 0.0625 + 0.03125, &sy, &cyaw);

        Vec3 top = v3(cx, cy + ry, cz);
        Vec3 bot = v3(cx, cy - ry, cz);
        Vec3 e0 = v3(cx + rx * cyaw, cy, cz + rx * sy);
        Vec3 e1 = v3(cx - rx * sy, cy, cz + rx * cyaw);
        Vec3 e2 = v3(cx - rx * cyaw, cy, cz - rx * sy);
        Vec3 e3 = v3(cx + rx * sy, cy, cz - rx * cyaw);

        int64_t base = k * 8;
        set_tri(m, base + 0, top, e0, e1);
        set_tri(m, base + 1, top, e1, e2);
        set_tri(m, base + 2, top, e2, e3);
        set_tri(m, base + 3, top, e3, e0);
        set_tri(m, base + 4, bot, e1, e0);
        set_tri(m, base + 5, bot, e2, e1);
        set_tri(m, base + 6, bot, e3, e2);
        set_tri(m, base + 7, bot, e0, e3);
    }
}

static void build_receiver_grid(RecvGrid *g) {
    double freq = 0.125 * TWO_PI_D;
    for (int64_t gy = 0; gy < RECV_H; gy++) {
        double wz = (((double)gy + 0.5) / (double)RECV_H * 2.0 - 1.0) * RECV_HALF;
        double sz = 0.0;
        double cz = 0.0;
        sincos_turns(wz * 0.125, &sz, &cz);
        for (int64_t gx = 0; gx < RECV_W; gx++) {
            int64_t idx = gy * RECV_W + gx;
            double wx = (((double)gx + 0.5) / (double)RECV_W * 2.0 - 1.0) * RECV_HALF;
            double sx = 0.0;
            double cx = 0.0;
            sincos_turns(wx * 0.125, &sx, &cx);

            double wy = 0.18 * sx * cz;
            double dhdx = 0.18 * freq * cx * cz;
            double dhdz = -0.18 * freq * sx * sz;
            Vec3 n = vnorm(v3(-dhdx, 1.0, -dhdz));

            int64_t chk = (floor_i(wx + 16.0) + floor_i(wz + 16.0)) & 1;
            g->px[idx] = wx;
            g->py[idx] = wy;
            g->pz[idx] = wz;
            g->nx[idx] = n.x;
            g->ny[idx] = n.y;
            g->nz[idx] = n.z;
            g->ar[idx] = chk == 0 ? 0.78 : 0.34;
            g->ag[idx] = chk == 0 ? 0.74 : 0.42;
            g->ab[idx] = chk == 0 ? 0.68 : 0.52;
        }
    }
}

static LightView build_light_view(int64_t frame) {
    double saz = 0.0;
    double caz = 0.0;
    sincos_turns(0.08 + (double)frame * 0.03125, &saz, &caz);
    Vec3 pos = v3(7.2 * caz, 7.6 + 0.8 * saz, 7.2 * saz);
    Vec3 target = v3(0.0, 0.5, 0.0);
    Vec3 fwd = vnorm(vsub(target, pos));
    Vec3 rx = vnorm(vcross(fwd, v3(0.0, 1.0, 0.0)));
    Vec3 ry = vcross(rx, fwd);
    LightView lv = {pos, rx, ry, fwd, v3(-fwd.x, -fwd.y, -fwd.z)};
    return lv;
}

static Vec3 project_to_smap(LightView lv, Vec3 p) {
    Vec3 d = vsub(p, lv.pos);
    double lx = vdot(d, lv.rx);
    double ly = vdot(d, lv.ry);
    double lz = vdot(d, lv.fwd);
    double sx = (lx / ORTHO_HALF * 0.5 + 0.5) * (double)SMAP_W;
    double sy = (ly / ORTHO_HALF * 0.5 + 0.5) * (double)SMAP_H;
    double sz = (lz - Z_NEAR) * INV_Z_SPAN;
    return v3(sx, sy, sz);
}

static int64_t rasterize_shadow_map(const TriMesh *m, LightView lv, double *depth) {
    for (int64_t i = 0; i < SMAP_PIXELS; i++) {
        depth[i] = 1.0;
    }
    int64_t writes = 0;
    for (int64_t ti = 0; ti < NUM_TRIS; ti++) {
        Vec3 p0 = project_to_smap(lv, v3(m->ax[ti], m->ay[ti], m->az[ti]));
        Vec3 p1 = project_to_smap(lv, v3(m->bx[ti], m->by[ti], m->bz[ti]));
        Vec3 p2 = project_to_smap(lv, v3(m->cx[ti], m->cy[ti], m->cz[ti]));
        double area = (p1.x - p0.x) * (p2.y - p0.y) - (p1.y - p0.y) * (p2.x - p0.x);
        if (area > MIN_AREA_EPS || area < -MIN_AREA_EPS) {
            double inv_a = 1.0 / area;
            int64_t min_x = iclamp(floor_i(fmin2(p0.x, fmin2(p1.x, p2.x))), 0, SMAP_W - 1);
            int64_t max_x = iclamp(floor_i(fmax2(p0.x, fmax2(p1.x, p2.x))), 0, SMAP_W - 1);
            int64_t min_y = iclamp(floor_i(fmin2(p0.y, fmin2(p1.y, p2.y))), 0, SMAP_H - 1);
            int64_t max_y = iclamp(floor_i(fmax2(p0.y, fmax2(p1.y, p2.y))), 0, SMAP_H - 1);
            for (int64_t py = min_y; py <= max_y; py++) {
                double fy = (double)py + 0.5;
                int64_t row = py * SMAP_W;
                for (int64_t px = min_x; px <= max_x; px++) {
                    double fx = (double)px + 0.5;
                    double w0 = ((p2.x - p1.x) * (fy - p1.y) - (p2.y - p1.y) * (fx - p1.x)) * inv_a;
                    double w1 = ((p0.x - p2.x) * (fy - p2.y) - (p0.y - p2.y) * (fx - p2.x)) * inv_a;
                    double w2 = 1.0 - w0 - w1;
                    if (w0 >= 0.0 && w1 >= 0.0 && w2 >= 0.0) {
                        double z = w0 * p0.z + w1 * p1.z + w2 * p2.z;
                        int64_t idx = row + px;
                        if (z >= 0.0 && z < depth[idx]) {
                            depth[idx] = z;
                            writes += 1;
                        }
                    }
                }
            }
        }
    }
    return writes;
}

static void shade_receiver_pcf(const RecvGrid *g, LightView lv, const double *depth,
                               ShadeStats *st) {
    Vec3 cam = v3(0.0, 5.2, 7.8);
    for (int64_t idx = 0; idx < RECV_PIXELS; idx++) {
        Vec3 pos = v3(g->px[idx], g->py[idx], g->pz[idx]);
        Vec3 n = v3(g->nx[idx], g->ny[idx], g->nz[idx]);
        Vec3 sp = project_to_smap(lv, pos);
        int64_t cx = floor_i(sp.x);
        int64_t cy = floor_i(sp.y);
        double ndotl = fmax2(0.0, vdot(n, lv.to_light));
        double bias = 0.0025 + 0.0065 * (1.0 - ndotl);
        double z_cmp = sp.z - bias;

        int64_t lit_w = 0;
        int64_t lit_t = 0;
        for (int64_t ky = 0; ky < PCF_SIZE; ky++) {
            int64_t ty = iclamp(cy + ky - PCF_RAD, 0, SMAP_H - 1);
            int64_t wy = pcf_weight_1d(ky);
            int64_t row = ty * SMAP_W;
            for (int64_t kx = 0; kx < PCF_SIZE; kx++) {
                int64_t tx = iclamp(cx + kx - PCF_RAD, 0, SMAP_W - 1);
                if (z_cmp <= depth[row + tx]) {
                    lit_w += wy * pcf_weight_1d(kx);
                    lit_t += 1;
                }
            }
        }

        double vis = (double)lit_w / PCF_WT_SUM_D;
        Vec3 vdir = vnorm(vsub(cam, pos));
        Vec3 hdir = vnorm(v3(lv.to_light.x + vdir.x, lv.to_light.y + vdir.y, lv.to_light.z + vdir.z));
        double ndoth = fmax2(0.0, vdot(n, hdir));
        double nh2 = ndoth * ndoth;
        double nh4 = nh2 * nh2;
        double nh8 = nh4 * nh4;
        double spec = 0.22 * vis * (nh8 * nh8);
        double diff = 1.15 * vis * ndotl;
        double amb = 0.14 + 0.08 * n.y;

        int64_t ri = quantize_chan(g->ar[idx] * (amb + diff) + spec);
        int64_t gi = quantize_chan(g->ag[idx] * (amb + diff) + spec);
        int64_t bi = quantize_chan(g->ab[idx] * (amb + diff) + spec);

        st->rgb_sum += ri + gi + bi;
        st->lit_taps += lit_t;
        if (lit_w > 0 && lit_w < PCF_WT_TOTAL) {
            st->penumbra_px += 1;
        } else if (lit_w == 0) {
            st->shadowed_px += 1;
        }
        st->hash = fnv64_byte(fnv64_byte(fnv64_byte(st->hash, ri), gi), bi);
    }
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > MAX_SCALE) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc >= 1 ? acc : 1;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1]);
        } else if (i == 1 && strcmp(argv[i], "--scale") != 0) {
            sc = parse_pos_int(argv[i]);
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t frames = BASE_FRAMES * scale;
    TriMesh *mesh = (TriMesh *)malloc(sizeof(TriMesh));
    RecvGrid *grid = (RecvGrid *)malloc(sizeof(RecvGrid));
    double *depth = (double *)malloc((size_t)SMAP_PIXELS * sizeof(double));
    if (!mesh || !grid || !depth) {
        free(mesh);
        free(grid);
        free(depth);
        return 1;
    }
    build_occluder_mesh(mesh);
    build_receiver_grid(grid);

    ShadeStats st = {UINT64_C(14695981039346656037), 0, 0, 0, 0};
    int64_t total_writes = 0;
    for (int64_t f = 0; f < frames; f++) {
        LightView lv = build_light_view(f);
        total_writes += rasterize_shadow_map(mesh, lv, depth);
        shade_receiver_pcf(grid, lv, depth, &st);
    }

    printf("render_shadow_map_pcf scale=%lld frames=%lld tris=%d smap=%dx%d recv=%dx%d pcf=5x5 "
           "depth_writes=%lld lit_taps=%lld penumbra_px=%lld shadowed_px=%lld rgb_sum=%lld "
           "fnv64=%016llx\n",
           (long long)scale, (long long)frames, NUM_TRIS, SMAP_W, SMAP_H, RECV_W, RECV_H,
           (long long)total_writes, (long long)st.lit_taps, (long long)st.penumbra_px,
           (long long)st.shadowed_px, (long long)st.rgb_sum, (unsigned long long)st.hash);

    free(depth);
    free(grid);
    free(mesh);
    return 0;
}
