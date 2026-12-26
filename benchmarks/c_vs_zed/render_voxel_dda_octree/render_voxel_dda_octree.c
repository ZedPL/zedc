/*
 * 3D Voxel Grid Amanatides-Woo DDA Raymarcher + Octree Brick Skipping + Shadow Rays + Voxel AO.
 * Strict C99 reference benchmark paired 1:1 with `render_voxel_dda_octree.zed` (bit-exact IEEE-754 parity).
 * Compile: gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror render_voxel_dda_octree.c -o render_voxel_dda_octree -lm
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 64
#define BRICK_S 4
#define COARSE_N (GRID_N / BRICK_S)
#define VOXEL_COUNT (GRID_N * GRID_N * GRID_N)
#define BRICK_COUNT (COARSE_N * COARSE_N * COARSE_N)
#define IMG_W 128
#define IMG_H 128
#define MAX_COARSE_STEPS 64
#define MAX_FINE_STEPS 24

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    int64_t hit;
    int64_t mat;
    int64_t vx;
    int64_t vy;
    int64_t vz;
    int64_t nx;
    int64_t ny;
    int64_t nz;
    int64_t dda_steps;
    int64_t octree_skips;
    double t;
} Hit;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline int64_t clamp_i(int64_t x, int64_t lo, int64_t hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 vmul3(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}
static inline double safe_inv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}
static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return (double)t > x ? t - 1 : t;
}

static inline uint32_t hash2i(int64_t x, int64_t z) {
    uint32_t h = (uint32_t)((x * 374761393LL + z * 668265263LL) & 0xFFFFFFFFULL);
    h = (h ^ (h >> 13)) * 1274126177U;
    return h ^ (h >> 16);
}

static double value_noise2(double x, double z) {
    int64_t ix = floor_i(x);
    int64_t iz = floor_i(z);
    double fx = x - (double)ix;
    double fz = z - (double)iz;
    double ux = fx * fx * (3.0 - 2.0 * fx);
    double uz = fz * fz * (3.0 - 2.0 * fz);
    double inv = 1.0 / 65536.0;
    double n00 = (double)(hash2i(ix, iz) & 65535U) * inv;
    double n10 = (double)(hash2i(ix + 1, iz) & 65535U) * inv;
    double n01 = (double)(hash2i(ix, iz + 1) & 65535U) * inv;
    double n11 = (double)(hash2i(ix + 1, iz + 1) & 65535U) * inv;
    double nx0 = n00 + (n10 - n00) * ux;
    double nx1 = n01 + (n11 - n01) * ux;
    return nx0 + (nx1 - nx0) * uz;
}

static int64_t terrain_height(int64_t x, int64_t z) {
    double fx = (double)x;
    double fz = (double)z;
    double n1 = value_noise2(fx * 0.0625, fz * 0.0625);
    double n2 = value_noise2(fx * 0.125 + 17.0, fz * 0.125 + 31.0);
    double n3 = value_noise2(fx * 0.25 + 53.0, fz * 0.25 + 11.0);
    double dx = fx - 32.0;
    double dz = fz - 32.0;
    double ridge = (dx - dz) * 0.04;
    double river_cut = 1.0 / (1.0 + ridge * ridge * 6.0);
    double h = 9.0 + n1 * 18.0 + n2 * 7.5 + n3 * 2.5 - river_cut * 8.5;
    return clamp_i(floor_i(h), 4, 42);
}

static int64_t eval_voxel(int64_t x, int64_t y, int64_t z, int64_t th) {
    int64_t water_y = 12;
    if (y <= th) {
        if (y <= 3) return 1;
        if (y == th && th > water_y + 1) return 3;
        if (y >= th - 1 && th <= water_y + 1) return 4;
        return 2;
    }
    if (y <= water_y) return 5;
    /* Stone arch spanning the valley near x = 28..35 */
    if (x >= 28 && x <= 35 && z >= 16 && z <= 48) {
        double dz = (double)(z - 32);
        double dy = (double)(y - 12);
        double dist2 = dz * dz + dy * dy;
        if (dist2 >= 115.0 && dist2 <= 225.0 && y >= 12) return 6;
    }
    /* Terraced watchtower on the northern hill */
    if (x >= 44 && x <= 53 && z >= 42 && z <= 51 && y <= 46) {
        int64_t border = (x == 44 || x == 53 || z == 42 || z == 51) ? 1 : 0;
        if (y <= 43 && border == 1) {
            int64_t win = (y >= 34 && y <= 37 && ((x >= 47 && x <= 50) || (z >= 45 && z <= 48))) ? 1 : 0;
            if (win == 0) return 6;
        }
        if (y == 44 && border == 1 && (((x + z) & 1) == 0)) return 6;
        if (y == 41 && border == 0) return 2;
    }
    /* Secondary monolith & overhang on the western ridge */
    if (x >= 12 && x <= 19 && z >= 38 && z <= 45 && y >= 16 && y <= 38) {
        int64_t hollow = (x >= 14 && x <= 17 && z >= 40 && z <= 43 && y >= 22 && y <= 32) ? 1 : 0;
        if (hollow == 0) return 6;
    }
    return 0;
}

static void build_scene(int64_t *vox, int64_t *occ, int64_t *solid_out, int64_t *occ_out) {
    int64_t hmap[GRID_N * GRID_N];
    for (int64_t z = 0; z < GRID_N; z++) {
        for (int64_t x = 0; x < GRID_N; x++) {
            hmap[z * GRID_N + x] = terrain_height(x, z);
        }
    }
    int64_t solids = 0;
    for (int64_t y = 0; y < GRID_N; y++) {
        for (int64_t z = 0; z < GRID_N; z++) {
            for (int64_t x = 0; x < GRID_N; x++) {
                int64_t m = eval_voxel(x, y, z, hmap[z * GRID_N + x]);
                vox[(y * GRID_N + z) * GRID_N + x] = m;
                if (m != 0) solids++;
            }
        }
    }
    int64_t occ_cnt = 0;
    for (int64_t by = 0; by < COARSE_N; by++) {
        for (int64_t bz = 0; bz < COARSE_N; bz++) {
            for (int64_t bx = 0; bx < COARSE_N; bx++) {
                int64_t has = 0;
                for (int64_t dy = 0; dy < BRICK_S && has == 0; dy++) {
                    for (int64_t dz = 0; dz < BRICK_S && has == 0; dz++) {
                        int64_t base = ((by * BRICK_S + dy) * GRID_N + (bz * BRICK_S + dz)) * GRID_N + bx * BRICK_S;
                        for (int64_t dx = 0; dx < BRICK_S; dx++) {
                            if (vox[base + dx] != 0) {
                                has = 1;
                                break;
                            }
                        }
                    }
                }
                occ[(by * COARSE_N + bz) * COARSE_N + bx] = has;
                occ_cnt += has;
            }
        }
    }
    *solid_out = solids;
    *occ_out = occ_cnt;
}

static inline int64_t get_vox(const int64_t *vox, int64_t x, int64_t y, int64_t z) {
    if (x < 0 || x >= GRID_N || y < 0 || y >= GRID_N || z < 0 || z >= GRID_N) return 0;
    return vox[(y * GRID_N + z) * GRID_N + x];
}

static Hit fine_dda_brick(
    const int64_t *vox, Vec3 ro, Vec3 rd, Vec3 inv,
    int64_t bx, int64_t by, int64_t bz,
    double t_start, int64_t inx, int64_t iny, int64_t inz
) {
    int64_t minx = bx * BRICK_S;
    int64_t miny = by * BRICK_S;
    int64_t minz = bz * BRICK_S;
    int64_t maxx = minx + BRICK_S - 1;
    int64_t maxy = miny + BRICK_S - 1;
    int64_t maxz = minz + BRICK_S - 1;
    Vec3 p = vadd(ro, vmul(rd, t_start + 1.0e-5));
    int64_t vx = clamp_i(floor_i(p.x), minx, maxx);
    int64_t vy = clamp_i(floor_i(p.y), miny, maxy);
    int64_t vz = clamp_i(floor_i(p.z), minz, maxz);
    int64_t sx = rd.x >= 0.0 ? 1 : -1;
    int64_t sy = rd.y >= 0.0 ? 1 : -1;
    int64_t sz = rd.z >= 0.0 ? 1 : -1;
    double tdx = fabs_d(inv.x);
    double tdy = fabs_d(inv.y);
    double tdz = fabs_d(inv.z);
    double tmx = ((double)(vx + (sx > 0 ? 1 : 0)) - ro.x) * inv.x;
    double tmy = ((double)(vy + (sy > 0 ? 1 : 0)) - ro.y) * inv.y;
    double tmz = ((double)(vz + (sz > 0 ? 1 : 0)) - ro.z) * inv.z;
    int64_t nx = inx, ny = iny, nz = inz;
    double cur_t = t_start;
    Hit res = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0.0};

    for (int64_t step = 0; step < MAX_FINE_STEPS; step++) {
        res.dda_steps = step + 1;
        int64_t m = vox[(vy * GRID_N + vz) * GRID_N + vx];
        if (m != 0) {
            res.hit = 1;
            res.mat = m;
            res.vx = vx;
            res.vy = vy;
            res.vz = vz;
            res.nx = nx;
            res.ny = ny;
            res.nz = nz;
            res.t = cur_t;
            return res;
        }
        if (tmx <= tmy && tmx <= tmz) {
            cur_t = tmx;
            vx += sx;
            tmx += tdx;
            nx = -sx;
            ny = 0;
            nz = 0;
        } else if (tmy <= tmz) {
            cur_t = tmy;
            vy += sy;
            tmy += tdy;
            nx = 0;
            ny = -sy;
            nz = 0;
        } else {
            cur_t = tmz;
            vz += sz;
            tmz += tdz;
            nx = 0;
            ny = 0;
            nz = -sz;
        }
        if (vx < minx || vx > maxx || vy < miny || vy > maxy || vz < minz || vz > maxz) break;
    }
    return res;
}

static Hit trace_dda(const int64_t *vox, const int64_t *occ, Vec3 ro, Vec3 rd) {
    Hit miss = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0.0};
    Vec3 inv = v3(safe_inv(rd.x), safe_inv(rd.y), safe_inv(rd.z));
    double g = (double)GRID_N;
    double tx0 = (0.0 - ro.x) * inv.x, tx1 = (g - ro.x) * inv.x;
    double ty0 = (0.0 - ro.y) * inv.y, ty1 = (g - ro.y) * inv.y;
    double tz0 = (0.0 - ro.z) * inv.z, tz1 = (g - ro.z) * inv.z;
    double tminx = fmin2(tx0, tx1), tmaxx = fmax2(tx0, tx1);
    double tminy = fmin2(ty0, ty1), tmaxy = fmax2(ty0, ty1);
    double tminz = fmin2(tz0, tz1), tmaxz = fmax2(tz0, tz1);
    double t_enter = fmax2(fmax2(tminx, tminy), tminz);
    double t_exit = fmin2(fmin2(tmaxx, tmaxy), tmaxz);
    if (t_exit < 0.0 || t_enter > t_exit) return miss;
    double t0 = t_enter > 0.0 ? t_enter : 0.0;

    int64_t sx = rd.x >= 0.0 ? 1 : -1;
    int64_t sy = rd.y >= 0.0 ? 1 : -1;
    int64_t sz = rd.z >= 0.0 ? 1 : -1;
    int64_t nx = 0, ny = 0, nz = 0;
    if (t_enter > 0.0) {
        if (tminx >= tminy && tminx >= tminz) nx = -sx;
        else if (tminy >= tminz) ny = -sy;
        else nz = -sz;
    }

    Vec3 p0 = vadd(ro, vmul(rd, t0 + 1.0e-5));
    int64_t bx = clamp_i(floor_i(p0.x * 0.25), 0, COARSE_N - 1);
    int64_t by = clamp_i(floor_i(p0.y * 0.25), 0, COARSE_N - 1);
    int64_t bz = clamp_i(floor_i(p0.z * 0.25), 0, COARSE_N - 1);
    double tdx = fabs_d(inv.x) * 4.0;
    double tdy = fabs_d(inv.y) * 4.0;
    double tdz = fabs_d(inv.z) * 4.0;
    double tmx = ((double)((bx + (sx > 0 ? 1 : 0)) * BRICK_S) - ro.x) * inv.x;
    double tmy = ((double)((by + (sy > 0 ? 1 : 0)) * BRICK_S) - ro.y) * inv.y;
    double tmz = ((double)((bz + (sz > 0 ? 1 : 0)) * BRICK_S) - ro.z) * inv.z;
    double cur_t = t0;
    int64_t steps = 0;
    int64_t skips = 0;

    for (int64_t cstep = 0; cstep < MAX_COARSE_STEPS; cstep++) {
        if (occ[(by * COARSE_N + bz) * COARSE_N + bx] != 0) {
            Hit fh = fine_dda_brick(vox, ro, rd, inv, bx, by, bz, cur_t, nx, ny, nz);
            steps += fh.dda_steps;
            if (fh.hit != 0) {
                fh.dda_steps = steps;
                fh.octree_skips = skips;
                return fh;
            }
        } else {
            skips++;
        }
        if (tmx <= tmy && tmx <= tmz) {
            cur_t = tmx;
            bx += sx;
            tmx += tdx;
            nx = -sx;
            ny = 0;
            nz = 0;
        } else if (tmy <= tmz) {
            cur_t = tmy;
            by += sy;
            tmy += tdy;
            nx = 0;
            ny = -sy;
            nz = 0;
        } else {
            cur_t = tmz;
            bz += sz;
            tmz += tdz;
            nx = 0;
            ny = 0;
            nz = -sz;
        }
        if (bx < 0 || bx >= COARSE_N || by < 0 || by >= COARSE_N || bz < 0 || bz >= COARSE_N) break;
    }
    miss.dda_steps = steps;
    miss.octree_skips = skips;
    return miss;
}

static inline double corner_ao(const int64_t *vox, int64_t ax, int64_t ay, int64_t az,
                               int64_t ux, int64_t uy, int64_t uz,
                               int64_t vx, int64_t vy, int64_t vz) {
    int64_t s1 = get_vox(vox, ax + ux, ay + uy, az + uz) != 0 ? 1 : 0;
    int64_t s2 = get_vox(vox, ax + vx, ay + vy, az + vz) != 0 ? 1 : 0;
    int64_t cr = get_vox(vox, ax + ux + vx, ay + uy + vy, az + uz + vz) != 0 ? 1 : 0;
    int64_t occ = (s1 == 1 && s2 == 1) ? 3 : (s1 + s2 + cr);
    return 1.0 - 0.22 * (double)occ;
}

static double compute_voxel_ao(const int64_t *vox, Hit h, Vec3 hp) {
    int64_t ax = h.vx + h.nx;
    int64_t ay = h.vy + h.ny;
    int64_t az = h.vz + h.nz;
    int64_t ux, uy, uz, vx, vy, vz;
    double fu, fv;
    if (h.nx != 0) {
        ux = 0; uy = 1; uz = 0;
        vx = 0; vy = 0; vz = 1;
        fu = clamp_d(hp.y - (double)h.vy, 0.0, 1.0);
        fv = clamp_d(hp.z - (double)h.vz, 0.0, 1.0);
    } else if (h.ny != 0) {
        ux = 1; uy = 0; uz = 0;
        vx = 0; vy = 0; vz = 1;
        fu = clamp_d(hp.x - (double)h.vx, 0.0, 1.0);
        fv = clamp_d(hp.z - (double)h.vz, 0.0, 1.0);
    } else {
        ux = 1; uy = 0; uz = 0;
        vx = 0; vy = 1; vz = 0;
        fu = clamp_d(hp.x - (double)h.vx, 0.0, 1.0);
        fv = clamp_d(hp.y - (double)h.vy, 0.0, 1.0);
    }
    double a00 = corner_ao(vox, ax, ay, az, -ux, -uy, -uz, -vx, -vy, -vz);
    double a10 = corner_ao(vox, ax, ay, az, ux, uy, uz, -vx, -vy, -vz);
    double a01 = corner_ao(vox, ax, ay, az, -ux, -uy, -uz, vx, vy, vz);
    double a11 = corner_ao(vox, ax, ay, az, ux, uy, uz, vx, vy, vz);
    double b0 = a00 + (a10 - a00) * fu;
    double b1 = a01 + (a11 - a01) * fu;
    return b0 + (b1 - b0) * fv;
}

static Vec3 material_albedo(int64_t mat, int64_t vx, int64_t vy, int64_t vz) {
    double var = 0.94 + 0.06 * (double)((vx * 7 + vy * 13 + vz * 19) & 3) * 0.3333333333333333;
    if (mat == 1) return vmul(v3(0.24, 0.25, 0.28), var);
    if (mat == 2) return vmul(v3(0.56, 0.54, 0.50), var);
    if (mat == 3) return vmul(v3(0.26, 0.58, 0.24), var);
    if (mat == 4) return vmul(v3(0.80, 0.72, 0.50), var);
    if (mat == 5) return vmul(v3(0.12, 0.42, 0.68), var);
    return vmul(v3(0.76, 0.44, 0.28), var);
}

static Vec3 sky_color(Vec3 rd, Vec3 sun_dir) {
    double t = clamp_d(0.5 * (rd.y + 1.0), 0.0, 1.0);
    Vec3 base = vadd(vmul(v3(0.78, 0.85, 0.94), 1.0 - t), vmul(v3(0.26, 0.52, 0.88), t));
    double sd = fmax2(vdot(rd, sun_dir), 0.0);
    double s2 = sd * sd;
    double s4 = s2 * s2;
    double s8 = s4 * s4;
    return vadd(base, vmul(v3(1.10, 0.92, 0.65), s8 * 0.85));
}

static inline int64_t quantize_u8(double c) {
    double tm = c / (1.0 + c);
    double g = sqrt(clamp_d(tm, 0.0, 1.0));
    int64_t q = (int64_t)(g * 255.0 + 0.5);
    return clamp_i(q, 0, 255);
}

static inline uint64_t fnv64_byte(uint64_t h, int64_t b) {
    h ^= (uint64_t)(b & 255);
    h *= 1099511628211ULL;
    return h;
}

static int64_t parse_scale(int argc, char **argv) {
    int64_t sc = 1;
    for (int i = 1; i < argc; i++) {
        const char *s = NULL;
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            s = argv[++i];
        } else if (i == 1 && strcmp(argv[i], "--scale") != 0) {
            s = argv[i];
        }
        if (s != NULL) {
            int64_t v = strtoll(s, NULL, 10);
            if (v >= 1 && v <= 1000000) sc = v;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t *vox = (int64_t *)malloc((size_t)VOXEL_COUNT * sizeof(int64_t));
    int64_t *occ = (int64_t *)malloc((size_t)BRICK_COUNT * sizeof(int64_t));
    if (!vox || !occ) {
        free(vox);
        free(occ);
        return 1;
    }

    int64_t solids = 0, occ_bricks = 0;
    build_scene(vox, occ, &solids, &occ_bricks);

    Vec3 cam_o = v3(-10.0, 44.0, -10.0);
    Vec3 cam_t = v3(32.0, 16.0, 32.0);
    Vec3 cw = vnorm(vsub(cam_t, cam_o));
    Vec3 cu = vnorm(vcross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = vcross(cu, cw);
    Vec3 sun_dir = vnorm(v3(-0.42, 0.82, 0.38));

    int64_t pixels = IMG_W * IMG_H;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_sc = 1.0 / (double)scale;

    int64_t total_rays = 0;
    int64_t total_hits = 0;
    int64_t shadow_rays = 0;
    int64_t shadow_hits = 0;
    int64_t dda_steps = 0;
    int64_t octree_skips = 0;
    int64_t rgb_sum = 0;
    double ao_accum = 0.0;
    uint64_t h = 14695981039346656037ULL;

    for (int64_t k = 0; k < pixels; k++) {
        int64_t py = k / IMG_W;
        int64_t px = k % IMG_W;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int64_t s = 0; s < scale; s++) {
            double jx = ((double)s + 0.5) * inv_sc;
            double jy = ((double)((s * 3 + 1) % scale) + 0.5) * inv_sc;
            double u = 2.0 * ((double)px + jx) * inv_w - 1.0;
            double v = 1.0 - 2.0 * ((double)py + jy) * inv_h;
            Vec3 rd = vnorm(vadd(vadd(vmul(cu, u), vmul(cv, v)), vmul(cw, 1.45)));
            Hit hit = trace_dda(vox, occ, cam_o, rd);
            total_rays++;
            dda_steps += hit.dda_steps;
            octree_skips += hit.octree_skips;
            Vec3 col;
            if (hit.hit != 0) {
                total_hits++;
                Vec3 hp = vadd(cam_o, vmul(rd, hit.t));
                Vec3 nrm = v3((double)hit.nx, (double)hit.ny, (double)hit.nz);
                double ao = compute_voxel_ao(vox, hit, hp);
                ao_accum += ao;
                double ndotl = fmax2(vdot(nrm, sun_dir), 0.0);
                double vis = 0.0;
                if (ndotl > 0.0) {
                    Vec3 s_orig = vadd(hp, vmul(nrm, 0.002));
                    Hit sh = trace_dda(vox, occ, s_orig, sun_dir);
                    shadow_rays++;
                    dda_steps += sh.dda_steps;
                    octree_skips += sh.octree_skips;
                    if (sh.hit != 0) {
                        shadow_hits++;
                    } else {
                        vis = 1.0;
                    }
                }
                Vec3 alb = material_albedo(hit.mat, hit.vx, hit.vy, hit.vz);
                Vec3 direct = vmul(vmul3(alb, v3(1.35, 1.24, 1.04)), ndotl * vis);
                double hemi = 0.5 + 0.5 * nrm.y;
                Vec3 amb = vmul(vmul3(alb, v3(0.30, 0.42, 0.58)), (0.28 + 0.42 * hemi) * ao);
                Vec3 surf = vadd(direct, amb);
                if (hit.mat == 5 && vis > 0.5) {
                    Vec3 half_v = vnorm(vsub(sun_dir, rd));
                    double sp = fmax2(vdot(nrm, half_v), 0.0);
                    double sp2 = sp * sp;
                    double sp4 = sp2 * sp2;
                    surf = vadd(surf, vmul(v3(0.95, 0.90, 0.80), sp4 * sp4 * 0.55));
                }
                double fog = clamp_d((hit.t - 35.0) / 115.0, 0.0, 0.65);
                Vec3 sky = sky_color(rd, sun_dir);
                col = vadd(vmul(surf, 1.0 - fog), vmul(sky, fog));
            } else {
                col = sky_color(rd, sun_dir);
            }
            acc = vadd(acc, col);
        }
        Vec3 avg = vmul(acc, inv_sc);
        int64_t r8 = quantize_u8(avg.x);
        int64_t g8 = quantize_u8(avg.y);
        int64_t b8 = quantize_u8(avg.z);
        rgb_sum += r8 + g8 + b8;
        h = fnv64_byte(fnv64_byte(fnv64_byte(h, r8), g8), b8);
    }

    int64_t mean_ao_e6 = total_hits > 0 ? (int64_t)((ao_accum / (double)total_hits) * 1.0e6 + 0.5) : 0;
    printf(
        "render_voxel_dda_octree scale=%lld grid=%d width=%d height=%d solids=%lld occ_bricks=%lld "
        "rays=%lld hits=%lld shadow_rays=%lld shadow_hits=%lld dda_steps=%lld octree_skips=%lld "
        "mean_ao_e6=%lld rgb_sum=%lld fnv64=%016llx\n",
        (long long)scale, GRID_N, IMG_W, IMG_H, (long long)solids, (long long)occ_bricks,
        (long long)total_rays, (long long)total_hits, (long long)shadow_rays,
        (long long)shadow_hits, (long long)dda_steps, (long long)octree_skips,
        (long long)mean_ao_e6, (long long)rgb_sum, (unsigned long long)h
    );

    free(vox);
    free(occ);
    return 0;
}
