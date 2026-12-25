/*
 * 3D Amanatides-Woo DDA Voxel Ray-Marcher with 2-Bounce Diffuse Global Illumination
 * & 4-Corner Bilinear Voxel Ambient Occlusion:
 *   - Procedural 32^3 Cornell-box voxel scene (walls, recessed ceiling area light,
 *     carved archway box, pedestal box, voxel crystal sphere, floor accent pillar)
 *   - Exact Amanatides-Woo 3D DDA grid traversal for primary, shadow (NEE), and GI rays
 *   - 4-corner bilinear voxel ambient occlusion sampling adjacent face neighbors
 *   - Exact 64-bit xorshift64* PRNG (split 32-bit limbs for overflow-free parity)
 *   - Next-Event Estimation (NEE) toward ceiling area light + 2-bounce cosine-weighted
 *     hemisphere diffuse GI, Reinhard tonemap + gamma sqrt, and FNV-1a 64-bit checksum
 *
 * Strict IEEE-754 double + hardware sqrt() only (zero libm trig/pow/exp) for
 * 100% bit-identical parity with benchmarks/c_vs_zed/render/voxel_dda_gi.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 32
#define GRID_N2 1024
#define GRID_VOL 32768
#define MAX_DDA_STEPS 96
#define MAX_BOUNCES 2
#define M32 0xffffffffULL
#define INV_PI_D 0.31830988618379067154
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    int64_t hi, lo;
} Rng64;

typedef struct {
    double c, s;
} SinCos;

typedef struct {
    int64_t hit;
    int64_t mat;
    int64_t vx, vy, vz;
    int64_t nx, ny, nz;
    int64_t axis;
    int64_t steps;
    double t;
} DdaHit;

typedef struct {
    Vec3 col;
    int64_t hits;
    int64_t steps;
    int64_t shadow_rays;
} PathOut;

static double fabs_d(double x) { return x < 0.0 ? -x : x; }
static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double clamp01(double x) { return x < 0.0 ? 0.0 : (x > 1.0 ? 1.0 : x); }
static int64_t clamp_i(int64_t x, int64_t lo, int64_t hi) {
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
static Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static Vec3 v3_norm(Vec3 a) {
    double l = sqrt(v3_dot(a, a));
    return l > 1.0e-12 ? v3_scale(a, 1.0 / l) : v3(0.0, 1.0, 0.0);
}

static SinCos sincos_unit(double u) {
    double q = u * 4.0;
    int64_t quad = (int64_t)q;
    double frac = q - (double)quad;
    double t = (frac - 0.5) * HALF_PI_D;
    double t2 = t * t;
    double st = t * (1.0 + t2 * (-1.0 / 6.0 + t2 * (1.0 / 120.0 +
                t2 * (-1.0 / 5040.0 + t2 * (1.0 / 362880.0)))));
    double ct = 1.0 + t2 * (-0.5 + t2 * (1.0 / 24.0 +
                t2 * (-1.0 / 720.0 + t2 * (1.0 / 40320.0))));
    double inv_s2 = 0.70710678118654752440;
    double c0 = (ct - st) * inv_s2;
    double s0 = (st + ct) * inv_s2;
    double inv_l = 1.0 / sqrt(c0 * c0 + s0 * s0);
    double c1 = c0 * inv_l;
    double s1 = s0 * inv_l;
    int64_t qm = quad & 3;
    SinCos sc;
    if (qm == 0) {
        sc.c = c1; sc.s = s1;
    } else if (qm == 1) {
        sc.c = -s1; sc.s = c1;
    } else if (qm == 2) {
        sc.c = -c1; sc.s = -s1;
    } else {
        sc.c = s1; sc.s = -c1;
    }
    return sc;
}

static Rng64 rng_shr(Rng64 r, int k) {
    Rng64 o;
    o.hi = (int64_t)(((uint64_t)r.hi) >> k);
    o.lo = (int64_t)(((((uint64_t)r.lo) >> k) | (((uint64_t)r.hi) << (32 - k))) & M32);
    return o;
}

static Rng64 rng_shl(Rng64 r, int k) {
    Rng64 o;
    o.hi = (int64_t)(((((uint64_t)r.hi) << k) | (((uint64_t)r.lo) >> (32 - k))) & M32);
    o.lo = (int64_t)((((uint64_t)r.lo) << k) & M32);
    return o;
}

static Rng64 rng_next(Rng64 r) {
    Rng64 s1 = rng_shr(r, 12);
    Rng64 x1 = {r.hi ^ s1.hi, r.lo ^ s1.lo};
    Rng64 s2 = rng_shl(x1, 25);
    Rng64 x2 = {x1.hi ^ s2.hi, x1.lo ^ s2.lo};
    Rng64 s3 = rng_shr(x2, 27);
    Rng64 x3 = {x2.hi ^ s3.hi, x2.lo ^ s3.lo};
    return x3;
}

static double rng_unit(Rng64 r) {
    uint64_t xlo_lo = (uint64_t)r.lo & 65535ULL;
    uint64_t xlo_hi = (uint64_t)r.lo >> 16;
    uint64_t xhi_lo = (uint64_t)r.hi & 65535ULL;
    uint64_t xhi_hi = (uint64_t)r.hi >> 16;
    uint64_t klo_lo = 56605ULL;
    uint64_t klo_hi = 20332ULL;
    uint64_t khi_lo = 62609ULL;
    uint64_t khi_hi = 9541ULL;
    uint64_t p0 = xlo_lo * klo_lo;
    uint64_t p1 = xlo_lo * klo_hi + xlo_hi * klo_lo + (p0 >> 16);
    uint64_t p2 = xlo_hi * klo_hi + (p1 >> 16);
    uint64_t out_lo = (p0 & 65535ULL) | ((p1 & 65535ULL) << 16);
    uint64_t c1 = xhi_lo * klo_lo + (((xhi_lo * klo_hi + xhi_hi * klo_lo) & 65535ULL) << 16);
    uint64_t c2 = xlo_lo * khi_lo + (((xlo_lo * khi_hi + xlo_hi * khi_lo) & 65535ULL) << 16);
    uint64_t out_hi = (p2 + c1 + c2) & M32;
    uint64_t top21 = out_lo >> 11;
    return ((double)out_hi * 2097152.0 + (double)top21) * (1.0 / 9007199254740992.0);
}

static int64_t scene_voxel(int64_t x, int64_t y, int64_t z) {
    if (y == 31 && x >= 11 && x <= 20 && z >= 11 && z <= 20) return 4;
    if (y == 0 || y == 31 || z == 0) return 1;
    if (x == 0) return 2;
    if (x == 31) return 3;
    if (x >= 6 && x <= 13 && y >= 1 && y <= 18 && z >= 6 && z <= 14) {
        if (x >= 8 && x <= 11 && y >= 1 && y <= 8 && z >= 6 && z <= 14) return 0;
        return 5;
    }
    if (x >= 18 && x <= 25 && y >= 1 && y <= 10 && z >= 15 && z <= 23) return 6;
    if (x >= 5 && x <= 8 && y >= 1 && y <= 6 && z >= 19 && z <= 22) return 7;
    double dx = (double)x + 0.5 - 21.5;
    double dy = (double)y + 0.5 - 14.0;
    double dz = (double)z + 0.5 - 19.0;
    if (dx * dx + dy * dy + dz * dz <= 10.24) return 8;
    return 0;
}

static void build_scene(int64_t *grid) {
    for (int64_t z = 0; z < GRID_N; z++) {
        for (int64_t y = 0; y < GRID_N; y++) {
            int64_t base = z * GRID_N2 + y * GRID_N;
            for (int64_t x = 0; x < GRID_N; x++) {
                grid[base + x] = scene_voxel(x, y, z);
            }
        }
    }
}

static int64_t grid_at(const int64_t *grid, int64_t x, int64_t y, int64_t z) {
    if (x < 0 || x >= GRID_N || y < 0 || y >= GRID_N || z < 0 || z >= GRID_N) return 0;
    return grid[z * GRID_N2 + y * GRID_N + x];
}

static Vec3 mat_albedo(int64_t mat) {
    if (mat == 2) return v3(0.72, 0.14, 0.12);
    if (mat == 3) return v3(0.14, 0.68, 0.20);
    if (mat == 4) return v3(0.95, 0.92, 0.85);
    if (mat == 5) return v3(0.80, 0.76, 0.68);
    if (mat == 6) return v3(0.28, 0.44, 0.74);
    if (mat == 7) return v3(0.78, 0.56, 0.22);
    if (mat == 8) return v3(0.22, 0.76, 0.78);
    return v3(0.76, 0.76, 0.74);
}

static Vec3 mat_emission(int64_t mat) {
    if (mat == 4) return v3(14.0, 12.6, 10.2);
    return v3(0.0, 0.0, 0.0);
}

static double slab_enter(Vec3 ro, Vec3 rd, double max_t) {
    double inv_x = fabs_d(rd.x) < 1.0e-12 ? (rd.x < 0.0 ? -1.0e12 : 1.0e12) : 1.0 / rd.x;
    double inv_y = fabs_d(rd.y) < 1.0e-12 ? (rd.y < 0.0 ? -1.0e12 : 1.0e12) : 1.0 / rd.y;
    double inv_z = fabs_d(rd.z) < 1.0e-12 ? (rd.z < 0.0 ? -1.0e12 : 1.0e12) : 1.0 / rd.z;
    double tx0 = (0.0 - ro.x) * inv_x;
    double tx1 = (32.0 - ro.x) * inv_x;
    double ty0 = (0.0 - ro.y) * inv_y;
    double ty1 = (32.0 - ro.y) * inv_y;
    double tz0 = (0.0 - ro.z) * inv_z;
    double tz1 = (32.0 - ro.z) * inv_z;
    double tmin = fmax2(fmax2(fmin2(tx0, tx1), fmin2(ty0, ty1)), fmin2(tz0, tz1));
    double tmax = fmin2(fmin2(fmax2(tx0, tx1), fmax2(ty0, ty1)), fmax2(tz0, tz1));
    if (tmax < 0.0 || tmin > tmax || tmin > max_t) return -1.0;
    return tmin > 0.0 ? tmin : 0.0;
}

static DdaHit dda_march(
    const int64_t *grid, int64_t vx, int64_t vy, int64_t vz,
    int64_t sx, int64_t sy, int64_t sz,
    double tmx, double tmy, double tmz,
    double tdx, double tdy, double tdz,
    double t_start, double max_t
) {
    DdaHit h = {0, 0, vx, vy, vz, 0, 1, 0, 1, MAX_DDA_STEPS, max_t};
    double cur_t = 0.0;
    int64_t axis = 1;
    for (int64_t step = 0; step < MAX_DDA_STEPS; step++) {
        if (vx < 0 || vx >= GRID_N || vy < 0 || vy >= GRID_N || vz < 0 || vz >= GRID_N) {
            h.steps = step;
            return h;
        }
        int64_t mat = grid[vz * GRID_N2 + vy * GRID_N + vx];
        if (mat > 0) {
            double total_t = t_start + cur_t;
            if (total_t <= max_t) {
                h.hit = 1;
                h.mat = mat;
                h.vx = vx; h.vy = vy; h.vz = vz;
                h.axis = axis;
                h.nx = axis == 0 ? -sx : 0;
                h.ny = axis == 1 ? -sy : 0;
                h.nz = axis == 2 ? -sz : 0;
                h.t = total_t;
            }
            h.steps = step + 1;
            return h;
        }
        if (tmx <= tmy && tmx <= tmz) {
            cur_t = tmx; tmx += tdx; vx += sx; axis = 0;
        } else if (tmy <= tmz) {
            cur_t = tmy; tmy += tdy; vy += sy; axis = 1;
        } else {
            cur_t = tmz; tmz += tdz; vz += sz; axis = 2;
        }
        if (t_start + cur_t > max_t) {
            h.steps = step + 1;
            return h;
        }
    }
    return h;
}

static DdaHit dda_trace(const int64_t *grid, Vec3 ro, Vec3 rd, double max_t) {
    double t_enter = slab_enter(ro, rd, max_t);
    if (t_enter < 0.0) {
        DdaHit miss = {0, 0, 0, 0, 0, 0, 1, 0, 1, 0, max_t};
        return miss;
    }
    double t_start = t_enter + 1.0e-5;
    Vec3 p = v3_add(ro, v3_scale(rd, t_start));
    int64_t vx = clamp_i(floor_i(p.x), 0, GRID_N - 1);
    int64_t vy = clamp_i(floor_i(p.y), 0, GRID_N - 1);
    int64_t vz = clamp_i(floor_i(p.z), 0, GRID_N - 1);
    int64_t sx = rd.x >= 0.0 ? 1 : -1;
    int64_t sy = rd.y >= 0.0 ? 1 : -1;
    int64_t sz = rd.z >= 0.0 ? 1 : -1;
    double tdx = fabs_d(rd.x) < 1.0e-12 ? 1.0e30 : 1.0 / fabs_d(rd.x);
    double tdy = fabs_d(rd.y) < 1.0e-12 ? 1.0e30 : 1.0 / fabs_d(rd.y);
    double tdz = fabs_d(rd.z) < 1.0e-12 ? 1.0e30 : 1.0 / fabs_d(rd.z);
    double tmx = rd.x > 1.0e-12 ? ((double)(vx + 1) - p.x) * tdx
               : (rd.x < -1.0e-12 ? (p.x - (double)vx) * tdx : 1.0e30);
    double tmy = rd.y > 1.0e-12 ? ((double)(vy + 1) - p.y) * tdy
               : (rd.y < -1.0e-12 ? (p.y - (double)vy) * tdy : 1.0e30);
    double tmz = rd.z > 1.0e-12 ? ((double)(vz + 1) - p.z) * tdz
               : (rd.z < -1.0e-12 ? (p.z - (double)vz) * tdz : 1.0e30);
    return dda_march(grid, vx, vy, vz, sx, sy, sz, tmx, tmy, tmz, tdx, tdy, tdz, t_start, max_t);
}

static double corner_ao(int64_t s1, int64_t s2, int64_t c) {
    if (s1 > 0 && s2 > 0) return 0.30;
    int64_t occ = (s1 > 0 ? 1 : 0) + (s2 > 0 ? 1 : 0) + (c > 0 ? 1 : 0);
    if (occ == 0) return 1.0;
    if (occ == 1) return 0.78;
    if (occ == 2) return 0.54;
    return 0.30;
}

static double sample_voxel_ao(const int64_t *grid, DdaHit h, Vec3 hp) {
    int64_t bx = h.vx + h.nx;
    int64_t by = h.vy + h.ny;
    int64_t bz = h.vz + h.nz;
    int64_t u1x = h.axis == 0 ? 0 : 1;
    int64_t u1y = h.axis == 0 ? 1 : 0;
    int64_t v1y = h.axis == 2 ? 1 : 0;
    int64_t v1z = h.axis == 2 ? 0 : 1;
    double fu = h.axis == 0 ? clamp01(hp.y - (double)h.vy) : clamp01(hp.x - (double)h.vx);
    double fv = h.axis == 2 ? clamp01(hp.y - (double)h.vy) : clamp01(hp.z - (double)h.vz);
    int64_t sm_u = grid_at(grid, bx - u1x, by - u1y, bz);
    int64_t sp_u = grid_at(grid, bx + u1x, by + u1y, bz);
    int64_t sm_v = grid_at(grid, bx, by - v1y, bz - v1z);
    int64_t sp_v = grid_at(grid, bx, by + v1y, bz + v1z);
    int64_t c00 = grid_at(grid, bx - u1x, by - u1y - v1y, bz - v1z);
    int64_t c10 = grid_at(grid, bx + u1x, by + u1y - v1y, bz - v1z);
    int64_t c01 = grid_at(grid, bx - u1x, by - u1y + v1y, bz + v1z);
    int64_t c11 = grid_at(grid, bx + u1x, by + u1y + v1y, bz + v1z);
    double a00 = corner_ao(sm_u, sm_v, c00);
    double a10 = corner_ao(sp_u, sm_v, c10);
    double a01 = corner_ao(sm_u, sp_v, c01);
    double a11 = corner_ao(sp_u, sp_v, c11);
    double top = a00 * (1.0 - fu) + a10 * fu;
    double bot = a01 * (1.0 - fu) + a11 * fu;
    return top * (1.0 - fv) + bot * fv;
}

static Vec3 cosine_hemi(Vec3 n, double u1, double u2) {
    double r = sqrt(clamp01(u1));
    SinCos sc = sincos_unit(u2);
    double lx = r * sc.c;
    double ly = r * sc.s;
    double lz = sqrt(fmax2(0.0, 1.0 - u1));
    Vec3 up = fabs_d(n.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 tx = v3_norm(v3_cross(up, n));
    Vec3 ty = v3_cross(n, tx);
    return v3_norm(v3_add(v3_add(v3_scale(tx, lx), v3_scale(ty, ly)), v3_scale(n, lz)));
}

static PathOut trace_path(const int64_t *grid, Vec3 ro, Vec3 rd, Rng64 rng) {
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 thr = v3(1.0, 1.0, 1.0);
    int64_t hits = 0;
    int64_t steps = 0;
    int64_t shadow_rays = 0;
    Vec3 cur_o = ro;
    Vec3 cur_d = rd;

    for (int64_t b = 0; b <= MAX_BOUNCES; b++) {
        DdaHit h = dda_trace(grid, cur_o, cur_d, 100.0);
        steps += h.steps;
        if (!h.hit) {
            rad = v3_add(rad, v3_mul(thr, v3(0.06, 0.07, 0.09)));
            break;
        }
        hits += 1;
        if (h.mat == 4) {
            if (b == 0) {
                rad = v3_add(rad, v3_mul(thr, mat_emission(h.mat)));
            }
            break;
        }
        Vec3 hp = v3_add(cur_o, v3_scale(cur_d, h.t));
        Vec3 n = v3((double)h.nx, (double)h.ny, (double)h.nz);
        Vec3 surf_alb = v3_scale(mat_albedo(h.mat), sample_voxel_ao(grid, h, hp));
        Vec3 orig = v3_add(hp, v3_scale(n, 1.0e-3));

        rng = rng_next(rng);
        double lx = 11.0 + 10.0 * rng_unit(rng);
        rng = rng_next(rng);
        double lz = 11.0 + 10.0 * rng_unit(rng);
        Vec3 to_l = v3_sub(v3(lx, 30.98, lz), orig);
        double dist2 = v3_dot(to_l, to_l);
        double dist = sqrt(dist2);
        Vec3 ldir = v3_scale(to_l, 1.0 / dist);
        double ndl = v3_dot(n, ldir);
        double cos_l = ldir.y;
        if (ndl > 0.0 && cos_l > 0.0) {
            shadow_rays += 1;
            DdaHit sh = dda_trace(grid, orig, ldir, dist - 0.05);
            steps += sh.steps;
            if (!sh.hit) {
                double geom = (ndl * cos_l * 100.0 * INV_PI_D) / dist2;
                Vec3 direct = v3_scale(v3_mul(surf_alb, mat_emission(4)), geom);
                rad = v3_add(rad, v3_mul(thr, direct));
            }
        }

        if (b == MAX_BOUNCES) break;
        thr = v3_mul(thr, surf_alb);
        rng = rng_next(rng);
        double u1 = rng_unit(rng);
        rng = rng_next(rng);
        double u2 = rng_unit(rng);
        cur_o = orig;
        cur_d = cosine_hemi(n, u1, u2);
    }

    PathOut out = {rad, hits, steps, shadow_rays};
    return out;
}

static void fnv_byte(int64_t *hi, int64_t *lo, int64_t b) {
    uint64_t h = (uint64_t)(*hi);
    uint64_t l = (uint64_t)(*lo) ^ ((uint64_t)b & 255ULL);
    uint64_t l_lo = l & 65535ULL;
    uint64_t l_hi = l >> 16;
    uint64_t p0 = l_lo * 435ULL;
    uint64_t p1 = l_hi * 435ULL + (p0 >> 16);
    uint64_t nlo = (p0 & 65535ULL) | ((p1 & 65535ULL) << 16);
    uint64_t carry = p1 >> 16;
    uint64_t nhi = (h * 435ULL + (l << 8) + carry) & M32;
    *hi = (int64_t)nhi;
    *lo = (int64_t)nlo;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        int64_t d = (int64_t)(*p - '0');
        if (acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t to_q(double x, double scale_f) {
    return (int64_t)(x * scale_f + 0.5);
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t *grid = (int64_t *)malloc((size_t)GRID_VOL * sizeof(int64_t));
    if (!grid) return 1;
    build_scene(grid);

    int64_t width = 64;
    int64_t height = 48;
    int64_t spp = 4 * scale;
    int64_t pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double inv_spp = 1.0 / (double)spp;
    double aspect = 4.0 / 3.0;
    Vec3 cam_pos = v3(16.0, 15.0, 31.2);
    Vec3 cam_tgt = v3(16.0, 13.5, 12.0);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    int64_t total_hits = 0;
    int64_t total_steps = 0;
    int64_t total_shadow = 0;
    int64_t r_sum = 0, g_sum = 0, b_sum = 0;
    int64_t fhi = 3421674724LL;
    int64_t flo = 2216829733LL;

    for (int64_t idx = 0; idx < pixels; idx++) {
        int64_t py = idx / width;
        int64_t px = idx - py * width;
        Rng64 rng;
        rng.hi = (int64_t)(((uint64_t)(idx * 2654435761LL + 1013904223LL)) & M32);
        rng.lo = (int64_t)(((uint64_t)(idx * 1664525LL + 374761393LL)) & M32);
        if (rng.hi == 0 && rng.lo == 0) rng.lo = 1;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int64_t s = 0; s < spp; s++) {
            rng = rng_next(rng);
            double jx = rng_unit(rng);
            rng = rng_next(rng);
            double jy = rng_unit(rng);
            double v = 1.0 - 2.0 * (((double)py + jy) * inv_h);
            double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
            Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 1.8)));
            rng = rng_next(rng);
            PathOut po = trace_path(grid, cam_pos, rd, rng);
            acc = v3_add(acc, po.col);
            total_hits += po.hits;
            total_steps += po.steps;
            total_shadow += po.shadow_rays;
        }
        Vec3 avg = v3_scale(acc, inv_spp);
        double tr = sqrt(clamp01(avg.x / (avg.x + 1.0)));
        double tg = sqrt(clamp01(avg.y / (avg.y + 1.0)));
        double tb = sqrt(clamp01(avg.z / (avg.z + 1.0)));
        r_sum += to_q(tr, 10000.0);
        g_sum += to_q(tg, 10000.0);
        b_sum += to_q(tb, 10000.0);
        fnv_byte(&fhi, &flo, to_q(tr, 255.0));
        fnv_byte(&fhi, &flo, to_q(tg, 255.0));
        fnv_byte(&fhi, &flo, to_q(tb, 255.0));
    }

    free(grid);
    printf(
        "voxel_dda_gi scale=%lld pixels=%lld spp=%lld hits=%lld dda_steps=%lld "
        "shadow_rays=%lld r_sum=%lld g_sum=%lld b_sum=%lld fnv64=%08x%08x\n",
        (long long)scale, (long long)pixels, (long long)spp,
        (long long)total_hits, (long long)total_steps, (long long)total_shadow,
        (long long)r_sum, (long long)g_sum, (long long)b_sum,
        (unsigned)fhi, (unsigned)flo
    );
    return 0;
}
