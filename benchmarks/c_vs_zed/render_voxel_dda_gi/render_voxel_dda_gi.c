/*
 * 3D Sparse Voxel Octree (SVO) DDA Raycaster with 2-Bounce Global Illumination & Voxel AO.
 * Clean C99 reference benchmark paired 1:1 with `render_voxel_dda_gi.zed` (exact IEEE-754 parity).
 * Compile: gcc -std=c99 -O3 -march=native -ffp-contract=off render_voxel_dda_gi.c -o render_voxel_dda_gi -lm
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 48
#define IMG_H 32
#define GRID_N 32
#define MAX_NODES 4800
#define MAX_DDA_STEPS 96
#define MAX_BOUNCES 3

typedef struct { double x, y, z; } Vec3;
typedef struct { uint32_t hi, lo; } U64;
typedef struct {
    int64_t hit, mat, vx, vy, vz, nx, ny, nz, steps, skips;
    double t;
    Vec3 p;
} Hit;
typedef struct {
    int64_t child[MAX_NODES * 8];
    int64_t root, nodes, solids;
} Svo;
typedef struct {
    Vec3 col;
    double ao;
    int64_t rays, srays, steps, skips, hits;
} TraceRes;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline int64_t clamp_i(int64_t x, int64_t lo, int64_t hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline Vec3 v3(double x, double y, double z) { Vec3 r = {x, y, z}; return r; }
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
static inline double sinv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}
static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return ((double)t > x) ? (t - 1) : t;
}

static inline double xs64s_draw(U64 *st) {
    uint32_t h1 = st->hi ^ (st->hi >> 12);
    uint32_t l1 = st->lo ^ ((st->lo >> 12) | ((st->hi & 4095u) << 20));
    uint32_t h2 = h1 ^ (((h1 & 127u) << 25) | (l1 >> 7));
    uint32_t l2 = l1 ^ ((l1 & 127u) << 25);
    uint32_t h3 = h2 ^ (h2 >> 27);
    uint32_t l3 = l2 ^ ((l2 >> 27) | ((h2 & 134217727u) << 5));
    uint64_t a3 = h3 >> 16, a2 = h3 & 65535u, a1 = l3 >> 16, a0 = l3 & 65535u;
    uint64_t p0 = a0 * 56605ull;
    uint64_t p1 = a0 * 20332ull + a1 * 56605ull + (p0 >> 16);
    uint64_t p2 = a0 * 62609ull + a1 * 20332ull + a2 * 56605ull + (p1 >> 16);
    uint64_t p3 = a0 * 9541ull + a1 * 62609ull + a2 * 20332ull + a3 * 56605ull + (p2 >> 16);
    uint32_t out_hi = (uint32_t)((p2 & 65535ull) | ((p3 & 65535ull) << 16));
    st->hi = h3;
    st->lo = l3;
    return (double)out_hi * (1.0 / 4294967296.0);
}

static inline U64 fnv_b(U64 h, int64_t byte_val) {
    uint32_t lo0 = h.lo ^ (uint32_t)(byte_val & 255);
    uint64_t a3 = h.hi >> 16, a2 = h.hi & 65535u, a1 = lo0 >> 16, a0 = lo0 & 65535u;
    uint64_t p0 = a0 * 435ull;
    uint64_t p1 = a1 * 435ull + (p0 >> 16);
    uint64_t p2 = a0 * 256ull + a2 * 435ull + (p1 >> 16);
    uint64_t p3 = a1 * 256ull + a3 * 435ull + (p2 >> 16);
    U64 out;
    out.hi = (uint32_t)((p2 & 65535ull) | ((p3 & 65535ull) << 16));
    out.lo = (uint32_t)((p0 & 65535ull) | ((p1 & 65535ull) << 16));
    return out;
}

static inline int64_t to_u8(double v) {
    double c = v < 0.0 ? 0.0 : v;
    int64_t iv = (int64_t)(sqrt(clamp_d(c / (1.0 + c), 0.0, 1.0)) * 255.0 + 0.5);
    return clamp_i(iv, 0, 255);
}

static int64_t voxel_mat(int64_t x, int64_t y, int64_t z) {
    if (y == 0) return (((x >> 2) + (z >> 2)) & 1) == 0 ? 1 : 4;
    if (y == 31) {
        if (x >= 11 && x <= 20 && z >= 11 && z <= 20) return 6;
        return 1;
    }
    if (x == 0) return 2;
    if (x == 31) return 3;
    if (z == 0) {
        if (x >= 8 && x <= 23 && y >= 8 && y <= 23 && (x == 8 || x == 23 || y == 8 || y == 23)) return 4;
        return 1;
    }
    if (x >= 10 && x <= 21 && z >= 9 && z <= 19 && y >= 1 && y <= 3) {
        if (x >= 14 && x <= 17 && y <= 3) return 0;
        return 5;
    }
    if (x >= 12 && x <= 19 && z >= 11 && z <= 17 && y >= 4 && y <= 6) return 5;
    if (x >= 14 && x <= 17 && z >= 13 && z <= 15 && y >= 7 && y <= 9) {
        if (x >= 15 && x <= 16 && z == 14 && y == 8) return 7;
        if (x >= 15 && x <= 16 && y == 7) return 0;
        return 4;
    }
    if (z >= 6 && z <= 7 && y >= 1 && y <= 22 && ((x >= 5 && x <= 6) || (x >= 25 && x <= 26))) return 4;
    if (z >= 6 && z <= 7 && y >= 21 && y <= 22 && x >= 5 && x <= 26) return 4;
    if (z >= 22 && z <= 23 && y >= 1 && y <= 18 && ((x >= 5 && x <= 6) || (x >= 25 && x <= 26))) return 4;
    if (y >= 13 && y <= 14 && z >= 15 && z <= 16 && ((x >= 8 && x <= 9) || (x >= 22 && x <= 23))) return 7;
    if (x >= 3 && x <= 6 && z >= 13 && z <= 16 && y >= 1 && y <= 6) return 1;
    if (x >= 25 && x <= 28 && z >= 13 && z <= 16 && y >= 1 && y <= 5) return 5;
    return 0;
}

static void build_svo_level(
    int64_t *child, int64_t *next_id, const int64_t *prev, int64_t prev_n, int64_t *cur
) {
    int64_t cur_n = prev_n >> 1;
    for (int64_t bz = 0; bz < cur_n; bz++) {
        for (int64_t by = 0; by < cur_n; by++) {
            for (int64_t bx = 0; bx < cur_n; bx++) {
                int64_t vals[8];
                int64_t any = 0;
                for (int64_t oct = 0; oct < 8; oct++) {
                    int64_t px = bx * 2 + (oct & 1);
                    int64_t py = by * 2 + ((oct >> 1) & 1);
                    int64_t pz = bz * 2 + ((oct >> 2) & 1);
                    int64_t v = prev[(pz * prev_n + py) * prev_n + px];
                    vals[oct] = v;
                    if (v >= 0) any = 1;
                }
                int64_t cidx = (bz * cur_n + by) * cur_n + bx;
                if (any) {
                    int64_t nid = (*next_id)++;
                    for (int64_t oct = 0; oct < 8; oct++) child[nid * 8 + oct] = vals[oct];
                    cur[cidx] = nid;
                } else {
                    cur[cidx] = -1;
                }
            }
        }
    }
}

static void build_svo(Svo *svo) {
    int64_t lvl4[4096], lvl3[512], lvl2[64], lvl1[8], lvl0[1];
    int64_t next_id = 0, solids = 0;
    for (int64_t i = 0; i < MAX_NODES * 8; i++) svo->child[i] = -1;
    for (int64_t bz = 0; bz < 16; bz++) {
        for (int64_t by = 0; by < 16; by++) {
            for (int64_t bx = 0; bx < 16; bx++) {
                int64_t vals[8], any = 0;
                for (int64_t oct = 0; oct < 8; oct++) {
                    int64_t vx = bx * 2 + (oct & 1);
                    int64_t vy = by * 2 + ((oct >> 1) & 1);
                    int64_t vz = bz * 2 + ((oct >> 2) & 1);
                    int64_t m = voxel_mat(vx, vy, vz);
                    vals[oct] = m;
                    if (m > 0) { any = 1; solids++; }
                }
                int64_t idx = (bz * 16 + by) * 16 + bx;
                if (any) {
                    int64_t nid = next_id++;
                    for (int64_t oct = 0; oct < 8; oct++) svo->child[nid * 8 + oct] = vals[oct];
                    lvl4[idx] = nid;
                } else {
                    lvl4[idx] = -1;
                }
            }
        }
    }
    build_svo_level(svo->child, &next_id, lvl4, 16, lvl3);
    build_svo_level(svo->child, &next_id, lvl3, 8, lvl2);
    build_svo_level(svo->child, &next_id, lvl2, 4, lvl1);
    build_svo_level(svo->child, &next_id, lvl1, 2, lvl0);
    svo->root = lvl0[0];
    svo->nodes = next_id;
    svo->solids = solids;
}

static inline void svo_descend(
    const Svo *svo, int64_t vx, int64_t vy, int64_t vz, int64_t *out_mat, int64_t *out_sub
) {
    int64_t node = svo->root;
    int64_t shift = 4;
    while (shift >= 0) {
        int64_t oct = ((vx >> shift) & 1) + (((vy >> shift) & 1) * 2) + (((vz >> shift) & 1) * 4);
        int64_t val = svo->child[node * 8 + oct];
        if (shift == 0) {
            *out_mat = val;
            *out_sub = 1;
            return;
        }
        if (val < 0) {
            *out_mat = 0;
            *out_sub = 1LL << shift;
            return;
        }
        node = val;
        shift--;
    }
    *out_mat = 0;
    *out_sub = 1;
}

static inline int64_t svo_is_solid(const Svo *svo, int64_t vx, int64_t vy, int64_t vz) {
    if (vx < 0 || vx >= GRID_N || vy < 0 || vy >= GRID_N || vz < 0 || vz >= GRID_N) return 0;
    int64_t mat = 0, sub = 1;
    svo_descend(svo, vx, vy, vz, &mat, &sub);
    return mat > 0 ? 1 : 0;
}

static Hit svo_dda_trace(const Svo *svo, Vec3 ro, Vec3 rd, double t_limit) {
    Hit res = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, t_limit, v3(0.0, 0.0, 0.0)};
    double ix = sinv(rd.x), iy = sinv(rd.y), iz = sinv(rd.z);
    double tx0 = (0.0 - ro.x) * ix, tx1 = (32.0 - ro.x) * ix;
    double ty0 = (0.0 - ro.y) * iy, ty1 = (32.0 - ro.y) * iy;
    double tz0 = (0.0 - ro.z) * iz, tz1 = (32.0 - ro.z) * iz;
    double tmin_x = fmin2(tx0, tx1), tmax_x = fmax2(tx0, tx1);
    double tmin_y = fmin2(ty0, ty1), tmax_y = fmax2(ty0, ty1);
    double tmin_z = fmin2(tz0, tz1), tmax_z = fmax2(tz0, tz1);
    double t_enter = fmax2(fmax2(tmin_x, tmin_y), tmin_z);
    double t_exit = fmin2(fmin2(tmax_x, tmax_y), tmax_z);
    if (t_exit < fmax2(t_enter, 0.0) || t_enter > t_limit) return res;
    double t_cur = t_enter > 0.0 ? t_enter : 0.0;
    double t_max = fmin2(t_exit, t_limit);
    Vec3 p = vadd(ro, vmul(rd, t_cur));
    int64_t vx = clamp_i(floor_i(p.x), 0, 31);
    int64_t vy = clamp_i(floor_i(p.y), 0, 31);
    int64_t vz = clamp_i(floor_i(p.z), 0, 31);
    int64_t nx = 0, ny = 0, nz = 0;
    if (t_enter > 0.0) {
        if (tmin_x >= tmin_y && tmin_x >= tmin_z) nx = rd.x > 0.0 ? -1 : 1;
        else if (tmin_y >= tmin_z) ny = rd.y > 0.0 ? -1 : 1;
        else nz = rd.z > 0.0 ? -1 : 1;
    }
    int64_t sx = rd.x >= 0.0 ? 1 : -1;
    int64_t sy = rd.y >= 0.0 ? 1 : -1;
    int64_t sz = rd.z >= 0.0 ? 1 : -1;
    for (int64_t step = 0; step < MAX_DDA_STEPS; step++) {
        if (vx < 0 || vx >= 32 || vy < 0 || vy >= 32 || vz < 0 || vz >= 32) break;
        int64_t mat = 0, sub = 1;
        svo_descend(svo, vx, vy, vz, &mat, &sub);
        res.steps++;
        if (mat > 0) {
            res.hit = 1;
            res.mat = mat;
            res.vx = vx; res.vy = vy; res.vz = vz;
            res.nx = nx; res.ny = ny; res.nz = nz;
            res.t = t_cur;
            res.p = p;
            return res;
        }
        if (sub > 1) res.skips++;
        int64_t bx = vx - (vx & (sub - 1));
        int64_t by = vy - (vy & (sub - 1));
        int64_t bz = vz - (vz & (sub - 1));
        double ntx = (rd.x > -1.0e-12 && rd.x < 1.0e-12) ? 1.0e30 : ((double)(sx > 0 ? bx + sub : bx) - ro.x) * ix;
        double nty = (rd.y > -1.0e-12 && rd.y < 1.0e-12) ? 1.0e30 : ((double)(sy > 0 ? by + sub : by) - ro.y) * iy;
        double ntz = (rd.z > -1.0e-12 && rd.z < 1.0e-12) ? 1.0e30 : ((double)(sz > 0 ? bz + sub : bz) - ro.z) * iz;
        double t_next = fmin2(ntx, fmin2(nty, ntz));
        if (t_next > t_max) break;
        p = vadd(ro, vmul(rd, t_next));
        t_cur = t_next;
        if (ntx <= nty && ntx <= ntz) {
            vx = sx > 0 ? bx + sub : bx - 1;
            vy = clamp_i(floor_i(p.y), by, by + sub - 1);
            vz = clamp_i(floor_i(p.z), bz, bz + sub - 1);
            nx = -sx; ny = 0; nz = 0;
        } else if (nty <= ntz) {
            vx = clamp_i(floor_i(p.x), bx, bx + sub - 1);
            vy = sy > 0 ? by + sub : by - 1;
            vz = clamp_i(floor_i(p.z), bz, bz + sub - 1);
            nx = 0; ny = -sy; nz = 0;
        } else {
            vx = clamp_i(floor_i(p.x), bx, bx + sub - 1);
            vy = clamp_i(floor_i(p.y), by, by + sub - 1);
            vz = sz > 0 ? bz + sub : bz - 1;
            nx = 0; ny = 0; nz = -sz;
        }
    }
    return res;
}

static inline double corner_ao(const Svo *svo, int64_t ax, int64_t ay, int64_t az,
                               int64_t t1x, int64_t t1y, int64_t t1z,
                               int64_t t2x, int64_t t2y, int64_t t2z) {
    int64_t s1 = svo_is_solid(svo, ax + t1x, ay + t1y, az + t1z);
    int64_t s2 = svo_is_solid(svo, ax + t2x, ay + t2y, az + t2z);
    int64_t cn = svo_is_solid(svo, ax + t1x + t2x, ay + t1y + t2y, az + t1z + t2z);
    int64_t occ = (s1 != 0 && s2 != 0) ? 3 : (s1 + s2 + cn);
    return 1.0 - (double)occ * 0.22;
}

static double voxel_ao(const Svo *svo, const Hit *h) {
    int64_t ax = h->vx + h->nx, ay = h->vy + h->ny, az = h->vz + h->nz;
    int64_t u1x = 0, u1y = 0, u1z = 0, v1x = 0, v1y = 0, v1z = 0;
    double fu = 0.5, fv = 0.5;
    if (h->nx != 0) {
        u1y = 1; v1z = 1;
        fu = clamp_d(h->p.y - (double)h->vy, 0.0, 1.0);
        fv = clamp_d(h->p.z - (double)h->vz, 0.0, 1.0);
    } else if (h->ny != 0) {
        u1x = 1; v1z = 1;
        fu = clamp_d(h->p.x - (double)h->vx, 0.0, 1.0);
        fv = clamp_d(h->p.z - (double)h->vz, 0.0, 1.0);
    } else {
        u1x = 1; v1y = 1;
        fu = clamp_d(h->p.x - (double)h->vx, 0.0, 1.0);
        fv = clamp_d(h->p.y - (double)h->vy, 0.0, 1.0);
    }
    double c00 = corner_ao(svo, ax, ay, az, -u1x, -u1y, -u1z, -v1x, -v1y, -v1z);
    double c10 = corner_ao(svo, ax, ay, az, u1x, u1y, u1z, -v1x, -v1y, -v1z);
    double c01 = corner_ao(svo, ax, ay, az, -u1x, -u1y, -u1z, v1x, v1y, v1z);
    double c11 = corner_ao(svo, ax, ay, az, u1x, u1y, u1z, v1x, v1y, v1z);
    double a0 = c00 + (c10 - c00) * fu;
    double a1 = c01 + (c11 - c01) * fu;
    return a0 + (a1 - a0) * fv;
}

static inline Vec3 mat_albedo(int64_t m) {
    if (m == 1) return v3(0.72, 0.70, 0.65);
    if (m == 2) return v3(0.78, 0.22, 0.18);
    if (m == 3) return v3(0.18, 0.72, 0.26);
    if (m == 4) return v3(0.45, 0.52, 0.68);
    if (m == 5) return v3(0.82, 0.64, 0.24);
    if (m == 6) return v3(0.95, 0.95, 0.95);
    return v3(0.98, 0.88, 0.70);
}

static inline Vec3 mat_emit(int64_t m) {
    if (m == 6) return v3(9.5, 9.0, 8.2);
    if (m == 7) return v3(5.5, 3.8, 1.8);
    return v3(0.0, 0.0, 0.0);
}

static inline Vec3 sample_hemi(Vec3 n, double u1, double u2) {
    double z = 2.0 * u1 - 1.0;
    double r = sqrt(fmax2(0.0, 1.0 - z * z));
    double t = 2.0 * u2 - 1.0;
    double d = 1.0 + t * t;
    double c = (1.0 - t * t) / d;
    double s = (2.0 * t) / d;
    Vec3 sp = v3(r * c, r * s, z);
    return vnorm(vadd(n, sp));
}

static inline Vec3 sky_color(Vec3 rd) {
    double t = clamp_d(0.5 * (rd.y + 1.0), 0.0, 1.0);
    return v3(0.16 + 0.14 * t, 0.20 + 0.22 * t, 0.28 + 0.34 * t);
}

static TraceRes trace_gi_ray(const Svo *svo, Vec3 ro, Vec3 rd, U64 *rng) {
    TraceRes tr = {v3(0.0, 0.0, 0.0), 1.0, 0, 0, 0, 0, 0};
    Vec3 thru = v3(1.0, 1.0, 1.0);
    Vec3 cur_o = ro, cur_d = rd;
    for (int64_t b = 0; b < MAX_BOUNCES; b++) {
        Hit h = svo_dda_trace(svo, cur_o, cur_d, 100.0);
        tr.rays++;
        tr.steps += h.steps;
        tr.skips += h.skips;
        if (!h.hit) {
            tr.col = vadd(tr.col, vmul3(thru, sky_color(cur_d)));
            break;
        }
        tr.hits++;
        Vec3 n = v3((double)h.nx, (double)h.ny, (double)h.nz);
        Vec3 alb = mat_albedo(h.mat);
        Vec3 em = mat_emit(h.mat);
        tr.col = vadd(tr.col, vmul3(thru, em));
        double ao = b == 0 ? voxel_ao(svo, &h) : 1.0;
        if (b == 0) tr.ao = ao;
        Vec3 hp = vadd(h.p, vmul(n, 1.0e-3));
        if (h.mat < 6) {
            double lu = xs64s_draw(rng);
            double lv = xs64s_draw(rng);
            Vec3 lpos = v3(11.0 + lu * 10.0, 30.92, 11.0 + lv * 10.0);
            Vec3 to_l = vsub(lpos, hp);
            double dist2 = vdot(to_l, to_l);
            double dist = sqrt(dist2);
            Vec3 ldir = vmul(to_l, 1.0 / dist);
            double ndl = vdot(n, ldir);
            if (ndl > 0.0 && ldir.y > 0.0) {
                Hit sh = svo_dda_trace(svo, hp, ldir, dist - 0.05);
                tr.srays++;
                tr.steps += sh.steps;
                tr.skips += sh.skips;
                if (!sh.hit) {
                    double geom = (ndl * ldir.y * 100.0) / (dist2 + 12.0);
                    double aom = b == 0 ? (0.45 + 0.55 * ao) : 1.0;
                    Vec3 dl = vmul(vmul3(alb, v3(9.5, 9.0, 8.2)), geom * 0.31830988618 * aom);
                    tr.col = vadd(tr.col, vmul3(thru, dl));
                }
            }
        }
        if (b + 1 < MAX_BOUNCES) {
            double u1 = xs64s_draw(rng);
            double u2 = xs64s_draw(rng);
            double aom = b == 0 ? (0.35 + 0.65 * ao) : 1.0;
            thru = vmul(vmul3(thru, alb), aom);
            cur_o = hp;
            cur_d = sample_hemi(n, u1, u2);
        }
    }
    return tr;
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = s[i] - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_scale(argv[1]) : 1;
    static Svo svo;
    build_svo(&svo);
    Vec3 cam_o = v3(16.0, 14.5, 30.2);
    Vec3 cam_t = v3(16.0, 11.5, 12.0);
    Vec3 cw = vnorm(vsub(cam_t, cam_o));
    Vec3 cu = vnorm(vcross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = vcross(cu, cw);
    double inv_w = 1.0 / (double)IMG_W, inv_h = 1.0 / (double)IMG_H;
    double inv_s = 1.0 / (double)scale, aspect = (double)IMG_W / (double)IMG_H;
    int64_t n_pix = IMG_W * IMG_H;
    int64_t tot_rays = 0, tot_srays = 0, tot_steps = 0, tot_skips = 0, tot_hits = 0;
    double tot_lum = 0.0, tot_ao = 0.0;
    U64 hh = {3421674724u, 2216829733u};
    for (int64_t pix = 0; pix < n_pix; pix++) {
        int64_t py = pix / IMG_W, px = pix - py * IMG_W;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        double ao_acc = 0.0;
        for (int64_t s = 0; s < scale; s++) {
            U64 rng = {(uint32_t)(1664525u * (uint32_t)(pix + 1) + 1013904223u),
                       (uint32_t)(2246822519u * (uint32_t)(s + 1) + 3266489917u)};
            double jx = xs64s_draw(&rng), jy = xs64s_draw(&rng);
            double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
            double vv = 1.0 - 2.0 * (((double)py + jy) * inv_h);
            Vec3 rd = vnorm(vadd(vadd(vmul(cu, u), vmul(cv, vv)), vmul(cw, 1.35)));
            TraceRes tr = trace_gi_ray(&svo, cam_o, rd, &rng);
            acc = vadd(acc, tr.col);
            ao_acc += tr.ao;
            tot_rays += tr.rays;
            tot_srays += tr.srays;
            tot_steps += tr.steps;
            tot_skips += tr.skips;
            tot_hits += tr.hits;
        }
        int64_t r8 = to_u8(acc.x * inv_s);
        int64_t g8 = to_u8(acc.y * inv_s);
        int64_t b8 = to_u8(acc.z * inv_s);
        tot_lum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
        tot_ao += ao_acc * inv_s;
        hh = fnv_b(fnv_b(fnv_b(hh, r8), g8), b8);
    }
    double inv_pix = 1.0 / (double)n_pix;
    int64_t mean_ao_e6 = (int64_t)(tot_ao * inv_pix * 1.0e6 + 0.5);
    int64_t mean_lum_e6 = (int64_t)(tot_lum * inv_pix * 1.0e6 + 0.5);
    printf("render_voxel_dda_gi scale=%lld width=%d height=%d spp=%lld grid=%d svo_nodes=%lld solid_voxels=%lld\n",
           (long long)scale, IMG_W, IMG_H, (long long)scale, GRID_N, (long long)svo.nodes, (long long)svo.solids);
    printf("result rays=%lld shadow_rays=%lld dda_steps=%lld svo_skips=%lld hits=%lld mean_ao_e6=%lld mean_lum_e6=%lld fnv64=%08x%08x\n",
           (long long)tot_rays, (long long)tot_srays, (long long)tot_steps, (long long)tot_skips,
           (long long)tot_hits, (long long)mean_ao_e6, (long long)mean_lum_e6, hh.hi, hh.lo);
    return 0;
}
