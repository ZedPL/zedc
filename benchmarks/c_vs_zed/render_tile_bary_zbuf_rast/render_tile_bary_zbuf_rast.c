/* Tile-Binned 3D Triangle Rasterizer with Fixed-Point Edge Functions,
 * Perspective-Correct Barycentric Interpolation & Two-Level Hi-Z (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RES_W 256
#define RES_H 256
#define N_PIX (RES_W * RES_H)
#define TILE_SZ 8
#define NTX (RES_W / TILE_SZ)
#define NTY (RES_H / TILE_SZ)
#define N_TILES (NTX * NTY)
#define MAX_TILE_TRIS 96
#define MAX_TRIS 1600
#define SUBPIX_SHIFT 4
#define SUBPIX_SCALE 16
#define TRI_STRIDE 28
#define SCR_STRIDE 32

static const double PI_V = 3.14159265358979323846;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double m[16];
} Mat4;

typedef struct {
    double tri[MAX_TRIS * TRI_STRIDE];
    int n_tris;
} Scene;

typedef struct {
    double scr[MAX_TRIS * SCR_STRIDE];
    int64_t scri[MAX_TRIS * 10];
    int tcnt[N_TILES];
    int tbins[N_TILES * MAX_TILE_TRIS];
    int fb[N_PIX];
    double tz[64];
    int tcol[64];
    double qz[4];
    int64_t st[10];
    double zsum;
    uint64_t fbh;
    uint64_t th;
} RastBuf;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double cf(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static inline int ci(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline int64_t ri64(double v) { return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5); }

static inline double fsin(double x) {
    double tp = 2.0 * PI_V;
    double hp = 0.5 * PI_V;
    double r0 = x - (double)ri64(x / tp) * tp;
    double r = r0 > hp ? PI_V - r0 : (r0 < -hp ? -PI_V - r0 : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 * (1.0 - r2 / 72.0))));
}

static inline double fcos(double x) { return fsin(x + 0.5 * PI_V); }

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
static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static inline uint32_t lcg_next(uint32_t s) { return (uint32_t)(s * 1664525U + 1013904223U); }
static inline double lcg_unit(uint32_t s) { return (double)((s >> 8) & 16777215U) / 16777216.0; }

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int q8(double v) { return ci((int)ri64(cf(v, 0.0, 1.0) * 255.0), 0, 255); }

static void push_tri(Scene *sc, Vec3 p0, Vec3 p1, Vec3 p2, Vec3 n0, Vec3 n1, Vec3 n2,
                     double u0, double v0, double u1, double v1, double u2, double v2,
                     Vec3 col, double spec) {
    if (sc->n_tris >= MAX_TRIS) return;
    double *d = &sc->tri[sc->n_tris * TRI_STRIDE];
    d[0] = p0.x;  d[1] = p0.y;  d[2] = p0.z;
    d[3] = p1.x;  d[4] = p1.y;  d[5] = p1.z;
    d[6] = p2.x;  d[7] = p2.y;  d[8] = p2.z;
    d[9] = n0.x;  d[10] = n0.y; d[11] = n0.z;
    d[12] = n1.x; d[13] = n1.y; d[14] = n1.z;
    d[15] = n2.x; d[16] = n2.y; d[17] = n2.z;
    d[18] = u0;   d[19] = v0;
    d[20] = u1;   d[21] = v1;
    d[22] = u2;   d[23] = v2;
    d[24] = col.x; d[25] = col.y; d[26] = col.z;
    d[27] = spec;
    sc->n_tris++;
}

static void push_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, double us, double vs,
                      Vec3 col, double spec) {
    Vec3 n = vnorm(vcross(vsub(b, a), vsub(c, a)));
    push_tri(sc, a, b, c, n, n, n, 0.0, 0.0, us, 0.0, us, vs, col, spec);
    push_tri(sc, a, c, d, n, n, n, 0.0, 0.0, us, vs, 0.0, vs, col, spec);
}

static void push_box(Scene *sc, Vec3 mn, Vec3 mx, Vec3 col, double spec) {
    Vec3 p000 = v3(mn.x, mn.y, mn.z), p100 = v3(mx.x, mn.y, mn.z);
    Vec3 p110 = v3(mx.x, mx.y, mn.z), p010 = v3(mn.x, mx.y, mn.z);
    Vec3 p001 = v3(mn.x, mn.y, mx.z), p101 = v3(mx.x, mn.y, mx.z);
    Vec3 p111 = v3(mx.x, mx.y, mx.z), p011 = v3(mn.x, mx.y, mx.z);
    push_quad(sc, p001, p101, p111, p011, 2.0, 2.0, col, spec);
    push_quad(sc, p100, p000, p010, p110, 2.0, 2.0, col, spec);
    push_quad(sc, p010, p011, p111, p110, 2.0, 2.0, col, spec);
    push_quad(sc, p000, p100, p101, p001, 2.0, 2.0, col, spec);
    push_quad(sc, p101, p100, p110, p111, 2.0, 2.0, col, spec);
    push_quad(sc, p000, p001, p011, p010, 2.0, 2.0, col, spec);
}

static void push_octa_sub(Scene *sc, Vec3 ctr, double rad, Vec3 a, Vec3 b, Vec3 c,
                          Vec3 col, double spec) {
    Vec3 na = vnorm(a), nb = vnorm(b), nc = vnorm(c);
    Vec3 ab = vnorm(vadd(na, nb)), bc = vnorm(vadd(nb, nc)), ca = vnorm(vadd(nc, na));
    Vec3 pa = vadd(ctr, vmul(na, rad)), pb = vadd(ctr, vmul(nb, rad)), pc = vadd(ctr, vmul(nc, rad));
    Vec3 pab = vadd(ctr, vmul(ab, rad)), pbc = vadd(ctr, vmul(bc, rad)), pca = vadd(ctr, vmul(ca, rad));
    push_tri(sc, pa, pab, pca, na, ab, ca, 0.0, 0.0, 0.5, 0.0, 0.0, 0.5, col, spec);
    push_tri(sc, pab, pb, pbc, ab, nb, bc, 0.5, 0.0, 1.0, 0.0, 0.5, 0.5, col, spec);
    push_tri(sc, pca, pbc, pc, ca, bc, nc, 0.0, 0.5, 0.5, 0.5, 0.0, 1.0, col, spec);
    push_tri(sc, pab, pbc, pca, ab, bc, ca, 0.5, 0.0, 0.5, 0.5, 0.0, 0.5, col, spec);
}

static void push_sphere(Scene *sc, Vec3 ctr, double rad, Vec3 col, double spec) {
    Vec3 xp = v3(1.0, 0.0, 0.0), xm = v3(-1.0, 0.0, 0.0);
    Vec3 yp = v3(0.0, 1.0, 0.0), ym = v3(0.0, -1.0, 0.0);
    Vec3 zp = v3(0.0, 0.0, 1.0), zm = v3(0.0, 0.0, -1.0);
    push_octa_sub(sc, ctr, rad, zp, xp, yp, col, spec);
    push_octa_sub(sc, ctr, rad, xp, zm, yp, col, spec);
    push_octa_sub(sc, ctr, rad, zm, xm, yp, col, spec);
    push_octa_sub(sc, ctr, rad, xm, zp, yp, col, spec);
    push_octa_sub(sc, ctr, rad, xp, zp, ym, col, spec);
    push_octa_sub(sc, ctr, rad, zm, xp, ym, col, spec);
    push_octa_sub(sc, ctr, rad, xm, zm, ym, col, spec);
    push_octa_sub(sc, ctr, rad, zp, xm, ym, col, spec);
}

static void build_scene(Scene *sc) {
    sc->n_tris = 0;
    /* Large ground plane and foreground occluder walls/pillars first to exercise Hi-Z. */
    push_quad(sc, v3(-9.0, 0.0, 9.0), v3(9.0, 0.0, 9.0), v3(9.0, 0.0, -9.0),
              v3(-9.0, 0.0, -9.0), 12.0, 12.0, v3(0.55, 0.58, 0.62), 0.15);
    push_box(sc, v3(-3.6, 0.0, 1.4), v3(-1.6, 3.2, 2.2), v3(0.72, 0.34, 0.28), 0.25);
    push_box(sc, v3(1.6, 0.0, 1.2), v3(3.6, 3.4, 2.0), v3(0.28, 0.52, 0.72), 0.25);
    push_box(sc, v3(-1.0, 0.0, -0.4), v3(1.0, 2.4, 0.4), v3(0.68, 0.64, 0.32), 0.35);
    push_box(sc, v3(-4.2, 0.0, -2.6), v3(-2.4, 4.0, -1.8), v3(0.45, 0.65, 0.42), 0.20);
    push_box(sc, v3(2.4, 0.0, -2.8), v3(4.2, 3.8, -2.0), v3(0.65, 0.42, 0.62), 0.20);

    /* Procedural field of spheres and boxes behind and around occluders. */
    uint32_t rng = 305419896U;
    for (int i = 0; i < 36; i++) {
        rng = lcg_next(rng);
        double fx = lcg_unit(rng) * 9.6 - 4.8;
        rng = lcg_next(rng);
        double fy = lcg_unit(rng) * 2.6 + 0.55;
        rng = lcg_next(rng);
        double fz = lcg_unit(rng) * 9.6 - 5.4;
        rng = lcg_next(rng);
        double rad = lcg_unit(rng) * 0.42 + 0.32;
        rng = lcg_next(rng);
        double cr = lcg_unit(rng) * 0.65 + 0.25;
        rng = lcg_next(rng);
        double cg = lcg_unit(rng) * 0.65 + 0.25;
        rng = lcg_next(rng);
        double cb = lcg_unit(rng) * 0.65 + 0.25;
        double sp = 0.2 + 0.6 * ((double)(i % 4) / 3.0);
        if ((i % 3) != 0) {
            push_sphere(sc, v3(fx, fy, fz), rad, v3(cr, cg, cb), sp);
        } else {
            double h = rad * 0.95;
            push_box(sc, v3(fx - h, fy - h, fz - h), v3(fx + h, fy + h, fz + h),
                     v3(cr, cg, cb), sp);
        }
    }
}

static Mat4 make_vp_matrix(int frame) {
    double ang = 0.42 * (double)frame + 0.35;
    Vec3 eye = v3(fcos(ang) * 7.8, 3.1 + 0.45 * fsin(ang * 1.5), fsin(ang) * 7.8);
    Vec3 tgt = v3(0.0, 1.35, -0.3);
    Vec3 fwd = vnorm(vsub(tgt, eye));
    Vec3 rt = vnorm(vcross(fwd, v3(0.0, 1.0, 0.0)));
    Vec3 up = vcross(rt, fwd);
    double focal = 1.65;
    double zn = 0.5;
    double zf = 45.0;
    double a = zf / (zf - zn);
    double b = (-zf * zn) / (zf - zn);
    Mat4 m;
    m.m[0] = rt.x * focal;  m.m[1] = rt.y * focal;  m.m[2] = rt.z * focal;  m.m[3] = -vdot(rt, eye) * focal;
    m.m[4] = up.x * focal;  m.m[5] = up.y * focal;  m.m[6] = up.z * focal;  m.m[7] = -vdot(up, eye) * focal;
    m.m[8] = fwd.x * a;     m.m[9] = fwd.y * a;     m.m[10] = fwd.z * a;    m.m[11] = -vdot(fwd, eye) * a + b;
    m.m[12] = fwd.x;        m.m[13] = fwd.y;        m.m[14] = fwd.z;        m.m[15] = -vdot(fwd, eye);
    return m;
}

static inline int64_t edge_fn(int64_t ax, int64_t ay, int64_t bx, int64_t by,
                              int64_t px, int64_t py) {
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax);
}

static inline int64_t top_left_bias(int64_t ax, int64_t ay, int64_t bx, int64_t by) {
    int64_t dy = by - ay;
    int64_t dx = bx - ax;
    return (dy < 0 || (dy == 0 && dx > 0)) ? 0 : -1;
}

static void setup_and_bin(const Scene *sc, int frame, RastBuf *b) {
    Mat4 vp = make_vp_matrix(frame);
    for (int t = 0; t < N_TILES; t++) b->tcnt[t] = 0;

    for (int i = 0; i < sc->n_tris; i++) {
        const double *td = &sc->tri[i * TRI_STRIDE];
        double cx[3], cy[3], cz[3], cw[3];
        int near_culled = 0;
        for (int k = 0; k < 3; k++) {
            double px = td[k * 3 + 0], py = td[k * 3 + 1], pz = td[k * 3 + 2];
            double w = vp.m[12] * px + vp.m[13] * py + vp.m[14] * pz + vp.m[15];
            if (w <= 0.55) {
                near_culled = 1;
                break;
            }
            double iw = 1.0 / w;
            cx[k] = (vp.m[0] * px + vp.m[1] * py + vp.m[2] * pz + vp.m[3]) * iw;
            cy[k] = (vp.m[4] * px + vp.m[5] * py + vp.m[6] * pz + vp.m[7]) * iw;
            cz[k] = (vp.m[8] * px + vp.m[9] * py + vp.m[10] * pz + vp.m[11]) * iw;
            cw[k] = iw;
        }
        if (near_culled) {
            b->st[1]++;
            continue;
        }
        double sx0 = (cx[0] * 0.5 + 0.5) * (double)RES_W;
        double sy0 = (0.5 - cy[0] * 0.5) * (double)RES_H;
        double sx1 = (cx[1] * 0.5 + 0.5) * (double)RES_W;
        double sy1 = (0.5 - cy[1] * 0.5) * (double)RES_H;
        double sx2 = (cx[2] * 0.5 + 0.5) * (double)RES_W;
        double sy2 = (0.5 - cy[2] * 0.5) * (double)RES_H;
        if (fmax2(sx0, fmax2(sx1, sx2)) < 0.0 || fmin2(sx0, fmin2(sx1, sx2)) >= (double)RES_W ||
            fmax2(sy0, fmax2(sy1, sy2)) < 0.0 || fmin2(sy0, fmin2(sy1, sy2)) >= (double)RES_H) {
            b->st[1]++;
            continue;
        }
        int64_t ix0 = ri64(sx0 * (double)SUBPIX_SCALE);
        int64_t iy0 = ri64(sy0 * (double)SUBPIX_SCALE);
        int64_t ix1 = ri64(sx1 * (double)SUBPIX_SCALE);
        int64_t iy1 = ri64(sy1 * (double)SUBPIX_SCALE);
        int64_t ix2 = ri64(sx2 * (double)SUBPIX_SCALE);
        int64_t iy2 = ri64(sy2 * (double)SUBPIX_SCALE);
        int64_t area2 = edge_fn(ix0, iy0, ix1, iy1, ix2, iy2);
        if (area2 <= 0) {
            b->st[1]++;
            continue;
        }
        double zmin = fmin2(cz[0], fmin2(cz[1], cz[2]));
        double zmax = fmax2(cz[0], fmax2(cz[1], cz[2]));
        if (zmax < 0.0 || zmin >= 1.0) {
            b->st[1]++;
            continue;
        }
        int min_x = ci((int)(fmin2(sx0, fmin2(sx1, sx2))), 0, RES_W - 1);
        int max_x = ci((int)(fmax2(sx0, fmax2(sx1, sx2))), 0, RES_W - 1);
        int min_y = ci((int)(fmin2(sy0, fmin2(sy1, sy2))), 0, RES_H - 1);
        int max_y = ci((int)(fmax2(sy0, fmax2(sy1, sy2))), 0, RES_H - 1);
        int tx0 = min_x / TILE_SZ;
        int tx1 = max_x / TILE_SZ;
        int ty0 = min_y / TILE_SZ;
        int ty1 = max_y / TILE_SZ;

        double *sd = &b->scr[i * SCR_STRIDE];
        sd[0] = 1.0 / (double)area2;
        sd[1] = zmin;
        sd[2] = cz[0]; sd[3] = cz[1]; sd[4] = cz[2];
        sd[5] = cw[0]; sd[6] = cw[1]; sd[7] = cw[2];
        sd[8] = td[18] * cw[0];  sd[9] = td[19] * cw[0];
        sd[10] = td[20] * cw[1]; sd[11] = td[21] * cw[1];
        sd[12] = td[22] * cw[2]; sd[13] = td[23] * cw[2];
        sd[14] = td[9] * cw[0];  sd[15] = td[10] * cw[0]; sd[16] = td[11] * cw[0];
        sd[17] = td[12] * cw[1]; sd[18] = td[13] * cw[1]; sd[19] = td[14] * cw[1];
        sd[20] = td[15] * cw[2]; sd[21] = td[16] * cw[2]; sd[22] = td[17] * cw[2];
        sd[23] = td[24]; sd[24] = td[25]; sd[25] = td[26]; sd[26] = td[27];
        sd[27] = 0.0; sd[28] = 0.0; sd[29] = 0.0; sd[30] = 0.0; sd[31] = 0.0;

        int64_t *si = &b->scri[i * 10];
        si[0] = ix0; si[1] = iy0;
        si[2] = ix1; si[3] = iy1;
        si[4] = ix2; si[5] = iy2;
        si[6] = top_left_bias(ix1, iy1, ix2, iy2);
        si[7] = top_left_bias(ix2, iy2, ix0, iy0);
        si[8] = top_left_bias(ix0, iy0, ix1, iy1);
        si[9] = area2;

        b->st[0]++;
        for (int ty = ty0; ty <= ty1; ty++) {
            for (int tx = tx0; tx <= tx1; tx++) {
                int tid = ty * NTX + tx;
                int c = b->tcnt[tid];
                if (c < MAX_TILE_TRIS) {
                    b->tbins[tid * MAX_TILE_TRIS + c] = i;
                    b->tcnt[tid] = c + 1;
                    b->st[2]++;
                }
            }
        }
    }
}

static inline int shade_pixel(const double *sd, double l0, double l1, double l2,
                              Vec3 ldir, Vec3 hdir) {
    double inv_w = l0 * sd[5] + l1 * sd[6] + l2 * sd[7];
    double w = 1.0 / inv_w;
    double u = (l0 * sd[8] + l1 * sd[10] + l2 * sd[12]) * w;
    double v = (l0 * sd[9] + l1 * sd[11] + l2 * sd[13]) * w;
    double nx = (l0 * sd[14] + l1 * sd[17] + l2 * sd[20]) * w;
    double ny = (l0 * sd[15] + l1 * sd[18] + l2 * sd[21]) * w;
    double nz = (l0 * sd[16] + l1 * sd[19] + l2 * sd[22]) * w;
    Vec3 n = vnorm(v3(nx, ny, nz));

    int iu = (int)ri64(u * 2.0 + 1000.0);
    int iv = (int)ri64(v * 2.0 + 1000.0);
    double chk = (((iu + iv) & 1) == 0) ? 1.0 : 0.78;
    double ndl = fmax2(0.0, vdot(n, ldir));
    double ndh = fmax2(0.0, vdot(n, hdir));
    double sp2 = ndh * ndh;
    double sp8 = sp2 * sp2 * sp2 * sp2;
    double spec = sp8 * sp8 * sd[26];
    double amb = 0.16 + 0.10 * (n.y * 0.5 + 0.5);
    double fog = cf((w - 6.0) / 26.0, 0.0, 0.72);
    double r = (sd[23] * chk * (amb + 0.85 * ndl) + spec) * (1.0 - fog) + 0.14 * fog;
    double g = (sd[24] * chk * (amb + 0.85 * ndl) + spec) * (1.0 - fog) + 0.19 * fog;
    double bl = (sd[25] * chk * (amb + 0.85 * ndl) + spec) * (1.0 - fog) + 0.28 * fog;
    return (q8(r) << 16) | (q8(g) << 8) | q8(bl);
}

static void raster_tile(int tid, Vec3 ldir, Vec3 hdir, RastBuf *b) {
    int tx = tid % NTX;
    int ty = tid / NTX;
    int bx = tx * TILE_SZ;
    int by = ty * TILE_SZ;
    int cnt = b->tcnt[tid];

    for (int ly = 0; ly < TILE_SZ; ly++) {
        double grad = (double)(by + ly) / (double)RES_H;
        int bg = (q8(0.10 + 0.10 * grad) << 16) | (q8(0.14 + 0.12 * grad) << 8) |
                 q8(0.24 + 0.14 * grad);
        for (int lx = 0; lx < TILE_SZ; lx++) {
            int lp = ly * TILE_SZ + lx;
            b->tz[lp] = 1.0;
            b->tcol[lp] = bg;
        }
    }

    if (cnt > 0) {
        b->st[3]++;
        b->qz[0] = 1.0; b->qz[1] = 1.0; b->qz[2] = 1.0; b->qz[3] = 1.0;
        double tile_maxz = 1.0;

        for (int bi = 0; bi < cnt; bi++) {
            int ti = b->tbins[tid * MAX_TILE_TRIS + bi];
            const double *sd = &b->scr[ti * SCR_STRIDE];
            const int64_t *si = &b->scri[ti * 10];
            double tri_minz = sd[1];

            /* Level-2 Hi-Z rejection (8x8 tile). */
            if (tri_minz >= tile_maxz) {
                b->st[4]++;
                continue;
            }

            int64_t ix0 = si[0], iy0 = si[1];
            int64_t ix1 = si[2], iy1 = si[3];
            int64_t ix2 = si[4], iy2 = si[5];
            int64_t b0 = si[6], b1 = si[7], b2 = si[8];
            int64_t dx0 = (iy1 - iy2) * SUBPIX_SCALE;
            int64_t dy0 = (ix2 - ix1) * SUBPIX_SCALE;
            int64_t dx1 = (iy2 - iy0) * SUBPIX_SCALE;
            int64_t dy1 = (ix0 - ix2) * SUBPIX_SCALE;
            int64_t dx2 = (iy0 - iy1) * SUBPIX_SCALE;
            int64_t dy2 = (ix1 - ix0) * SUBPIX_SCALE;
            double inv_area = sd[0];
            int tile_dirty = 0;

            for (int q = 0; q < 4; q++) {
                int qx = (q & 1) * 4;
                int qy = (q >> 1) * 4;

                /* Level-1 Hi-Z rejection (4x4 sub-block). */
                if (tri_minz >= b->qz[q]) {
                    b->st[5]++;
                    continue;
                }

                int64_t px0 = (int64_t)(bx + qx) * SUBPIX_SCALE + (SUBPIX_SCALE / 2);
                int64_t py0 = (int64_t)(by + qy) * SUBPIX_SCALE + (SUBPIX_SCALE / 2);
                int64_t e0_base = edge_fn(ix1, iy1, ix2, iy2, px0, py0) + b0;
                int64_t e1_base = edge_fn(ix2, iy2, ix0, iy0, px0, py0) + b1;
                int64_t e2_base = edge_fn(ix0, iy0, ix1, iy1, px0, py0) + b2;

                /* 4x4 block trivial reject using reject-corner offsets. */
                int64_t m0 = (dx0 > 0 ? 3 * dx0 : 0) + (dy0 > 0 ? 3 * dy0 : 0);
                int64_t m1 = (dx1 > 0 ? 3 * dx1 : 0) + (dy1 > 0 ? 3 * dy1 : 0);
                int64_t m2 = (dx2 > 0 ? 3 * dx2 : 0) + (dy2 > 0 ? 3 * dy2 : 0);
                if (e0_base + m0 < 0 || e1_base + m1 < 0 || e2_base + m2 < 0) {
                    b->st[6]++;
                    continue;
                }

                int q_dirty = 0;
                int64_t e0_row = e0_base, e1_row = e1_base, e2_row = e2_base;
                for (int sy = 0; sy < 4; sy++) {
                    int64_t e0 = e0_row, e1 = e1_row, e2 = e2_row;
                    int row_off = (qy + sy) * TILE_SZ + qx;
                    for (int sx = 0; sx < 4; sx++) {
                        if (e0 >= 0 && e1 >= 0 && e2 >= 0) {
                            b->st[7]++;
                            int lp = row_off + sx;
                            double l0 = (double)(e0 - b0) * inv_area;
                            double l1 = (double)(e1 - b1) * inv_area;
                            double l2 = 1.0 - l0 - l1;
                            double z = l0 * sd[2] + l1 * sd[3] + l2 * sd[4];
                            if (z < b->tz[lp]) {
                                b->tz[lp] = z;
                                b->tcol[lp] = shade_pixel(sd, l0, l1, l2, ldir, hdir);
                                b->st[9]++;
                                q_dirty = 1;
                            } else {
                                b->st[8]++;
                            }
                        }
                        e0 += dx0;
                        e1 += dx1;
                        e2 += dx2;
                    }
                    e0_row += dy0;
                    e1_row += dy1;
                    e2_row += dy2;
                }

                if (q_dirty) {
                    double mx = 0.0;
                    for (int sy = 0; sy < 4; sy++) {
                        int row_off = (qy + sy) * TILE_SZ + qx;
                        for (int sx = 0; sx < 4; sx++) {
                            double zv = b->tz[row_off + sx];
                            if (zv > mx) mx = zv;
                        }
                    }
                    b->qz[q] = mx;
                    tile_dirty = 1;
                }
            }

            if (tile_dirty) {
                tile_maxz = fmax2(fmax2(b->qz[0], b->qz[1]), fmax2(b->qz[2], b->qz[3]));
            }
        }
    }

    int64_t tacc = 0;
    double tzs = 0.0;
    for (int ly = 0; ly < TILE_SZ; ly++) {
        int row = (by + ly) * RES_W + bx;
        for (int lx = 0; lx < TILE_SZ; lx++) {
            int lp = ly * TILE_SZ + lx;
            int rgb = b->tcol[lp];
            b->fb[row + lx] = rgb;
            tacc += (int64_t)rgb;
            tzs += b->tz[lp];
        }
    }
    b->zsum += tzs;
    b->th = fnv64_step(b->th, tacc);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = 6 * scale;
    Scene *sc = (Scene *)calloc(1, sizeof(Scene));
    RastBuf *b = (RastBuf *)calloc(1, sizeof(RastBuf));
    build_scene(sc);
    Vec3 ldir = vnorm(v3(0.55, 0.85, 0.45));
    Vec3 hdir = vnorm(vadd(ldir, v3(0.0, 0.25, 0.96)));
    b->fbh = 14695981039346656037ULL;
    b->th = 14695981039346656037ULL;

    for (int f = 0; f < frames; f++) {
        setup_and_bin(sc, f, b);
        for (int tid = 0; tid < N_TILES; tid++) {
            raster_tile(tid, ldir, hdir, b);
        }
        for (int p = 0; p < N_PIX; p++) {
            b->fbh = fnv64_step(b->fbh, (int64_t)b->fb[p]);
        }
    }

    printf("render_tile_bary_zbuf_rast scale=%d res=%dx%d tile=%dx%d frames=%d tris=%d\n",
           scale, RES_W, RES_H, TILE_SZ, TILE_SZ, frames, sc->n_tris);
    printf("stats vis_tris=%lld culled_tris=%lld binned_refs=%lld active_tiles=%lld hiz_tile_rej=%lld hiz_blk_rej=%lld edge_blk_rej=%lld\n",
           (long long)b->st[0], (long long)b->st[1], (long long)b->st[2], (long long)b->st[3],
           (long long)b->st[4], (long long)b->st[5], (long long)b->st[6]);
    printf("pixels inside=%lld early_z_rej=%lld shaded=%lld\n",
           (long long)b->st[7], (long long)b->st[8], (long long)b->st[9]);
    printf("result z_sum_e4=%lld fb_fnv64=%016llx tile_fnv64=%016llx\n",
           (long long)ri64(b->zsum * 10000.0), (unsigned long long)b->fbh, (unsigned long long)b->th);

    free(sc);
    free(b);
    return 0;
}
