/*
 * Multi-Cascade Shadow Map (3-Cascade CSM 3x3 PCF) + Tiled G-Buffer Rasterizer
 * with Tangent-Space Normal Mapping & Specular IBL Approximation (C99 Reference).
 *
 * Bit-exact counterpart to `render_raster_deferred_csm.zed`:
 * - Fixed-seed deterministic procedural 3D scene (7 meshes, 428 triangles, TBN + UV).
 * - Pass 1: 3-cascade orthographic shadow maps (3 x 128x128) with texel snapping.
 * - Pass 2: 192x192 8x8 tiled G-buffer rasterizer with Early-Z & tangent-space normal mapping.
 * - Pass 3: Deferred Cook-Torrance GGX + 3x3 PCF CSM + split-sum Specular IBL + ACES tone map.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    RES_W = 192,
    RES_H = 192,
    N_PIX = 36864,
    TILE_SZ = 8,
    NTX = 24,
    NTY = 24,
    N_TILES = 576,
    MAX_TILE_TRIS = 64,
    CSM_RES = 128,
    CSM_PIX = 16384,
    CSM_TOTAL = 49152,
    N_CASCADES = 3,
    MAX_TRIS = 512,
    TSTRIDE = 58,
    GB_STRIDE = 12,
    ST_BASE = 37440,
    BINS_LEN = 37460
};

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double *pos;
    double *nrm;
    double *tan;
    double *uv;
    int64_t *idx;
    int64_t n_verts;
    int64_t n_tris;
    double mat[8];
} Mesh;

typedef struct {
    double lvp[48];
    double splits[3];
    Vec3 ldir;
    Vec3 cam;
} LightCtx;

typedef struct {
    int64_t fb[N_PIX];
    double csm[CSM_TOTAL];
    double zbuf[N_PIX];
    double gbuf[N_PIX * GB_STRIDE];
    double tbuf[MAX_TRIS * TSTRIDE];
    int64_t bins[BINS_LEN];
} RState;

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static double vdot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static double clamp_f(double v, double lo, double hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static int64_t clamp_i(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static double min_f(double a, double b) {
    return a < b ? a : b;
}

static double max_f(double a, double b) {
    return a > b ? a : b;
}

static double edge_fn(double ax, double ay, double bx, double by, double px, double py) {
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax);
}

static Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) {
        return v3(0.0, 1.0, 0.0);
    }
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static int64_t xorshift32(int64_t s) {
    int64_t x1 = (s ^ ((s << 13) & 4294967295LL)) & 4294967295LL;
    int64_t x2 = x1 ^ (x1 >> 17);
    return (x2 ^ ((x2 << 5) & 4294967295LL)) & 4294967295LL;
}

static double prng_f(int64_t s) {
    return (double)s / 2147483647.5 - 1.0;
}

static void fnv_u24(int64_t *hi, int64_t *lo, int64_t v) {
    for (int k = 0; k < 3; k++) {
        int64_t b = (v >> ((2 - k) * 8)) & 255LL;
        int64_t x = (*lo) ^ b;
        int64_t nh = ((*hi) * 435LL + ((x * 435LL) >> 32) + (x & 16777215LL) * 256LL) & 4294967295LL;
        *hi = nh;
        *lo = (x * 435LL) & 4294967295LL;
    }
}

/* Deterministic degree-11 polynomial sine (zero libm transcendental drift). */
static double poly_sin(double x_in) {
    const double pi = 3.14159265358979323846;
    const double hp = 1.57079632679489661923;
    const double tau = 6.28318530717958647692;
    double x = x_in;
    while (x > pi || x < 0.0 - pi) {
        x = (x > pi) ? (x - tau) : (x + tau);
    }
    double xf = (x > hp) ? (pi - x) : ((x < 0.0 - hp) ? (0.0 - pi - x) : x);
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static double pcos(double x) {
    return poly_sin(x + 1.57079632679489661923);
}

static void mat4_mul(const double *a, const double *b, double *out) {
    for (int idx = 0; idx < 16; idx++) {
        int r = (idx / 4) * 4;
        int c = idx % 4;
        out[idx] = a[r] * b[c] + a[r + 1] * b[4 + c] + a[r + 2] * b[8 + c] + a[r + 3] * b[12 + c];
    }
}

static Vec3 mat4_pt(const double *m, Vec3 p) {
    return v3(
        m[0] * p.x + m[1] * p.y + m[2] * p.z + m[3],
        m[4] * p.x + m[5] * p.y + m[6] * p.z + m[7],
        m[8] * p.x + m[9] * p.y + m[10] * p.z + m[11]
    );
}

static Vec3 mat4_dir(const double *m, Vec3 d) {
    return v3(
        m[0] * d.x + m[1] * d.y + m[2] * d.z,
        m[4] * d.x + m[5] * d.y + m[6] * d.z,
        m[8] * d.x + m[9] * d.y + m[10] * d.z
    );
}

static void mat4_model(const double *xf, double *m) {
    double cx = pcos(xf[3]);
    double snx = poly_sin(xf[3]);
    double cy = pcos(xf[4]);
    double sny = poly_sin(xf[4]);
    double sx = xf[5];
    double sy = xf[6];
    double sz = xf[7];
    m[0] = cy * sx;
    m[1] = sny * snx * sy;
    m[2] = sny * cx * sz;
    m[3] = xf[0];
    m[4] = 0.0;
    m[5] = cx * sy;
    m[6] = (0.0 - snx) * sz;
    m[7] = xf[1];
    m[8] = (0.0 - sny) * sx;
    m[9] = cy * snx * sy;
    m[10] = cy * cx * sz;
    m[11] = xf[2];
    m[12] = 0.0;
    m[13] = 0.0;
    m[14] = 0.0;
    m[15] = 1.0;
}

static void mat4_look_at(Vec3 eye, Vec3 tgt, double *m) {
    Vec3 f = vnorm(v3(tgt.x - eye.x, tgt.y - eye.y, tgt.z - eye.z));
    Vec3 up = (fabs(f.y) > 0.98) ? v3(0.0, 0.0, 1.0) : v3(0.0, 1.0, 0.0);
    Vec3 r = vnorm(vcross(f, up));
    Vec3 u = vcross(r, f);
    m[0] = r.x;
    m[1] = r.y;
    m[2] = r.z;
    m[3] = 0.0 - vdot(r, eye);
    m[4] = u.x;
    m[5] = u.y;
    m[6] = u.z;
    m[7] = 0.0 - vdot(u, eye);
    m[8] = 0.0 - f.x;
    m[9] = 0.0 - f.y;
    m[10] = 0.0 - f.z;
    m[11] = vdot(f, eye);
    m[12] = 0.0;
    m[13] = 0.0;
    m[14] = 0.0;
    m[15] = 1.0;
}

static Vec3 make_tangent(Vec3 n) {
    Vec3 ref = (fabs(n.y) < 0.9) ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    return vnorm(vcross(ref, n));
}

static Mesh alloc_mesh(int64_t nv, int64_t nt, const double *mat) {
    Mesh me;
    me.pos = (double *)malloc((size_t)(nv * 3) * sizeof(double));
    me.nrm = (double *)malloc((size_t)(nv * 3) * sizeof(double));
    me.tan = (double *)malloc((size_t)(nv * 3) * sizeof(double));
    me.uv = (double *)malloc((size_t)(nv * 2) * sizeof(double));
    me.idx = (int64_t *)malloc((size_t)(nt * 3) * sizeof(int64_t));
    me.n_verts = nv;
    me.n_tris = nt;
    for (int i = 0; i < 8; i++) {
        me.mat[i] = mat[i];
    }
    return me;
}

static void free_mesh(Mesh *me) {
    free(me->pos);
    free(me->nrm);
    free(me->tan);
    free(me->uv);
    free(me->idx);
}

static Mesh build_terrain(int64_t grid, double half_ext, int64_t seed0, const double *mat) {
    int64_t side = grid + 1;
    int64_t nv = side * side;
    int64_t nt = grid * grid * 2;
    Mesh me = alloc_mesh(nv, nt, mat);
    double *hts = (double *)malloc((size_t)nv * sizeof(double));
    int64_t s = seed0;
    for (int64_t gz = 0; gz < side; gz++) {
        for (int64_t gx = 0; gx < side; gx++) {
            s = xorshift32(s);
            double u = (double)gx / (double)grid;
            double v = (double)gz / (double)grid;
            double wx = (u * 2.0 - 1.0) * half_ext;
            double wz = (v * 2.0 - 1.0) * half_ext;
            double h = 0.22 * poly_sin(wx * 0.45) * pcos(wz * 0.40) + 0.08 * prng_f(s);
            hts[gz * side + gx] = h;
            int64_t vi = gz * side + gx;
            me.pos[vi * 3] = wx;
            me.pos[vi * 3 + 1] = h;
            me.pos[vi * 3 + 2] = wz;
            me.uv[vi * 2] = u * 8.0;
            me.uv[vi * 2 + 1] = v * 8.0;
        }
    }
    double step = (2.0 * half_ext) / (double)grid;
    for (int64_t gz = 0; gz < side; gz++) {
        for (int64_t gx = 0; gx < side; gx++) {
            int64_t xm = gx > 0 ? gx - 1 : 0;
            int64_t xp = gx < grid ? gx + 1 : grid;
            int64_t zm = gz > 0 ? gz - 1 : 0;
            int64_t zp = gz < grid ? gz + 1 : grid;
            double dhdx = (hts[gz * side + xp] - hts[gz * side + xm]) / (step * (double)(xp - xm));
            double dhdz = (hts[zp * side + gx] - hts[zm * side + gx]) / (step * (double)(zp - zm));
            Vec3 n = vnorm(v3(0.0 - dhdx, 1.0, 0.0 - dhdz));
            Vec3 t = vnorm(v3(1.0, dhdx, 0.0));
            int64_t vi = gz * side + gx;
            me.nrm[vi * 3] = n.x;
            me.nrm[vi * 3 + 1] = n.y;
            me.nrm[vi * 3 + 2] = n.z;
            me.tan[vi * 3] = t.x;
            me.tan[vi * 3 + 1] = t.y;
            me.tan[vi * 3 + 2] = t.z;
        }
    }
    int64_t ti = 0;
    for (int64_t gz = 0; gz < grid; gz++) {
        for (int64_t gx = 0; gx < grid; gx++) {
            int64_t i00 = gz * side + gx;
            int64_t i10 = i00 + 1;
            int64_t i01 = i00 + side;
            int64_t i11 = i01 + 1;
            me.idx[ti * 3] = i00;
            me.idx[ti * 3 + 1] = i01;
            me.idx[ti * 3 + 2] = i11;
            ti++;
            me.idx[ti * 3] = i00;
            me.idx[ti * 3 + 1] = i11;
            me.idx[ti * 3 + 2] = i10;
            ti++;
        }
    }
    free(hts);
    return me;
}

static Mesh build_cube(const double *mat) {
    static const double nf[18] = {
        0.0, 0.0, 1.0,  0.0, 0.0, -1.0, 1.0, 0.0, 0.0,
        -1.0, 0.0, 0.0, 0.0, 1.0, 0.0,  0.0, -1.0, 0.0
    };
    static const double tf[24] = {
        1.0, 0.0, 1.0, 0.0,  -1.0, 0.0, 1.0, 0.0,  0.0, -1.0, 1.0, 0.0,
        0.0, 1.0, 1.0, 0.0,  1.0, 0.0, 0.0, -1.0,  1.0, 0.0, 0.0, 1.0
    };
    Mesh me = alloc_mesh(24, 12, mat);
    for (int f = 0; f < 6; f++) {
        Vec3 n = v3(nf[f * 3], nf[f * 3 + 1], nf[f * 3 + 2]);
        int bv = f * 4;
        double cx = n.x * 0.5;
        double cy = n.y * 0.5;
        double cz = n.z * 0.5;
        double hx = tf[bv] * 0.5;
        double hz = tf[bv + 1] * 0.5;
        double ky = tf[bv + 2] * 0.5;
        double kz = tf[bv + 3] * 0.5;
        Vec3 pts[4] = {
            v3(cx - hx, cy - ky, cz - hz - kz),
            v3(cx + hx, cy - ky, cz + hz - kz),
            v3(cx + hx, cy + ky, cz + hz + kz),
            v3(cx - hx, cy + ky, cz - hz + kz)
        };
        Vec3 tg = vnorm(v3(pts[1].x - pts[0].x, pts[1].y - pts[0].y, pts[1].z - pts[0].z));
        double us[4] = {0.0, 2.0, 2.0, 0.0};
        double vs[4] = {0.0, 0.0, 2.0, 2.0};
        for (int k = 0; k < 4; k++) {
            int vi = bv + k;
            me.pos[vi * 3] = pts[k].x;
            me.pos[vi * 3 + 1] = pts[k].y;
            me.pos[vi * 3 + 2] = pts[k].z;
            me.nrm[vi * 3] = n.x;
            me.nrm[vi * 3 + 1] = n.y;
            me.nrm[vi * 3 + 2] = n.z;
            me.tan[vi * 3] = tg.x;
            me.tan[vi * 3 + 1] = tg.y;
            me.tan[vi * 3 + 2] = tg.z;
            me.uv[vi * 2] = us[k];
            me.uv[vi * 2 + 1] = vs[k];
        }
        int bi = f * 6;
        me.idx[bi] = bv;
        me.idx[bi + 1] = bv + 1;
        me.idx[bi + 2] = bv + 2;
        me.idx[bi + 3] = bv;
        me.idx[bi + 4] = bv + 2;
        me.idx[bi + 5] = bv + 3;
    }
    return me;
}

static Mesh build_ico(const double *mat) {
    const double phi = 1.6180339887498949;
    const double raw[36] = {
        -1.0, phi, 0.0,  1.0, phi, 0.0,  -1.0, -phi, 0.0,  1.0, -phi, 0.0,
        0.0, -1.0, phi,  0.0, 1.0, phi,  0.0, -1.0, -phi,  0.0, 1.0, -phi,
        phi, 0.0, -1.0,  phi, 0.0, 1.0,  -phi, 0.0, -1.0,  -phi, 0.0, 1.0
    };
    static const int faces[60] = {
        0, 11, 5,  0, 5, 1,   0, 1, 7,   0, 7, 10,  0, 10, 11,
        1, 5, 9,   5, 11, 4,  11, 10, 2, 10, 7, 6,  7, 1, 8,
        3, 9, 4,   3, 4, 2,   3, 2, 6,   3, 6, 8,   3, 8, 9,
        4, 9, 5,   2, 4, 11,  6, 2, 10,  8, 6, 7,   9, 8, 1
    };
    Vec3 base[12];
    for (int i = 0; i < 12; i++) {
        base[i] = vnorm(v3(raw[i * 3], raw[i * 3 + 1], raw[i * 3 + 2]));
    }
    Mesh me = alloc_mesh(240, 80, mat);
    int vi = 0;
    int ti = 0;
    for (int f = 0; f < 20; f++) {
        Vec3 a = base[faces[f * 3]];
        Vec3 b = base[faces[f * 3 + 1]];
        Vec3 c = base[faces[f * 3 + 2]];
        Vec3 ab = vnorm(v3(a.x + b.x, a.y + b.y, a.z + b.z));
        Vec3 bc = vnorm(v3(b.x + c.x, b.y + c.y, b.z + c.z));
        Vec3 ca = vnorm(v3(c.x + a.x, c.y + a.y, c.z + a.z));
        Vec3 sub[12] = {a, ab, ca, b, bc, ab, c, ca, bc, ab, bc, ca};
        for (int s = 0; s < 4; s++) {
            for (int k = 0; k < 3; k++) {
                Vec3 p = sub[s * 3 + k];
                Vec3 tg = make_tangent(p);
                me.pos[vi * 3] = p.x;
                me.pos[vi * 3 + 1] = p.y;
                me.pos[vi * 3 + 2] = p.z;
                me.nrm[vi * 3] = p.x;
                me.nrm[vi * 3 + 1] = p.y;
                me.nrm[vi * 3 + 2] = p.z;
                me.tan[vi * 3] = tg.x;
                me.tan[vi * 3 + 1] = tg.y;
                me.tan[vi * 3 + 2] = tg.z;
                me.uv[vi * 2] = (p.x * 0.5 + 0.5) * 3.0;
                me.uv[vi * 2 + 1] = (p.y * 0.5 + 0.5) * 3.0;
                me.idx[ti * 3 + k] = vi;
                vi++;
            }
            ti++;
        }
    }
    return me;
}

static Mesh build_pillar(int64_t segs, const double *mat) {
    int64_t nv = segs * 4;
    int64_t nt = segs * 2;
    Mesh me = alloc_mesh(nv, nt, mat);
    const double tau = 6.28318530717958647692;
    for (int64_t i = 0; i < segs; i++) {
        double a0 = (double)i * tau / (double)segs;
        double a1 = (double)(i + 1) * tau / (double)segs;
        double c0 = pcos(a0);
        double s0 = poly_sin(a0);
        double c1 = pcos(a1);
        double s1 = poly_sin(a1);
        Vec3 pts[4] = {
            v3(c0 * 0.55, -1.0, s0 * 0.55),
            v3(c1 * 0.55, -1.0, s1 * 0.55),
            v3(c1 * 0.45, 1.0, s1 * 0.45),
            v3(c0 * 0.45, 1.0, s0 * 0.45)
        };
        Vec3 ns[4] = {
            vnorm(v3(c0, 0.05, s0)),
            vnorm(v3(c1, 0.05, s1)),
            vnorm(v3(c1, 0.05, s1)),
            vnorm(v3(c0, 0.05, s0))
        };
        Vec3 ts[4] = {
            vnorm(v3(0.0 - s0, 0.0, c0)),
            vnorm(v3(0.0 - s1, 0.0, c1)),
            vnorm(v3(0.0 - s1, 0.0, c1)),
            vnorm(v3(0.0 - s0, 0.0, c0))
        };
        double u0 = (double)i / (double)segs * 4.0;
        double u1 = (double)(i + 1) / (double)segs * 4.0;
        double us[4] = {u0, u1, u1, u0};
        double vs[4] = {0.0, 0.0, 3.0, 3.0};
        int64_t bv = i * 4;
        for (int k = 0; k < 4; k++) {
            int64_t vi = bv + k;
            me.pos[vi * 3] = pts[k].x;
            me.pos[vi * 3 + 1] = pts[k].y;
            me.pos[vi * 3 + 2] = pts[k].z;
            me.nrm[vi * 3] = ns[k].x;
            me.nrm[vi * 3 + 1] = ns[k].y;
            me.nrm[vi * 3 + 2] = ns[k].z;
            me.tan[vi * 3] = ts[k].x;
            me.tan[vi * 3 + 1] = ts[k].y;
            me.tan[vi * 3 + 2] = ts[k].z;
            me.uv[vi * 2] = us[k];
            me.uv[vi * 2 + 1] = vs[k];
        }
        int64_t bi = i * 6;
        me.idx[bi] = bv;
        me.idx[bi + 1] = bv + 1;
        me.idx[bi + 2] = bv + 2;
        me.idx[bi + 3] = bv;
        me.idx[bi + 4] = bv + 2;
        me.idx[bi + 5] = bv + 3;
    }
    return me;
}

static void build_cascade_lvp(Vec3 ldir, Vec3 focus, double half_ext, double *out) {
    Vec3 eye = v3(focus.x + ldir.x * 16.0, focus.y + ldir.y * 16.0, focus.z + ldir.z * 16.0);
    double lv[16];
    mat4_look_at(eye, focus, lv);
    /* Texel-space snapping in light view space to prevent shadow edge swimming. */
    double texel = (2.0 * half_ext) / (double)CSM_RES;
    lv[3] = floor(lv[3] / texel) * texel;
    lv[7] = floor(lv[7] / texel) * texel;
    double inv_h = 1.0 / half_ext;
    double ortho[16] = {
        inv_h, 0.0, 0.0, 0.0,
        0.0, inv_h, 0.0, 0.0,
        0.0, 0.0, (0.0 - 1.0) / 32.0, (0.0 - 0.5) / 32.0,
        0.0, 0.0, 0.0, 1.0
    };
    mat4_mul(ortho, lv, out);
}

static void submit_csm_mesh(RState *st, const Mesh *me, const double *lvp, const double *xf, int cidx) {
    double md[16];
    double lmvp[16];
    mat4_model(xf, md);
    mat4_mul(lvp, md, lmvp);
    int64_t base_off = (int64_t)cidx * CSM_PIX;
    int64_t stat_idx = ST_BASE + 1 + cidx;
    for (int64_t t = 0; t < me->n_tris; t++) {
        int64_t i0 = me->idx[t * 3];
        int64_t i1 = me->idx[t * 3 + 1];
        int64_t i2 = me->idx[t * 3 + 2];
        Vec3 c0 = mat4_pt(lmvp, v3(me->pos[i0 * 3], me->pos[i0 * 3 + 1], me->pos[i0 * 3 + 2]));
        Vec3 c1 = mat4_pt(lmvp, v3(me->pos[i1 * 3], me->pos[i1 * 3 + 1], me->pos[i1 * 3 + 2]));
        Vec3 c2 = mat4_pt(lmvp, v3(me->pos[i2 * 3], me->pos[i2 * 3 + 1], me->pos[i2 * 3 + 2]));
        double ax0 = (c0.x * 0.5 + 0.5) * (double)CSM_RES;
        double ay0 = (0.5 - c0.y * 0.5) * (double)CSM_RES;
        double ax1 = (c1.x * 0.5 + 0.5) * (double)CSM_RES;
        double ay1 = (0.5 - c1.y * 0.5) * (double)CSM_RES;
        double ax2 = (c2.x * 0.5 + 0.5) * (double)CSM_RES;
        double ay2 = (0.5 - c2.y * 0.5) * (double)CSM_RES;
        double a_raw = edge_fn(ax0, ay0, ax2, ay2, ax1, ay1);
        if (a_raw > 1.0e-6 || a_raw < 0.0 - 1.0e-6) {
            int flip = a_raw < 0.0;
            double bx1 = flip ? ax1 : ax2;
            double by1 = flip ? ay1 : ay2;
            double bz1 = flip ? c1.z : c2.z;
            double bx2 = flip ? ax2 : ax1;
            double by2 = flip ? ay2 : ay1;
            double bz2 = flip ? c2.z : c1.z;
            double inv_a = 1.0 / (flip ? (0.0 - a_raw) : a_raw);
            int64_t x0 = clamp_i((int64_t)floor(min_f(ax0, min_f(bx1, bx2))), 0, CSM_RES - 1);
            int64_t x1 = clamp_i((int64_t)floor(max_f(ax0, max_f(bx1, bx2))), 0, CSM_RES - 1);
            int64_t y0 = clamp_i((int64_t)floor(min_f(ay0, min_f(by1, by2))), 0, CSM_RES - 1);
            int64_t y1 = clamp_i((int64_t)floor(max_f(ay0, max_f(by1, by2))), 0, CSM_RES - 1);
            for (int64_t py = y0; py <= y1; py++) {
                double cy = (double)py + 0.5;
                for (int64_t px = x0; px <= x1; px++) {
                    double cx = (double)px + 0.5;
                    double e0 = edge_fn(bx1, by1, bx2, by2, cx, cy);
                    double e1 = edge_fn(bx2, by2, ax0, ay0, cx, cy);
                    double e2 = edge_fn(ax0, ay0, bx1, by1, cx, cy);
                    double z = (e0 * c0.z + e1 * bz1 + e2 * bz2) * inv_a;
                    int64_t pi = base_off + py * CSM_RES + px;
                    if (e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0 && z >= 0.0 && z <= 1.0 && z < st->csm[pi]) {
                        st->csm[pi] = z;
                        st->bins[stat_idx] += 1;
                    }
                }
            }
        }
    }
}

static int tile_reject(double ax, double ay, double bx, double by, double tx0, double ty0) {
    double cx = (by - ay < 0.0) ? (tx0 + (double)TILE_SZ) : tx0;
    double cy = (bx - ax > 0.0) ? (ty0 + (double)TILE_SZ) : ty0;
    return edge_fn(ax, ay, bx, by, cx, cy) < 0.0;
}

static void write_vtx(
    double *tb, int64_t o, double sx, double sy, double z, double iw,
    Vec3 wp, Vec3 wn, Vec3 wt, double u, double v, double zv
) {
    tb[o] = sx;
    tb[o + 1] = sy;
    tb[o + 2] = z;
    tb[o + 3] = iw;
    tb[o + 4] = wp.x * iw;
    tb[o + 5] = wp.y * iw;
    tb[o + 6] = wp.z * iw;
    tb[o + 7] = wn.x * iw;
    tb[o + 8] = wn.y * iw;
    tb[o + 9] = wn.z * iw;
    tb[o + 10] = wt.x * iw;
    tb[o + 11] = wt.y * iw;
    tb[o + 12] = wt.z * iw;
    tb[o + 13] = u * iw;
    tb[o + 14] = v * iw;
    tb[o + 15] = zv * iw;
}

static void submit_geom_mesh(
    RState *st, const Mesh *me, const double *view, const double *vp, const double *xf
) {
    double md[16];
    double mv[16];
    double mvp[16];
    mat4_model(xf, md);
    mat4_mul(view, md, mv);
    mat4_mul(vp, md, mvp);
    for (int64_t t = 0; t < me->n_tris; t++) {
        int64_t i0 = me->idx[t * 3];
        int64_t i1 = me->idx[t * 3 + 1];
        int64_t i2 = me->idx[t * 3 + 2];
        Vec3 p0 = v3(me->pos[i0 * 3], me->pos[i0 * 3 + 1], me->pos[i0 * 3 + 2]);
        Vec3 p1 = v3(me->pos[i1 * 3], me->pos[i1 * 3 + 1], me->pos[i1 * 3 + 2]);
        Vec3 p2 = v3(me->pos[i2 * 3], me->pos[i2 * 3 + 1], me->pos[i2 * 3 + 2]);
        double cw0 = mvp[12] * p0.x + mvp[13] * p0.y + mvp[14] * p0.z + mvp[15];
        double cw1 = mvp[12] * p1.x + mvp[13] * p1.y + mvp[14] * p1.z + mvp[15];
        double cw2 = mvp[12] * p2.x + mvp[13] * p2.y + mvp[14] * p2.z + mvp[15];
        if (cw0 <= 0.15 || cw1 <= 0.15 || cw2 <= 0.15) {
            st->bins[ST_BASE + 5] += 1;
            continue;
        }
        Vec3 c0 = mat4_pt(mvp, p0);
        Vec3 c1 = mat4_pt(mvp, p1);
        Vec3 c2 = mat4_pt(mvp, p2);
        double iw0 = 1.0 / cw0;
        double iw1 = 1.0 / cw1;
        double iw2 = 1.0 / cw2;
        double sx0 = (c0.x * iw0 * 0.5 + 0.5) * (double)RES_W;
        double sy0 = (0.5 - c0.y * iw0 * 0.5) * (double)RES_H;
        double sx1 = (c1.x * iw1 * 0.5 + 0.5) * (double)RES_W;
        double sy1 = (0.5 - c1.y * iw1 * 0.5) * (double)RES_H;
        double sx2 = (c2.x * iw2 * 0.5 + 0.5) * (double)RES_W;
        double sy2 = (0.5 - c2.y * iw2 * 0.5) * (double)RES_H;
        double area = edge_fn(sx0, sy0, sx2, sy2, sx1, sy1);
        int64_t ti = st->bins[ST_BASE];
        if (area <= 1.0e-5 || ti >= MAX_TRIS) {
            st->bins[ST_BASE + 5] += 1;
            continue;
        }
        int64_t x0 = clamp_i((int64_t)floor(min_f(sx0, min_f(sx1, sx2))), 0, RES_W - 1);
        int64_t x1 = clamp_i((int64_t)floor(max_f(sx0, max_f(sx1, sx2))), 0, RES_W - 1);
        int64_t y0 = clamp_i((int64_t)floor(min_f(sy0, min_f(sy1, sy2))), 0, RES_H - 1);
        int64_t y1 = clamp_i((int64_t)floor(max_f(sy0, max_f(sy1, sy2))), 0, RES_H - 1);
        if (x1 < x0 || y1 < y0) {
            st->bins[ST_BASE + 5] += 1;
            continue;
        }
        double zv0 = 0.0 - (mv[8] * p0.x + mv[9] * p0.y + mv[10] * p0.z + mv[11]);
        double zv1 = 0.0 - (mv[8] * p1.x + mv[9] * p1.y + mv[10] * p1.z + mv[11]);
        double zv2 = 0.0 - (mv[8] * p2.x + mv[9] * p2.y + mv[10] * p2.z + mv[11]);
        Vec3 wp0 = mat4_pt(md, p0);
        Vec3 wp1 = mat4_pt(md, p1);
        Vec3 wp2 = mat4_pt(md, p2);
        Vec3 wn0 = vnorm(mat4_dir(md, v3(me->nrm[i0 * 3], me->nrm[i0 * 3 + 1], me->nrm[i0 * 3 + 2])));
        Vec3 wn1 = vnorm(mat4_dir(md, v3(me->nrm[i1 * 3], me->nrm[i1 * 3 + 1], me->nrm[i1 * 3 + 2])));
        Vec3 wn2 = vnorm(mat4_dir(md, v3(me->nrm[i2 * 3], me->nrm[i2 * 3 + 1], me->nrm[i2 * 3 + 2])));
        Vec3 wt0 = vnorm(mat4_dir(md, v3(me->tan[i0 * 3], me->tan[i0 * 3 + 1], me->tan[i0 * 3 + 2])));
        Vec3 wt1 = vnorm(mat4_dir(md, v3(me->tan[i1 * 3], me->tan[i1 * 3 + 1], me->tan[i1 * 3 + 2])));
        Vec3 wt2 = vnorm(mat4_dir(md, v3(me->tan[i2 * 3], me->tan[i2 * 3 + 1], me->tan[i2 * 3 + 2])));
        int64_t o = ti * TSTRIDE;
        write_vtx(st->tbuf, o, sx0, sy0, c0.z * iw0 * 0.5 + 0.5, iw0, wp0, wn0, wt0,
                  me->uv[i0 * 2], me->uv[i0 * 2 + 1], zv0);
        write_vtx(st->tbuf, o + 16, sx2, sy2, c2.z * iw2 * 0.5 + 0.5, iw2, wp2, wn2, wt2,
                  me->uv[i2 * 2], me->uv[i2 * 2 + 1], zv2);
        write_vtx(st->tbuf, o + 32, sx1, sy1, c1.z * iw1 * 0.5 + 0.5, iw1, wp1, wn1, wt1,
                  me->uv[i1 * 2], me->uv[i1 * 2 + 1], zv1);
        for (int k = 0; k < 8; k++) {
            st->tbuf[o + 48 + k] = me->mat[k];
        }
        st->tbuf[o + 56] = 1.0 / area;
        st->tbuf[o + 57] = 0.0;
        st->bins[ST_BASE] = ti + 1;
        st->bins[ST_BASE + 4] += 1;
        int64_t tx0 = x0 / TILE_SZ;
        int64_t tx1 = x1 / TILE_SZ;
        int64_t ty0 = y0 / TILE_SZ;
        int64_t ty1 = y1 / TILE_SZ;
        for (int64_t ty = ty0; ty <= ty1; ty++) {
            double fy = (double)(ty * TILE_SZ);
            for (int64_t tx = tx0; tx <= tx1; tx++) {
                double fx = (double)(tx * TILE_SZ);
                if (!tile_reject(sx2, sy2, sx1, sy1, fx, fy) &&
                    !tile_reject(sx1, sy1, sx0, sy0, fx, fy) &&
                    !tile_reject(sx0, sy0, sx2, sy2, fx, fy)) {
                    int64_t tid = ty * NTX + tx;
                    int64_t cnt = st->bins[tid];
                    if (cnt < MAX_TILE_TRIS) {
                        st->bins[N_TILES + tid * MAX_TILE_TRIS + cnt] = ti;
                        st->bins[tid] = cnt + 1;
                        st->bins[ST_BASE + 6] += 1;
                    }
                }
            }
        }
    }
}

/* Procedural tangent-space normal map evaluation: returns tangent-space unit normal. */
static Vec3 sample_ts_normal(double u, double v, double freq, double bump, int pat) {
    double su = u * freq;
    double sv = v * freq;
    double dhdu = 0.0;
    double dhdv = 0.0;
    if (pat == 0) {
        /* Ashlar stone / brick bevel gradient */
        dhdu = pcos(su) * 0.65 + pcos(su * 2.0 + sv * 0.5) * 0.35;
        dhdv = pcos(sv) * 0.65 - poly_sin(sv * 2.0 - su * 0.5) * 0.35;
    } else if (pat == 1) {
        /* Micro-brushed anisotropic metallic ripple */
        dhdu = pcos(su * 2.5 + poly_sin(sv) * 0.6) * 0.85;
        dhdv = poly_sin(sv * 1.2) * 0.25;
    } else {
        /* Diamond quilted ceramic relief */
        double s1 = su + sv;
        double s2 = su - sv;
        dhdu = (pcos(s1) + pcos(s2)) * 0.55;
        dhdv = (pcos(s1) - pcos(s2)) * 0.55;
    }
    return vnorm(v3(0.0 - dhdu * bump, 0.0 - dhdv * bump, 1.0));
}

static void rast_tile_gbuffer(RState *st, int64_t tid) {
    int64_t cnt = st->bins[tid];
    int64_t px0 = (tid % NTX) * TILE_SZ;
    int64_t py0 = (tid / NTX) * TILE_SZ;
    for (int64_t k = 0; k < cnt; k++) {
        int64_t ti = st->bins[N_TILES + tid * MAX_TILE_TRIS + k];
        const double *t = &st->tbuf[ti * TSTRIDE];
        double x0 = t[0], y0 = t[1], z0 = t[2], iw0 = t[3];
        double x1 = t[16], y1 = t[17], z1 = t[18], iw1 = t[19];
        double x2 = t[32], y2 = t[33], z2 = t[34], iw2 = t[35];
        double inv_a = t[56];
        double ar = t[48], ag = t[49], ab = t[50];
        double met = t[51], rgh = t[52], freq = t[53], bump = t[54];
        int pat = (int)t[55];
        for (int64_t ly = 0; ly < TILE_SZ; ly++) {
            int64_t py = py0 + ly;
            double cy = (double)py + 0.5;
            for (int64_t lx = 0; lx < TILE_SZ; lx++) {
                int64_t px = px0 + lx;
                double cx = (double)px + 0.5;
                double e0 = edge_fn(x1, y1, x2, y2, cx, cy);
                double e1 = edge_fn(x2, y2, x0, y0, cx, cy);
                double e2 = edge_fn(x0, y0, x1, y1, cx, cy);
                if (e0 < 0.0 || e1 < 0.0 || e2 < 0.0) {
                    continue;
                }
                double w0 = e0 * inv_a;
                double w1 = e1 * inv_a;
                double w2 = e2 * inv_a;
                double z = w0 * z0 + w1 * z1 + w2 * z2;
                int64_t pi = py * RES_W + px;
                if (z < 0.0 || z > 1.0 || z >= st->zbuf[pi]) {
                    continue;
                }
                double iw = w0 * iw0 + w1 * iw1 + w2 * iw2;
                if (iw <= 1.0e-12) {
                    continue;
                }
                double w = 1.0 / iw;
                double wx = (w0 * t[4] + w1 * t[20] + w2 * t[36]) * w;
                double wy = (w0 * t[5] + w1 * t[21] + w2 * t[37]) * w;
                double wz = (w0 * t[6] + w1 * t[22] + w2 * t[38]) * w;
                Vec3 gn = vnorm(v3(
                    (w0 * t[7] + w1 * t[23] + w2 * t[39]) * w,
                    (w0 * t[8] + w1 * t[24] + w2 * t[40]) * w,
                    (w0 * t[9] + w1 * t[25] + w2 * t[41]) * w
                ));
                Vec3 gt_raw = v3(
                    (w0 * t[10] + w1 * t[26] + w2 * t[42]) * w,
                    (w0 * t[11] + w1 * t[27] + w2 * t[43]) * w,
                    (w0 * t[12] + w1 * t[28] + w2 * t[44]) * w
                );
                /* Gram-Schmidt orthonormalization of tangent against interpolated normal. */
                double ndt = vdot(gn, gt_raw);
                Vec3 gt = vnorm(v3(gt_raw.x - gn.x * ndt, gt_raw.y - gn.y * ndt, gt_raw.z - gn.z * ndt));
                Vec3 gb = vcross(gn, gt);
                double u = (w0 * t[13] + w1 * t[29] + w2 * t[45]) * w;
                double v = (w0 * t[14] + w1 * t[30] + w2 * t[46]) * w;
                double zv = (w0 * t[15] + w1 * t[31] + w2 * t[47]) * w;
                Vec3 nts = sample_ts_normal(u, v, freq, bump, pat);
                Vec3 wn = vnorm(v3(
                    gt.x * nts.x + gb.x * nts.y + gn.x * nts.z,
                    gt.y * nts.x + gb.y * nts.y + gn.y * nts.z,
                    gt.z * nts.x + gb.z * nts.y + gn.z * nts.z
                ));
                /* Subtle procedural albedo modulation from UV pattern. */
                double mod_c = 0.92 + 0.08 * poly_sin(u * freq * 0.5) * pcos(v * freq * 0.5);
                st->zbuf[pi] = z;
                int64_t go = pi * GB_STRIDE;
                st->gbuf[go] = zv;
                st->gbuf[go + 1] = wx;
                st->gbuf[go + 2] = wy;
                st->gbuf[go + 3] = wz;
                st->gbuf[go + 4] = wn.x;
                st->gbuf[go + 5] = wn.y;
                st->gbuf[go + 6] = wn.z;
                st->gbuf[go + 7] = clamp_f(ar * mod_c, 0.0, 1.0);
                st->gbuf[go + 8] = clamp_f(ag * mod_c, 0.0, 1.0);
                st->gbuf[go + 9] = clamp_f(ab * mod_c, 0.0, 1.0);
                st->gbuf[go + 10] = met;
                st->gbuf[go + 11] = rgh;
                st->bins[ST_BASE + 7] += 1;
            }
        }
    }
}

/* 3x3 PCF shadow sampling in the selected cascade. */
static double sample_csm_pcf3x3(const RState *st, const LightCtx *lt, int cidx, Vec3 wp, Vec3 wn, double ndl) {
    const double *lvp = &lt->lvp[cidx * 16];
    double bias_n = (cidx == 0) ? 0.035 : ((cidx == 1) ? 0.075 : 0.14);
    Vec3 p_off = v3(wp.x + wn.x * bias_n, wp.y + wn.y * bias_n, wp.z + wn.z * bias_n);
    Vec3 lc = mat4_pt(lvp, p_off);
    double su = (lc.x * 0.5 + 0.5) * (double)CSM_RES;
    double sv = (0.5 - lc.y * 0.5) * (double)CSM_RES;
    double sz = lc.z;
    if (su < 1.0 || su >= (double)(CSM_RES - 1) || sv < 1.0 || sv >= (double)(CSM_RES - 1) || sz > 1.0) {
        return 1.0;
    }
    double slope_bias = 0.0025 + 0.0065 * (1.0 - ndl);
    int64_t ix = (int64_t)floor(su);
    int64_t iy = (int64_t)floor(sv);
    int64_t base_off = (int64_t)cidx * CSM_PIX;
    double lit = 0.0;
    for (int64_t dy = -1; dy <= 1; dy++) {
        int64_t sy = clamp_i(iy + dy, 0, CSM_RES - 1);
        for (int64_t dx = -1; dx <= 1; dx++) {
            int64_t sx = clamp_i(ix + dx, 0, CSM_RES - 1);
            if (sz - slope_bias <= st->csm[base_off + sy * CSM_RES + sx]) {
                lit += 1.0;
            }
        }
    }
    return lit / 9.0;
}

/* Procedural diffuse & pre-filtered specular IBL environment lookup. */
static Vec3 eval_sky_env(Vec3 dir, Vec3 ldir, double rough) {
    double t = clamp_f(dir.y * 0.5 + 0.5, 0.0, 1.0);
    double horiz = 1.0 - fabs(dir.y);
    double h2 = horiz * horiz;
    Vec3 zenith = v3(0.16, 0.34, 0.68);
    Vec3 horizon = v3(0.72, 0.78, 0.86);
    Vec3 ground = v3(0.18, 0.15, 0.12);
    double r = (dir.y >= 0.0) ? (horizon.x * (1.0 - dir.y) + zenith.x * dir.y)
                              : (horizon.x * (1.0 + dir.y) + ground.x * (0.0 - dir.y));
    double g = (dir.y >= 0.0) ? (horizon.y * (1.0 - dir.y) + zenith.y * dir.y)
                              : (horizon.y * (1.0 + dir.y) + ground.y * (0.0 - dir.y));
    double b = (dir.y >= 0.0) ? (horizon.z * (1.0 - dir.y) + zenith.z * dir.y)
                              : (horizon.z * (1.0 + dir.y) + ground.z * (0.0 - dir.y));
    /* Roughness-blurred mip blend toward hemisphere average + directional sun glint. */
    double r_blur = r * (1.0 - rough * 0.55) + (0.34 + 0.12 * t) * (rough * 0.55);
    double g_blur = g * (1.0 - rough * 0.55) + (0.38 + 0.12 * t) * (rough * 0.55);
    double b_blur = b * (1.0 - rough * 0.55) + (0.46 + 0.14 * t) * (rough * 0.55);
    double sun_d = max_f(vdot(dir, ldir), 0.0);
    double s2 = sun_d * sun_d;
    double s4 = s2 * s2;
    double s8 = s4 * s4;
    double glint = s8 * (1.0 - rough * 0.82) * 1.45 + h2 * 0.06;
    return v3(r_blur + glint * 1.0, g_blur + glint * 0.92, b_blur + glint * 0.78);
}

static double aces_tonemap(double x) {
    double n = x * (2.51 * x + 0.03);
    double d = x * (2.43 * x + 0.59) + 0.14;
    return clamp_f(n / d, 0.0, 1.0);
}

static void deferred_lighting_pass(RState *st, const LightCtx *lt) {
    const double pi = 3.14159265358979323846;
    for (int64_t py = 0; py < RES_H; py++) {
        double v_bg = (double)py / (double)RES_H;
        for (int64_t px = 0; px < RES_W; px++) {
            int64_t pi_idx = py * RES_W + px;
            if (st->zbuf[pi_idx] >= 1.0) {
                /* Sky gradient background */
                double r_bg = clamp_f(0.14 + 0.38 * v_bg, 0.0, 1.0);
                double g_bg = clamp_f(0.24 + 0.42 * v_bg, 0.0, 1.0);
                double b_bg = clamp_f(0.46 + 0.36 * v_bg, 0.0, 1.0);
                int64_t ri = clamp_i((int64_t)floor(sqrt(r_bg) * 255.0 + 0.5), 0, 255);
                int64_t gi = clamp_i((int64_t)floor(sqrt(g_bg) * 255.0 + 0.5), 0, 255);
                int64_t bi = clamp_i((int64_t)floor(sqrt(b_bg) * 255.0 + 0.5), 0, 255);
                st->fb[pi_idx] = (ri << 16) | (gi << 8) | bi;
                continue;
            }
            int64_t go = pi_idx * GB_STRIDE;
            double zv = st->gbuf[go];
            Vec3 wp = v3(st->gbuf[go + 1], st->gbuf[go + 2], st->gbuf[go + 3]);
            Vec3 wn = v3(st->gbuf[go + 4], st->gbuf[go + 5], st->gbuf[go + 6]);
            Vec3 alb = v3(st->gbuf[go + 7], st->gbuf[go + 8], st->gbuf[go + 9]);
            double met = st->gbuf[go + 10];
            double rgh = clamp_f(st->gbuf[go + 11], 0.06, 1.0);

            int cidx = (zv <= lt->splits[0]) ? 0 : ((zv <= lt->splits[1]) ? 1 : 2);
            st->bins[ST_BASE + 8 + cidx] += 1;

            Vec3 vdir = vnorm(v3(lt->cam.x - wp.x, lt->cam.y - wp.y, lt->cam.z - wp.z));
            double ndv = max_f(vdot(wn, vdir), 0.001);
            double ndl = max_f(vdot(wn, lt->ldir), 0.0);
            double vis = (ndl > 0.0) ? sample_csm_pcf3x3(st, lt, cidx, wp, wn, ndl) : 0.0;
            if (vis < 0.999) {
                st->bins[ST_BASE + 11] += 1;
            }

            /* Cook-Torrance GGX direct sun lighting */
            Vec3 hdir = vnorm(v3(lt->ldir.x + vdir.x, lt->ldir.y + vdir.y, lt->ldir.z + vdir.z));
            double ndh = max_f(vdot(wn, hdir), 0.0);
            double vdh = max_f(vdot(vdir, hdir), 0.0);
            double a = rgh * rgh;
            double a2 = a * a;
            double d_den = ndh * ndh * (a2 - 1.0) + 1.0;
            double ndf = a2 / (pi * d_den * d_den + 1.0e-7);
            double k_g = (rgh + 1.0) * (rgh + 1.0) * 0.125;
            double gv = ndv / (ndv * (1.0 - k_g) + k_g);
            double gl = ndl / (ndl * (1.0 - k_g) + k_g);
            double geom = gv * gl;

            double f0r = 0.04 * (1.0 - met) + alb.x * met;
            double f0g = 0.04 * (1.0 - met) + alb.y * met;
            double f0b = 0.04 * (1.0 - met) + alb.z * met;
            double omv = 1.0 - vdh;
            double omv2 = omv * omv;
            double omv5 = omv2 * omv2 * omv;
            double fr = f0r + (1.0 - f0r) * omv5;
            double fg = f0g + (1.0 - f0g) * omv5;
            double fb = f0b + (1.0 - f0b) * omv5;

            double spec_s = (ndf * geom) / (4.0 * ndv * ndl + 0.001);
            double rad = vis * ndl * 2.65;
            double dr = ((1.0 - fr) * (1.0 - met) * alb.x / pi + fr * spec_s) * rad;
            double dg = ((1.0 - fg) * (1.0 - met) * alb.y / pi + fg * spec_s) * rad;
            double db = ((1.0 - fb) * (1.0 - met) * alb.z / pi + fb * spec_s) * rad;

            /* Split-sum Specular + Diffuse IBL approximation */
            double omn = 1.0 - ndv;
            double omn2 = omn * omn;
            double omn5 = omn2 * omn2 * omn;
            double omr = 1.0 - rgh;
            double fi_r = f0r + (max_f(omr, f0r) - f0r) * omn5;
            double fi_g = f0g + (max_f(omr, f0g) - f0g) * omn5;
            double fi_b = f0b + (max_f(omr, f0b) - f0b) * omn5;
            /* Analytic EnvBRDF split-sum approximation (Karis polynomial) */
            double brdf_s = 1.0 - rgh * (0.45 + 0.35 * omn);
            double brdf_b = (0.04 + 0.16 * omn5) * (1.0 - 0.55 * rgh);

            Vec3 rdir = vnorm(v3(
                2.0 * ndv * wn.x - vdir.x,
                2.0 * ndv * wn.y - vdir.y,
                2.0 * ndv * wn.z - vdir.z
            ));
            Vec3 pref = eval_sky_env(rdir, lt->ldir, rgh);
            Vec3 irrad = eval_sky_env(wn, lt->ldir, 0.92);

            double ibl_r = (1.0 - fi_r) * (1.0 - met) * alb.x * irrad.x * 0.42
                         + pref.x * (fi_r * brdf_s + brdf_b) * 0.58;
            double ibl_g = (1.0 - fi_g) * (1.0 - met) * alb.y * irrad.y * 0.42
                         + pref.y * (fi_g * brdf_s + brdf_b) * 0.58;
            double ibl_b = (1.0 - fi_b) * (1.0 - met) * alb.z * irrad.z * 0.42
                         + pref.z * (fi_b * brdf_s + brdf_b) * 0.58;

            double cr = aces_tonemap(dr + ibl_r);
            double cg = aces_tonemap(dg + ibl_g);
            double cb = aces_tonemap(db + ibl_b);
            int64_t ri = clamp_i((int64_t)floor(sqrt(cr) * 255.0 + 0.5), 0, 255);
            int64_t gi = clamp_i((int64_t)floor(sqrt(cg) * 255.0 + 0.5), 0, 255);
            int64_t bi = clamp_i((int64_t)floor(sqrt(cb) * 255.0 + 0.5), 0, 255);
            st->fb[pi_idx] = (ri << 16) | (gi << 8) | bi;
        }
    }
}

static void hash_frame(RState *st) {
    int64_t fb_hi = st->bins[ST_BASE + 12];
    int64_t fb_lo = st->bins[ST_BASE + 13];
    int64_t gb_hi = st->bins[ST_BASE + 14];
    int64_t gb_lo = st->bins[ST_BASE + 15];
    int64_t cs_hi = st->bins[ST_BASE + 16];
    int64_t cs_lo = st->bins[ST_BASE + 17];
    for (int64_t i = 0; i < N_PIX; i++) {
        fnv_u24(&fb_hi, &fb_lo, st->fb[i]);
        int64_t qz = clamp_i((int64_t)floor(st->zbuf[i] * 16777215.0), 0, 16777215);
        int64_t qn = 0;
        if (st->zbuf[i] < 1.0) {
            int64_t go = i * GB_STRIDE;
            int64_t nxq = clamp_i((int64_t)floor((st->gbuf[go + 4] * 0.5 + 0.5) * 255.0), 0, 255);
            int64_t nyq = clamp_i((int64_t)floor((st->gbuf[go + 5] * 0.5 + 0.5) * 255.0), 0, 255);
            int64_t nzq = clamp_i((int64_t)floor((st->gbuf[go + 6] * 0.5 + 0.5) * 255.0), 0, 255);
            qn = (nxq << 16) | (nyq << 8) | nzq;
        }
        fnv_u24(&gb_hi, &gb_lo, qz ^ qn);
    }
    for (int64_t i = 0; i < CSM_TOTAL; i++) {
        int64_t qc = clamp_i((int64_t)floor(st->csm[i] * 16777215.0), 0, 16777215);
        fnv_u24(&cs_hi, &cs_lo, qc);
    }
    st->bins[ST_BASE + 12] = fb_hi;
    st->bins[ST_BASE + 13] = fb_lo;
    st->bins[ST_BASE + 14] = gb_hi;
    st->bins[ST_BASE + 15] = gb_lo;
    st->bins[ST_BASE + 16] = cs_hi;
    st->bins[ST_BASE + 17] = cs_lo;
}

static void run_frame(RState *st, const Mesh *ms, const double *proj, int64_t f, int64_t frames) {
    /* Reset per-frame buffers */
    for (int64_t i = 0; i < N_PIX; i++) {
        st->zbuf[i] = 1.0;
    }
    for (int64_t i = 0; i < CSM_TOTAL; i++) {
        st->csm[i] = 1.0;
    }
    for (int64_t i = 0; i < N_TILES; i++) {
        st->bins[i] = 0;
    }
    st->bins[ST_BASE] = 0;

    double ang = (double)f * 6.28318530717958647692 / (double)frames;
    Vec3 cam = v3(poly_sin(ang * 0.5) * 2.2, 3.4 + 0.35 * pcos(ang), 6.8 + 0.6 * pcos(ang * 0.5));
    Vec3 tgt = v3(0.0, 1.0, -3.2);
    double view[16];
    double vp[16];
    mat4_look_at(cam, tgt, view);
    mat4_mul(proj, view, vp);

    Vec3 ldir = vnorm(v3(2.8 + 0.8 * poly_sin(ang), 5.2 + 0.4 * pcos(ang), 2.4 + 0.5 * pcos(ang)));
    Vec3 fwd = vnorm(v3(tgt.x - cam.x, tgt.y - cam.y, tgt.z - cam.z));
    LightCtx lt;
    lt.ldir = ldir;
    lt.cam = cam;
    lt.splits[0] = 6.5;
    lt.splits[1] = 14.0;
    lt.splits[2] = 30.0;
    double c_dists[3] = {3.5, 9.5, 18.0};
    double c_exts[3] = {4.2, 9.0, 17.5};
    for (int c = 0; c < N_CASCADES; c++) {
        Vec3 foc = v3(
            cam.x + fwd.x * c_dists[c],
            cam.y + fwd.y * c_dists[c] * 0.35,
            cam.z + fwd.z * c_dists[c]
        );
        build_cascade_lvp(ldir, foc, c_exts[c], &lt.lvp[c * 16]);
    }

    double xfs[7][8] = {
        {0.0, 0.0, -3.5, 0.0, 0.0, 1.0, 1.0, 1.0},
        {0.0, 1.35 + 0.15 * poly_sin(ang), 1.4, ang * 0.35, ang * 0.8, 0.85, 0.85, 0.85},
        {-2.1, 1.05, 2.2, 0.12, ang * 0.5 + 0.4, 1.15, 1.85, 1.15},
        {2.3, 1.35, -1.8, 0.0, ang * 0.4, 1.05, 1.35, 1.05},
        {-2.8, 1.55, -4.6, ang * 0.25, 0.0 - ang * 0.6, 1.05, 1.05, 1.05},
        {3.8, 2.35, -8.8, 0.05, 0.35 - ang * 0.2, 1.4, 4.2, 1.4},
        {-4.2, 1.85, -11.2, 0.0, 0.65 + ang * 0.15, 2.2, 3.2, 1.6}
    };

    /* Pass 1: 3-Cascade Shadow Map generation */
    for (int c = 0; c < N_CASCADES; c++) {
        for (int m = 0; m < 7; m++) {
            submit_csm_mesh(st, &ms[m], &lt.lvp[c * 16], xfs[m], c);
        }
    }

    /* Pass 2: Screen-space triangle setup + 8x8 tile binning + tiled G-Buffer raster */
    for (int m = 0; m < 7; m++) {
        submit_geom_mesh(st, &ms[m], view, vp, xfs[m]);
    }
    for (int64_t tid = 0; tid < N_TILES; tid++) {
        if (st->bins[tid] > 0) {
            rast_tile_gbuffer(st, tid);
        }
    }

    /* Pass 3: Deferred lighting with 3-cascade CSM 3x3 PCF + GGX + Specular IBL */
    deferred_lighting_pass(st, &lt);

    /* Accumulate bit-exact checksums */
    hash_frame(st);
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        const char *s = argv[1];
        int64_t acc = 0;
        int ok = (*s != '\0');
        for (; *s != '\0' && ok; s++) {
            int d = (int)(*s) - 48;
            if (d < 0 || d > 9 || acc > 1000000) {
                ok = 0;
            } else {
                acc = acc * 10 + d;
            }
        }
        if (ok && acc > 0 && acc <= 1000000) {
            scale = acc;
        }
    }

    int64_t frames = scale * 16;
    const double mats[7][8] = {
        {0.58, 0.56, 0.52, 0.04, 0.78, 3.2, 0.38, 0.0},
        {0.95, 0.76, 0.34, 0.88, 0.24, 5.0, 0.30, 1.0},
        {0.18, 0.44, 0.88, 0.08, 0.22, 4.0, 0.42, 2.0},
        {0.88, 0.42, 0.26, 0.85, 0.30, 4.5, 0.32, 1.0},
        {0.16, 0.72, 0.44, 0.12, 0.32, 4.2, 0.36, 2.0},
        {0.34, 0.38, 0.46, 0.72, 0.38, 3.6, 0.34, 0.0},
        {0.74, 0.42, 0.32, 0.04, 0.72, 3.0, 0.40, 0.0}
    };
    Mesh ms[7];
    ms[0] = build_terrain(10, 13.0, 1592647841LL, mats[0]);
    ms[1] = build_ico(mats[1]);
    ms[2] = build_cube(mats[2]);
    ms[3] = build_pillar(16, mats[3]);
    ms[4] = build_ico(mats[4]);
    ms[5] = build_cube(mats[5]);
    ms[6] = build_cube(mats[6]);

    double pf = 1.0 / 0.58;
    double proj[16] = {
        pf, 0.0, 0.0, 0.0,
        0.0, pf, 0.0, 0.0,
        0.0, 0.0, (0.0 - 30.5) / 29.5, (0.0 - 30.0) / 29.5,
        0.0, 0.0, 0.0 - 1.0, 0.0
    };

    RState *st = (RState *)calloc(1, sizeof(RState));
    if (!st) {
        return 1;
    }
    st->bins[ST_BASE + 12] = 3421674724LL;
    st->bins[ST_BASE + 13] = 2216829733LL;
    st->bins[ST_BASE + 14] = 3421674724LL;
    st->bins[ST_BASE + 15] = 2216829733LL;
    st->bins[ST_BASE + 16] = 3421674724LL;
    st->bins[ST_BASE + 17] = 2216829733LL;

    for (int64_t f = 0; f < frames; f++) {
        run_frame(st, ms, proj, f, frames);
    }

    const int64_t *b = st->bins;
    printf(
        "render_raster_deferred_csm scale=%lld width=%d height=%d csm=3x%dx%d tile=%dx%d frames=%lld tris=428\n",
        (long long)scale, RES_W, RES_H, CSM_RES, CSM_RES, TILE_SZ, TILE_SZ, (long long)frames
    );
    printf(
        "stats csm_writes=%lld,%lld,%lld visible_tris=%lld culled_tris=%lld binned=%lld gbuf_writes=%lld"
        " csm_pix=%lld,%lld,%lld shadowed_px=%lld\n",
        (long long)b[ST_BASE + 1], (long long)b[ST_BASE + 2], (long long)b[ST_BASE + 3],
        (long long)b[ST_BASE + 4], (long long)b[ST_BASE + 5], (long long)b[ST_BASE + 6],
        (long long)b[ST_BASE + 7], (long long)b[ST_BASE + 8], (long long)b[ST_BASE + 9],
        (long long)b[ST_BASE + 10], (long long)b[ST_BASE + 11]
    );
    printf(
        "checksum fb_fnv64=%08llx%08llx gbuf_fnv64=%08llx%08llx csm_fnv64=%08llx%08llx\n",
        (unsigned long long)b[ST_BASE + 12], (unsigned long long)b[ST_BASE + 13],
        (unsigned long long)b[ST_BASE + 14], (unsigned long long)b[ST_BASE + 15],
        (unsigned long long)b[ST_BASE + 16], (unsigned long long)b[ST_BASE + 17]
    );

    for (int m = 0; m < 7; m++) {
        free_mesh(&ms[m]);
    }
    free(st);
    return 0;
}
