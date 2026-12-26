/*
 * BVH4 SAH Ray-Hierarchy Build + GGX Microfacet BRDF Monte Carlo Path Tracer
 * Benchmark (C99 reference implementation).
 *
 * Deterministic procedural Cornell-box + metallic/dielectric microfacet scene
 * (~390 triangles), 8-bin SAH binary BVH2 build collapsed into a 4-wide BVH4
 * (QBVH) ray hierarchy, ordered 4-wide slab traversal + Moller-Trumbore
 * intersection, multi-bounce Monte Carlo path tracing with Next-Event
 * Estimation (NEE) and GGX microfacet BRDF importance sampling, ACES filmic
 * tone mapping, and bit-exact 64-bit FNV-1a checksums.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    RES_W = 64,
    RES_H = 64,
    N_PIX = 4096,
    BASE_SPP = 8,
    MAX_BOUNCES = 4,
    SAH_BINS = 8,
    BVH_LEAF_MAX = 4,
    MAX_TRIS = 512,
    MAX_BVH2_NODES = 1024,
    MAX_BVH4_NODES = 512,
    BTRI_STRIDE = 18,
    NRM_STRIDE = 9,
    MAT_STRIDE = 8,
    BVH4_BB_STRIDE = 24,
    BVH4_CH_STRIDE = 8
};

static const double PI_V = 3.14159265358979323846;
static const double INV_PI = 0.31830988618379067154;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    double btri[MAX_TRIS * BTRI_STRIDE]; /* a(3), e1(3), e2(3), mn(3), mx(3), ct(3) */
    double nrm[MAX_TRIS * NRM_STRIDE];   /* na(3), nb(3), nc(3) */
    double mat[MAX_TRIS * MAT_STRIDE];   /* alb(3), met, rgh, em(3) */
    int n_tris;
} Scene;

typedef struct {
    double bb[MAX_BVH2_NODES * 6]; /* mn(3), mx(3) */
    int left[MAX_BVH2_NODES];
    int right[MAX_BVH2_NODES];
    int start[MAX_BVH2_NODES];
    int count[MAX_BVH2_NODES];
    int prim[MAX_TRIS];
    int node_count;
} Bvh2;

typedef struct {
    /* Per BVH4 node: 24 doubles = [mnx0..3, mxx0..3, mny0..3, mxy0..3, mnz0..3, mxz0..3] */
    double bb[MAX_BVH4_NODES * BVH4_BB_STRIDE];
    /* Per BVH4 node: 8 ints = [ref0..3, cnt0..3]
     * cnt == 0: empty slot
     * cnt < 0:  internal BVH4 child at index ref
     * cnt > 0:  leaf with prim[ref .. ref + cnt)
     */
    int ch[MAX_BVH4_NODES * BVH4_CH_STRIDE];
    int prim[MAX_TRIS];
    int node_count;
    int leaf_count;
    int max_depth;
} Bvh4;

typedef struct {
    Vec3 p, fwd, rt, up;
} Cam;

typedef struct {
    int hit;
    double t;
    double u, v;
    int tri;
    int64_t nodes_visited;
    int64_t aabb_tests;
    int64_t tri_tests;
} HitInfo;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double cf(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static inline int ci(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline double fsin(double x) {
    double tp = 2.0 * PI_V;
    double hp = 0.5 * PI_V;
    double r0 = x - (double)ri64(x / tp) * tp;
    double r = r0 > hp ? (PI_V - r0) : (r0 < 0.0 - hp ? (0.0 - PI_V - r0) : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 * (1.0 - r2 / 72.0))));
}

static inline double fcos(double x) {
    return fsin(x + 0.5 * PI_V);
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 vhad(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vmin3(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}
static inline Vec3 vmax3(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}
static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static inline double safe_inv(double d) {
    if (d >= 0.0 && d < 1.0e-9) return 1.0e9;
    if (d < 0.0 && d > -1.0e-9) return -1.0e9;
    return 1.0 / d;
}

static inline double aabb_area(Aabb b) {
    double dx = fmax2(0.0, b.mx.x - b.mn.x);
    double dy = fmax2(0.0, b.mx.y - b.mn.y);
    double dz = fmax2(0.0, b.mx.z - b.mn.z);
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

static inline Aabb aabb_empty(void) {
    Aabb b = {v3(1.0e30, 1.0e30, 1.0e30), v3(-1.0e30, -1.0e30, -1.0e30)};
    return b;
}

static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r = {vmin3(a.mn, b.mn), vmax3(a.mx, b.mx)};
    return r;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

/* Deterministic 32-bit LCG + xorshift output mixer (safe in signed 64-bit int) */
static inline uint32_t rng_next(uint32_t s) {
    return (uint32_t)((s * 1664525U + 1013904223U) & 0xffffffffU);
}

static inline double rng_u01(uint32_t s) {
    uint32_t x = s ^ (s >> 13);
    x = (uint32_t)((x * 1103515245U) & 0xffffffffU);
    x = x ^ (x >> 16);
    return (double)((x >> 8) & 16777215U) * (1.0 / 16777216.0);
}

static inline double aces_ch(double x) {
    double v = fmax2(0.0, x);
    return cf((v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14), 0.0, 1.0);
}

static inline int q8(double v) {
    return ci((int)ri64(sqrt(cf(v, 0.0, 1.0)) * 255.0), 0, 255);
}

static void push_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c,
                     Vec3 na, Vec3 nb, Vec3 nc,
                     Vec3 alb, double met, double rgh, Vec3 em) {
    int i = sc->n_tris;
    Vec3 e1 = vsub(b, a);
    Vec3 e2 = vsub(c, a);
    Vec3 mn = vmin3(a, vmin3(b, c));
    Vec3 mx = vmax3(a, vmax3(b, c));
    Vec3 ct = vmul(vadd(mn, mx), 0.5);
    int bo = i * BTRI_STRIDE;
    sc->btri[bo + 0] = a.x;  sc->btri[bo + 1] = a.y;  sc->btri[bo + 2] = a.z;
    sc->btri[bo + 3] = e1.x; sc->btri[bo + 4] = e1.y; sc->btri[bo + 5] = e1.z;
    sc->btri[bo + 6] = e2.x; sc->btri[bo + 7] = e2.y; sc->btri[bo + 8] = e2.z;
    sc->btri[bo + 9] = mn.x; sc->btri[bo + 10] = mn.y; sc->btri[bo + 11] = mn.z;
    sc->btri[bo + 12] = mx.x; sc->btri[bo + 13] = mx.y; sc->btri[bo + 14] = mx.z;
    sc->btri[bo + 15] = ct.x; sc->btri[bo + 16] = ct.y; sc->btri[bo + 17] = ct.z;
    int no = i * NRM_STRIDE;
    sc->nrm[no + 0] = na.x; sc->nrm[no + 1] = na.y; sc->nrm[no + 2] = na.z;
    sc->nrm[no + 3] = nb.x; sc->nrm[no + 4] = nb.y; sc->nrm[no + 5] = nb.z;
    sc->nrm[no + 6] = nc.x; sc->nrm[no + 7] = nc.y; sc->nrm[no + 8] = nc.z;
    int mo = i * MAT_STRIDE;
    sc->mat[mo + 0] = alb.x; sc->mat[mo + 1] = alb.y; sc->mat[mo + 2] = alb.z;
    sc->mat[mo + 3] = met;   sc->mat[mo + 4] = rgh;
    sc->mat[mo + 5] = em.x;  sc->mat[mo + 6] = em.y;  sc->mat[mo + 7] = em.z;
    sc->n_tris = i + 1;
}

static void push_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d,
                      Vec3 alb, double met, double rgh, Vec3 em) {
    Vec3 n = vnorm(vcross(vsub(b, a), vsub(c, a)));
    push_tri(sc, a, b, c, n, n, n, alb, met, rgh, em);
    push_tri(sc, a, c, d, n, n, n, alb, met, rgh, em);
}

static void push_rot_box(Scene *sc, Vec3 center, Vec3 half, double yaw,
                         Vec3 alb, double met, double rgh) {
    double cy = fcos(yaw);
    double sy = fsin(yaw);
    Vec3 p[8];
    for (int idx = 0; idx < 8; idx++) {
        double lx = (idx & 1) ? half.x : -half.x;
        double ly = (idx & 2) ? half.y : -half.y;
        double lz = (idx & 4) ? half.z : -half.z;
        double rx = lx * cy - lz * sy + center.x;
        double rz = lx * sy + lz * cy + center.z;
        p[idx] = v3(rx, ly + center.y, rz);
    }
    Vec3 z0 = v3(0.0, 0.0, 0.0);
    push_quad(sc, p[0], p[1], p[3], p[2], alb, met, rgh, z0);
    push_quad(sc, p[5], p[4], p[6], p[7], alb, met, rgh, z0);
    push_quad(sc, p[4], p[0], p[2], p[6], alb, met, rgh, z0);
    push_quad(sc, p[1], p[5], p[7], p[3], alb, met, rgh, z0);
    push_quad(sc, p[4], p[5], p[1], p[0], alb, met, rgh, z0);
    push_quad(sc, p[2], p[3], p[7], p[6], alb, met, rgh, z0);
}

static void push_uv_sphere(Scene *sc, Vec3 center, double radius, int stacks, int slices,
                           Vec3 alb, double met, double rgh) {
    Vec3 z0 = v3(0.0, 0.0, 0.0);
    for (int st = 0; st < stacks; st++) {
        double t0 = PI_V * (double)st / (double)stacks;
        double t1 = PI_V * (double)(st + 1) / (double)stacks;
        double st0 = fsin(t0), ct0 = fcos(t0);
        double st1 = fsin(t1), ct1 = fcos(t1);
        for (int sl = 0; sl < slices; sl++) {
            double p0 = 2.0 * PI_V * (double)sl / (double)slices;
            double p1 = 2.0 * PI_V * (double)(sl + 1) / (double)slices;
            double sp0 = fsin(p0), cp0 = fcos(p0);
            double sp1 = fsin(p1), cp1 = fcos(p1);
            Vec3 n00 = v3(st0 * cp0, ct0, st0 * sp0);
            Vec3 n10 = v3(st1 * cp0, ct1, st1 * sp0);
            Vec3 n11 = v3(st1 * cp1, ct1, st1 * sp1);
            Vec3 n01 = v3(st0 * cp1, ct0, st0 * sp1);
            Vec3 v00 = vadd(center, vmul(n00, radius));
            Vec3 v10 = vadd(center, vmul(n10, radius));
            Vec3 v11 = vadd(center, vmul(n11, radius));
            Vec3 v01 = vadd(center, vmul(n01, radius));
            if (st > 0) {
                push_tri(sc, v00, v10, v11, n00, n10, n11, alb, met, rgh, z0);
            }
            if (st + 1 < stacks) {
                push_tri(sc, v00, v11, v01, n00, n11, n01, alb, met, rgh, z0);
            }
        }
    }
}

static void push_prism(Scene *sc, Vec3 center, double r, double h, int sides,
                       Vec3 alb, double met, double rgh) {
    Vec3 z0 = v3(0.0, 0.0, 0.0);
    double y0 = center.y - h * 0.5;
    double y1 = center.y + h * 0.5;
    Vec3 top_c = v3(center.x, y1, center.z);
    Vec3 bot_c = v3(center.x, y0, center.z);
    for (int i = 0; i < sides; i++) {
        double a0 = 2.0 * PI_V * (double)i / (double)sides;
        double a1 = 2.0 * PI_V * (double)(i + 1) / (double)sides;
        Vec3 b0 = v3(center.x + r * fcos(a0), y0, center.z + r * fsin(a0));
        Vec3 b1 = v3(center.x + r * fcos(a1), y0, center.z + r * fsin(a1));
        Vec3 t0 = v3(center.x + r * fcos(a0), y1, center.z + r * fsin(a0));
        Vec3 t1 = v3(center.x + r * fcos(a1), y1, center.z + r * fsin(a1));
        push_quad(sc, b0, b1, t1, t0, alb, met, rgh, z0);
        Vec3 nu = v3(0.0, 1.0, 0.0);
        Vec3 nd = v3(0.0, -1.0, 0.0);
        push_tri(sc, top_c, t0, t1, nu, nu, nu, alb, met, rgh, z0);
        push_tri(sc, bot_c, b1, b0, nd, nd, nd, alb, met, rgh, z0);
    }
}

static void build_scene(Scene *sc) {
    sc->n_tris = 0;
    Vec3 z0 = v3(0.0, 0.0, 0.0);
    push_quad(sc, v3(-2.6, 0.0, -2.6), v3(2.6, 0.0, -2.6), v3(2.6, 0.0, 2.6), v3(-2.6, 0.0, 2.6),
              v3(0.72, 0.70, 0.66), 0.05, 0.55, z0);
    push_quad(sc, v3(-2.6, 4.2, 2.6), v3(2.6, 4.2, 2.6), v3(2.6, 4.2, -2.6), v3(-2.6, 4.2, -2.6),
              v3(0.74, 0.74, 0.72), 0.0, 0.85, z0);
    push_quad(sc, v3(-2.6, 0.0, -2.6), v3(-2.6, 4.2, -2.6), v3(2.6, 4.2, -2.6), v3(2.6, 0.0, -2.6),
              v3(0.72, 0.72, 0.75), 0.0, 0.75, z0);
    push_quad(sc, v3(-2.6, 0.0, 2.6), v3(-2.6, 4.2, 2.6), v3(-2.6, 4.2, -2.6), v3(-2.6, 0.0, -2.6),
              v3(0.68, 0.14, 0.12), 0.0, 0.78, z0);
    push_quad(sc, v3(2.6, 0.0, -2.6), v3(2.6, 4.2, -2.6), v3(2.6, 4.2, 2.6), v3(2.6, 0.0, 2.6),
              v3(0.14, 0.52, 0.44), 0.0, 0.78, z0);

    push_quad(sc, v3(-0.9, 4.16, -0.7), v3(-0.9, 4.16, 0.7), v3(0.9, 4.16, 0.7), v3(0.9, 4.16, -0.7),
              v3(1.0, 1.0, 1.0), 0.0, 1.0, v3(14.0, 12.6, 10.8));

    push_quad(sc, v3(-2.56, 2.2, -0.8), v3(-2.56, 2.6, -0.8), v3(-2.56, 2.6, 0.4), v3(-2.56, 2.2, 0.4),
              v3(1.0, 0.9, 0.8), 0.0, 1.0, v3(4.2, 2.8, 1.8));

    push_rot_box(sc, v3(-1.05, 0.85, -0.75), v3(0.55, 0.85, 0.55), 0.34,
                 v3(0.76, 0.74, 0.70), 0.08, 0.48);
    push_rot_box(sc, v3(1.10, 0.45, 0.45), v3(0.58, 0.45, 0.52), -0.42,
                 v3(0.78, 0.62, 0.36), 0.85, 0.24);

    push_uv_sphere(sc, v3(-1.05, 2.22, -0.75), 0.52, 7, 10, v3(0.95, 0.76, 0.32), 0.94, 0.18);
    push_uv_sphere(sc, v3(0.05, 0.62, 0.35), 0.62, 7, 10, v3(0.18, 0.46, 0.86), 0.05, 0.10);
    push_uv_sphere(sc, v3(1.10, 1.38, 0.45), 0.48, 6, 8, v3(0.88, 0.44, 0.28), 0.88, 0.34);

    push_prism(sc, v3(0.95, 1.10, -1.25), 0.36, 2.20, 8, v3(0.82, 0.86, 0.92), 0.65, 0.14);
}

static void bvh2_bounds(const Scene *sc, const int *prim, int start, int count,
                        Aabb *out_bb, Aabb *out_cb) {
    Aabb bb = aabb_empty();
    Aabb cb = aabb_empty();
    for (int i = 0; i < count; i++) {
        int ti = prim[start + i];
        int bo = ti * BTRI_STRIDE;
        Vec3 mn = v3(sc->btri[bo + 9], sc->btri[bo + 10], sc->btri[bo + 11]);
        Vec3 mx = v3(sc->btri[bo + 12], sc->btri[bo + 13], sc->btri[bo + 14]);
        Vec3 ct = v3(sc->btri[bo + 15], sc->btri[bo + 16], sc->btri[bo + 17]);
        bb.mn = vmin3(bb.mn, mn);
        bb.mx = vmax3(bb.mx, mx);
        cb.mn = vmin3(cb.mn, ct);
        cb.mx = vmax3(cb.mx, ct);
    }
    *out_bb = bb;
    *out_cb = cb;
}

static int build_bvh2_rec(const Scene *sc, Bvh2 *bvh, int start, int count) {
    int idx = bvh->node_count++;
    Aabb bb, cb;
    bvh2_bounds(sc, bvh->prim, start, count, &bb, &cb);
    bvh->bb[idx * 6 + 0] = bb.mn.x; bvh->bb[idx * 6 + 1] = bb.mn.y; bvh->bb[idx * 6 + 2] = bb.mn.z;
    bvh->bb[idx * 6 + 3] = bb.mx.x; bvh->bb[idx * 6 + 4] = bb.mx.y; bvh->bb[idx * 6 + 5] = bb.mx.z;
    bvh->left[idx] = -1;
    bvh->right[idx] = -1;
    bvh->start[idx] = start;
    bvh->count[idx] = count;

    if (count <= BVH_LEAF_MAX) return idx;

    double parent_area = aabb_area(bb);
    if (parent_area <= 1.0e-12) return idx;

    int best_axis = -1;
    int best_bin = 0;
    double best_cost = (double)count;
    double best_cmin = 0.0;
    double best_inv_ext = 0.0;

    for (int axis = 0; axis < 3; axis++) {
        double cmin = axis == 0 ? cb.mn.x : (axis == 1 ? cb.mn.y : cb.mn.z);
        double cmax = axis == 0 ? cb.mx.x : (axis == 1 ? cb.mx.y : cb.mx.z);
        double ext = cmax - cmin;
        if (ext <= 1.0e-9) continue;
        double inv_ext = (double)SAH_BINS / ext;

        int bcnt[SAH_BINS];
        Aabb bbb[SAH_BINS];
        for (int b = 0; b < SAH_BINS; b++) {
            bcnt[b] = 0;
            bbb[b] = aabb_empty();
        }
        for (int i = 0; i < count; i++) {
            int ti = bvh->prim[start + i];
            int bo = ti * BTRI_STRIDE;
            double cval = sc->btri[bo + 15 + axis];
            int bin = ci((int)((cval - cmin) * inv_ext), 0, SAH_BINS - 1);
            bcnt[bin]++;
            Aabb tbb = {
                v3(sc->btri[bo + 9], sc->btri[bo + 10], sc->btri[bo + 11]),
                v3(sc->btri[bo + 12], sc->btri[bo + 13], sc->btri[bo + 14])
            };
            bbb[bin] = aabb_union(bbb[bin], tbb);
        }

        Aabb left_bb[SAH_BINS - 1];
        int left_cnt[SAH_BINS - 1];
        Aabb acc_l = aabb_empty();
        int cnt_l = 0;
        for (int s = 0; s < SAH_BINS - 1; s++) {
            if (bcnt[s] > 0) acc_l = aabb_union(acc_l, bbb[s]);
            cnt_l += bcnt[s];
            left_bb[s] = acc_l;
            left_cnt[s] = cnt_l;
        }

        Aabb acc_r = aabb_empty();
        int cnt_r = 0;
        for (int s = SAH_BINS - 2; s >= 0; s--) {
            if (bcnt[s + 1] > 0) acc_r = aabb_union(acc_r, bbb[s + 1]);
            cnt_r += bcnt[s + 1];
            if (left_cnt[s] > 0 && cnt_r > 0) {
                double cost = 0.5 + (aabb_area(left_bb[s]) * (double)left_cnt[s] +
                                     aabb_area(acc_r) * (double)cnt_r) / parent_area;
                if (cost < best_cost) {
                    best_cost = cost;
                    best_axis = axis;
                    best_bin = s;
                    best_cmin = cmin;
                    best_inv_ext = inv_ext;
                }
            }
        }
    }

    int mid = start;
    if (best_axis < 0) {
        mid = start + count / 2;
    } else {
        int i = start;
        int j = start + count - 1;
        while (i <= j) {
            int ti = bvh->prim[i];
            double cval = sc->btri[ti * BTRI_STRIDE + 15 + best_axis];
            int bin = ci((int)((cval - best_cmin) * best_inv_ext), 0, SAH_BINS - 1);
            if (bin <= best_bin) {
                i++;
            } else {
                int tmp = bvh->prim[i];
                bvh->prim[i] = bvh->prim[j];
                bvh->prim[j] = tmp;
                j--;
            }
        }
        mid = i;
        if (mid == start || mid == start + count) {
            mid = start + count / 2;
        }
    }

    int lc = build_bvh2_rec(sc, bvh, start, mid - start);
    int rc = build_bvh2_rec(sc, bvh, mid, start + count - mid);
    bvh->left[idx] = lc;
    bvh->right[idx] = rc;
    bvh->count[idx] = 0;
    return idx;
}

static double bvh2_node_area(const Bvh2 *bvh2, int nid) {
    int o = nid * 6;
    Aabb b = {v3(bvh2->bb[o + 0], bvh2->bb[o + 1], bvh2->bb[o + 2]),
              v3(bvh2->bb[o + 3], bvh2->bb[o + 4], bvh2->bb[o + 5])};
    return aabb_area(b);
}

static int collapse_bvh4_rec(const Bvh2 *bvh2, Bvh4 *bvh4, int root2, int depth) {
    if (depth > bvh4->max_depth) bvh4->max_depth = depth;
    int nid4 = bvh4->node_count++;
    int bbo = nid4 * BVH4_BB_STRIDE;
    int cho = nid4 * BVH4_CH_STRIDE;
    for (int k = 0; k < 4; k++) {
        bvh4->bb[bbo + 0 + k] = 1.0e30;
        bvh4->bb[bbo + 4 + k] = -1.0e30;
        bvh4->bb[bbo + 8 + k] = 1.0e30;
        bvh4->bb[bbo + 12 + k] = -1.0e30;
        bvh4->bb[bbo + 16 + k] = 1.0e30;
        bvh4->bb[bbo + 20 + k] = -1.0e30;
        bvh4->ch[cho + k] = 0;
        bvh4->ch[cho + 4 + k] = 0;
    }

    int c2[4];
    int n_ch = 0;
    if (bvh2->count[root2] > 0) {
        c2[0] = root2;
        n_ch = 1;
    } else {
        c2[0] = bvh2->left[root2];
        c2[1] = bvh2->right[root2];
        n_ch = 2;
        while (n_ch < 4) {
            int best_slot = -1;
            double best_area = -1.0;
            for (int s = 0; s < n_ch; s++) {
                if (bvh2->count[c2[s]] == 0) {
                    double a = bvh2_node_area(bvh2, c2[s]);
                    if (a > best_area) {
                        best_area = a;
                        best_slot = s;
                    }
                }
            }
            if (best_slot < 0) break;
            int exp_node = c2[best_slot];
            c2[best_slot] = bvh2->left[exp_node];
            c2[n_ch] = bvh2->right[exp_node];
            n_ch++;
        }
    }

    for (int s = 0; s < n_ch; s++) {
        int cn = c2[s];
        int o = cn * 6;
        bvh4->bb[bbo + 0 + s] = bvh2->bb[o + 0];
        bvh4->bb[bbo + 4 + s] = bvh2->bb[o + 3];
        bvh4->bb[bbo + 8 + s] = bvh2->bb[o + 1];
        bvh4->bb[bbo + 12 + s] = bvh2->bb[o + 4];
        bvh4->bb[bbo + 16 + s] = bvh2->bb[o + 2];
        bvh4->bb[bbo + 20 + s] = bvh2->bb[o + 5];
        if (bvh2->count[cn] > 0) {
            bvh4->ch[cho + s] = bvh2->start[cn];
            bvh4->ch[cho + 4 + s] = bvh2->count[cn];
            bvh4->leaf_count++;
        } else {
            int sub = collapse_bvh4_rec(bvh2, bvh4, cn, depth + 1);
            bvh4->ch[cho + s] = sub;
            bvh4->ch[cho + 4 + s] = -1;
        }
    }
    return nid4;
}

static uint64_t build_bvh4(const Scene *sc, Bvh4 *bvh4) {
    Bvh2 bvh2;
    bvh2.node_count = 0;
    for (int i = 0; i < sc->n_tris; i++) bvh2.prim[i] = i;
    build_bvh2_rec(sc, &bvh2, 0, sc->n_tris);

    bvh4->node_count = 0;
    bvh4->leaf_count = 0;
    bvh4->max_depth = 0;
    for (int i = 0; i < sc->n_tris; i++) bvh4->prim[i] = bvh2.prim[i];
    collapse_bvh4_rec(&bvh2, bvh4, 0, 1);

    uint64_t h = 14695981039346656037ULL;
    h = fnv64_step(h, (int64_t)bvh4->node_count);
    h = fnv64_step(h, (int64_t)bvh4->leaf_count);
    h = fnv64_step(h, (int64_t)bvh4->max_depth);
    for (int n = 0; n < bvh4->node_count; n++) {
        int cho = n * BVH4_CH_STRIDE;
        int bbo = n * BVH4_BB_STRIDE;
        for (int s = 0; s < 4; s++) {
            int cnt = bvh4->ch[cho + 4 + s];
            h = fnv64_step(h, (int64_t)bvh4->ch[cho + s]);
            h = fnv64_step(h, (int64_t)cnt);
            if (cnt != 0) {
                h = fnv64_step(h, ri64(bvh4->bb[bbo + 0 + s] * 10000.0));
                h = fnv64_step(h, ri64(bvh4->bb[bbo + 4 + s] * 10000.0));
                h = fnv64_step(h, ri64(bvh4->bb[bbo + 8 + s] * 10000.0));
                h = fnv64_step(h, ri64(bvh4->bb[bbo + 12 + s] * 10000.0));
                h = fnv64_step(h, ri64(bvh4->bb[bbo + 16 + s] * 10000.0));
                h = fnv64_step(h, ri64(bvh4->bb[bbo + 20 + s] * 10000.0));
            }
        }
    }
    return h;
}

static inline int ray_aabb_tnear(Vec3 ro, Vec3 invd, double tmax,
                                 double mnx, double mxx, double mny, double mxy,
                                 double mnz, double mxz, double *out_tnear) {
    double tx1 = (mnx - ro.x) * invd.x;
    double tx2 = (mxx - ro.x) * invd.x;
    double tmin = fmin2(tx1, tx2);
    double tmax_l = fmax2(tx1, tx2);

    double ty1 = (mny - ro.y) * invd.y;
    double ty2 = (mxy - ro.y) * invd.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax_l = fmin2(tmax_l, fmax2(ty1, ty2));

    double tz1 = (mnz - ro.z) * invd.z;
    double tz2 = (mxz - ro.z) * invd.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax_l = fmin2(tmax_l, fmax2(tz1, tz2));

    if (tmax_l >= fmax2(1.0e-5, tmin) && tmin < tmax) {
        *out_tnear = tmin;
        return 1;
    }
    return 0;
}

static HitInfo trace_bvh4(const Scene *sc, const Bvh4 *bvh, Vec3 ro, Vec3 rd, double tmax_init) {
    HitInfo res;
    res.hit = 0;
    res.t = tmax_init;
    res.u = 0.0;
    res.v = 0.0;
    res.tri = -1;
    res.nodes_visited = 0;
    res.aabb_tests = 0;
    res.tri_tests = 0;

    Vec3 invd = v3(safe_inv(rd.x), safe_inv(rd.y), safe_inv(rd.z));
    int stk_ref[64];
    int stk_cnt[64];
    double stk_tn[64];
    int sp = 0;
    stk_ref[sp] = 0;
    stk_cnt[sp] = -1;
    stk_tn[sp] = 0.0;
    sp++;

    while (sp > 0) {
        sp--;
        int ref = stk_ref[sp];
        int cnt = stk_cnt[sp];
        double tn_pop = stk_tn[sp];
        if (tn_pop >= res.t) continue;

        if (cnt > 0) {
            for (int k = 0; k < cnt; k++) {
                int ti = bvh->prim[ref + k];
                int bo = ti * BTRI_STRIDE;
                res.tri_tests++;
                Vec3 a = v3(sc->btri[bo + 0], sc->btri[bo + 1], sc->btri[bo + 2]);
                Vec3 e1 = v3(sc->btri[bo + 3], sc->btri[bo + 4], sc->btri[bo + 5]);
                Vec3 e2 = v3(sc->btri[bo + 6], sc->btri[bo + 7], sc->btri[bo + 8]);
                Vec3 h = vcross(rd, e2);
                double det = vdot(e1, h);
                if (det > -1.0e-9 && det < 1.0e-9) continue;
                double inv_det = 1.0 / det;
                Vec3 s = vsub(ro, a);
                double u = inv_det * vdot(s, h);
                if (u < 0.0 || u > 1.0) continue;
                Vec3 q = vcross(s, e1);
                double v = inv_det * vdot(rd, q);
                if (v < 0.0 || u + v > 1.0) continue;
                double t = inv_det * vdot(e2, q);
                if (t > 1.0e-4 && t < res.t) {
                    res.hit = 1;
                    res.t = t;
                    res.u = u;
                    res.v = v;
                    res.tri = ti;
                }
            }
        } else {
            res.nodes_visited++;
            int bbo = ref * BVH4_BB_STRIDE;
            int cho = ref * BVH4_CH_STRIDE;
            int hr[4];
            int hc[4];
            double ht[4];
            int nh = 0;

            for (int s = 0; s < 4; s++) {
                int c_cnt = bvh->ch[cho + 4 + s];
                if (c_cnt == 0) continue;
                res.aabb_tests++;
                double tn = 0.0;
                if (ray_aabb_tnear(ro, invd, res.t,
                                   bvh->bb[bbo + 0 + s], bvh->bb[bbo + 4 + s],
                                   bvh->bb[bbo + 8 + s], bvh->bb[bbo + 12 + s],
                                   bvh->bb[bbo + 16 + s], bvh->bb[bbo + 20 + s], &tn)) {
                    hr[nh] = bvh->ch[cho + s];
                    hc[nh] = c_cnt;
                    ht[nh] = tn;
                    nh++;
                }
            }

            for (int i = 1; i < nh; i++) {
                int kr = hr[i], kc = hc[i];
                double kt = ht[i];
                int j = i - 1;
                while (j >= 0 && ht[j] < kt) {
                    hr[j + 1] = hr[j];
                    hc[j + 1] = hc[j];
                    ht[j + 1] = ht[j];
                    j--;
                }
                hr[j + 1] = kr;
                hc[j + 1] = kc;
                ht[j + 1] = kt;
            }

            for (int i = 0; i < nh; i++) {
                if (sp < 64) {
                    stk_ref[sp] = hr[i];
                    stk_cnt[sp] = hc[i];
                    stk_tn[sp] = ht[i];
                    sp++;
                }
            }
        }
    }
    return res;
}

static inline double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static inline Vec3 fresnel_schlick(double cos_theta, Vec3 f0) {
    double f = pow5(cf(1.0 - cos_theta, 0.0, 1.0));
    return v3(f0.x + (1.0 - f0.x) * f, f0.y + (1.0 - f0.y) * f, f0.z + (1.0 - f0.z) * f);
}

static inline double ggx_d(double ndoth, double alpha) {
    double a2 = alpha * alpha;
    double d = ndoth * ndoth * (a2 - 1.0) + 1.0;
    return a2 / (PI_V * d * d + 1.0e-12);
}

static inline double smith_g1(double ndotx, double k) {
    return ndotx / (ndotx * (1.0 - k) + k + 1.0e-12);
}

static Vec3 eval_ggx_brdf(Vec3 n, Vec3 v, Vec3 l, Vec3 alb, double met, double rgh) {
    double ndotv = fmax2(vdot(n, v), 1.0e-5);
    double ndotl = fmax2(vdot(n, l), 0.0);
    if (ndotl <= 0.0) return v3(0.0, 0.0, 0.0);
    Vec3 h = vnorm(vadd(v, l));
    double ndoth = fmax2(vdot(n, h), 0.0);
    double vdoth = fmax2(vdot(v, h), 0.0);

    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met,
                 0.04 + (alb.y - 0.04) * met,
                 0.04 + (alb.z - 0.04) * met);
    Vec3 F = fresnel_schlick(vdoth, f0);
    double alpha = fmax2(rgh * rgh, 0.02);
    double D = ggx_d(ndoth, alpha);
    double r1 = rgh + 1.0;
    double k = (r1 * r1) * 0.125;
    double G = smith_g1(ndotv, k) * smith_g1(ndotl, k);
    double spec_den = 4.0 * ndotv * ndotl + 1.0e-6;
    double spec_s = (D * G) / spec_den;

    Vec3 kd = v3((1.0 - F.x) * (1.0 - met),
                 (1.0 - F.y) * (1.0 - met),
                 (1.0 - F.z) * (1.0 - met));
    return v3(kd.x * alb.x * INV_PI + F.x * spec_s,
              kd.y * alb.y * INV_PI + F.y * spec_s,
              kd.z * alb.z * INV_PI + F.z * spec_s);
}

static void make_onb(Vec3 n, Vec3 *t_out, Vec3 *b_out) {
    Vec3 up = (n.y > 0.9 || n.y < -0.9) ? v3(1.0, 0.0, 0.0) : v3(0.0, 1.0, 0.0);
    Vec3 t = vnorm(vcross(up, n));
    Vec3 b = vcross(n, t);
    *t_out = t;
    *b_out = b;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int spp = BASE_SPP * scale;

    Scene *sc = (Scene *)calloc(1, sizeof(Scene));
    Bvh4 *bvh = (Bvh4 *)calloc(1, sizeof(Bvh4));
    int *fb = (int *)calloc(N_PIX, sizeof(int));

    build_scene(sc);
    uint64_t bvh4_fnv = build_bvh4(sc, bvh);

    Cam cam;
    cam.p = v3(0.0, 1.85, 5.10);
    cam.fwd = vnorm(vsub(v3(0.0, 1.45, -0.5), cam.p));
    cam.rt = vnorm(vcross(cam.fwd, v3(0.0, 1.0, 0.0)));
    cam.up = vcross(cam.rt, cam.fwd);
    double tan_half = 0.44;

    double light_area = 1.8 * 1.4;
    Vec3 light_em = v3(14.0, 12.6, 10.8);
    Vec3 light_n = v3(0.0, -1.0, 0.0);

    int64_t st_rays = 0;
    int64_t st_primary_hits = 0;
    int64_t st_bounce_hits = 0;
    int64_t st_shadow_rays = 0;
    int64_t st_shadow_vis = 0;
    int64_t st_nodes = 0;
    int64_t st_aabbs = 0;
    int64_t st_tris = 0;

    double total_hdr_energy = 0.0;
    uint64_t rad_fnv = 14695981039346656037ULL;

    for (int py = 0; py < RES_H; py++) {
        for (int px = 0; px < RES_W; px++) {
            uint32_t rng = (uint32_t)(((py * RES_W + px + 1) * 747796405U + 2891336453U) & 0xffffffffU);
            Vec3 acc = v3(0.0, 0.0, 0.0);

            for (int s = 0; s < spp; s++) {
                rng = rng_next(rng);
                double jx = rng_u01(rng);
                rng = rng_next(rng);
                double jy = rng_u01(rng);

                double ndc_x = (2.0 * ((double)px + jx) / (double)RES_W - 1.0) * tan_half;
                double ndc_y = (1.0 - 2.0 * ((double)py + jy) / (double)RES_H) * tan_half;
                Vec3 ro = cam.p;
                Vec3 rd = vnorm(vadd(cam.fwd, vadd(vmul(cam.rt, ndc_x), vmul(cam.up, ndc_y))));

                Vec3 tp = v3(1.0, 1.0, 1.0);
                Vec3 rad = v3(0.0, 0.0, 0.0);
                int prev_spec = 1;

                for (int bounce = 0; bounce < MAX_BOUNCES; bounce++) {
                    st_rays++;
                    HitInfo hi = trace_bvh4(sc, bvh, ro, rd, 1.0e20);
                    st_nodes += hi.nodes_visited;
                    st_aabbs += hi.aabb_tests;
                    st_tris += hi.tri_tests;

                    if (!hi.hit) {
                        double t_sky = 0.5 * (rd.y + 1.0);
                        Vec3 env = v3(0.06 + 0.14 * t_sky, 0.07 + 0.16 * t_sky, 0.10 + 0.22 * t_sky);
                        rad = vadd(rad, vhad(tp, env));
                        break;
                    }
                    if (bounce == 0) st_primary_hits++;
                    else st_bounce_hits++;

                    int ti = hi.tri;
                    int no = ti * NRM_STRIDE;
                    int mo = ti * MAT_STRIDE;
                    double w0 = 1.0 - hi.u - hi.v;
                    Vec3 n = vnorm(v3(
                        sc->nrm[no + 0] * w0 + sc->nrm[no + 3] * hi.u + sc->nrm[no + 6] * hi.v,
                        sc->nrm[no + 1] * w0 + sc->nrm[no + 4] * hi.u + sc->nrm[no + 7] * hi.v,
                        sc->nrm[no + 2] * w0 + sc->nrm[no + 5] * hi.u + sc->nrm[no + 8] * hi.v
                    ));
                    Vec3 v = vmul(rd, -1.0);
                    if (vdot(n, v) < 0.0) n = vmul(n, -1.0);

                    Vec3 alb = v3(sc->mat[mo + 0], sc->mat[mo + 1], sc->mat[mo + 2]);
                    double met = sc->mat[mo + 3];
                    double rgh = sc->mat[mo + 4];
                    Vec3 em = v3(sc->mat[mo + 5], sc->mat[mo + 6], sc->mat[mo + 7]);

                    if (em.x > 0.0 || em.y > 0.0 || em.z > 0.0) {
                        if (bounce == 0 || prev_spec) {
                            rad = vadd(rad, vhad(tp, em));
                        }
                        break;
                    }

                    Vec3 wp = vadd(ro, vmul(rd, hi.t));
                    Vec3 origin_off = vadd(wp, vmul(n, 2.0e-3));

                    rng = rng_next(rng);
                    double lu1 = rng_u01(rng);
                    rng = rng_next(rng);
                    double lu2 = rng_u01(rng);
                    Vec3 lp = v3(-0.9 + 1.8 * lu1, 4.155, -0.7 + 1.4 * lu2);
                    Vec3 to_l = vsub(lp, origin_off);
                    double d2 = vdot(to_l, to_l);
                    double dist = sqrt(d2);
                    Vec3 ld = vmul(to_l, 1.0 / dist);
                    double ndotl = vdot(n, ld);
                    double cos_l = vdot(light_n, vmul(ld, -1.0));

                    if (ndotl > 0.0 && cos_l > 0.0) {
                        st_shadow_rays++;
                        HitInfo sh = trace_bvh4(sc, bvh, origin_off, ld, dist - 4.0e-3);
                        st_nodes += sh.nodes_visited;
                        st_aabbs += sh.aabb_tests;
                        st_tris += sh.tri_tests;
                        if (!sh.hit) {
                            st_shadow_vis++;
                            Vec3 brdf = eval_ggx_brdf(n, v, ld, alb, met, rgh);
                            double geom = (ndotl * cos_l * light_area) / (d2 + 1.0e-6);
                            Vec3 contrib = vmul(vhad(tp, vhad(brdf, light_em)), geom);
                            rad = vadd(rad, v3(fmin2(contrib.x, 8.0), fmin2(contrib.y, 8.0), fmin2(contrib.z, 8.0)));
                        }
                    }

                    double p_spec = cf(0.15 + 0.72 * met + 0.13 * (1.0 - rgh), 0.15, 0.90);
                    rng = rng_next(rng);
                    double u_lobe = rng_u01(rng);
                    rng = rng_next(rng);
                    double u1 = rng_u01(rng);
                    rng = rng_next(rng);
                    double u2 = rng_u01(rng);

                    Vec3 T, B;
                    make_onb(n, &T, &B);
                    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met,
                                 0.04 + (alb.y - 0.04) * met,
                                 0.04 + (alb.z - 0.04) * met);
                    Vec3 next_dir;

                    if (u_lobe < p_spec) {
                        double alpha = fmax2(rgh * rgh, 0.02);
                        double a2 = alpha * alpha;
                        double cos_th = sqrt(cf((1.0 - u1) / (1.0 + (a2 - 1.0) * u1), 0.0, 1.0));
                        double sin_th = sqrt(fmax2(0.0, 1.0 - cos_th * cos_th));
                        double phi = 2.0 * PI_V * u2;
                        Vec3 h_loc = v3(sin_th * fcos(phi), sin_th * fsin(phi), cos_th);
                        Vec3 H = vnorm(vadd(vadd(vmul(T, h_loc.x), vmul(B, h_loc.y)), vmul(n, h_loc.z)));
                        double vdoth = vdot(v, H);
                        if (vdoth <= 1.0e-5) break;
                        next_dir = vnorm(vsub(vmul(H, 2.0 * vdoth), v));
                        double ndotl_i = vdot(n, next_dir);
                        if (ndotl_i <= 1.0e-5) break;
                        double ndotv = fmax2(vdot(n, v), 1.0e-5);
                        double ndoth = fmax2(vdot(n, H), 1.0e-5);
                        Vec3 F = fresnel_schlick(vdoth, f0);
                        double r1 = rgh + 1.0;
                        double k = (r1 * r1) * 0.125;
                        double G = smith_g1(ndotv, k) * smith_g1(ndotl_i, k);
                        double w_s = fmin2((G * vdoth) / (ndotv * ndoth * p_spec + 1.0e-6), 4.0);
                        tp = vhad(tp, vmul(F, w_s));
                        prev_spec = (rgh < 0.25) ? 1 : 0;
                    } else {
                        double r_d = sqrt(u1);
                        double phi = 2.0 * PI_V * u2;
                        double z_d = sqrt(fmax2(0.0, 1.0 - u1));
                        next_dir = vnorm(vadd(vadd(vmul(T, r_d * fcos(phi)), vmul(B, r_d * fsin(phi))), vmul(n, z_d)));
                        double inv_pd = 1.0 / (1.0 - p_spec);
                        Vec3 diff_w = v3((1.0 - f0.x) * (1.0 - met) * alb.x * inv_pd,
                                         (1.0 - f0.y) * (1.0 - met) * alb.y * inv_pd,
                                         (1.0 - f0.z) * (1.0 - met) * alb.z * inv_pd);
                        tp = vhad(tp, diff_w);
                        prev_spec = 0;
                    }

                    if (bounce >= 1) {
                        double p_rr = cf(fmax2(tp.x, fmax2(tp.y, tp.z)), 0.10, 0.95);
                        rng = rng_next(rng);
                        if (rng_u01(rng) > p_rr) break;
                        tp = vmul(tp, 1.0 / p_rr);
                    }

                    ro = origin_off;
                    rd = next_dir;
                }
                acc = vadd(acc, rad);
            }

            Vec3 col = vmul(acc, 1.0 / (double)spp);
            total_hdr_energy += col.x + col.y + col.z;
            rad_fnv = fnv64_step(rad_fnv, ri64((col.x + col.y + col.z) * 10000.0));
            int rgb = (q8(aces_ch(col.x)) << 16) | (q8(aces_ch(col.y)) << 8) | q8(aces_ch(col.z));
            fb[py * RES_W + px] = rgb;
        }
    }

    uint64_t fb_fnv = 14695981039346656037ULL;
    for (int p = 0; p < N_PIX; p++) {
        fb_fnv = fnv64_step(fb_fnv, (int64_t)fb[p]);
    }

    printf("raytrace_bvh4_ggx_pathtrace scale=%d res=%dx%d spp=%d bounces=%d tris=%d bvh4_nodes=%d bvh4_leaves=%d bvh4_depth=%d\n",
           scale, RES_W, RES_H, spp, MAX_BOUNCES, sc->n_tris, bvh->node_count, bvh->leaf_count, bvh->max_depth);
    printf("stats rays=%lld primary_hits=%lld bounce_hits=%lld shadow_rays=%lld shadow_vis=%lld bvh4_nodes=%lld aabb_tests=%lld tri_tests=%lld\n",
           (long long)st_rays, (long long)st_primary_hits, (long long)st_bounce_hits,
           (long long)st_shadow_rays, (long long)st_shadow_vis,
           (long long)st_nodes, (long long)st_aabbs, (long long)st_tris);
    printf("result hdr_energy_e4=%lld bvh4_fnv64=%016llx rad_fnv64=%016llx fb_fnv64=%016llx\n",
           (long long)ri64(total_hdr_energy * 10000.0),
           (unsigned long long)bvh4_fnv,
           (unsigned long long)rad_fnv,
           (unsigned long long)fb_fnv);

    free(sc);
    free(bvh);
    free(fb);
    return 0;
}
