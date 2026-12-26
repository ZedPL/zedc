/*
 * SAH Binned BVH Builder + 4-Ray Coherent Packet Intersection Tracer (C99 Reference)
 *
 * Procedural 4,084-triangle multi-material 3D scene generated with a fixed xorshift32
 * seed (180 faceted icosahedra + 40 faceted crystal pillars + 4 studio floor/backdrop
 * triangles), 16-bin Surface-Area-Heuristic (SAH) iterative BVH builder with midpoint
 * fallback, 2x2 coherent 4-ray packet BVH traversal (per-lane active masks, slab AABB
 * culling, split-axis near-child-first ordering, 4-lane Moller-Trumbore triangle
 * intersection), 4-ray coherent shadow packet tracing with all-occluded early exit,
 * Blinn-Phong + hemisphere ambient shading, Reinhard + sqrt tone mapping, and
 * overflow-free 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MAX_NODES = 10240,
    MAX_LEAF = 4,
    N_BINS = 16,
    STACK_CAP = 64,
    IMG_W = 384,
    BASE_H = 288,
    NUM_ICOS = 180,
    NUM_PILLARS = 40
};

static const double INF_D = 1.0e30;
static const double EPS_MT = 1.0e-9;
static const double T_MIN = 1.0e-4;
static const double C_TRAV = 1.0;
static const double C_ISECT = 1.5;

static const int64_t PRNG_SEED = 1592636529LL;
static const int64_t FNV_HI = 3421674724LL;
static const int64_t FNV_LO = 2216829733LL;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn;
    Vec3 mx;
} Aabb;

typedef struct {
    Vec3 o;
    Vec3 d;
    Vec3 inv;
} Ray;

typedef struct {
    Ray r0, r1, r2, r3;
} Packet4;

typedef struct {
    Vec3 kd;
    double ks;
    int64_t shininess;
} Material;

typedef struct {
    double *geom; /* stride 21: v0(3) e1(3) e2(3) mn(3) mx(3) cen(3) nrm(3) */
    int64_t *mat;
    int64_t len;
    int64_t cap;
} Mesh;

typedef struct {
    double *bb;    /* stride 6: min(3), max(3) */
    int64_t *tr;   /* stride 4: left_or_first, right_or_count, axis, is_leaf */
    int64_t *prim; /* length = num_tris */
    int64_t node_count;
} Bvh;

typedef struct {
    int64_t axis;
    int64_t bin;
    double cost;
    double cmin;
    double inv_ext;
} SahBest;

typedef struct {
    int64_t tri0, tri1, tri2, tri3;
    double t0, t1, t2, t3;
    int64_t nodes;
    int64_t full4;
    int64_t leaves;
    int64_t tri_tests;
} Hit4;

typedef struct {
    int64_t occ_mask;
    int64_t nodes;
    int64_t leaves;
    int64_t tri_tests;
} Shadow4;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fabs64(double x) { return x < 0.0 ? -x : x; }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 v3_min(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}

static inline Vec3 v3_max(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = sqrt(v3_dot(a, a));
    if (len <= 1.0e-12) {
        return v3(0.0, 0.0, 0.0);
    }
    double inv = 1.0 / len;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static inline double safe_inv(double d) {
    if (d >= 0.0 && d < EPS_MT) {
        return 1.0e9;
    }
    if (d < 0.0 && d > -EPS_MT) {
        return -1.0e9;
    }
    return 1.0 / d;
}

static inline Ray make_ray(Vec3 o, Vec3 d) {
    Ray r;
    r.o = o;
    r.d = d;
    r.inv = v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z));
    return r;
}

static inline Aabb aabb_empty(void) {
    Aabb b;
    b.mn = v3(INF_D, INF_D, INF_D);
    b.mx = v3(-INF_D, -INF_D, -INF_D);
    return b;
}

static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r;
    r.mn = v3_min(a.mn, b.mn);
    r.mx = v3_max(a.mx, b.mx);
    return r;
}

static inline double aabb_area(Aabb b) {
    double dx = b.mx.x - b.mn.x;
    double dy = b.mx.y - b.mn.y;
    double dz = b.mx.z - b.mn.z;
    if (dx < 0.0 || dy < 0.0 || dz < 0.0) {
        return 0.0;
    }
    return dx * dy + dy * dz + dz * dx;
}

static inline int64_t rng_next(int64_t s) {
    int64_t x1 = (s ^ ((s * 8192LL) & 4294967295LL)) & 4294967295LL;
    int64_t x2 = (x1 ^ (x1 >> 17)) & 4294967295LL;
    int64_t x3 = (x2 ^ ((x2 * 32LL) & 4294967295LL)) & 4294967295LL;
    return x3;
}

static inline double rng_u01(int64_t s) {
    return (double)(s & 16777215LL) / 16777216.0;
}

static inline Hash64 fnv64_step(Hash64 h, int64_t v) {
    int64_t lo_x = h.lo ^ (v & 4294967295LL);
    int64_t lo_prod = lo_x * 435LL;
    int64_t hi_new = (h.hi * 435LL + (lo_prod / 4294967296LL) + (lo_x & 16777215LL) * 256LL) & 4294967295LL;
    Hash64 r = {hi_new, lo_prod & 4294967295LL};
    return r;
}

static void mesh_push_tri(Mesh *m, Vec3 a, Vec3 b, Vec3 c, int64_t mat_id) {
    if (m->len >= m->cap) {
        int64_t ncap = m->cap == 0 ? 512 : m->cap * 2;
        m->geom = (double *)realloc(m->geom, (size_t)ncap * 21u * sizeof(double));
        m->mat = (int64_t *)realloc(m->mat, (size_t)ncap * sizeof(int64_t));
        m->cap = ncap;
    }
    Vec3 e1 = v3_sub(b, a);
    Vec3 e2 = v3_sub(c, a);
    Vec3 mn = v3_min(v3_min(a, b), c);
    Vec3 mx = v3_max(v3_max(a, b), c);
    Vec3 cen = v3(0.5 * (mn.x + mx.x), 0.5 * (mn.y + mx.y), 0.5 * (mn.z + mx.z));
    Vec3 nrm = v3_norm(v3_cross(e1, e2));
    double *g = m->geom + m->len * 21;
    g[0] = a.x;   g[1] = a.y;   g[2] = a.z;
    g[3] = e1.x;  g[4] = e1.y;  g[5] = e1.z;
    g[6] = e2.x;  g[7] = e2.y;  g[8] = e2.z;
    g[9] = mn.x;  g[10] = mn.y; g[11] = mn.z;
    g[12] = mx.x; g[13] = mx.y; g[14] = mx.z;
    g[15] = cen.x; g[16] = cen.y; g[17] = cen.z;
    g[18] = nrm.x; g[19] = nrm.y; g[20] = nrm.z;
    m->mat[m->len] = mat_id;
    m->len += 1;
}

static void mesh_push_quad(Mesh *m, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int64_t mat_id) {
    mesh_push_tri(m, a, b, c, mat_id);
    mesh_push_tri(m, a, c, d, mat_id);
}

static inline Vec3 xform_pt(Vec3 local_p, Vec3 cen, Vec3 rx, Vec3 ry, Vec3 rz, double rad) {
    double px = local_p.x * rad;
    double py = local_p.y * rad;
    double pz = local_p.z * rad;
    return v3(
        cen.x + rx.x * px + ry.x * py + rz.x * pz,
        cen.y + rx.y * px + ry.y * py + rz.y * pz,
        cen.z + rx.z * px + ry.z * py + rz.z * pz
    );
}

static void add_rotated_ico(Mesh *m, Vec3 cen, Vec3 rx, Vec3 ry, Vec3 rz, double rad, int64_t mat_id) {
    double phi = 0.5 * (1.0 + sqrt(5.0));
    Vec3 raw[12] = {
        v3_norm(v3(-1.0,  phi, 0.0)), v3_norm(v3( 1.0,  phi, 0.0)),
        v3_norm(v3(-1.0, -phi, 0.0)), v3_norm(v3( 1.0, -phi, 0.0)),
        v3_norm(v3( 0.0, -1.0,  phi)), v3_norm(v3( 0.0,  1.0,  phi)),
        v3_norm(v3( 0.0, -1.0, -phi)), v3_norm(v3( 0.0,  1.0, -phi)),
        v3_norm(v3( phi, 0.0, -1.0)), v3_norm(v3( phi, 0.0,  1.0)),
        v3_norm(v3(-phi, 0.0, -1.0)), v3_norm(v3(-phi, 0.0,  1.0))
    };
    static const int faces[20][3] = {
        {0, 11, 5}, {0, 5, 1},  {0, 1, 7},  {0, 7, 10}, {0, 10, 11},
        {1, 5, 9},  {5, 11, 4}, {11, 10, 2},{10, 7, 6}, {7, 1, 8},
        {3, 9, 4},  {3, 4, 2},  {3, 2, 6},  {3, 6, 8},  {3, 8, 9},
        {4, 9, 5},  {2, 4, 11}, {6, 2, 10}, {8, 6, 7},  {9, 8, 1}
    };
    Vec3 v[12];
    for (int i = 0; i < 12; i++) {
        v[i] = xform_pt(raw[i], cen, rx, ry, rz, rad);
    }
    for (int f = 0; f < 20; f++) {
        mesh_push_tri(m, v[faces[f][0]], v[faces[f][1]], v[faces[f][2]], mat_id);
    }
}

static void add_crystal_pillar(Mesh *m, Vec3 base, double r, double h, int64_t mat_id) {
    Vec3 b0 = v3(base.x + r, base.y, base.z);
    Vec3 b1 = v3(base.x, base.y, base.z + r);
    Vec3 b2 = v3(base.x - r, base.y, base.z);
    Vec3 b3 = v3(base.x, base.y, base.z - r);
    double ym = base.y + h * 0.72;
    Vec3 t0 = v3(base.x + r * 0.78, ym, base.z);
    Vec3 t1 = v3(base.x, ym, base.z + r * 0.78);
    Vec3 t2 = v3(base.x - r * 0.78, ym, base.z);
    Vec3 t3 = v3(base.x, ym, base.z - r * 0.78);
    Vec3 apex = v3(base.x, base.y + h, base.z);
    mesh_push_quad(m, b0, b1, t1, t0, mat_id);
    mesh_push_quad(m, b1, b2, t2, t1, mat_id);
    mesh_push_quad(m, b2, b3, t3, t2, mat_id);
    mesh_push_quad(m, b3, b0, t0, t3, mat_id);
    mesh_push_tri(m, t0, t1, apex, mat_id);
    mesh_push_tri(m, t1, t2, apex, mat_id);
    mesh_push_tri(m, t2, t3, apex, mat_id);
    mesh_push_tri(m, t3, t0, apex, mat_id);
}

static Mesh build_scene(void) {
    Mesh m = {NULL, NULL, 0, 0};
    /* Ground plane & backdrop (4 triangles) */
    mesh_push_quad(&m, v3(-9.0, -1.2, 4.0), v3(9.0, -1.2, 4.0), v3(9.0, -1.2, -14.0), v3(-9.0, -1.2, -14.0), 0);
    mesh_push_quad(&m, v3(-9.0, -1.2, -14.0), v3(9.0, -1.2, -14.0), v3(9.0, 7.5, -14.0), v3(-9.0, 7.5, -14.0), 1);

    int64_t rng = PRNG_SEED;
    for (int64_t i = 0; i < NUM_ICOS; i++) {
        rng = rng_next(rng);
        double ux = rng_u01(rng);
        rng = rng_next(rng);
        double uy = rng_u01(rng);
        rng = rng_next(rng);
        double uz = rng_u01(rng);
        rng = rng_next(rng);
        double ur = rng_u01(rng);
        rng = rng_next(rng);
        double ax = rng_u01(rng) * 2.0 - 1.0;
        rng = rng_next(rng);
        double ay = rng_u01(rng) * 2.0 - 1.0;
        rng = rng_next(rng);
        double az = rng_u01(rng) * 2.0 - 1.0;

        Vec3 cen = v3((ux - 0.5) * 11.2, -0.85 + uy * 4.4, -1.8 - uz * 10.6);
        double rad = 0.16 + ur * 0.34;
        Vec3 rz = v3_norm(v3(ax, ay + 0.15, az));
        Vec3 up = fabs64(rz.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
        Vec3 rx = v3_norm(v3_cross(up, rz));
        Vec3 ry = v3_cross(rz, rx);
        int64_t mat_id = 2 + (i % 6);
        add_rotated_ico(&m, cen, rx, ry, rz, rad, mat_id);
    }

    for (int64_t i = 0; i < NUM_PILLARS; i++) {
        rng = rng_next(rng);
        double ux = rng_u01(rng);
        rng = rng_next(rng);
        double uz = rng_u01(rng);
        rng = rng_next(rng);
        double ur = rng_u01(rng);
        rng = rng_next(rng);
        double uh = rng_u01(rng);

        Vec3 base = v3((ux - 0.5) * 12.0, -1.2, -2.2 - uz * 10.5);
        double r = 0.18 + ur * 0.24;
        double h = 0.90 + uh * 2.40;
        int64_t mat_id = 2 + ((i + 3) % 6);
        add_crystal_pillar(&m, base, r, h, mat_id);
    }
    return m;
}

static inline double tri_cen_axis(const Mesh *m, int64_t ti, int64_t axis) {
    return m->geom[ti * 21 + 15 + axis];
}

static inline Aabb tri_aabb(const Mesh *m, int64_t ti) {
    const double *g = m->geom + ti * 21;
    Aabb b;
    b.mn = v3(g[9], g[10], g[11]);
    b.mx = v3(g[12], g[13], g[14]);
    return b;
}

static SahBest eval_sah_axis(const Mesh *m, const int64_t *prim, int64_t start, int64_t count,
                             int64_t axis, double parent_area, SahBest cur) {
    double cmin = INF_D;
    double cmax = -INF_D;
    for (int64_t i = 0; i < count; i++) {
        double c = tri_cen_axis(m, prim[start + i], axis);
        if (c < cmin) cmin = c;
        if (c > cmax) cmax = c;
    }
    double ext = cmax - cmin;
    if (ext <= 1.0e-12) {
        return cur;
    }
    double inv_ext = (double)N_BINS / ext;
    Aabb bin_bb[N_BINS];
    int64_t bin_cnt[N_BINS];
    for (int64_t b = 0; b < N_BINS; b++) {
        bin_bb[b] = aabb_empty();
        bin_cnt[b] = 0;
    }
    for (int64_t i = 0; i < count; i++) {
        int64_t ti = prim[start + i];
        double c = tri_cen_axis(m, ti, axis);
        int64_t bi = (int64_t)((c - cmin) * inv_ext);
        if (bi < 0) bi = 0;
        if (bi >= N_BINS) bi = N_BINS - 1;
        bin_bb[bi] = aabb_union(bin_bb[bi], tri_aabb(m, ti));
        bin_cnt[bi] += 1;
    }

    Aabb left_bb[N_BINS];
    int64_t left_cnt[N_BINS];
    Aabb acc_l = aabb_empty();
    int64_t cnt_l = 0;
    for (int64_t b = 0; b < N_BINS - 1; b++) {
        acc_l = aabb_union(acc_l, bin_bb[b]);
        cnt_l += bin_cnt[b];
        left_bb[b] = acc_l;
        left_cnt[b] = cnt_l;
    }

    Aabb acc_r = aabb_empty();
    int64_t cnt_r = 0;
    SahBest best = cur;
    for (int64_t b = N_BINS - 1; b >= 1; b--) {
        acc_r = aabb_union(acc_r, bin_bb[b]);
        cnt_r += bin_cnt[b];
        int64_t lc = left_cnt[b - 1];
        if (lc > 0 && cnt_r > 0) {
            double area_l = aabb_area(left_bb[b - 1]);
            double area_r = aabb_area(acc_r);
            double cost = C_TRAV + C_ISECT * ((double)lc * area_l + (double)cnt_r * area_r) / parent_area;
            if (cost < best.cost) {
                best.axis = axis;
                best.bin = b;
                best.cost = cost;
                best.cmin = cmin;
                best.inv_ext = inv_ext;
            }
        }
    }
    return best;
}

static Bvh build_bvh(const Mesh *m) {
    Bvh bvh;
    bvh.bb = (double *)calloc((size_t)MAX_NODES * 6u, sizeof(double));
    bvh.tr = (int64_t *)calloc((size_t)MAX_NODES * 4u, sizeof(int64_t));
    bvh.prim = (int64_t *)malloc((size_t)m->len * sizeof(int64_t));
    for (int64_t i = 0; i < m->len; i++) {
        bvh.prim[i] = i;
    }
    bvh.node_count = 1;

    int64_t st_node[STACK_CAP];
    int64_t st_start[STACK_CAP];
    int64_t st_count[STACK_CAP];
    int64_t sp = 1;
    st_node[0] = 0;
    st_start[0] = 0;
    st_count[0] = m->len;

    while (sp > 0) {
        sp -= 1;
        int64_t ni = st_node[sp];
        int64_t start = st_start[sp];
        int64_t count = st_count[sp];

        Aabb nb = aabb_empty();
        for (int64_t i = 0; i < count; i++) {
            nb = aabb_union(nb, tri_aabb(m, bvh.prim[start + i]));
        }
        bvh.bb[ni * 6 + 0] = nb.mn.x;
        bvh.bb[ni * 6 + 1] = nb.mn.y;
        bvh.bb[ni * 6 + 2] = nb.mn.z;
        bvh.bb[ni * 6 + 3] = nb.mx.x;
        bvh.bb[ni * 6 + 4] = nb.mx.y;
        bvh.bb[ni * 6 + 5] = nb.mx.z;

        double p_area = aabb_area(nb);
        int make_leaf = (count <= MAX_LEAF) || (p_area <= 1.0e-12) || (bvh.node_count + 2 > MAX_NODES) ||
                        (sp + 2 > STACK_CAP);
        int64_t split_mid = -1;
        int64_t split_axis = 0;

        if (!make_leaf) {
            SahBest best = {-1, 0, INF_D, 0.0, 0.0};
            best = eval_sah_axis(m, bvh.prim, start, count, 0, p_area, best);
            best = eval_sah_axis(m, bvh.prim, start, count, 1, p_area, best);
            best = eval_sah_axis(m, bvh.prim, start, count, 2, p_area, best);
            double leaf_cost = C_ISECT * (double)count;
            if (best.axis >= 0 && best.cost < leaf_cost) {
                int64_t lo = start;
                int64_t hi = start + count - 1;
                while (lo <= hi) {
                    double c = tri_cen_axis(m, bvh.prim[lo], best.axis);
                    int64_t bi = (int64_t)((c - best.cmin) * best.inv_ext);
                    if (bi < 0) bi = 0;
                    if (bi >= N_BINS) bi = N_BINS - 1;
                    if (bi < best.bin) {
                        lo += 1;
                    } else {
                        int64_t tmp = bvh.prim[lo];
                        bvh.prim[lo] = bvh.prim[hi];
                        bvh.prim[hi] = tmp;
                        hi -= 1;
                    }
                }
                if (lo > start && lo < start + count) {
                    split_mid = lo;
                    split_axis = best.axis;
                }
            }
            if (split_mid < 0 && count > MAX_LEAF * 2) {
                double dx = nb.mx.x - nb.mn.x;
                double dy = nb.mx.y - nb.mn.y;
                double dz = nb.mx.z - nb.mn.z;
                split_axis = (dx >= dy && dx >= dz) ? 0 : (dy >= dz ? 1 : 2);
                split_mid = start + count / 2;
            }
        }

        if (split_mid < 0) {
            bvh.tr[ni * 4 + 0] = start;
            bvh.tr[ni * 4 + 1] = count;
            bvh.tr[ni * 4 + 2] = 0;
            bvh.tr[ni * 4 + 3] = 1;
        } else {
            int64_t lc = bvh.node_count;
            int64_t rc = bvh.node_count + 1;
            bvh.node_count += 2;
            bvh.tr[ni * 4 + 0] = lc;
            bvh.tr[ni * 4 + 1] = rc;
            bvh.tr[ni * 4 + 2] = split_axis;
            bvh.tr[ni * 4 + 3] = 0;
            st_node[sp] = rc;
            st_start[sp] = split_mid;
            st_count[sp] = start + count - split_mid;
            st_node[sp + 1] = lc;
            st_start[sp + 1] = start;
            st_count[sp + 1] = split_mid - start;
            sp += 2;
        }
    }
    return bvh;
}

static inline int ray_aabb_hit(Ray r, double x0, double y0, double z0,
                               double x1, double y1, double z1, double tmax_in) {
    double tx1 = (x0 - r.o.x) * r.inv.x;
    double tx2 = (x1 - r.o.x) * r.inv.x;
    double tmin = fmin2(tx1, tx2);
    double tmax = fmax2(tx1, tx2);

    double ty1 = (y0 - r.o.y) * r.inv.y;
    double ty2 = (y1 - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax = fmin2(tmax, fmax2(ty1, ty2));

    double tz1 = (z0 - r.o.z) * r.inv.z;
    double tz2 = (z1 - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax = fmin2(tmax, fmax2(tz1, tz2));

    return (tmax >= fmax2(T_MIN, tmin)) && (tmin <= tmax_in);
}

static inline int64_t packet_aabb_mask(const Bvh *bvh, int64_t ni, Packet4 pkt,
                                       double t0, double t1, double t2, double t3) {
    const double *bb = bvh->bb + ni * 6;
    double x0 = bb[0], y0 = bb[1], z0 = bb[2];
    double x1 = bb[3], y1 = bb[4], z1 = bb[5];
    int64_t mask = 0;
    if (t0 > T_MIN && ray_aabb_hit(pkt.r0, x0, y0, z0, x1, y1, z1, t0)) mask |= 1;
    if (t1 > T_MIN && ray_aabb_hit(pkt.r1, x0, y0, z0, x1, y1, z1, t1)) mask |= 2;
    if (t2 > T_MIN && ray_aabb_hit(pkt.r2, x0, y0, z0, x1, y1, z1, t2)) mask |= 4;
    if (t3 > T_MIN && ray_aabb_hit(pkt.r3, x0, y0, z0, x1, y1, z1, t3)) mask |= 8;
    return mask;
}

static inline double ray_tri_mt(Ray r, Vec3 v0, Vec3 e1, Vec3 e2, double tmax) {
    Vec3 pvec = v3_cross(r.d, e2);
    double det = v3_dot(e1, pvec);
    if (fabs64(det) <= EPS_MT) {
        return -1.0;
    }
    double inv_det = 1.0 / det;
    Vec3 tvec = v3_sub(r.o, v0);
    double u = v3_dot(tvec, pvec) * inv_det;
    if (u < 0.0 || u > 1.0) {
        return -1.0;
    }
    Vec3 qvec = v3_cross(tvec, e1);
    double v = v3_dot(r.d, qvec) * inv_det;
    if (v < 0.0 || u + v > 1.0) {
        return -1.0;
    }
    double t = v3_dot(e2, qvec) * inv_det;
    if (t > T_MIN && t < tmax) {
        return t;
    }
    return -1.0;
}

static inline int ray_dir_neg_axis(Ray r, int64_t axis) {
    if (axis == 0) return r.d.x < 0.0;
    if (axis == 1) return r.d.y < 0.0;
    return r.d.z < 0.0;
}

static Hit4 trace_packet4(const Mesh *m, const Bvh *bvh, Packet4 pkt) {
    Hit4 out = {-1, -1, -1, -1, INF_D, INF_D, INF_D, INF_D, 0, 0, 0, 0};
    int64_t root_mask = packet_aabb_mask(bvh, 0, pkt, out.t0, out.t1, out.t2, out.t3);
    if (root_mask == 0) {
        return out;
    }

    int64_t stack[STACK_CAP];
    int64_t sp = 1;
    stack[0] = 0;

    while (sp > 0) {
        sp -= 1;
        int64_t ni = stack[sp];
        out.nodes += 1;
        int64_t f0 = bvh->tr[ni * 4 + 0];
        int64_t f1 = bvh->tr[ni * 4 + 1];
        int64_t axis = bvh->tr[ni * 4 + 2];
        int64_t is_leaf = bvh->tr[ni * 4 + 3];

        if (is_leaf != 0) {
            out.leaves += 1;
            int64_t leaf_mask = packet_aabb_mask(bvh, ni, pkt, out.t0, out.t1, out.t2, out.t3);
            if (leaf_mask == 15) {
                out.full4 += 1;
            }
            if (leaf_mask != 0) {
                for (int64_t i = 0; i < f1; i++) {
                    int64_t ti = bvh->prim[f0 + i];
                    const double *g = m->geom + ti * 21;
                    Vec3 v0 = v3(g[0], g[1], g[2]);
                    Vec3 e1 = v3(g[3], g[4], g[5]);
                    Vec3 e2 = v3(g[6], g[7], g[8]);
                    out.tri_tests += 1;
                    if ((leaf_mask & 1) != 0) {
                        double th = ray_tri_mt(pkt.r0, v0, e1, e2, out.t0);
                        if (th > 0.0) { out.t0 = th; out.tri0 = ti; }
                    }
                    if ((leaf_mask & 2) != 0) {
                        double th = ray_tri_mt(pkt.r1, v0, e1, e2, out.t1);
                        if (th > 0.0) { out.t1 = th; out.tri1 = ti; }
                    }
                    if ((leaf_mask & 4) != 0) {
                        double th = ray_tri_mt(pkt.r2, v0, e1, e2, out.t2);
                        if (th > 0.0) { out.t2 = th; out.tri2 = ti; }
                    }
                    if ((leaf_mask & 8) != 0) {
                        double th = ray_tri_mt(pkt.r3, v0, e1, e2, out.t3);
                        if (th > 0.0) { out.t3 = th; out.tri3 = ti; }
                    }
                }
            }
        } else {
            int64_t ml = packet_aabb_mask(bvh, f0, pkt, out.t0, out.t1, out.t2, out.t3);
            int64_t mr = packet_aabb_mask(bvh, f1, pkt, out.t0, out.t1, out.t2, out.t3);
            if (ml == 15) out.full4 += 1;
            if (mr == 15) out.full4 += 1;
            if (ml != 0 && mr != 0) {
                if (ray_dir_neg_axis(pkt.r0, axis)) {
                    stack[sp] = f0;
                    stack[sp + 1] = f1;
                } else {
                    stack[sp] = f1;
                    stack[sp + 1] = f0;
                }
                sp += 2;
            } else if (ml != 0) {
                stack[sp] = f0;
                sp += 1;
            } else if (mr != 0) {
                stack[sp] = f1;
                sp += 1;
            }
        }
    }
    return out;
}

static Shadow4 trace_shadow_packet4(const Mesh *m, const Bvh *bvh, Packet4 pkt,
                                    double t0, double t1, double t2, double t3,
                                    int64_t active_mask) {
    Shadow4 out = {0, 0, 0, 0};
    if (active_mask == 0) {
        return out;
    }
    int64_t rem = active_mask;
    double lt0 = (rem & 1) != 0 ? t0 : 0.0;
    double lt1 = (rem & 2) != 0 ? t1 : 0.0;
    double lt2 = (rem & 4) != 0 ? t2 : 0.0;
    double lt3 = (rem & 8) != 0 ? t3 : 0.0;
    if (packet_aabb_mask(bvh, 0, pkt, lt0, lt1, lt2, lt3) == 0) {
        return out;
    }

    int64_t stack[STACK_CAP];
    int64_t sp = 1;
    stack[0] = 0;

    while (sp > 0 && rem != 0) {
        sp -= 1;
        int64_t ni = stack[sp];
        out.nodes += 1;
        int64_t f0 = bvh->tr[ni * 4 + 0];
        int64_t f1 = bvh->tr[ni * 4 + 1];
        int64_t is_leaf = bvh->tr[ni * 4 + 3];

        lt0 = (rem & 1) != 0 ? t0 : 0.0;
        lt1 = (rem & 2) != 0 ? t1 : 0.0;
        lt2 = (rem & 4) != 0 ? t2 : 0.0;
        lt3 = (rem & 8) != 0 ? t3 : 0.0;

        if (is_leaf != 0) {
            out.leaves += 1;
            int64_t lm = packet_aabb_mask(bvh, ni, pkt, lt0, lt1, lt2, lt3);
            if (lm != 0) {
                for (int64_t i = 0; i < f1 && rem != 0; i++) {
                    int64_t ti = bvh->prim[f0 + i];
                    const double *g = m->geom + ti * 21;
                    Vec3 v0 = v3(g[0], g[1], g[2]);
                    Vec3 e1 = v3(g[3], g[4], g[5]);
                    Vec3 e2 = v3(g[6], g[7], g[8]);
                    out.tri_tests += 1;
                    if ((lm & rem & 1) != 0 && ray_tri_mt(pkt.r0, v0, e1, e2, t0) > 0.0) {
                        out.occ_mask |= 1;
                        rem &= ~1LL;
                    }
                    if ((lm & rem & 2) != 0 && ray_tri_mt(pkt.r1, v0, e1, e2, t1) > 0.0) {
                        out.occ_mask |= 2;
                        rem &= ~2LL;
                    }
                    if ((lm & rem & 4) != 0 && ray_tri_mt(pkt.r2, v0, e1, e2, t2) > 0.0) {
                        out.occ_mask |= 4;
                        rem &= ~4LL;
                    }
                    if ((lm & rem & 8) != 0 && ray_tri_mt(pkt.r3, v0, e1, e2, t3) > 0.0) {
                        out.occ_mask |= 8;
                        rem &= ~8LL;
                    }
                }
            }
        } else {
            int64_t ml = packet_aabb_mask(bvh, f0, pkt, lt0, lt1, lt2, lt3);
            int64_t mr = packet_aabb_mask(bvh, f1, pkt, lt0, lt1, lt2, lt3);
            if (mr != 0) { stack[sp] = f1; sp += 1; }
            if (ml != 0) { stack[sp] = f0; sp += 1; }
        }
    }
    return out;
}

static Material get_material(int64_t id) {
    if (id == 0) { Material r = {v3(0.56, 0.54, 0.50), 0.12, 16}; return r; }
    if (id == 1) { Material r = {v3(0.22, 0.28, 0.38), 0.08, 12}; return r; }
    if (id == 2) { Material r = {v3(0.84, 0.26, 0.22), 0.35, 32}; return r; }
    if (id == 3) { Material r = {v3(0.22, 0.72, 0.42), 0.30, 24}; return r; }
    if (id == 4) { Material r = {v3(0.24, 0.50, 0.88), 0.42, 48}; return r; }
    if (id == 5) { Material r = {v3(0.90, 0.72, 0.22), 0.38, 36}; return r; }
    if (id == 6) { Material r = {v3(0.76, 0.32, 0.78), 0.32, 28}; return r; }
    Material r = {v3(0.22, 0.76, 0.78), 0.40, 40};
    return r;
}

static double pow_int(double x, int64_t p) {
    double acc = 1.0;
    double base = x;
    int64_t e = p;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc *= base;
        }
        base *= base;
        e /= 2;
    }
    return acc;
}

static Vec3 shade_hit(const Mesh *m, Ray r, int64_t tri, double t, int occluded, Vec3 light_pos) {
    if (tri < 0) {
        double ty = fmax2(0.0, fmin2(1.0, 0.5 * (r.d.y + 1.0)));
        return v3(0.10 + 0.14 * ty, 0.14 + 0.22 * ty, 0.22 + 0.34 * ty);
    }
    const double *g = m->geom + tri * 21;
    Vec3 n = v3(g[18], g[19], g[20]);
    if (v3_dot(n, r.d) > 0.0) {
        n = v3_scale(n, -1.0);
    }
    Vec3 hit_p = v3_add(r.o, v3_scale(r.d, t));
    Material mat = get_material(m->mat[tri]);
    double hemi = 0.5 * (n.y + 1.0);
    Vec3 amb = v3_mul(mat.kd, v3(0.14 + 0.12 * hemi, 0.16 + 0.14 * hemi, 0.20 + 0.16 * hemi));
    if (occluded) {
        return amb;
    }
    Vec3 lvec = v3_sub(light_pos, hit_p);
    double ldist2 = v3_dot(lvec, lvec);
    Vec3 ldir = v3_norm(lvec);
    double ndl = fmax2(0.0, v3_dot(n, ldir));
    double atten = 28.0 / (ldist2 + 8.0);
    Vec3 vdir = v3_scale(r.d, -1.0);
    Vec3 hvec = v3_norm(v3_add(ldir, vdir));
    double spec = mat.ks * pow_int(fmax2(0.0, v3_dot(n, hvec)), mat.shininess);
    Vec3 diff = v3_scale(mat.kd, ndl * atten);
    Vec3 spc = v3_scale(v3(1.0, 0.96, 0.90), spec * atten);
    return v3_add(amb, v3_add(diff, spc));
}

static inline int64_t quantize_chan(double c) {
    double tm = c / (1.0 + c);
    double gm = sqrt(fmax2(0.0, tm));
    int64_t q = (int64_t)(gm * 255.0 + 0.5);
    if (q < 0) return 0;
    if (q > 255) return 255;
    return q;
}

static Ray cam_ray(Vec3 cam_o, int64_t px, int64_t py, double inv_w, double inv_h) {
    double u = 2.0 * ((double)px + 0.5) * inv_w - 1.0;
    double v = 1.0 - 2.0 * ((double)py + 0.5) * inv_h;
    Vec3 rd = v3_norm(v3(u * 1.48, v * 1.08 + 0.06, -1.65));
    return make_ray(cam_o, rd);
}

static Ray make_shadow_ray(const Mesh *m, Ray prim, int64_t tri, double t, Vec3 light_pos, double *out_dist) {
    if (tri < 0) {
        *out_dist = 0.0;
        return make_ray(v3(0.0, 0.0, 0.0), v3(0.0, 1.0, 0.0));
    }
    const double *g = m->geom + tri * 21;
    Vec3 n = v3(g[18], g[19], g[20]);
    if (v3_dot(n, prim.d) > 0.0) {
        n = v3_scale(n, -1.0);
    }
    Vec3 hit_p = v3_add(prim.o, v3_scale(prim.d, t));
    Vec3 orig = v3_add(hit_p, v3_scale(n, 1.0e-3));
    Vec3 to_l = v3_sub(light_pos, orig);
    double dist = sqrt(v3_dot(to_l, to_l));
    *out_dist = dist - 1.0e-3;
    return make_ray(orig, v3_norm(to_l));
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') {
            acc = acc * 10 + (int64_t)(s[i] - '0');
        } else {
            return def_val;
        }
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t img_h = BASE_H * scale;
    int64_t tiles_x = IMG_W / 2;
    int64_t tiles_y = img_h / 2;
    int64_t num_packets = tiles_x * tiles_y;
    int64_t pixels = IMG_W * img_h;

    Mesh mesh = build_scene();
    Bvh bvh = build_bvh(&mesh);

    Vec3 cam_o = v3(0.0, 1.15, 2.35);
    Vec3 light_pos = v3(4.5, 6.8, 1.8);
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)img_h;

    int64_t primary_hits = 0;
    int64_t shadow_hits = 0;
    int64_t packet_nodes = 0;
    int64_t full4_nodes = 0;
    int64_t leaf_visits = 0;
    int64_t tri_tests = 0;
    int64_t rgb_sum = 0;
    Hash64 h = {FNV_HI, FNV_LO};

    for (int64_t pk = 0; pk < num_packets; pk++) {
        int64_t ty = pk / tiles_x;
        int64_t tx = pk % tiles_x;
        int64_t px = tx * 2;
        int64_t py = ty * 2;

        Packet4 pkt;
        pkt.r0 = cam_ray(cam_o, px,     py,     inv_w, inv_h);
        pkt.r1 = cam_ray(cam_o, px + 1, py,     inv_w, inv_h);
        pkt.r2 = cam_ray(cam_o, px,     py + 1, inv_w, inv_h);
        pkt.r3 = cam_ray(cam_o, px + 1, py + 1, inv_w, inv_h);

        Hit4 hit = trace_packet4(&mesh, &bvh, pkt);
        packet_nodes += hit.nodes;
        full4_nodes += hit.full4;
        leaf_visits += hit.leaves;
        tri_tests += hit.tri_tests;

        int64_t act = 0;
        if (hit.tri0 >= 0) { primary_hits += 1; act |= 1; }
        if (hit.tri1 >= 0) { primary_hits += 1; act |= 2; }
        if (hit.tri2 >= 0) { primary_hits += 1; act |= 4; }
        if (hit.tri3 >= 0) { primary_hits += 1; act |= 8; }

        double sd0 = 0.0, sd1 = 0.0, sd2 = 0.0, sd3 = 0.0;
        Packet4 spkt;
        spkt.r0 = make_shadow_ray(&mesh, pkt.r0, hit.tri0, hit.t0, light_pos, &sd0);
        spkt.r1 = make_shadow_ray(&mesh, pkt.r1, hit.tri1, hit.t1, light_pos, &sd1);
        spkt.r2 = make_shadow_ray(&mesh, pkt.r2, hit.tri2, hit.t2, light_pos, &sd2);
        spkt.r3 = make_shadow_ray(&mesh, pkt.r3, hit.tri3, hit.t3, light_pos, &sd3);

        Shadow4 sh = trace_shadow_packet4(&mesh, &bvh, spkt, sd0, sd1, sd2, sd3, act);
        packet_nodes += sh.nodes;
        leaf_visits += sh.leaves;
        tri_tests += sh.tri_tests;

        if ((sh.occ_mask & 1) != 0) shadow_hits += 1;
        if ((sh.occ_mask & 2) != 0) shadow_hits += 1;
        if ((sh.occ_mask & 4) != 0) shadow_hits += 1;
        if ((sh.occ_mask & 8) != 0) shadow_hits += 1;

        Vec3 c0 = shade_hit(&mesh, pkt.r0, hit.tri0, hit.t0, (sh.occ_mask & 1) != 0, light_pos);
        Vec3 c1 = shade_hit(&mesh, pkt.r1, hit.tri1, hit.t1, (sh.occ_mask & 2) != 0, light_pos);
        Vec3 c2 = shade_hit(&mesh, pkt.r2, hit.tri2, hit.t2, (sh.occ_mask & 4) != 0, light_pos);
        Vec3 c3 = shade_hit(&mesh, pkt.r3, hit.tri3, hit.t3, (sh.occ_mask & 8) != 0, light_pos);

        Vec3 cols[4] = {c0, c1, c2, c3};
        for (int i = 0; i < 4; i++) {
            int64_t ri = quantize_chan(cols[i].x);
            int64_t gi = quantize_chan(cols[i].y);
            int64_t bi = quantize_chan(cols[i].z);
            rgb_sum += ri + gi + bi;
            h = fnv64_step(h, ri * 65536LL + gi * 256LL + bi);
        }
    }

    printf("render_bvh_sah_packet_trace scale=%lld tris=%lld bvh_nodes=%lld "
           "width=%lld height=%lld packets=%lld pixels=%lld "
           "primary_hits=%lld shadow_hits=%lld packet_nodes=%lld "
           "full4_nodes=%lld leaf_visits=%lld tri_tests=%lld "
           "rgb_sum=%lld fnv64=%08llx%08llx\n",
           (long long)scale, (long long)mesh.len, (long long)bvh.node_count,
           (long long)IMG_W, (long long)img_h, (long long)num_packets, (long long)pixels,
           (long long)primary_hits, (long long)shadow_hits, (long long)packet_nodes,
           (long long)full4_nodes, (long long)leaf_visits, (long long)tri_tests,
           (long long)rgb_sum, (unsigned long long)h.hi, (unsigned long long)h.lo);

    free(bvh.bb);
    free(bvh.tr);
    free(bvh.prim);
    free(mesh.geom);
    free(mesh.mat);
    return 0;
}
