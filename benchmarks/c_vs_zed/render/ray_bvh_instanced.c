/* Instanced 2-Level SAH BVH Raytracer with Moller-Trumbore Intersection & Metallic Reflections:
 * 4 procedural triangle meshes (32-tri studio floor, 128-tri geodesic sphere, 192-tri torus,
 * 80-tri twisted star crystal; 432 unique triangles) each accelerated by an 8-bin SAH BLAS BVH,
 * instanced 28 times (3,632 instanced triangles) with full 3x3 affine transforms + inverse-transpose
 * normals inside an 8-bin SAH TLAS BVH. Renders 64x64 across 4 camera poses with metallic Schlick
 * Fresnel multi-bounce reflections and 2-light shadow rays.
 *
 * Strict IEEE-754 double + hardware sqrt only (no libm sin/cos/pow, -ffp-contract=off) for 100%
 * bit-identical parity with benchmarks/c_vs_zed/render/ray_bvh_instanced.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 64
#define IMG_H 64
#define N_POSES 4
#define SPP 4
#define MAX_BOUNCES 5

#define N_BLAS 4
#define N_INST 28
#define MAX_TRIS 512
#define TRI_STRIDE 12
#define BOX_STRIDE 9
#define INST_STRIDE 34
#define MAX_BLAS_NODES 1024
#define MAX_TLAS_NODES 64
#define SAH_BINS 8
#define STK_CAP 64

#define M32 4294967295ULL
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    double c, s;
} SinCos;

typedef struct {
    int64_t axis, bin;
    double cost, cmin, inv_ext;
} SahBest;

typedef struct {
    double *bb;
    int64_t *tr;
    int64_t *prim;
    int64_t node_count;
} Bvh;

typedef struct {
    Vec3 o, d, inv;
} Ray;

typedef struct {
    int64_t hit_inst;
    int64_t hit_tri;
    double hit_t;
    Vec3 n;
    int64_t tlas_visits;
    int64_t blas_visits;
    int64_t tri_tests;
} HitRec;

typedef struct {
    double *tris;
    int64_t tri_count;
    int64_t blas_start[N_BLAS];
    int64_t blas_count[N_BLAS];
    int64_t blas_root[N_BLAS];
} MeshPool;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }
static inline double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}
static inline double pow16(double x) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    return x8 * x8;
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 v3_norm(Vec3 a) {
    double l = sqrt(v3_dot(a, a));
    return l > 1.0e-12 ? v3_scale(a, 1.0 / l) : v3(0.0, 1.0, 0.0);
}
static inline Vec3 v3_min(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}
static inline Vec3 v3_max(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}

static inline Aabb aabb_empty(void) {
    Aabb b = {v3(1.0e30, 1.0e30, 1.0e30), v3(-1.0e30, -1.0e30, -1.0e30)};
    return b;
}
static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r = {v3_min(a.mn, b.mn), v3_max(a.mx, b.mx)};
    return r;
}
static inline double aabb_area(Aabb b) {
    double dx = fmax2(0.0, b.mx.x - b.mn.x);
    double dy = fmax2(0.0, b.mx.y - b.mn.y);
    double dz = fmax2(0.0, b.mx.z - b.mn.z);
    return 2.0 * (dx * dy + dy * dz + dz * dx);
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
    SinCos out;
    if (qm == 0) {
        out.c = c1;
        out.s = s1;
    } else if (qm == 1) {
        out.c = -s1;
        out.s = c1;
    } else if (qm == 2) {
        out.c = -c1;
        out.s = -s1;
    } else {
        out.c = s1;
        out.s = -c1;
    }
    return out;
}

static inline int64_t to_q(double x, double scale_f) {
    return (int64_t)(x * scale_f + 0.5);
}

static inline void fnv_byte(int64_t *hi, int64_t *lo, int64_t b) {
    uint64_t xlo = (uint64_t)(*lo) ^ (uint64_t)(b & 255);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + (plo >> 32) + ((xlo & 16777215ULL) << 8)) & M32;
    *hi = (int64_t)nhi;
    *lo = (int64_t)(plo & M32);
}

static void fnv_u32(int64_t *hi, int64_t *lo, int64_t v) {
    fnv_byte(hi, lo, v & 255);
    fnv_byte(hi, lo, (v >> 8) & 255);
    fnv_byte(hi, lo, (v >> 16) & 255);
    fnv_byte(hi, lo, (v >> 24) & 255);
}

/* ---- Procedural Triangle Mesh Builders ---- */

static void push_tri(MeshPool *mp, Vec3 v0, Vec3 v1, Vec3 v2) {
    int64_t o = mp->tri_count * TRI_STRIDE;
    Vec3 e1 = v3_sub(v1, v0);
    Vec3 e2 = v3_sub(v2, v0);
    Vec3 n = v3_norm(v3_cross(e1, e2));
    mp->tris[o + 0] = v0.x;
    mp->tris[o + 1] = v0.y;
    mp->tris[o + 2] = v0.z;
    mp->tris[o + 3] = e1.x;
    mp->tris[o + 4] = e1.y;
    mp->tris[o + 5] = e1.z;
    mp->tris[o + 6] = e2.x;
    mp->tris[o + 7] = e2.y;
    mp->tris[o + 8] = e2.z;
    mp->tris[o + 9] = n.x;
    mp->tris[o + 10] = n.y;
    mp->tris[o + 11] = n.z;
    mp->tri_count++;
}

static void build_floor_mesh(MeshPool *mp) {
    mp->blas_start[0] = mp->tri_count;
    double span = 12.0;
    double step = span / 4.0;
    for (int64_t iz = 0; iz < 4; iz++) {
        for (int64_t ix = 0; ix < 4; ix++) {
            double x0 = -6.0 + (double)ix * step;
            double x1 = x0 + step;
            double z0 = -6.0 + (double)iz * step;
            double z1 = z0 + step;
            Vec3 p00 = v3(x0, 0.0, z0);
            Vec3 p10 = v3(x1, 0.0, z0);
            Vec3 p11 = v3(x1, 0.0, z1);
            Vec3 p01 = v3(x0, 0.0, z1);
            push_tri(mp, p00, p01, p11);
            push_tri(mp, p00, p11, p10);
        }
    }
    mp->blas_count[0] = mp->tri_count - mp->blas_start[0];
}

static void subdiv_oct_face(MeshPool *mp, Vec3 a, Vec3 b, Vec3 c) {
    Vec3 ab = v3_norm(v3_add(a, b));
    Vec3 bc = v3_norm(v3_add(b, c));
    Vec3 ca = v3_norm(v3_add(c, a));
    Vec3 sub[4][3] = {
        {a, ab, ca},
        {ab, b, bc},
        {ca, bc, c},
        {ab, bc, ca}
    };
    for (int64_t k = 0; k < 4; k++) {
        Vec3 p0 = sub[k][0];
        Vec3 p1 = sub[k][1];
        Vec3 p2 = sub[k][2];
        Vec3 m01 = v3_norm(v3_add(p0, p1));
        Vec3 m12 = v3_norm(v3_add(p1, p2));
        Vec3 m20 = v3_norm(v3_add(p2, p0));
        push_tri(mp, p0, m01, m20);
        push_tri(mp, m01, p1, m12);
        push_tri(mp, m20, m12, p2);
        push_tri(mp, m01, m12, m20);
    }
}

static void build_geosphere_mesh(MeshPool *mp) {
    mp->blas_start[1] = mp->tri_count;
    Vec3 px = v3(1.0, 0.0, 0.0);
    Vec3 nx = v3(-1.0, 0.0, 0.0);
    Vec3 py = v3(0.0, 1.0, 0.0);
    Vec3 ny = v3(0.0, -1.0, 0.0);
    Vec3 pz = v3(0.0, 0.0, 1.0);
    Vec3 nz = v3(0.0, 0.0, -1.0);
    subdiv_oct_face(mp, py, pz, px);
    subdiv_oct_face(mp, py, px, nz);
    subdiv_oct_face(mp, py, nz, nx);
    subdiv_oct_face(mp, py, nx, pz);
    subdiv_oct_face(mp, ny, px, pz);
    subdiv_oct_face(mp, ny, nz, px);
    subdiv_oct_face(mp, ny, nx, nz);
    subdiv_oct_face(mp, ny, pz, nx);
    mp->blas_count[1] = mp->tri_count - mp->blas_start[1];
}

static Vec3 torus_pt(int64_t i, int64_t j) {
    double rmaj = 0.72;
    double rmin = 0.26;
    SinCos su = sincos_unit((double)i / 12.0);
    SinCos sv = sincos_unit((double)j / 8.0);
    double ring = rmaj + rmin * sv.c;
    return v3(ring * su.c, rmin * sv.s, ring * su.s);
}

static void build_torus_mesh(MeshPool *mp) {
    mp->blas_start[2] = mp->tri_count;
    for (int64_t i = 0; i < 12; i++) {
        int64_t i1 = (i + 1) % 12;
        for (int64_t j = 0; j < 8; j++) {
            int64_t j1 = (j + 1) % 8;
            Vec3 p00 = torus_pt(i, j);
            Vec3 p10 = torus_pt(i1, j);
            Vec3 p11 = torus_pt(i1, j1);
            Vec3 p01 = torus_pt(i, j1);
            push_tri(mp, p00, p10, p11);
            push_tri(mp, p00, p11, p01);
        }
    }
    mp->blas_count[2] = mp->tri_count - mp->blas_start[2];
}

static Vec3 crystal_pt(int64_t ring, int64_t side) {
    double y = -0.85 + (double)ring * (1.70 / 4.0);
    double r = (side & 1) == 0 ? 0.82 : 0.48;
    double u = (double)side / 8.0 + (double)ring * 0.0625;
    SinCos sc = sincos_unit(u);
    return v3(r * sc.c, y, r * sc.s);
}

static void build_crystal_mesh(MeshPool *mp) {
    mp->blas_start[3] = mp->tri_count;
    for (int64_t r = 0; r < 4; r++) {
        for (int64_t s = 0; s < 8; s++) {
            int64_t s1 = (s + 1) % 8;
            Vec3 p00 = crystal_pt(r, s);
            Vec3 p10 = crystal_pt(r, s1);
            Vec3 p11 = crystal_pt(r + 1, s1);
            Vec3 p01 = crystal_pt(r + 1, s);
            push_tri(mp, p00, p10, p11);
            push_tri(mp, p00, p11, p01);
        }
    }
    Vec3 bot = v3(0.0, -1.15, 0.0);
    Vec3 top = v3(0.0, 1.15, 0.0);
    for (int64_t s = 0; s < 8; s++) {
        int64_t s1 = (s + 1) % 8;
        push_tri(mp, bot, crystal_pt(0, s1), crystal_pt(0, s));
        push_tri(mp, top, crystal_pt(4, s), crystal_pt(4, s1));
    }
    mp->blas_count[3] = mp->tri_count - mp->blas_start[3];
}

/* ---- Generic 8-Bin SAH BVH Builder ---- */

static inline int64_t bin_idx(double c, double cmin, double inv_ext) {
    int64_t b = (int64_t)((c - cmin) * inv_ext * (double)SAH_BINS);
    if (b < 0) return 0;
    if (b >= SAH_BINS) return SAH_BINS - 1;
    return b;
}

static inline Aabb box_from_arr(const double *pboxes, int64_t p) {
    int64_t o = p * BOX_STRIDE;
    Aabb b = {v3(pboxes[o], pboxes[o + 1], pboxes[o + 2]),
              v3(pboxes[o + 3], pboxes[o + 4], pboxes[o + 5])};
    return b;
}

static inline double box_centroid(const double *pboxes, int64_t p, int64_t axis) {
    return pboxes[p * BOX_STRIDE + 6 + axis];
}

static SahBest eval_sah_axis(
    const double *pboxes, const int64_t *prim, int64_t st_i, int64_t cnt,
    int64_t axis, double cmin, double cmax, SahBest best
) {
    double ext = cmax - cmin;
    if (ext <= 1.0e-12) return best;
    double inv_ext = 1.0 / ext;
    int64_t bcnt[SAH_BINS];
    Aabb bbox[SAH_BINS];
    for (int64_t i = 0; i < SAH_BINS; i++) {
        bcnt[i] = 0;
        bbox[i] = aabb_empty();
    }
    for (int64_t k = 0; k < cnt; k++) {
        int64_t p = prim[st_i + k];
        int64_t b = bin_idx(box_centroid(pboxes, p, axis), cmin, inv_ext);
        bcnt[b]++;
        bbox[b] = aabb_union(bbox[b], box_from_arr(pboxes, p));
    }
    int64_t lcnt[SAH_BINS - 1];
    double larea[SAH_BINS - 1];
    Aabb acc = aabb_empty();
    int64_t n = 0;
    for (int64_t i = 0; i < SAH_BINS - 1; i++) {
        n += bcnt[i];
        acc = aabb_union(acc, bbox[i]);
        lcnt[i] = n;
        larea[i] = aabb_area(acc);
    }
    acc = aabb_empty();
    n = 0;
    for (int64_t i = SAH_BINS - 2; i >= 0; i--) {
        n += bcnt[i + 1];
        acc = aabb_union(acc, bbox[i + 1]);
        if (lcnt[i] > 0 && n > 0) {
            double cost = (double)lcnt[i] * larea[i] + (double)n * aabb_area(acc);
            if (cost < best.cost) {
                best.axis = axis;
                best.bin = i;
                best.cost = cost;
                best.cmin = cmin;
                best.inv_ext = inv_ext;
            }
        }
    }
    return best;
}

static int64_t partition_prims(
    const double *pboxes, int64_t *prim, int64_t st_i, int64_t cnt, SahBest s
) {
    if (s.axis < 0) return cnt / 2;
    int64_t i = st_i;
    int64_t j = st_i + cnt - 1;
    while (i <= j) {
        int64_t p = prim[i];
        if (bin_idx(box_centroid(pboxes, p, s.axis), s.cmin, s.inv_ext) <= s.bin) {
            i++;
        } else {
            prim[i] = prim[j];
            prim[j] = p;
            j--;
        }
    }
    int64_t lcnt = i - st_i;
    return (lcnt <= 0 || lcnt >= cnt) ? (cnt / 2) : lcnt;
}

static int64_t build_sah_bvh_sub(
    Bvh *bvh, const double *pboxes, int64_t range_start, int64_t range_count,
    int64_t max_nodes, int64_t leaf_max
) {
    int64_t root = bvh->node_count;
    bvh->node_count++;
    int64_t sn[STK_CAP], ss[STK_CAP], sc[STK_CAP];
    sn[0] = root;
    ss[0] = range_start;
    sc[0] = range_count;
    int64_t sp = 1;

    while (sp > 0) {
        sp--;
        int64_t nid = sn[sp];
        int64_t st_i = ss[sp];
        int64_t cnt = sc[sp];
        Aabb nb = aabb_empty();
        Aabb cb = aabb_empty();
        for (int64_t k = 0; k < cnt; k++) {
            int64_t p = bvh->prim[st_i + k];
            int64_t po = p * BOX_STRIDE;
            Vec3 c = v3(pboxes[po + 6], pboxes[po + 7], pboxes[po + 8]);
            nb = aabb_union(nb, box_from_arr(pboxes, p));
            cb.mn = v3_min(cb.mn, c);
            cb.mx = v3_max(cb.mx, c);
        }
        int64_t bo = nid * 6;
        int64_t to = nid * 4;
        bvh->bb[bo + 0] = nb.mn.x;
        bvh->bb[bo + 1] = nb.mn.y;
        bvh->bb[bo + 2] = nb.mn.z;
        bvh->bb[bo + 3] = nb.mx.x;
        bvh->bb[bo + 4] = nb.mx.y;
        bvh->bb[bo + 5] = nb.mx.z;

        if (cnt <= leaf_max || bvh->node_count + 2 > max_nodes) {
            bvh->tr[to + 0] = -1;
            bvh->tr[to + 1] = -1;
            bvh->tr[to + 2] = st_i;
            bvh->tr[to + 3] = cnt;
        } else {
            SahBest init = {-1, 0, 1.0e30, 0.0, 0.0};
            SahBest s0 = eval_sah_axis(pboxes, bvh->prim, st_i, cnt, 0, cb.mn.x, cb.mx.x, init);
            SahBest s1 = eval_sah_axis(pboxes, bvh->prim, st_i, cnt, 1, cb.mn.y, cb.mx.y, s0);
            SahBest s2 = eval_sah_axis(pboxes, bvh->prim, st_i, cnt, 2, cb.mn.z, cb.mx.z, s1);
            int64_t lcnt = partition_prims(pboxes, bvh->prim, st_i, cnt, s2);
            int64_t lid = bvh->node_count;
            int64_t rid = bvh->node_count + 1;
            bvh->node_count += 2;
            bvh->tr[to + 0] = lid;
            bvh->tr[to + 1] = rid;
            bvh->tr[to + 2] = st_i;
            bvh->tr[to + 3] = 0;
            sn[sp] = rid;
            ss[sp] = st_i + lcnt;
            sc[sp] = cnt - lcnt;
            sn[sp + 1] = lid;
            ss[sp + 1] = st_i;
            sc[sp + 1] = lcnt;
            sp += 2;
        }
    }
    return root;
}

/* ---- Instance Transforms & Scene Assembly ---- */

static inline Vec3 mat3_mul(const double *m, int64_t off, Vec3 v) {
    return v3(
        m[off + 0] * v.x + m[off + 1] * v.y + m[off + 2] * v.z,
        m[off + 3] * v.x + m[off + 4] * v.y + m[off + 5] * v.z,
        m[off + 6] * v.x + m[off + 7] * v.y + m[off + 8] * v.z
    );
}

static void write_instance(
    double *insts, int64_t *inst_blas, int64_t idx, int64_t blas_id,
    double yaw_u, double pitch_u, Vec3 scl, Vec3 pos, Vec3 albedo, double metallic
) {
    inst_blas[idx] = blas_id;
    SinCos sy = sincos_unit(yaw_u);
    SinCos sp = sincos_unit(pitch_u);
    /* R = Ry(yaw) * Rx(pitch) */
    double r00 = sy.c;
    double r01 = sy.s * sp.s;
    double r02 = sy.s * sp.c;
    double r10 = 0.0;
    double r11 = sp.c;
    double r12 = -sp.s;
    double r20 = -sy.s;
    double r21 = sy.c * sp.s;
    double r22 = sy.c * sp.c;

    double isx = 1.0 / scl.x;
    double isy = 1.0 / scl.y;
    double isz = 1.0 / scl.z;

    int64_t o = idx * INST_STRIDE;
    /* Forward M = R * S */
    insts[o + 0] = r00 * scl.x;
    insts[o + 1] = r01 * scl.y;
    insts[o + 2] = r02 * scl.z;
    insts[o + 3] = r10 * scl.x;
    insts[o + 4] = r11 * scl.y;
    insts[o + 5] = r12 * scl.z;
    insts[o + 6] = r20 * scl.x;
    insts[o + 7] = r21 * scl.y;
    insts[o + 8] = r22 * scl.z;

    /* Inverse invM = S^-1 * R^T */
    insts[o + 9] = r00 * isx;
    insts[o + 10] = r10 * isx;
    insts[o + 11] = r20 * isx;
    insts[o + 12] = r01 * isy;
    insts[o + 13] = r11 * isy;
    insts[o + 14] = r21 * isy;
    insts[o + 15] = r02 * isz;
    insts[o + 16] = r12 * isz;
    insts[o + 17] = r22 * isz;

    /* Inverse-transpose invMT = R * S^-1 */
    insts[o + 18] = r00 * isx;
    insts[o + 19] = r01 * isy;
    insts[o + 20] = r02 * isz;
    insts[o + 21] = r10 * isx;
    insts[o + 22] = r11 * isy;
    insts[o + 23] = r12 * isz;
    insts[o + 24] = r20 * isx;
    insts[o + 25] = r21 * isy;
    insts[o + 26] = r22 * isz;

    insts[o + 27] = pos.x;
    insts[o + 28] = pos.y;
    insts[o + 29] = pos.z;
    insts[o + 30] = albedo.x;
    insts[o + 31] = albedo.y;
    insts[o + 32] = albedo.z;
    insts[o + 33] = metallic;
}

static Vec3 palette_color(int64_t k) {
    int64_t m = k % 6;
    if (m == 0) return v3(0.95, 0.78, 0.36);
    if (m == 1) return v3(0.86, 0.89, 0.94);
    if (m == 2) return v3(0.92, 0.56, 0.42);
    if (m == 3) return v3(0.45, 0.72, 0.92);
    if (m == 4) return v3(0.42, 0.84, 0.64);
    return v3(0.84, 0.54, 0.88);
}

static void build_instances(double *insts, int64_t *inst_blas) {
    /* 0: reflective studio floor */
    write_instance(
        insts, inst_blas, 0, 0, 0.0, 0.0,
        v3(1.0, 1.0, 1.0), v3(0.0, 0.0, 0.0), v3(0.38, 0.42, 0.48), 0.58
    );
    /* 1..3: hero centerpiece trio */
    write_instance(
        insts, inst_blas, 1, 1, 0.05, 0.02,
        v3(1.05, 1.05, 1.05), v3(0.0, 1.15, 0.0), v3(0.96, 0.80, 0.38), 0.94
    );
    write_instance(
        insts, inst_blas, 2, 2, 0.14, 0.18,
        v3(1.15, 1.15, 1.15), v3(-1.75, 1.08, 0.45), v3(0.94, 0.58, 0.44), 0.92
    );
    write_instance(
        insts, inst_blas, 3, 3, 0.21, 0.06,
        v3(0.88, 1.12, 0.88), v3(1.75, 1.22, -0.35), v3(0.88, 0.92, 0.96), 0.95
    );
    /* 4..15: inner sculptural ring (12 instances) */
    for (int64_t k = 0; k < 12; k++) {
        double u = (double)k / 12.0 + 0.02;
        SinCos sc = sincos_unit(u);
        int64_t bid = 1 + (k % 3);
        double rad = 3.15;
        double y = 0.72 + 0.22 * (double)(k % 3);
        double sx = 0.62 + 0.06 * (double)(k % 3);
        double sy = 0.68 + 0.08 * (double)((k + 1) % 3);
        double sz = 0.62 + 0.05 * (double)((k + 2) % 3);
        write_instance(
            insts, inst_blas, 4 + k, bid, u * 1.5, 0.07 * (double)(k % 4),
            v3(sx, sy, sz), v3(rad * sc.c, y, rad * sc.s),
            palette_color(k), 0.84 + 0.03 * (double)(k % 4)
        );
    }
    /* 16..27: outer elevated orbital ring (12 instances) */
    for (int64_t k = 0; k < 12; k++) {
        double u = (double)k / 12.0 + 0.0625;
        SinCos sc = sincos_unit(u);
        int64_t bid = 1 + ((k + 1) % 3);
        double rad = 4.65;
        double y = 1.65 + 0.28 * (double)(k % 3);
        double sx = 0.58 + 0.07 * (double)((k + 1) % 3);
        double sy = 0.64 + 0.07 * (double)((k + 2) % 3);
        double sz = 0.58 + 0.06 * (double)(k % 3);
        write_instance(
            insts, inst_blas, 16 + k, bid, u * 2.0 + 0.1, 0.11 * (double)((k + 1) % 4),
            v3(sx, sy, sz), v3(rad * sc.c, y, rad * sc.s),
            palette_color(k + 3), 0.86 + 0.02 * (double)(k % 4)
        );
    }
}

/* ---- Ray-AABB Slab & Moller-Trumbore Ray-Triangle Intersection ---- */

static inline double safe_inv(double d) {
    return fabs_d(d) < 1.0e-12 ? (d < 0.0 ? -1.0e12 : 1.0e12) : (1.0 / d);
}

static inline Ray make_ray(Vec3 o, Vec3 d) {
    Ray r = {o, d, v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z))};
    return r;
}

static inline double slab_hit(const double *bb, int64_t nid, Ray r, double t_max) {
    int64_t o = nid * 6;
    double tx1 = (bb[o + 0] - r.o.x) * r.inv.x;
    double tx2 = (bb[o + 3] - r.o.x) * r.inv.x;
    double tmin = fmin2(tx1, tx2);
    double tmax = fmax2(tx1, tx2);
    double ty1 = (bb[o + 1] - r.o.y) * r.inv.y;
    double ty2 = (bb[o + 4] - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax = fmin2(tmax, fmax2(ty1, ty2));
    double tz1 = (bb[o + 2] - r.o.z) * r.inv.z;
    double tz2 = (bb[o + 5] - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax = fmin2(tmax, fmax2(tz1, tz2));
    if (tmax >= fmax2(1.0e-5, tmin) && tmin < t_max) {
        return tmin > 0.0 ? tmin : 0.0;
    }
    return 1.0e30;
}

static void trace_blas(
    const double *tris, const Bvh *blas, int64_t root, Ray r_obj,
    const double *insts, int64_t inst_id, HitRec *hr
) {
    int64_t stk[STK_CAP];
    if (slab_hit(blas->bb, root, r_obj, hr->hit_t) >= hr->hit_t) return;
    stk[0] = root;
    int64_t sp = 1;
    int64_t io = inst_id * INST_STRIDE;

    while (sp > 0) {
        sp--;
        int64_t nid = stk[sp];
        hr->blas_visits++;
        int64_t to = nid * 4;
        int64_t lid = blas->tr[to + 0];
        int64_t rid = blas->tr[to + 1];
        if (lid < 0) {
            int64_t st_i = blas->tr[to + 2];
            int64_t cnt = blas->tr[to + 3];
            for (int64_t k = 0; k < cnt; k++) {
                int64_t tid = blas->prim[st_i + k];
                int64_t o = tid * TRI_STRIDE;
                hr->tri_tests++;
                Vec3 v0 = v3(tris[o + 0], tris[o + 1], tris[o + 2]);
                Vec3 e1 = v3(tris[o + 3], tris[o + 4], tris[o + 5]);
                Vec3 e2 = v3(tris[o + 6], tris[o + 7], tris[o + 8]);
                Vec3 pvec = v3_cross(r_obj.d, e2);
                double det = v3_dot(e1, pvec);
                if (fabs_d(det) > 1.0e-12) {
                    double inv_det = 1.0 / det;
                    Vec3 tvec = v3_sub(r_obj.o, v0);
                    double u = v3_dot(tvec, pvec) * inv_det;
                    if (u >= 0.0 && u <= 1.0) {
                        Vec3 qvec = v3_cross(tvec, e1);
                        double v = v3_dot(r_obj.d, qvec) * inv_det;
                        if (v >= 0.0 && u + v <= 1.0) {
                            double t = v3_dot(e2, qvec) * inv_det;
                            if (t > 1.0e-5 && t < hr->hit_t) {
                                hr->hit_t = t;
                                hr->hit_inst = inst_id;
                                hr->hit_tri = tid;
                                Vec3 n_obj = v3(tris[o + 9], tris[o + 10], tris[o + 11]);
                                hr->n = v3_norm(mat3_mul(insts, io + 18, n_obj));
                            }
                        }
                    }
                }
            }
        } else {
            double dl = slab_hit(blas->bb, lid, r_obj, hr->hit_t);
            double dr = slab_hit(blas->bb, rid, r_obj, hr->hit_t);
            int hl = dl < hr->hit_t;
            int hr_b = dr < hr->hit_t;
            if (hl && hr_b) {
                if (dl <= dr) {
                    stk[sp] = rid;
                    stk[sp + 1] = lid;
                } else {
                    stk[sp] = lid;
                    stk[sp + 1] = rid;
                }
                sp += 2;
            } else if (hl) {
                stk[sp] = lid;
                sp++;
            } else if (hr_b) {
                stk[sp] = rid;
                sp++;
            }
        }
    }
}

static HitRec trace_scene(
    const double *tris, const Bvh *blas, const int64_t *blas_root,
    const double *insts, const int64_t *inst_blas, const Bvh *tlas,
    Ray ray, double max_t
) {
    HitRec hr;
    hr.hit_inst = -1;
    hr.hit_tri = -1;
    hr.hit_t = max_t;
    hr.n = v3(0.0, 1.0, 0.0);
    hr.tlas_visits = 0;
    hr.blas_visits = 0;
    hr.tri_tests = 0;

    if (slab_hit(tlas->bb, 0, ray, max_t) >= max_t) return hr;
    int64_t stk[STK_CAP];
    stk[0] = 0;
    int64_t sp = 1;

    while (sp > 0) {
        sp--;
        int64_t nid = stk[sp];
        hr.tlas_visits++;
        int64_t to = nid * 4;
        int64_t lid = tlas->tr[to + 0];
        int64_t rid = tlas->tr[to + 1];
        if (lid < 0) {
            int64_t st_i = tlas->tr[to + 2];
            int64_t cnt = tlas->tr[to + 3];
            for (int64_t k = 0; k < cnt; k++) {
                int64_t iid = tlas->prim[st_i + k];
                int64_t io = iid * INST_STRIDE;
                Vec3 pos = v3(insts[io + 27], insts[io + 28], insts[io + 29]);
                Vec3 o_obj = mat3_mul(insts, io + 9, v3_sub(ray.o, pos));
                Vec3 d_obj = mat3_mul(insts, io + 9, ray.d);
                Ray r_obj = make_ray(o_obj, d_obj);
                trace_blas(tris, blas, blas_root[inst_blas[iid]], r_obj, insts, iid, &hr);
            }
        } else {
            double dl = slab_hit(tlas->bb, lid, ray, hr.hit_t);
            double dr = slab_hit(tlas->bb, rid, ray, hr.hit_t);
            int hl = dl < hr.hit_t;
            int hr_b = dr < hr.hit_t;
            if (hl && hr_b) {
                if (dl <= dr) {
                    stk[sp] = rid;
                    stk[sp + 1] = lid;
                } else {
                    stk[sp] = lid;
                    stk[sp + 1] = rid;
                }
                sp += 2;
            } else if (hl) {
                stk[sp] = lid;
                sp++;
            } else if (hr_b) {
                stk[sp] = rid;
                sp++;
            }
        }
    }
    return hr;
}

static Vec3 env_sky(Vec3 d, Vec3 l0) {
    double t = clamp01(0.5 * (d.y + 1.0));
    Vec3 base = v3(0.08 + 0.14 * t, 0.10 + 0.22 * t, 0.16 + 0.34 * t);
    double sun = fmax2(0.0, v3_dot(d, l0));
    double glow = pow16(sun) * 1.4;
    return v3(base.x + glow * 1.0, base.y + glow * 0.92, base.z + glow * 0.78);
}

typedef struct {
    Vec3 col;
    int64_t hits;
    int64_t bounce_chk;
    int64_t tlas_visits;
    int64_t blas_visits;
    int64_t tri_tests;
} PathOut;

static PathOut trace_metallic_path(
    const double *tris, const Bvh *blas, const int64_t *blas_root,
    const double *insts, const int64_t *inst_blas, const Bvh *tlas,
    Vec3 ro0, Vec3 rd0, Vec3 l0, Vec3 l1
) {
    Vec3 l0_col = v3(2.35, 2.15, 1.90);
    Vec3 l1_col = v3(1.10, 1.35, 1.75);
    Vec3 ro = ro0;
    Vec3 rd = rd0;
    Vec3 thr = v3(1.0, 1.0, 1.0);
    Vec3 rad = v3(0.0, 0.0, 0.0);
    int64_t hits = 0;
    int64_t bounce_chk = 0;
    int64_t tlas_v = 0;
    int64_t blas_v = 0;
    int64_t tri_t = 0;

    for (int64_t b = 0; b < MAX_BOUNCES; b++) {
        HitRec hr = trace_scene(tris, blas, blas_root, insts, inst_blas, tlas,
                                make_ray(ro, rd), 1.0e20);
        tlas_v += hr.tlas_visits;
        blas_v += hr.blas_visits;
        tri_t += hr.tri_tests;
        if (hr.hit_inst < 0) {
            rad = v3_add(rad, v3_mul(thr, env_sky(rd, l0)));
            break;
        }
        hits++;
        int64_t q_t = to_q(clamp_d(hr.hit_t, 0.0, 100.0), 1000.0);
        bounce_chk += (b + 1) * (hr.hit_inst * 31 + hr.hit_tri * 7 + q_t);

        Vec3 n = v3_dot(hr.n, rd) > 0.0 ? v3_scale(hr.n, -1.0) : hr.n;
        Vec3 hp = v3_add(ro, v3_scale(rd, hr.hit_t));
        Vec3 hp_eps = v3_add(hp, v3_scale(n, 1.0e-4));
        int64_t io = hr.hit_inst * INST_STRIDE;
        Vec3 alb = v3(insts[io + 30], insts[io + 31], insts[io + 32]);
        double met = insts[io + 33];
        double diff_w = 1.0 - met;
        Vec3 vdir = v3_scale(rd, -1.0);
        double ndotv = clamp01(v3_dot(n, vdir));
        double f_term = pow5(1.0 - ndotv);
        Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met,
                     0.04 + (alb.y - 0.04) * met,
                     0.04 + (alb.z - 0.04) * met);
        Vec3 fres = v3(f0.x + (1.0 - f0.x) * f_term,
                       f0.y + (1.0 - f0.y) * f_term,
                       f0.z + (1.0 - f0.z) * f_term);

        /* Ambient hemisphere */
        double amb = 0.09 + 0.07 * clamp01(0.5 * (n.y + 1.0));
        Vec3 direct = v3_scale(alb, amb * diff_w);

        /* Key light 0 + shadow ray */
        double ndl0 = v3_dot(n, l0);
        if (ndl0 > 0.0) {
            HitRec sh0 = trace_scene(tris, blas, blas_root, insts, inst_blas, tlas,
                                     make_ray(hp_eps, l0), 1.0e20);
            tlas_v += sh0.tlas_visits;
            blas_v += sh0.blas_visits;
            tri_t += sh0.tri_tests;
            if (sh0.hit_inst < 0) {
                Vec3 h0 = v3_norm(v3_add(l0, vdir));
                double spec0 = pow16(fmax2(0.0, v3_dot(n, h0))) * (0.35 + 0.65 * met);
                Vec3 d0 = v3_scale(alb, diff_w * ndl0 * 0.31830988618379067154);
                Vec3 s0 = v3_scale(fres, spec0);
                direct = v3_add(direct, v3_mul(v3_add(d0, s0), l0_col));
            }
        }
        /* Rim light 1 + shadow ray */
        double ndl1 = v3_dot(n, l1);
        if (ndl1 > 0.0) {
            HitRec sh1 = trace_scene(tris, blas, blas_root, insts, inst_blas, tlas,
                                     make_ray(hp_eps, l1), 1.0e20);
            tlas_v += sh1.tlas_visits;
            blas_v += sh1.blas_visits;
            tri_t += sh1.tri_tests;
            if (sh1.hit_inst < 0) {
                Vec3 h1 = v3_norm(v3_add(l1, vdir));
                double spec1 = pow16(fmax2(0.0, v3_dot(n, h1))) * (0.35 + 0.65 * met);
                Vec3 d1 = v3_scale(alb, diff_w * ndl1 * 0.31830988618379067154);
                Vec3 s1 = v3_scale(fres, spec1);
                direct = v3_add(direct, v3_mul(v3_add(d1, s1), l1_col));
            }
        }
        rad = v3_add(rad, v3_mul(thr, direct));

        /* Metallic reflection bounce */
        thr = v3_scale(v3_mul(thr, fres), 0.92);
        double max_t_c = fmax2(thr.x, fmax2(thr.y, thr.z));
        if (max_t_c < 0.015) break;
        double d_dot_n = v3_dot(rd, n);
        rd = v3_norm(v3_sub(rd, v3_scale(n, 2.0 * d_dot_n)));
        ro = hp_eps;
    }

    PathOut po = {rad, hits, bounce_chk, tlas_v, blas_v, tri_t};
    return po;
}

int main(void) {
    MeshPool mp;
    mp.tris = (double *)calloc((size_t)(MAX_TRIS * TRI_STRIDE), sizeof(double));
    mp.tri_count = 0;
    build_floor_mesh(&mp);
    build_geosphere_mesh(&mp);
    build_torus_mesh(&mp);
    build_crystal_mesh(&mp);

    /* Compute triangle AABBs + centroids */
    double *tri_boxes = (double *)calloc((size_t)(mp.tri_count * BOX_STRIDE), sizeof(double));
    for (int64_t i = 0; i < mp.tri_count; i++) {
        int64_t to = i * TRI_STRIDE;
        Vec3 v0 = v3(mp.tris[to + 0], mp.tris[to + 1], mp.tris[to + 2]);
        Vec3 v1 = v3_add(v0, v3(mp.tris[to + 3], mp.tris[to + 4], mp.tris[to + 5]));
        Vec3 v2 = v3_add(v0, v3(mp.tris[to + 6], mp.tris[to + 7], mp.tris[to + 8]));
        Vec3 mn = v3_min(v0, v3_min(v1, v2));
        Vec3 mx = v3_max(v0, v3_max(v1, v2));
        int64_t bo = i * BOX_STRIDE;
        tri_boxes[bo + 0] = mn.x;
        tri_boxes[bo + 1] = mn.y;
        tri_boxes[bo + 2] = mn.z;
        tri_boxes[bo + 3] = mx.x;
        tri_boxes[bo + 4] = mx.y;
        tri_boxes[bo + 5] = mx.z;
        tri_boxes[bo + 6] = (mn.x + mx.x) * 0.5;
        tri_boxes[bo + 7] = (mn.y + mx.y) * 0.5;
        tri_boxes[bo + 8] = (mn.z + mx.z) * 0.5;
    }

    Bvh blas;
    blas.bb = (double *)calloc((size_t)(MAX_BLAS_NODES * 6), sizeof(double));
    blas.tr = (int64_t *)calloc((size_t)(MAX_BLAS_NODES * 4), sizeof(int64_t));
    blas.prim = (int64_t *)calloc((size_t)mp.tri_count, sizeof(int64_t));
    blas.node_count = 0;
    for (int64_t i = 0; i < mp.tri_count; i++) blas.prim[i] = i;
    for (int64_t b = 0; b < N_BLAS; b++) {
        mp.blas_root[b] = build_sah_bvh_sub(
            &blas, tri_boxes, mp.blas_start[b], mp.blas_count[b], MAX_BLAS_NODES, 2
        );
    }

    /* Build 28 instances and their world-space AABBs */
    double *insts = (double *)calloc((size_t)(N_INST * INST_STRIDE), sizeof(double));
    int64_t *inst_blas = (int64_t *)calloc((size_t)N_INST, sizeof(int64_t));
    build_instances(insts, inst_blas);

    double *inst_boxes = (double *)calloc((size_t)(N_INST * BOX_STRIDE), sizeof(double));
    for (int64_t i = 0; i < N_INST; i++) {
        int64_t root = mp.blas_root[inst_blas[i]];
        int64_t bo_b = root * 6;
        Vec3 lmn = v3(blas.bb[bo_b + 0], blas.bb[bo_b + 1], blas.bb[bo_b + 2]);
        Vec3 lmx = v3(blas.bb[bo_b + 3], blas.bb[bo_b + 4], blas.bb[bo_b + 5]);
        int64_t io = i * INST_STRIDE;
        Vec3 pos = v3(insts[io + 27], insts[io + 28], insts[io + 29]);
        Aabb wb = aabb_empty();
        for (int64_t c = 0; c < 8; c++) {
            Vec3 corner = v3(
                (c & 1) ? lmx.x : lmn.x,
                (c & 2) ? lmx.y : lmn.y,
                (c & 4) ? lmx.z : lmn.z
            );
            Vec3 wp = v3_add(mat3_mul(insts, io, corner), pos);
            wb.mn = v3_min(wb.mn, wp);
            wb.mx = v3_max(wb.mx, wp);
        }
        int64_t ib = i * BOX_STRIDE;
        inst_boxes[ib + 0] = wb.mn.x;
        inst_boxes[ib + 1] = wb.mn.y;
        inst_boxes[ib + 2] = wb.mn.z;
        inst_boxes[ib + 3] = wb.mx.x;
        inst_boxes[ib + 4] = wb.mx.y;
        inst_boxes[ib + 5] = wb.mx.z;
        inst_boxes[ib + 6] = (wb.mn.x + wb.mx.x) * 0.5;
        inst_boxes[ib + 7] = (wb.mn.y + wb.mx.y) * 0.5;
        inst_boxes[ib + 8] = (wb.mn.z + wb.mx.z) * 0.5;
    }

    Bvh tlas;
    tlas.bb = (double *)calloc((size_t)(MAX_TLAS_NODES * 6), sizeof(double));
    tlas.tr = (int64_t *)calloc((size_t)(MAX_TLAS_NODES * 4), sizeof(int64_t));
    tlas.prim = (int64_t *)calloc((size_t)N_INST, sizeof(int64_t));
    tlas.node_count = 0;
    for (int64_t i = 0; i < N_INST; i++) tlas.prim[i] = i;
    (void)build_sah_bvh_sub(&tlas, inst_boxes, 0, N_INST, MAX_TLAS_NODES, 1);

    /* Render 64x64 across 4 camera poses */
    Vec3 cam_pos[N_POSES] = {
        {0.40, 2.80, 7.60},
        {6.20, 4.60, 5.20},
        {-5.80, 1.45, 4.80},
        {-2.20, 3.10, -7.20}
    };
    Vec3 cam_tgt[N_POSES] = {
        {0.00, 1.05, 0.00},
        {0.00, 0.95, 0.00},
        {0.20, 1.15, -0.20},
        {0.00, 1.05, 0.00}
    };
    Vec3 l0 = v3_norm(v3(0.55, 0.80, 0.45));
    Vec3 l1 = v3_norm(v3(-0.65, 0.55, -0.50));
    double jx[SPP] = {0.25, 0.75, 0.25, 0.75};
    double jy[SPP] = {0.25, 0.25, 0.75, 0.75};
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_spp = 1.0 / (double)SPP;

    int64_t total_hits = 0;
    int64_t total_bchk = 0;
    int64_t total_tlas_v = 0;
    int64_t total_blas_v = 0;
    int64_t total_tri_t = 0;
    int64_t r_sum = 0, g_sum = 0, b_sum = 0;
    int64_t fhi = 3421674724LL;
    int64_t flo = 2216829733LL;

    for (int64_t pose = 0; pose < N_POSES; pose++) {
        Vec3 cp = cam_pos[pose];
        Vec3 cw = v3_norm(v3_sub(cam_tgt[pose], cp));
        Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
        Vec3 cv = v3_cross(cu, cw);
        for (int64_t py = 0; py < IMG_H; py++) {
            for (int64_t px = 0; px < IMG_W; px++) {
                Vec3 acc = v3(0.0, 0.0, 0.0);
                for (int64_t s = 0; s < SPP; s++) {
                    double v = 1.0 - 2.0 * (((double)py + jy[s]) * inv_h);
                    double u = 2.0 * (((double)px + jx[s]) * inv_w) - 1.0;
                    Vec3 rd = v3_norm(
                        v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 2.0))
                    );
                    PathOut po = trace_metallic_path(
                        mp.tris, &blas, mp.blas_root, insts, inst_blas, &tlas, cp, rd, l0, l1
                    );
                    acc = v3_add(acc, po.col);
                    total_hits += po.hits;
                    total_bchk += po.bounce_chk;
                    total_tlas_v += po.tlas_visits;
                    total_blas_v += po.blas_visits;
                    total_tri_t += po.tri_tests;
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
        }
    }

    fnv_u32(&fhi, &flo, total_hits & (int64_t)M32);
    fnv_u32(&fhi, &flo, total_bchk & (int64_t)M32);

    printf(
        "ray_bvh_instanced res=%dx%d poses=%d spp=%d tris=%lld insts=%d "
        "tlas_nodes=%lld blas_nodes=%lld hits=%lld bounce_checksum=%lld "
        "tlas_visits=%lld blas_visits=%lld tri_tests=%lld "
        "r_sum=%lld g_sum=%lld b_sum=%lld fnv64=%08x%08x\n",
        IMG_W, IMG_H, N_POSES, SPP, (long long)mp.tri_count, N_INST,
        (long long)tlas.node_count, (long long)blas.node_count,
        (long long)total_hits, (long long)total_bchk,
        (long long)total_tlas_v, (long long)total_blas_v, (long long)total_tri_t,
        (long long)r_sum, (long long)g_sum, (long long)b_sum,
        (unsigned)fhi, (unsigned)flo
    );

    free(tlas.prim);
    free(tlas.tr);
    free(tlas.bb);
    free(inst_boxes);
    free(inst_blas);
    free(insts);
    free(blas.prim);
    free(blas.tr);
    free(blas.bb);
    free(tri_boxes);
    free(mp.tris);
    return 0;
}
