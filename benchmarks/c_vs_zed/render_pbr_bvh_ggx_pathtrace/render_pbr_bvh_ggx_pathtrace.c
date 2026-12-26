/*
 * Physically-Based BVH Ray-Triangle Path Tracer with GGX Microfacet BRDF (C99).
 *
 * Deterministic workload (fixed Xorshift64 seeds, zero external inputs, scale=1..8):
 *   - Pure-triangle Cornell-style studio scene (126 triangles): 4x4 tiled floor, walls,
 *     ceiling, overhead emissive area light, central subdivided octahedron (brushed gold),
 *     rotated glossy cobalt box, rough copper hexagonal prism, and two faceted octahedra.
 *   - 8-bin Surface Area Heuristic (SAH) BVH builder (iterative stack, leaf <= 4).
 *   - Iterative near-child-first slab-AABB BVH traversal with Moller-Trumbore ray-triangle
 *     intersection and early-exit shadow rays for Next-Event Estimation (NEE).
 *   - GGX microfacet BRDF (Trowbridge-Reitz NDF, Smith-GGX masking-shadowing, Fresnel Schlick)
 *     with deterministic Xorshift64 GGX + cosine-weighted hemisphere importance sampling,
 *     Russian roulette termination, ACES filmic tone mapping, and 64-bit FNV-1a RGB checksum
 *     over 128x96 image x (4 * scale) spp.
 *
 * Bit-exact parity with Pure Zed (`render_pbr_bvh_ggx_pathtrace.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define IMG_W 128
#define IMG_H 96
#define BASE_SPP 4
#define MAX_DEPTH 4
#define MAX_TRIS 256
#define MAX_NODES 512
#define MAX_LEAF 4
#define N_BINS 8
#define STACK_CAP 64

#define INF_D 1.0e30
#define EPS_MT 1.0e-9
#define T_MIN 1.0e-4
#define C_TRAV 1.0
#define C_ISECT 1.5

#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923
#define QUARTER_PI_D 0.78539816339744830962
#define INV_PI_D 0.31830988618379067154

#define LIGHT_Y 2.98
#define LIGHT_MIN -0.75
#define LIGHT_SPAN 1.5
#define LIGHT_AREA 2.25

#define FNV_HI 3421674724ULL
#define FNV_LO 2216829733ULL
#define U32_MASK 4294967295ULL

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    Vec3 o, d, inv;
} Ray;

typedef struct {
    Vec3 albedo;
    Vec3 emission;
    double metallic;
    double roughness;
} Material;

typedef struct {
    double v0[MAX_TRIS * 3];
    double e1[MAX_TRIS * 3];
    double e2[MAX_TRIS * 3];
    double n[MAX_TRIS * 3];
    int mat[MAX_TRIS];
    int n_tris;
    Material mats[10];
} Scene;

typedef struct {
    double bb[MAX_NODES * 6];
    int tr[MAX_NODES * 4];
    int prim[MAX_TRIS];
    int node_count;
} Bvh;

typedef struct {
    uint32_t hi, lo;
} Rng64;

typedef struct {
    uint32_t hi, lo;
} Hash64;

typedef struct {
    int hit;
    int tri_idx;
    double t;
    int64_t nodes_visited;
    int64_t tris_tested;
} HitRes;

typedef struct {
    int occluded;
    int64_t nodes_visited;
    int64_t tris_tested;
} ShadowRes;

typedef struct {
    Vec3 col;
    Rng64 rng;
    int64_t bounce_rays;
    int64_t shadow_rays;
    int64_t tri_hits;
    int64_t nodes_visited;
    int64_t tris_tested;
} PathRes;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 vscale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vnorm(Vec3 a) {
    double l2 = vdot(a, a);
    if (l2 <= 1.0e-24) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return vscale(a, inv);
}
static inline Vec3 vlerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}

static inline double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline Ray make_ray(Vec3 o, Vec3 d) {
    Ray r;
    r.o = o;
    r.d = d;
    r.inv = v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z));
    return r;
}

/* Exact 64-bit unsigned Xorshift64 (split-32 to match Pure Zed bit-for-bit). */
static inline Rng64 xorshift64_step(Rng64 s) {
    uint32_t hi = s.hi;
    uint32_t lo = s.lo;
    uint32_t sh_hi1 = ((hi & 524287u) << 13) | (lo >> 19);
    uint32_t sh_lo1 = (lo & 524287u) << 13;
    hi ^= sh_hi1;
    lo ^= sh_lo1;
    uint32_t sh_hi2 = hi >> 7;
    uint32_t sh_lo2 = (lo >> 7) | ((hi & 127u) << 25);
    hi ^= sh_hi2;
    lo ^= sh_lo2;
    uint32_t sh_hi3 = ((hi & 32767u) << 17) | (lo >> 15);
    uint32_t sh_lo3 = (lo & 32767u) << 17;
    hi ^= sh_hi3;
    lo ^= sh_lo3;
    Rng64 out = {hi, lo};
    return out;
}

static inline double rng_to_f64(Rng64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline Rng64 rng_seed(int pix, int sample) {
    uint32_t p = (uint32_t)(pix + 1);
    uint32_t q = (uint32_t)(sample + 1);
    uint32_t hi = (2654435769u ^ (p * 2654435761u)) & 4294967295u;
    uint32_t lo = (2246822507u ^ (q * 2246822519u + p * 3266489917u)) & 4294967295u;
    if (hi == 0u && lo == 0u) lo = 1u;
    Rng64 r = {hi, lo};
    r = xorshift64_step(r);
    r = xorshift64_step(r);
    return r;
}

/* Pure IEEE-754 double-precision (cos(2*pi*u), sin(2*pi*u)) for u in [0, 1). */
static inline void sincos_turns(double u, double *out_c, double *out_s) {
    double x, csign, ssign;
    if (u < 0.25) {
        x = u * TWO_PI_D;
        csign = 1.0;
        ssign = 1.0;
    } else if (u < 0.5) {
        x = (0.5 - u) * TWO_PI_D;
        csign = -1.0;
        ssign = 1.0;
    } else if (u < 0.75) {
        x = (u - 0.5) * TWO_PI_D;
        csign = -1.0;
        ssign = -1.0;
    } else {
        x = (1.0 - u) * TWO_PI_D;
        csign = 1.0;
        ssign = -1.0;
    }
    int swap = x > QUARTER_PI_D;
    double y = swap ? (HALF_PI_D - x) : x;
    double y2 = y * y;
    double pc = 1.0 + y2 * (-0.5 + y2 * (0.041666666666666664
        + y2 * (-0.001388888888888889 + y2 * (2.48015873015873e-5
        + y2 * (-2.7557319223985893e-7 + y2 * 2.08767569878681e-9)))));
    double ps = y * (1.0 + y2 * (-0.16666666666666666 + y2 * (0.008333333333333333
        + y2 * (-0.0001984126984126984 + y2 * (2.755731922398589e-6
        + y2 * (-2.505210838544172e-8 + y2 * 1.6059043836821613e-10))))));
    double c0 = swap ? ps : pc;
    double s0 = swap ? pc : ps;
    *out_c = csign * c0;
    *out_s = ssign * s0;
}

static inline Hash64 fnv_byte(Hash64 h, int b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t xhi = (uint64_t)h.hi;
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & U32_MASK;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & U32_MASK)};
    return out;
}

static void add_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, int mat_id) {
    int idx = sc->n_tris;
    Vec3 e1 = vsub(b, a);
    Vec3 e2 = vsub(c, a);
    Vec3 n = vnorm(vcross(e1, e2));
    int o = idx * 3;
    sc->v0[o] = a.x; sc->v0[o + 1] = a.y; sc->v0[o + 2] = a.z;
    sc->e1[o] = e1.x; sc->e1[o + 1] = e1.y; sc->e1[o + 2] = e1.z;
    sc->e2[o] = e2.x; sc->e2[o + 1] = e2.y; sc->e2[o + 2] = e2.z;
    sc->n[o] = n.x; sc->n[o + 1] = n.y; sc->n[o + 2] = n.z;
    sc->mat[idx] = mat_id;
    sc->n_tris = idx + 1;
}

static void add_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int mat_id) {
    add_tri(sc, a, b, c, mat_id);
    add_tri(sc, a, c, d, mat_id);
}

static void add_subdiv_oct_face(Scene *sc, Vec3 ctr, double r, Vec3 a, Vec3 b, Vec3 c, int mat) {
    Vec3 ab = vnorm(vadd(a, b));
    Vec3 bc = vnorm(vadd(b, c));
    Vec3 ca = vnorm(vadd(c, a));
    Vec3 pa = vadd(ctr, vscale(a, r));
    Vec3 pb = vadd(ctr, vscale(b, r));
    Vec3 pc = vadd(ctr, vscale(c, r));
    Vec3 pab = vadd(ctr, vscale(ab, r));
    Vec3 pbc = vadd(ctr, vscale(bc, r));
    Vec3 pca = vadd(ctr, vscale(ca, r));
    add_tri(sc, pa, pab, pca, mat);
    add_tri(sc, pab, pb, pbc, mat);
    add_tri(sc, pca, pbc, pc, mat);
    add_tri(sc, pab, pbc, pca, mat);
}

static void add_octahedron(Scene *sc, Vec3 ctr, double r, int mat, int subdiv) {
    Vec3 xp = v3(1.0, 0.0, 0.0), xm = v3(-1.0, 0.0, 0.0);
    Vec3 yp = v3(0.0, 1.0, 0.0), ym = v3(0.0, -1.0, 0.0);
    Vec3 zp = v3(0.0, 0.0, 1.0), zm = v3(0.0, 0.0, -1.0);
    Vec3 f[8][3] = {
        {yp, zp, xp}, {yp, xp, zm}, {yp, zm, xm}, {yp, xm, zp},
        {ym, xp, zp}, {ym, zm, xp}, {ym, xm, zm}, {ym, zp, xm}
    };
    for (int i = 0; i < 8; i++) {
        if (subdiv) {
            add_subdiv_oct_face(sc, ctr, r, f[i][0], f[i][1], f[i][2], mat);
        } else {
            add_tri(sc, vadd(ctr, vscale(f[i][0], r)),
                    vadd(ctr, vscale(f[i][1], r)),
                    vadd(ctr, vscale(f[i][2], r)), mat);
        }
    }
}

static void add_rot_box(Scene *sc, Vec3 ctr, Vec3 he, double cy, double sy, int mat) {
    Vec3 c[8];
    for (int i = 0; i < 8; i++) {
        double lx = (i & 1) ? he.x : -he.x;
        double ly = (i & 2) ? he.y : -he.y;
        double lz = (i & 4) ? he.z : -he.z;
        double rx = lx * cy + lz * sy;
        double rz = -lx * sy + lz * cy;
        c[i] = v3(ctr.x + rx, ctr.y + ly, ctr.z + rz);
    }
    add_quad(sc, c[4], c[5], c[7], c[6], mat);
    add_quad(sc, c[1], c[0], c[2], c[3], mat);
    add_quad(sc, c[0], c[4], c[6], c[2], mat);
    add_quad(sc, c[5], c[1], c[3], c[7], mat);
    add_quad(sc, c[6], c[7], c[3], c[2], mat);
    add_quad(sc, c[0], c[1], c[5], c[4], mat);
}

static void add_hex_prism(Scene *sc, Vec3 base, double r, double h, int mat) {
    double s60 = sqrt(3.0) * 0.5;
    double cx[6] = {1.0, 0.5, -0.5, -1.0, -0.5, 0.5};
    double cz[6] = {0.0, s60, s60, 0.0, -s60, -s60};
    Vec3 top_c = v3(base.x, base.y + h, base.z);
    for (int i = 0; i < 6; i++) {
        int j = (i + 1) % 6;
        Vec3 b0 = v3(base.x + cx[i] * r, base.y, base.z + cz[i] * r);
        Vec3 b1 = v3(base.x + cx[j] * r, base.y, base.z + cz[j] * r);
        Vec3 t0 = v3(base.x + cx[i] * r, base.y + h, base.z + cz[i] * r);
        Vec3 t1 = v3(base.x + cx[j] * r, base.y + h, base.z + cz[j] * r);
        add_quad(sc, b0, b1, t1, t0, mat);
        add_tri(sc, top_c, t0, t1, mat);
        add_tri(sc, base, b1, b0, mat);
    }
}

static void build_scene(Scene *sc) {
    sc->n_tris = 0;
    sc->mats[0] = (Material){v3(0.76, 0.74, 0.70), v3(0.0, 0.0, 0.0), 0.0, 0.85};
    sc->mats[1] = (Material){v3(0.72, 0.14, 0.12), v3(0.0, 0.0, 0.0), 0.0, 0.82};
    sc->mats[2] = (Material){v3(0.14, 0.58, 0.22), v3(0.0, 0.0, 0.0), 0.0, 0.82};
    sc->mats[3] = (Material){v3(0.0, 0.0, 0.0), v3(18.0, 16.5, 14.0), 0.0, 1.0};
    sc->mats[4] = (Material){v3(0.18, 0.20, 0.24), v3(0.0, 0.0, 0.0), 0.05, 0.35};
    sc->mats[5] = (Material){v3(0.68, 0.64, 0.56), v3(0.0, 0.0, 0.0), 0.0, 0.55};
    sc->mats[6] = (Material){v3(0.95, 0.76, 0.34), v3(0.0, 0.0, 0.0), 0.92, 0.22};
    sc->mats[7] = (Material){v3(0.16, 0.36, 0.82), v3(0.0, 0.0, 0.0), 0.0, 0.16};
    sc->mats[8] = (Material){v3(0.92, 0.48, 0.32), v3(0.0, 0.0, 0.0), 0.86, 0.36};
    sc->mats[9] = (Material){v3(0.18, 0.72, 0.52), v3(0.0, 0.0, 0.0), 0.0, 0.24};

    /* 4x4 tiled studio floor (32 triangles) */
    for (int gz = 0; gz < 4; gz++) {
        for (int gx = 0; gx < 4; gx++) {
            double x0 = -2.0 + (double)gx * 1.0;
            double x1 = x0 + 1.0;
            double z0 = -2.5 + (double)gz * 1.25;
            double z1 = z0 + 1.25;
            int tm = ((gx + gz) & 1) == 0 ? 4 : 5;
            add_quad(sc, v3(x0, 0.0, z1), v3(x1, 0.0, z1),
                     v3(x1, 0.0, z0), v3(x0, 0.0, z0), tm);
        }
    }
    /* Ceiling, back, left, right walls (8 triangles) */
    add_quad(sc, v3(-2.0, 3.0, -2.5), v3(2.0, 3.0, -2.5),
             v3(2.0, 3.0, 2.5), v3(-2.0, 3.0, 2.5), 0);
    add_quad(sc, v3(-2.0, 0.0, -2.5), v3(2.0, 0.0, -2.5),
             v3(2.0, 3.0, -2.5), v3(-2.0, 3.0, -2.5), 0);
    add_quad(sc, v3(-2.0, 0.0, 2.5), v3(-2.0, 0.0, -2.5),
             v3(-2.0, 3.0, -2.5), v3(-2.0, 3.0, 2.5), 1);
    add_quad(sc, v3(2.0, 0.0, -2.5), v3(2.0, 0.0, 2.5),
             v3(2.0, 3.0, 2.5), v3(2.0, 3.0, -2.5), 2);
    /* Overhead area light quad (2 triangles) */
    add_quad(sc, v3(-0.75, LIGHT_Y, -0.75), v3(0.75, LIGHT_Y, -0.75),
             v3(0.75, LIGHT_Y, 0.75), v3(-0.75, LIGHT_Y, 0.75), 3);
    /* Geometric PBR solids (32 + 12 + 24 + 8 + 8 = 84 triangles) */
    add_octahedron(sc, v3(0.0, 0.62, -0.35), 0.62, 6, 1);
    add_rot_box(sc, v3(-1.05, 0.55, -0.85), v3(0.42, 0.55, 0.42), 0.882947592858927,
                0.4694715627858908, 7);
    add_hex_prism(sc, v3(1.05, 0.0, -0.65), 0.42, 1.25, 8);
    add_octahedron(sc, v3(-0.82, 0.32, 0.52), 0.32, 9, 0);
    add_octahedron(sc, v3(0.82, 0.28, 0.45), 0.28, 6, 0);
}

static inline Aabb aabb_empty(void) {
    Aabb b = {v3(INF_D, INF_D, INF_D), v3(-INF_D, -INF_D, -INF_D)};
    return b;
}
static inline Aabb aabb_grow_pt(Aabb b, Vec3 p) {
    Aabb r;
    r.mn = v3(fmin2(b.mn.x, p.x), fmin2(b.mn.y, p.y), fmin2(b.mn.z, p.z));
    r.mx = v3(fmax2(b.mx.x, p.x), fmax2(b.mx.y, p.y), fmax2(b.mx.z, p.z));
    return r;
}
static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r;
    r.mn = v3(fmin2(a.mn.x, b.mn.x), fmin2(a.mn.y, b.mn.y), fmin2(a.mn.z, b.mn.z));
    r.mx = v3(fmax2(a.mx.x, b.mx.x), fmax2(a.mx.y, b.mx.y), fmax2(a.mx.z, b.mx.z));
    return r;
}
static inline double aabb_area(Aabb b) {
    double dx = b.mx.x - b.mn.x;
    double dy = b.mx.y - b.mn.y;
    double dz = b.mx.z - b.mn.z;
    if (dx <= 0.0 || dy <= 0.0 || dz <= 0.0) {
        dx = fmax2(0.0, dx);
        dy = fmax2(0.0, dy);
        dz = fmax2(0.0, dz);
    }
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

static inline Aabb tri_bounds(const Scene *sc, int idx) {
    int o = idx * 3;
    Vec3 a = v3(sc->v0[o], sc->v0[o + 1], sc->v0[o + 2]);
    Vec3 b = v3(a.x + sc->e1[o], a.y + sc->e1[o + 1], a.z + sc->e1[o + 2]);
    Vec3 c = v3(a.x + sc->e2[o], a.y + sc->e2[o + 1], a.z + sc->e2[o + 2]);
    Aabb box = aabb_grow_pt(aabb_grow_pt(aabb_grow_pt(aabb_empty(), a), b), c);
    return box;
}

static inline Vec3 tri_centroid(const Scene *sc, int idx) {
    int o = idx * 3;
    double ax = sc->v0[o], ay = sc->v0[o + 1], az = sc->v0[o + 2];
    double cx = ax + (sc->e1[o] + sc->e2[o]) * (1.0 / 3.0);
    double cy = ay + (sc->e1[o + 1] + sc->e2[o + 1]) * (1.0 / 3.0);
    double cz = az + (sc->e1[o + 2] + sc->e2[o + 2]) * (1.0 / 3.0);
    return v3(cx, cy, cz);
}

static inline double v3_axis(Vec3 v, int axis) {
    return axis == 0 ? v.x : (axis == 1 ? v.y : v.z);
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    int n = sc->n_tris;
    for (int i = 0; i < n; i++) bvh->prim[i] = i;
    bvh->node_count = 1;

    int wk_node[STACK_CAP], wk_start[STACK_CAP], wk_count[STACK_CAP];
    int sp = 0;
    wk_node[sp] = 0;
    wk_start[sp] = 0;
    wk_count[sp] = n;
    sp++;

    while (sp > 0) {
        sp--;
        int ni = wk_node[sp];
        int start = wk_start[sp];
        int count = wk_count[sp];

        Aabb nbox = aabb_empty();
        Aabb cbox = aabb_empty();
        for (int i = start; i < start + count; i++) {
            int pi = bvh->prim[i];
            nbox = aabb_union(nbox, tri_bounds(sc, pi));
            cbox = aabb_grow_pt(cbox, tri_centroid(sc, pi));
        }
        int bo = ni * 6;
        bvh->bb[bo] = nbox.mn.x; bvh->bb[bo + 1] = nbox.mn.y; bvh->bb[bo + 2] = nbox.mn.z;
        bvh->bb[bo + 3] = nbox.mx.x; bvh->bb[bo + 4] = nbox.mx.y; bvh->bb[bo + 5] = nbox.mx.z;

        if (count <= MAX_LEAF || bvh->node_count + 2 > MAX_NODES) {
            int to = ni * 4;
            bvh->tr[to] = -1;
            bvh->tr[to + 1] = -1;
            bvh->tr[to + 2] = start;
            bvh->tr[to + 3] = count;
            continue;
        }

        double ex = cbox.mx.x - cbox.mn.x;
        double ey = cbox.mx.y - cbox.mn.y;
        double ez = cbox.mx.z - cbox.mn.z;
        int axis = 0;
        double ext = ex;
        if (ey > ext) { axis = 1; ext = ey; }
        if (ez > ext) { axis = 2; ext = ez; }

        int mid = start + count / 2;
        if (ext > 1.0e-7) {
            Aabb b_box[N_BINS];
            int b_cnt[N_BINS];
            for (int b = 0; b < N_BINS; b++) {
                b_box[b] = aabb_empty();
                b_cnt[b] = 0;
            }
            double cmin = v3_axis(cbox.mn, axis);
            double inv_ext = (double)N_BINS / ext;
            for (int i = start; i < start + count; i++) {
                int pi = bvh->prim[i];
                double cv = v3_axis(tri_centroid(sc, pi), axis);
                int bi = (int)((cv - cmin) * inv_ext);
                if (bi < 0) bi = 0;
                if (bi >= N_BINS) bi = N_BINS - 1;
                b_box[bi] = aabb_union(b_box[bi], tri_bounds(sc, pi));
                b_cnt[bi]++;
            }

            Aabb lbox[N_BINS - 1], rbox[N_BINS - 1];
            int lcnt[N_BINS - 1], rcnt[N_BINS - 1];
            Aabb acc = aabb_empty();
            int ac = 0;
            for (int b = 0; b < N_BINS - 1; b++) {
                acc = aabb_union(acc, b_box[b]);
                ac += b_cnt[b];
                lbox[b] = acc;
                lcnt[b] = ac;
            }
            acc = aabb_empty();
            ac = 0;
            for (int b = N_BINS - 1; b >= 1; b--) {
                acc = aabb_union(acc, b_box[b]);
                ac += b_cnt[b];
                rbox[b - 1] = acc;
                rcnt[b - 1] = ac;
            }

            double p_area = fmax2(1.0e-12, aabb_area(nbox));
            double best_cost = INF_D;
            int best_bin = -1;
            for (int b = 0; b < N_BINS - 1; b++) {
                if (lcnt[b] > 0 && rcnt[b] > 0) {
                    double cost = C_TRAV + C_ISECT * (
                        (aabb_area(lbox[b]) * (double)lcnt[b]
                         + aabb_area(rbox[b]) * (double)rcnt[b]) / p_area);
                    if (cost < best_cost) {
                        best_cost = cost;
                        best_bin = b;
                    }
                }
            }

            if (best_bin >= 0) {
                int lo = start;
                int hi = start + count - 1;
                while (lo <= hi) {
                    int pi = bvh->prim[lo];
                    double cv = v3_axis(tri_centroid(sc, pi), axis);
                    int bi = (int)((cv - cmin) * inv_ext);
                    if (bi < 0) bi = 0;
                    if (bi >= N_BINS) bi = N_BINS - 1;
                    if (bi <= best_bin) {
                        lo++;
                    } else {
                        int tmp = bvh->prim[lo];
                        bvh->prim[lo] = bvh->prim[hi];
                        bvh->prim[hi] = tmp;
                        hi--;
                    }
                }
                if (lo > start && lo < start + count) {
                    mid = lo;
                }
            }
        }

        int left_i = bvh->node_count;
        int right_i = left_i + 1;
        bvh->node_count += 2;
        int to = ni * 4;
        bvh->tr[to] = left_i;
        bvh->tr[to + 1] = right_i;
        bvh->tr[to + 2] = 0;
        bvh->tr[to + 3] = 0;

        wk_node[sp] = right_i;
        wk_start[sp] = mid;
        wk_count[sp] = start + count - mid;
        sp++;
        wk_node[sp] = left_i;
        wk_start[sp] = start;
        wk_count[sp] = mid - start;
        sp++;
    }
}

static inline double slab_hit(const Bvh *bvh, int ni, Ray r, double t_max) {
    int bo = ni * 6;
    double tx0 = (bvh->bb[bo] - r.o.x) * r.inv.x;
    double tx1 = (bvh->bb[bo + 3] - r.o.x) * r.inv.x;
    double tmin = fmax2(T_MIN, fmin2(tx0, tx1));
    double tmax = fmin2(t_max, fmax2(tx0, tx1));
    if (tmax < tmin) return INF_D;
    double ty0 = (bvh->bb[bo + 1] - r.o.y) * r.inv.y;
    double ty1 = (bvh->bb[bo + 4] - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));
    if (tmax < tmin) return INF_D;
    double tz0 = (bvh->bb[bo + 2] - r.o.z) * r.inv.z;
    double tz1 = (bvh->bb[bo + 5] - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));
    return tmax >= tmin ? tmin : INF_D;
}

static inline double intersect_tri(const Scene *sc, int idx, Ray r, double t_max) {
    int o = idx * 3;
    double e1x = sc->e1[o], e1y = sc->e1[o + 1], e1z = sc->e1[o + 2];
    double e2x = sc->e2[o], e2y = sc->e2[o + 1], e2z = sc->e2[o + 2];
    double px = r.d.y * e2z - r.d.z * e2y;
    double py = r.d.z * e2x - r.d.x * e2z;
    double pz = r.d.x * e2y - r.d.y * e2x;
    double det = e1x * px + e1y * py + e1z * pz;
    if (fabs_d(det) < EPS_MT) return INF_D;
    double inv_det = 1.0 / det;
    double tx = r.o.x - sc->v0[o];
    double ty = r.o.y - sc->v0[o + 1];
    double tz = r.o.z - sc->v0[o + 2];
    double u = (tx * px + ty * py + tz * pz) * inv_det;
    if (u < 0.0 || u > 1.0) return INF_D;
    double qx = ty * e1z - tz * e1y;
    double qy = tz * e1x - tx * e1z;
    double qz = tx * e1y - ty * e1x;
    double v = (r.d.x * qx + r.d.y * qy + r.d.z * qz) * inv_det;
    if (v < 0.0 || u + v > 1.0) return INF_D;
    double t = (e2x * qx + e2y * qy + e2z * qz) * inv_det;
    return (t >= T_MIN && t < t_max) ? t : INF_D;
}

static HitRes bvh_intersect(const Scene *sc, const Bvh *bvh, Ray r) {
    HitRes res = {0, -1, INF_D, 0, 0};
    if (slab_hit(bvh, 0, r, INF_D) >= INF_D) return res;
    int stk[STACK_CAP];
    int sp = 0;
    stk[sp++] = 0;
    while (sp > 0) {
        int ni = stk[--sp];
        res.nodes_visited++;
        int to = ni * 4;
        int left_i = bvh->tr[to];
        if (left_i < 0) {
            int start = bvh->tr[to + 2];
            int count = bvh->tr[to + 3];
            for (int i = start; i < start + count; i++) {
                int pi = bvh->prim[i];
                res.tris_tested++;
                double t = intersect_tri(sc, pi, r, res.t);
                if (t < res.t) {
                    res.hit = 1;
                    res.tri_idx = pi;
                    res.t = t;
                }
            }
        } else {
            int right_i = bvh->tr[to + 1];
            double dl = slab_hit(bvh, left_i, r, res.t);
            double dr = slab_hit(bvh, right_i, r, res.t);
            if (dl < INF_D && dr < INF_D) {
                if (dl <= dr) {
                    stk[sp++] = right_i;
                    stk[sp++] = left_i;
                } else {
                    stk[sp++] = left_i;
                    stk[sp++] = right_i;
                }
            } else if (dl < INF_D) {
                stk[sp++] = left_i;
            } else if (dr < INF_D) {
                stk[sp++] = right_i;
            }
        }
    }
    return res;
}

static ShadowRes bvh_occluded(const Scene *sc, const Bvh *bvh, Ray r, double t_max) {
    ShadowRes res = {0, 0, 0};
    if (slab_hit(bvh, 0, r, t_max) >= INF_D) return res;
    int stk[STACK_CAP];
    int sp = 0;
    stk[sp++] = 0;
    while (sp > 0) {
        int ni = stk[--sp];
        res.nodes_visited++;
        int to = ni * 4;
        int left_i = bvh->tr[to];
        if (left_i < 0) {
            int start = bvh->tr[to + 2];
            int count = bvh->tr[to + 3];
            for (int i = start; i < start + count; i++) {
                int pi = bvh->prim[i];
                res.tris_tested++;
                if (intersect_tri(sc, pi, r, t_max) < t_max) {
                    res.occluded = 1;
                    return res;
                }
            }
        } else {
            int right_i = bvh->tr[to + 1];
            double dl = slab_hit(bvh, left_i, r, t_max);
            double dr = slab_hit(bvh, right_i, r, t_max);
            if (dl < INF_D && dr < INF_D) {
                if (dl <= dr) {
                    stk[sp++] = right_i;
                    stk[sp++] = left_i;
                } else {
                    stk[sp++] = left_i;
                    stk[sp++] = right_i;
                }
            } else if (dl < INF_D) {
                stk[sp++] = left_i;
            } else if (dr < INF_D) {
                stk[sp++] = right_i;
            }
        }
    }
    return res;
}

static inline Vec3 fresnel_schlick(Vec3 f0, double cos_t) {
    double m = fclamp(1.0 - cos_t, 0.0, 1.0);
    double m2 = m * m;
    double m5 = m2 * m2 * m;
    return v3(f0.x + (1.0 - f0.x) * m5,
              f0.y + (1.0 - f0.y) * m5,
              f0.z + (1.0 - f0.z) * m5);
}

static inline double ggx_ndf(double ndh, double a2) {
    double d = ndh * ndh * (a2 - 1.0) + 1.0;
    return a2 / fmax2(1.0e-12, PI_D * d * d);
}

static inline double smith_g1(double ndx, double k) {
    return ndx / fmax2(1.0e-12, ndx * (1.0 - k) + k);
}

static inline double smith_ggx(double ndv, double ndl, double rough) {
    double r1 = rough + 1.0;
    double k = (r1 * r1) * 0.125;
    return smith_g1(ndv, k) * smith_g1(ndl, k);
}

static PathRes trace_path(const Scene *sc, const Bvh *bvh, Ray ray, Rng64 rng) {
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 thru = v3(1.0, 1.0, 1.0);
    int64_t bounce_rays = 0;
    int64_t shadow_rays = 0;
    int64_t tri_hits = 0;
    int64_t nodes_visited = 0;
    int64_t tris_tested = 0;

    for (int depth = 0; depth < MAX_DEPTH; depth++) {
        HitRes h = bvh_intersect(sc, bvh, ray);
        nodes_visited += h.nodes_visited;
        tris_tested += h.tris_tested;
        if (!h.hit) {
            double sky_t = fclamp(0.5 * (ray.d.y + 1.0), 0.0, 1.0);
            Vec3 sky = vlerp(v3(0.03, 0.035, 0.05), v3(0.08, 0.10, 0.14), sky_t);
            rad = vadd(rad, vmul(thru, sky));
            break;
        }
        tri_hits++;
        int mid = sc->mat[h.tri_idx];
        Material mat = sc->mats[mid];
        if (mat.emission.x > 0.0 || mat.emission.y > 0.0 || mat.emission.z > 0.0) {
            if (depth == 0) {
                rad = vadd(rad, vmul(thru, mat.emission));
            }
            break;
        }

        Vec3 hit_p = vadd(ray.o, vscale(ray.d, h.t));
        int no = h.tri_idx * 3;
        Vec3 ng = v3(sc->n[no], sc->n[no + 1], sc->n[no + 2]);
        Vec3 v = vscale(ray.d, -1.0);
        Vec3 n = vdot(ng, v) >= 0.0 ? ng : vscale(ng, -1.0);
        double ndv = fmax2(1.0e-6, vdot(n, v));

        double rough = fclamp(mat.roughness, 0.04, 1.0);
        double alpha = rough * rough;
        double a2 = alpha * alpha;
        Vec3 f0 = vlerp(v3(0.04, 0.04, 0.04), mat.albedo, mat.metallic);
        Vec3 kd = vscale(mat.albedo, 1.0 - mat.metallic);

        /* Next-Event Estimation (NEE) toward overhead area light */
        rng = xorshift64_step(rng);
        double lu1 = rng_to_f64(rng);
        rng = xorshift64_step(rng);
        double lu2 = rng_to_f64(rng);
        Vec3 lp = v3(LIGHT_MIN + LIGHT_SPAN * lu1, LIGHT_Y, LIGHT_MIN + LIGHT_SPAN * lu2);
        Vec3 to_l = vsub(lp, hit_p);
        double d2 = vdot(to_l, to_l);
        double dist = sqrt(d2);
        Vec3 ldir = vscale(to_l, 1.0 / fmax2(1.0e-12, dist));
        double ndl = vdot(n, ldir);
        double cos_l = ldir.y;
        if (ndl > 1.0e-5 && cos_l > 1.0e-5 && dist > 2.0e-3) {
            shadow_rays++;
            Vec3 sh_o = vadd(hit_p, vscale(n, 2.0e-4));
            ShadowRes sr = bvh_occluded(sc, bvh, make_ray(sh_o, ldir), dist - 4.0e-4);
            nodes_visited += sr.nodes_visited;
            tris_tested += sr.tris_tested;
            if (!sr.occluded) {
                Vec3 hv = vnorm(vadd(v, ldir));
                double ndh = fmax2(0.0, vdot(n, hv));
                double vdh = fmax2(0.0, vdot(v, hv));
                Vec3 f_val = fresnel_schlick(f0, vdh);
                double d_val = ggx_ndf(ndh, a2);
                double g_val = smith_ggx(ndv, ndl, rough);
                double spec_s = (d_val * g_val) / fmax2(1.0e-7, 4.0 * ndv * ndl);
                Vec3 spec = vscale(f_val, spec_s);
                Vec3 one_m_f = v3(1.0 - f_val.x, 1.0 - f_val.y, 1.0 - f_val.z);
                Vec3 diff = vscale(vmul(kd, one_m_f), INV_PI_D);
                double geom = (ndl * cos_l * LIGHT_AREA) / fmax2(1.0e-6, d2);
                Vec3 le = v3(18.0, 16.5, 14.0);
                rad = vadd(rad, vmul(thru, vscale(vmul(le, vadd(diff, spec)), geom)));
            }
        }

        if (depth + 1 >= MAX_DEPTH) break;

        /* Build tangent frame around n */
        Vec3 up = fabs_d(n.y) < 0.99 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
        Vec3 tan_x = vnorm(vcross(up, n));
        Vec3 tan_y = vcross(n, tan_x);

        double p_spec = fclamp(0.25 + 0.65 * mat.metallic
                               + 0.35 * (1.0 - rough) * (1.0 - mat.metallic), 0.15, 0.92);
        rng = xorshift64_step(rng);
        double u_lobe = rng_to_f64(rng);
        rng = xorshift64_step(rng);
        double u1 = rng_to_f64(rng);
        rng = xorshift64_step(rng);
        double u2 = rng_to_f64(rng);
        double cphi, sphi;
        sincos_turns(u2, &cphi, &sphi);

        Vec3 next_d;
        Vec3 weight;
        if (u_lobe < p_spec) {
            /* GGX microfacet half-vector importance sampling */
            double cos_th = sqrt(fmax2(0.0, (1.0 - u1) / (1.0 + (a2 - 1.0) * u1)));
            double sin_th = sqrt(fmax2(0.0, 1.0 - cos_th * cos_th));
            Vec3 hv = vnorm(vadd(vadd(vscale(tan_x, sin_th * cphi),
                                      vscale(tan_y, sin_th * sphi)),
                                 vscale(n, cos_th)));
            double vdh_raw = vdot(v, hv);
            next_d = vsub(vscale(hv, 2.0 * vdh_raw), v);
            double ndl_b = vdot(n, next_d);
            if (ndl_b <= 1.0e-5) break;
            double vdh = fmax2(1.0e-6, vdh_raw);
            double ndh = fmax2(1.0e-6, vdot(n, hv));
            Vec3 f_val = fresnel_schlick(f0, vdh);
            double g_val = smith_ggx(ndv, ndl_b, rough);
            double w_s = (g_val * vdh) / fmax2(1.0e-7, ndv * ndh * p_spec);
            weight = v3(fmin2(8.0, f_val.x * w_s),
                        fmin2(8.0, f_val.y * w_s),
                        fmin2(8.0, f_val.z * w_s));
        } else {
            /* Cosine-weighted hemisphere importance sampling */
            double cos_th = sqrt(fmax2(0.0, 1.0 - u1));
            double sin_th = sqrt(fmax2(0.0, u1));
            next_d = vnorm(vadd(vadd(vscale(tan_x, sin_th * cphi),
                                     vscale(tan_y, sin_th * sphi)),
                                vscale(n, cos_th)));
            Vec3 hv = vnorm(vadd(v, next_d));
            double vdh = fmax2(0.0, vdot(v, hv));
            Vec3 f_val = fresnel_schlick(f0, vdh);
            double inv_pd = 1.0 / (1.0 - p_spec);
            weight = v3(kd.x * (1.0 - f_val.x) * inv_pd,
                        kd.y * (1.0 - f_val.y) * inv_pd,
                        kd.z * (1.0 - f_val.z) * inv_pd);
        }

        thru = vmul(thru, weight);
        if (depth >= 2) {
            double p_rr = fclamp(fmax2(thru.x, fmax2(thru.y, thru.z)), 0.10, 0.95);
            rng = xorshift64_step(rng);
            if (rng_to_f64(rng) > p_rr) break;
            thru = vscale(thru, 1.0 / p_rr);
        }
        bounce_rays++;
        ray = make_ray(vadd(hit_p, vscale(n, 2.0e-4)), next_d);
    }

    PathRes out = {rad, rng, bounce_rays, shadow_rays, tri_hits, nodes_visited, tris_tested};
    return out;
}

static inline int quantize_chan(double c) {
    double x = fmax2(0.0, c);
    double tm = (x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14);
    double g = sqrt(fclamp(tm, 0.0, 1.0));
    int iv = (int)(g * 255.0 + 0.5);
    return iv < 0 ? 0 : (iv > 255 ? 255 : iv);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int spp = BASE_SPP * scale;
    Scene sc;
    Bvh bvh;
    build_scene(&sc);
    build_bvh(&sc, &bvh);

    int pixels = IMG_W * IMG_H;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_spp = 1.0 / (double)spp;
    Vec3 cam_o = v3(0.0, 1.35, 3.35);

    int64_t primary_rays = 0;
    int64_t bounce_rays = 0;
    int64_t shadow_rays = 0;
    int64_t tri_hits = 0;
    int64_t nodes_visited = 0;
    int64_t tris_tested = 0;
    int64_t rgb_sum = 0;
    Hash64 hh = {(uint32_t)FNV_HI, (uint32_t)FNV_LO};

    for (int pix = 0; pix < pixels; pix++) {
        int py = pix / IMG_W;
        int px = pix % IMG_W;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            Rng64 rng = rng_seed(pix, s);
            rng = xorshift64_step(rng);
            double jx = rng_to_f64(rng);
            rng = xorshift64_step(rng);
            double jy = rng_to_f64(rng);
            double u = 2.0 * ((double)px + jx) * inv_w - 1.0;
            double v = 1.0 - 2.0 * ((double)py + jy) * inv_h;
            Vec3 rd = vnorm(v3(u * 1.12, v * 0.84 - 0.14, -1.72));
            primary_rays++;
            PathRes pr = trace_path(&sc, &bvh, make_ray(cam_o, rd), rng);
            acc = vadd(acc, pr.col);
            bounce_rays += pr.bounce_rays;
            shadow_rays += pr.shadow_rays;
            tri_hits += pr.tri_hits;
            nodes_visited += pr.nodes_visited;
            tris_tested += pr.tris_tested;
        }
        Vec3 pcol = vscale(acc, inv_spp);
        int ri = quantize_chan(pcol.x);
        int gi = quantize_chan(pcol.y);
        int bi = quantize_chan(pcol.z);
        rgb_sum += (int64_t)(ri + gi + bi);
        hh = fnv_byte(fnv_byte(fnv_byte(hh, ri), gi), bi);
    }

    printf("render_pbr_bvh_ggx_pathtrace scale=%d width=%d height=%d spp=%d tris=%d bvh_nodes=%d "
           "primary_rays=%lld bounce_rays=%lld shadow_rays=%lld tri_hits=%lld "
           "nodes_visited=%lld tris_tested=%lld rgb_sum=%lld checksum=%08x%08x\n",
           scale, IMG_W, IMG_H, spp, sc.n_tris, bvh.node_count,
           (long long)primary_rays, (long long)bounce_rays, (long long)shadow_rays,
           (long long)tri_hits, (long long)nodes_visited, (long long)tris_tested,
           (long long)rgb_sum, hh.hi, hh.lo);
    return 0;
}
