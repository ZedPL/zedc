/*
 * Cook-Torrance PBR Path Tracer + 8-Bin SAH BVH Acceleration (C99 Reference)
 *
 * Deterministic 3D Monte Carlo path tracer over an exact 256-triangle studio
 * scene (room enclosure + area light + 2 subdivided geodesic icosahedra +
 * subdivided octahedral crystal + 4 rotated boxes/monoliths + accent
 * tetrahedron), accelerated by an iterative 8-bin Surface Area Heuristic (SAH)
 * BVH with near-child-first slab traversal and Moller-Trumbore ray-triangle
 * intersection.
 *
 * Shading uses Cook-Torrance microfacet GGX BRDF (Trowbridge-Reitz NDF,
 * separable Smith-GGX masking-shadowing, Schlick Fresnel), Next-Event
 * Estimation (NEE) toward the overhead area light with BVH shadow rays,
 * deterministic xorshift64* sampling, GGX / cosine-hemisphere importance
 * sampling, Russian roulette, ACES filmic tone mapping, gamma-2.0 encoding,
 * and a 64-bit FNV-1a RGB framebuffer checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_TRIS = 256,
    MAX_NODES = 1024,
    MAX_LEAF = 4,
    N_BINS = 8,
    STACK_CAP = 64,
    MAX_BOUNCES = 4,
    IMG_W = 64,
    IMG_H = 48,
    BASE_SPP = 4
};

static const double INF_D = 1.0e30;
static const double EPS_MT = 1.0e-9;
static const double T_MIN = 1.0e-4;
static const double C_TRAV = 1.0;
static const double C_ISECT = 1.5;
static const double PI_D = 3.14159265358979323846;
static const double TWO_PI_D = 6.28318530717958647692;
static const double HALF_PI_D = 1.57079632679489661923;
static const double QUARTER_PI_D = 0.78539816339744830962;
static const double INV_PI_D = 0.31830988618379067154;

static const double LIGHT_Y = 2.96;
static const double LIGHT_MIN_X = -0.65;
static const double LIGHT_MIN_Z = -0.65;
static const double LIGHT_SPAN = 1.30;
static const double LIGHT_AREA = 1.69;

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
    Vec3 v0[NUM_TRIS];
    Vec3 e1[NUM_TRIS];
    Vec3 e2[NUM_TRIS];
    Vec3 n[NUM_TRIS];
    int mat[NUM_TRIS];
    int count;
} Scene;

typedef struct {
    double bmin[MAX_NODES * 3];
    double bmax[MAX_NODES * 3];
    int left[MAX_NODES];
    int right[MAX_NODES];
    int start[MAX_NODES];
    int count[MAX_NODES];
    int prim[NUM_TRIS];
    int node_count;
} Bvh;

typedef struct {
    int tri_id;
    double t;
    Vec3 nrm;
    int64_t nodes_visited;
    int64_t tris_tested;
} HitRes;

typedef struct {
    Vec3 col;
    int64_t rays;
    int64_t hits;
    int64_t shadow_rays;
    int64_t nodes_visited;
    int64_t tris_tested;
} TraceOut;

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
    return vscale(a, 1.0 / sqrt(l2));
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

/* Exact xorshift64* (Vigna 2014) returning uniform f64 in [0, 1). */
static inline uint64_t xorshift64star_step(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static inline double rng_f64(uint64_t *state) {
    uint64_t out = xorshift64star_step(state);
    uint64_t hi = out >> 32;
    uint64_t lo = out & 0xFFFFFFFFULL;
    return ((double)hi * 2097152.0 + (double)(lo >> 11)) * 1.1102230246251565e-16;
}

static inline uint64_t rng_seed(int pix, int sample) {
    uint64_t hi = ((uint64_t)(pix + 1) * 2654435761ULL) & 0xFFFFFFFFULL;
    uint64_t lo = (((uint64_t)(sample + 1) * 2246822519ULL) ^ 0x9E3779B9ULL) & 0xFFFFFFFFULL;
    uint64_t st = (hi << 32) | (lo == 0 ? 1ULL : lo);
    (void)xorshift64star_step(&st);
    (void)xorshift64star_step(&st);
    return st;
}

/* Deterministic polynomial sin/cos on turns u in [0, 1) (zero libm drift). */
static inline void sincos_turns(double u, double *out_s, double *out_c) {
    double t = u * TWO_PI_D;
    int q = (int)((t + QUARTER_PI_D) / HALF_PI_D);
    double r = t - (double)q * HALF_PI_D;
    double r2 = r * r;
    double s = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 + r2 * (-1.0 / 5040.0 + r2 * (1.0 / 362880.0)))));
    double c = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * (1.0 / 40320.0))));
    int qm = q & 3;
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

static inline uint64_t fnv64_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 0xFF)) * 0x00000100000001B3ULL;
}

static Material get_material(int id) {
    Material m;
    m.emission = v3(0.0, 0.0, 0.0);
    if (id == 0) { /* Matte warm stone floor */
        m.albedo = v3(0.76, 0.73, 0.68);
        m.metallic = 0.0;
        m.roughness = 0.85;
    } else if (id == 1) { /* Matte off-white ceiling/back wall */
        m.albedo = v3(0.78, 0.79, 0.81);
        m.metallic = 0.0;
        m.roughness = 0.88;
    } else if (id == 2) { /* Crimson left wall */
        m.albedo = v3(0.74, 0.16, 0.14);
        m.metallic = 0.0;
        m.roughness = 0.82;
    } else if (id == 3) { /* Emerald-teal right wall */
        m.albedo = v3(0.14, 0.62, 0.44);
        m.metallic = 0.0;
        m.roughness = 0.82;
    } else if (id == 4) { /* Overhead area light */
        m.albedo = v3(1.0, 0.96, 0.90);
        m.emission = v3(14.0, 13.0, 11.5);
        m.metallic = 0.0;
        m.roughness = 1.0;
    } else if (id == 5) { /* Polished gold conductor */
        m.albedo = v3(1.0, 0.78, 0.34);
        m.metallic = 0.95;
        m.roughness = 0.14;
    } else if (id == 6) { /* Brushed copper conductor */
        m.albedo = v3(0.95, 0.56, 0.44);
        m.metallic = 0.85;
        m.roughness = 0.32;
    } else if (id == 7) { /* Glossy cobalt ceramic */
        m.albedo = v3(0.18, 0.42, 0.88);
        m.metallic = 0.08;
        m.roughness = 0.16;
    } else if (id == 8) { /* Matte charcoal pedestal */
        m.albedo = v3(0.24, 0.25, 0.28);
        m.metallic = 0.05;
        m.roughness = 0.65;
    } else if (id == 9) { /* Ivory plaster pedestal */
        m.albedo = v3(0.84, 0.80, 0.72);
        m.metallic = 0.0;
        m.roughness = 0.75;
    } else if (id == 10) { /* Satin chrome monolith */
        m.albedo = v3(0.88, 0.90, 0.94);
        m.metallic = 0.92;
        m.roughness = 0.22;
    } else if (id == 11) { /* Matte terracotta block */
        m.albedo = v3(0.78, 0.38, 0.22);
        m.metallic = 0.0;
        m.roughness = 0.78;
    } else { /* Brushed silver tetrahedron */
        m.albedo = v3(0.92, 0.94, 0.98);
        m.metallic = 0.90;
        m.roughness = 0.10;
    }
    return m;
}

static void add_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, int mat) {
    int idx = sc->count;
    Vec3 e1 = vsub(b, a);
    Vec3 e2 = vsub(c, a);
    sc->v0[idx] = a;
    sc->e1[idx] = e1;
    sc->e2[idx] = e2;
    sc->n[idx] = vnorm(vcross(e1, e2));
    sc->mat[idx] = mat;
    sc->count = idx + 1;
}

static void add_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int mat) {
    add_tri(sc, a, b, c, mat);
    add_tri(sc, a, c, d, mat);
}

static void add_subdiv_tri(Scene *sc, Vec3 ctr, double r, Vec3 a, Vec3 b, Vec3 c, int mat) {
    Vec3 va = vnorm(a);
    Vec3 vb = vnorm(b);
    Vec3 vc = vnorm(c);
    Vec3 ab = vnorm(vadd(va, vb));
    Vec3 bc = vnorm(vadd(vb, vc));
    Vec3 ca = vnorm(vadd(vc, va));
    Vec3 pa = vadd(ctr, vscale(va, r));
    Vec3 pb = vadd(ctr, vscale(vb, r));
    Vec3 pc = vadd(ctr, vscale(vc, r));
    Vec3 pab = vadd(ctr, vscale(ab, r));
    Vec3 pbc = vadd(ctr, vscale(bc, r));
    Vec3 pca = vadd(ctr, vscale(ca, r));
    add_tri(sc, pa, pab, pca, mat);
    add_tri(sc, pab, pb, pbc, mat);
    add_tri(sc, pca, pbc, pc, mat);
    add_tri(sc, pab, pbc, pca, mat);
}

/* 1-level subdivided icosahedron = 20 * 4 = 80 triangles. */
static void add_geodesic_ico(Scene *sc, Vec3 ctr, double r, int mat) {
    double phi = (1.0 + sqrt(5.0)) * 0.5;
    Vec3 v[12];
    v[0] = v3(-1.0, phi, 0.0);
    v[1] = v3(1.0, phi, 0.0);
    v[2] = v3(-1.0, -phi, 0.0);
    v[3] = v3(1.0, -phi, 0.0);
    v[4] = v3(0.0, -1.0, phi);
    v[5] = v3(0.0, 1.0, phi);
    v[6] = v3(0.0, -1.0, -phi);
    v[7] = v3(0.0, 1.0, -phi);
    v[8] = v3(phi, 0.0, -1.0);
    v[9] = v3(phi, 0.0, 1.0);
    v[10] = v3(-phi, 0.0, -1.0);
    v[11] = v3(-phi, 0.0, 1.0);
    static const int faces[20][3] = {
        {0, 11, 5}, {0, 5, 1}, {0, 1, 7}, {0, 7, 10}, {0, 10, 11},
        {1, 5, 9}, {5, 11, 4}, {11, 10, 2}, {10, 7, 6}, {7, 1, 8},
        {3, 9, 4}, {3, 4, 2}, {3, 2, 6}, {3, 6, 8}, {3, 8, 9},
        {4, 9, 5}, {2, 4, 11}, {6, 2, 10}, {8, 6, 7}, {9, 8, 1}
    };
    for (int i = 0; i < 20; i++) {
        add_subdiv_tri(sc, ctr, r, v[faces[i][0]], v[faces[i][1]], v[faces[i][2]], mat);
    }
}

/* 1-level subdivided octahedron = 8 * 4 = 32 triangles. */
static void add_subdiv_oct(Scene *sc, Vec3 ctr, double r, int mat) {
    Vec3 px = v3(1.0, 0.0, 0.0);
    Vec3 nx = v3(-1.0, 0.0, 0.0);
    Vec3 py = v3(0.0, 1.0, 0.0);
    Vec3 ny = v3(0.0, -1.0, 0.0);
    Vec3 pz = v3(0.0, 0.0, 1.0);
    Vec3 nz = v3(0.0, 0.0, -1.0);
    add_subdiv_tri(sc, ctr, r, py, pz, px, mat);
    add_subdiv_tri(sc, ctr, r, py, px, nz, mat);
    add_subdiv_tri(sc, ctr, r, py, nz, nx, mat);
    add_subdiv_tri(sc, ctr, r, py, nx, pz, mat);
    add_subdiv_tri(sc, ctr, r, ny, px, pz, mat);
    add_subdiv_tri(sc, ctr, r, ny, nz, px, mat);
    add_subdiv_tri(sc, ctr, r, ny, nx, nz, mat);
    add_subdiv_tri(sc, ctr, r, ny, pz, nx, mat);
}

static Vec3 box_corner(Vec3 ctr, Vec3 he, double cy, double sy, int idx) {
    double lx = (idx & 1) ? he.x : -he.x;
    double ly = (idx & 2) ? he.y : -he.y;
    double lz = (idx & 4) ? he.z : -he.z;
    return v3(ctr.x + lx * cy - lz * sy, ctr.y + ly, ctr.z + lx * sy + lz * cy);
}

/* Rotated box = 6 quads = 12 triangles. */
static void add_rot_box(Scene *sc, Vec3 ctr, Vec3 he, double cy, double sy, int mat) {
    Vec3 c0 = box_corner(ctr, he, cy, sy, 0);
    Vec3 c1 = box_corner(ctr, he, cy, sy, 1);
    Vec3 c2 = box_corner(ctr, he, cy, sy, 2);
    Vec3 c3 = box_corner(ctr, he, cy, sy, 3);
    Vec3 c4 = box_corner(ctr, he, cy, sy, 4);
    Vec3 c5 = box_corner(ctr, he, cy, sy, 5);
    Vec3 c6 = box_corner(ctr, he, cy, sy, 6);
    Vec3 c7 = box_corner(ctr, he, cy, sy, 7);
    add_quad(sc, c4, c5, c7, c6, mat); /* +z */
    add_quad(sc, c1, c0, c2, c3, mat); /* -z */
    add_quad(sc, c5, c1, c3, c7, mat); /* +x */
    add_quad(sc, c0, c4, c6, c2, mat); /* -x */
    add_quad(sc, c6, c7, c3, c2, mat); /* +y */
    add_quad(sc, c0, c1, c5, c4, mat); /* -y */
}

/* Regular tetrahedron = 4 triangles. */
static void add_tetrahedron(Scene *sc, Vec3 ctr, double r, int mat) {
    Vec3 a = vadd(ctr, vscale(vnorm(v3(1.0, 1.0, 1.0)), r));
    Vec3 b = vadd(ctr, vscale(vnorm(v3(-1.0, -1.0, 1.0)), r));
    Vec3 c = vadd(ctr, vscale(vnorm(v3(-1.0, 1.0, -1.0)), r));
    Vec3 d = vadd(ctr, vscale(vnorm(v3(1.0, -1.0, -1.0)), r));
    add_tri(sc, a, b, c, mat);
    add_tri(sc, a, d, b, mat);
    add_tri(sc, a, c, d, mat);
    add_tri(sc, b, d, c, mat);
}

static void build_scene(Scene *sc) {
    sc->count = 0;
    /* 1. Studio room + overhead area light: 6 quads = 12 triangles */
    add_quad(sc, v3(-2.0, 0.0, 2.0), v3(2.0, 0.0, 2.0), v3(2.0, 0.0, -2.0), v3(-2.0, 0.0, -2.0), 0);
    add_quad(sc, v3(-2.0, 3.0, -2.0), v3(2.0, 3.0, -2.0), v3(2.0, 3.0, 2.0), v3(-2.0, 3.0, 2.0), 1);
    add_quad(sc, v3(-2.0, 0.0, -2.0), v3(2.0, 0.0, -2.0), v3(2.0, 3.0, -2.0), v3(-2.0, 3.0, -2.0), 1);
    add_quad(sc, v3(-2.0, 0.0, 2.0), v3(-2.0, 0.0, -2.0), v3(-2.0, 3.0, -2.0), v3(-2.0, 3.0, 2.0), 2);
    add_quad(sc, v3(2.0, 0.0, -2.0), v3(2.0, 0.0, 2.0), v3(2.0, 3.0, 2.0), v3(2.0, 3.0, -2.0), 3);
    add_quad(sc,
             v3(LIGHT_MIN_X, LIGHT_Y, LIGHT_MIN_Z),
             v3(LIGHT_MIN_X + LIGHT_SPAN, LIGHT_Y, LIGHT_MIN_Z),
             v3(LIGHT_MIN_X + LIGHT_SPAN, LIGHT_Y, LIGHT_MIN_Z + LIGHT_SPAN),
             v3(LIGHT_MIN_X, LIGHT_Y, LIGHT_MIN_Z + LIGHT_SPAN),
             4);

    /* 2. Polished gold geodesic sphere: 80 triangles */
    add_geodesic_ico(sc, v3(-0.78, 1.02, -0.35), 0.52, 5);

    /* 3. Brushed copper geodesic sphere: 80 triangles */
    add_geodesic_ico(sc, v3(0.82, 0.92, -0.15), 0.48, 6);

    /* 4. Glossy cobalt octahedral crystal: 32 triangles */
    add_subdiv_oct(sc, v3(0.05, 0.56, 0.62), 0.42, 7);

    /* 5. Four rotated boxes/pedestals/monolith: 4 * 12 = 48 triangles */
    add_rot_box(sc, v3(-0.78, 0.25, -0.35), v3(0.46, 0.25, 0.46), 0.96, 0.28, 8);
    add_rot_box(sc, v3(0.82, 0.22, -0.15), v3(0.42, 0.22, 0.42), 0.92, -0.39191835884530846, 9);
    add_rot_box(sc, v3(0.02, 1.15, -1.28), v3(0.36, 1.15, 0.26), 0.98, 0.198997487421324, 10);
    add_rot_box(sc, v3(-0.92, 0.20, 0.85), v3(0.28, 0.20, 0.24), 0.8660254037844386, 0.5, 11);

    /* 6. Floating brushed silver tetrahedron: 4 triangles */
    add_tetrahedron(sc, v3(0.88, 1.78, 0.48), 0.30, 12);
    /* Total = 12 + 80 + 80 + 32 + 48 + 4 = 256 triangles */
}

static inline Aabb aabb_empty(void) {
    Aabb b;
    b.mn = v3(INF_D, INF_D, INF_D);
    b.mx = v3(-INF_D, -INF_D, -INF_D);
    return b;
}

static inline Aabb aabb_union_pt(Aabb b, Vec3 p) {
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
    double dx = fmax2(0.0, b.mx.x - b.mn.x);
    double dy = fmax2(0.0, b.mx.y - b.mn.y);
    double dz = fmax2(0.0, b.mx.z - b.mn.z);
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

static inline double vec_axis(Vec3 v, int axis) {
    return axis == 0 ? v.x : (axis == 1 ? v.y : v.z);
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    int n = sc->count;
    Aabb tbox[NUM_TRIS];
    Vec3 tcent[NUM_TRIS];
    for (int i = 0; i < n; i++) {
        Vec3 a = sc->v0[i];
        Vec3 b = vadd(a, sc->e1[i]);
        Vec3 c = vadd(a, sc->e2[i]);
        Aabb bx = aabb_empty();
        bx = aabb_union_pt(bx, a);
        bx = aabb_union_pt(bx, b);
        bx = aabb_union_pt(bx, c);
        tbox[i] = bx;
        tcent[i] = vscale(vadd(bx.mn, bx.mx), 0.5);
        bvh->prim[i] = i;
    }

    int st_node[STACK_CAP];
    int st_start[STACK_CAP];
    int st_count[STACK_CAP];
    int sp = 0;

    bvh->node_count = 1;
    st_node[sp] = 0;
    st_start[sp] = 0;
    st_count[sp] = n;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = st_node[sp];
        int start = st_start[sp];
        int count = st_count[sp];

        Aabb nb = aabb_empty();
        Aabb cb = aabb_empty();
        for (int i = start; i < start + count; i++) {
            int p = bvh->prim[i];
            nb = aabb_union(nb, tbox[p]);
            cb = aabb_union_pt(cb, tcent[p]);
        }

        bvh->bmin[nid * 3 + 0] = nb.mn.x;
        bvh->bmin[nid * 3 + 1] = nb.mn.y;
        bvh->bmin[nid * 3 + 2] = nb.mn.z;
        bvh->bmax[nid * 3 + 0] = nb.mx.x;
        bvh->bmax[nid * 3 + 1] = nb.mx.y;
        bvh->bmax[nid * 3 + 2] = nb.mx.z;

        if (count <= MAX_LEAF || bvh->node_count + 2 > MAX_NODES) {
            bvh->left[nid] = -1;
            bvh->right[nid] = -1;
            bvh->start[nid] = start;
            bvh->count[nid] = count;
            continue;
        }

        double parent_area = aabb_area(nb);
        double leaf_cost = C_ISECT * (double)count;
        int best_axis = -1;
        int best_bin = 0;
        double best_cost = leaf_cost;
        double best_cmin = 0.0;
        double best_inv_ext = 0.0;

        for (int axis = 0; axis < 3; axis++) {
            double cmin = vec_axis(cb.mn, axis);
            double cmax = vec_axis(cb.mx, axis);
            double ext = cmax - cmin;
            if (ext <= 1.0e-9) continue;

            Aabb bin_b[N_BINS];
            int bin_c[N_BINS];
            for (int b = 0; b < N_BINS; b++) {
                bin_b[b] = aabb_empty();
                bin_c[b] = 0;
            }
            double inv_ext = (double)N_BINS / ext;
            for (int i = start; i < start + count; i++) {
                int p = bvh->prim[i];
                int bi = (int)((vec_axis(tcent[p], axis) - cmin) * inv_ext);
                if (bi < 0) bi = 0;
                if (bi >= N_BINS) bi = N_BINS - 1;
                bin_b[bi] = aabb_union(bin_b[bi], tbox[p]);
                bin_c[bi]++;
            }

            Aabb left_b[N_BINS - 1];
            int left_c[N_BINS - 1];
            Aabb acc = aabb_empty();
            int acc_c = 0;
            for (int b = 0; b < N_BINS - 1; b++) {
                acc = aabb_union(acc, bin_b[b]);
                acc_c += bin_c[b];
                left_b[b] = acc;
                left_c[b] = acc_c;
            }

            Aabb racc = aabb_empty();
            int racc_c = 0;
            for (int b = N_BINS - 2; b >= 0; b--) {
                racc = aabb_union(racc, bin_b[b + 1]);
                racc_c += bin_c[b + 1];
                if (left_c[b] > 0 && racc_c > 0 && parent_area > 1.0e-12) {
                    double cost = C_TRAV +
                                  C_ISECT * ((aabb_area(left_b[b]) * (double)left_c[b] +
                                              aabb_area(racc) * (double)racc_c) /
                                             parent_area);
                    if (cost < best_cost) {
                        best_cost = cost;
                        best_axis = axis;
                        best_bin = b + 1;
                        best_cmin = cmin;
                        best_inv_ext = inv_ext;
                    }
                }
            }
        }

        int mid = start;
        if (best_axis >= 0) {
            int i = start;
            int j = start + count - 1;
            while (i <= j) {
                int p = bvh->prim[i];
                int bi = (int)((vec_axis(tcent[p], best_axis) - best_cmin) * best_inv_ext);
                if (bi < 0) bi = 0;
                if (bi >= N_BINS) bi = N_BINS - 1;
                if (bi < best_bin) {
                    i++;
                } else {
                    int tmp = bvh->prim[i];
                    bvh->prim[i] = bvh->prim[j];
                    bvh->prim[j] = tmp;
                    j--;
                }
            }
            mid = i;
        }

        if (mid <= start || mid >= start + count) {
            mid = start + count / 2;
        }

        int lc = bvh->node_count;
        int rc = bvh->node_count + 1;
        bvh->node_count += 2;
        bvh->left[nid] = lc;
        bvh->right[nid] = rc;
        bvh->start[nid] = 0;
        bvh->count[nid] = 0;

        st_node[sp] = rc;
        st_start[sp] = mid;
        st_count[sp] = start + count - mid;
        sp++;
        st_node[sp] = lc;
        st_start[sp] = start;
        st_count[sp] = mid - start;
        sp++;
    }
}

static inline double slab_hit(const Bvh *bvh, int nid, Ray r, double t_max) {
    int base = nid * 3;
    double tx0 = (bvh->bmin[base + 0] - r.o.x) * r.inv.x;
    double tx1 = (bvh->bmax[base + 0] - r.o.x) * r.inv.x;
    double tmin = fmin2(tx0, tx1);
    double tmax = fmax2(tx0, tx1);

    double ty0 = (bvh->bmin[base + 1] - r.o.y) * r.inv.y;
    double ty1 = (bvh->bmax[base + 1] - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));

    double tz0 = (bvh->bmin[base + 2] - r.o.z) * r.inv.z;
    double tz1 = (bvh->bmax[base + 2] - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));

    if (tmax >= fmax2(T_MIN, tmin) && tmin < t_max) {
        return tmin;
    }
    return INF_D;
}

static inline double tri_hit(const Scene *sc, int tid, Ray r, double t_max) {
    Vec3 e1 = sc->e1[tid];
    Vec3 e2 = sc->e2[tid];
    Vec3 h = vcross(r.d, e2);
    double a = vdot(e1, h);
    if (fabs_d(a) < EPS_MT) return INF_D;
    double f = 1.0 / a;
    Vec3 s = vsub(r.o, sc->v0[tid]);
    double u = f * vdot(s, h);
    if (u < 0.0 || u > 1.0) return INF_D;
    Vec3 q = vcross(s, e1);
    double v = f * vdot(r.d, q);
    if (v < 0.0 || u + v > 1.0) return INF_D;
    double t = f * vdot(e2, q);
    if (t > T_MIN && t < t_max) return t;
    return INF_D;
}

static HitRes bvh_trace(const Scene *sc, const Bvh *bvh, Ray r, double t_limit) {
    HitRes hr;
    hr.tri_id = -1;
    hr.t = t_limit;
    hr.nrm = v3(0.0, 1.0, 0.0);
    hr.nodes_visited = 0;
    hr.tris_tested = 0;

    if (slab_hit(bvh, 0, r, hr.t) >= INF_D) return hr;

    int st[STACK_CAP];
    int sp = 0;
    st[sp++] = 0;

    while (sp > 0) {
        int nid = st[--sp];
        hr.nodes_visited++;
        int cnt = bvh->count[nid];
        if (cnt > 0) {
            int s = bvh->start[nid];
            for (int i = s; i < s + cnt; i++) {
                int tid = bvh->prim[i];
                hr.tris_tested++;
                double th = tri_hit(sc, tid, r, hr.t);
                if (th < hr.t) {
                    hr.t = th;
                    hr.tri_id = tid;
                    Vec3 nrm = sc->n[tid];
                    hr.nrm = vdot(nrm, r.d) > 0.0 ? vscale(nrm, -1.0) : nrm;
                }
            }
        } else {
            int lc = bvh->left[nid];
            int rc = bvh->right[nid];
            double tl = slab_hit(bvh, lc, r, hr.t);
            double tr = slab_hit(bvh, rc, r, hr.t);
            if (tl < INF_D && tr < INF_D) {
                if (tl <= tr) {
                    st[sp++] = rc;
                    st[sp++] = lc;
                } else {
                    st[sp++] = lc;
                    st[sp++] = rc;
                }
            } else if (tl < INF_D) {
                st[sp++] = lc;
            } else if (tr < INF_D) {
                st[sp++] = rc;
            }
        }
    }
    return hr;
}

static inline int bvh_occluded(const Scene *sc, const Bvh *bvh, Ray r, double t_limit,
                               int64_t *nodes_out, int64_t *tris_out) {
    if (slab_hit(bvh, 0, r, t_limit) >= INF_D) return 0;
    int st[STACK_CAP];
    int sp = 0;
    st[sp++] = 0;
    while (sp > 0) {
        int nid = st[--sp];
        (*nodes_out)++;
        int cnt = bvh->count[nid];
        if (cnt > 0) {
            int s = bvh->start[nid];
            for (int i = s; i < s + cnt; i++) {
                int tid = bvh->prim[i];
                (*tris_out)++;
                if (sc->mat[tid] == 4) continue; /* Ignore area light emitter itself */
                if (tri_hit(sc, tid, r, t_limit) < INF_D) return 1;
            }
        } else {
            int lc = bvh->left[nid];
            int rc = bvh->right[nid];
            double tl = slab_hit(bvh, lc, r, t_limit);
            double tr = slab_hit(bvh, rc, r, t_limit);
            if (tl < INF_D) st[sp++] = lc;
            if (tr < INF_D) st[sp++] = rc;
        }
    }
    return 0;
}

/* Cook-Torrance microfacet GGX BRDF evaluation. */
static inline double ggx_d(double ndoth, double alpha) {
    double a2 = alpha * alpha;
    double d = ndoth * ndoth * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * d * d + 1.0e-12);
}

static inline double smith_g1(double ndotx, double k) {
    return ndotx / (ndotx * (1.0 - k) + k + 1.0e-12);
}

static inline Vec3 fresnel_schlick(double cos_theta, Vec3 f0) {
    double om = fclamp(1.0 - cos_theta, 0.0, 1.0);
    double om2 = om * om;
    double om5 = om2 * om2 * om;
    return v3(f0.x + (1.0 - f0.x) * om5, f0.y + (1.0 - f0.y) * om5, f0.z + (1.0 - f0.z) * om5);
}

static inline Vec3 eval_cook_torrance(Material mat, Vec3 n, Vec3 v, Vec3 l) {
    double ndotl = vdot(n, l);
    double ndotv = vdot(n, v);
    if (ndotl <= 1.0e-6 || ndotv <= 1.0e-6) return v3(0.0, 0.0, 0.0);
    Vec3 h = vnorm(vadd(v, l));
    double ndoth = fmax2(vdot(n, h), 0.0);
    double vdoth = fmax2(vdot(v, h), 0.0);
    double r = fclamp(mat.roughness, 0.06, 1.0);
    double alpha = r * r;
    double k = (r + 1.0) * (r + 1.0) * 0.125;
    double D = ggx_d(ndoth, alpha);
    double G = smith_g1(ndotv, k) * smith_g1(ndotl, k);
    Vec3 f0 = vlerp(v3(0.04, 0.04, 0.04), mat.albedo, mat.metallic);
    Vec3 F = fresnel_schlick(vdoth, f0);
    double spec_scale = (D * G) / (4.0 * ndotv * ndotl + 1.0e-7);
    Vec3 spec = vscale(F, spec_scale);
    Vec3 kd = vscale(vsub(v3(1.0, 1.0, 1.0), F), 1.0 - mat.metallic);
    Vec3 diff = vscale(vmul(kd, mat.albedo), INV_PI_D);
    return vadd(diff, spec);
}

static inline void build_onb(Vec3 n, Vec3 *t, Vec3 *b) {
    Vec3 up = fabs_d(n.y) < 0.999 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    *t = vnorm(vcross(up, n));
    *b = vcross(n, *t);
}

static inline Vec3 to_world(Vec3 local, Vec3 t, Vec3 b, Vec3 n) {
    return vadd(vadd(vscale(t, local.x), vscale(b, local.y)), vscale(n, local.z));
}

static inline Vec3 sample_cosine_hemi(Vec3 n, double u1, double u2) {
    double r = sqrt(u1);
    double sp, cp;
    sincos_turns(u2, &sp, &cp);
    double z = sqrt(fmax2(0.0, 1.0 - u1));
    Vec3 t, b;
    build_onb(n, &t, &b);
    return vnorm(to_world(v3(r * cp, r * sp, z), t, b, n));
}

static inline Vec3 sample_ggx_half(Vec3 n, double alpha, double u1, double u2) {
    double a2 = alpha * alpha;
    double cos_t = sqrt(fmax2(0.0, (1.0 - u1) / (1.0 + (a2 - 1.0) * u1 + 1.0e-12)));
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
    double sp, cp;
    sincos_turns(u2, &sp, &cp);
    Vec3 t, b;
    build_onb(n, &t, &b);
    return vnorm(to_world(v3(sin_t * cp, sin_t * sp, cos_t), t, b, n));
}

static TraceOut trace_path(const Scene *sc, const Bvh *bvh, Ray ray, uint64_t *rng) {
    TraceOut out;
    out.col = v3(0.0, 0.0, 0.0);
    out.rays = 0;
    out.hits = 0;
    out.shadow_rays = 0;
    out.nodes_visited = 0;
    out.tris_tested = 0;

    Vec3 throughput = v3(1.0, 1.0, 1.0);
    Ray cur = ray;

    for (int bounce = 0; bounce < MAX_BOUNCES; bounce++) {
        out.rays++;
        HitRes hr = bvh_trace(sc, bvh, cur, INF_D);
        out.nodes_visited += hr.nodes_visited;
        out.tris_tested += hr.tris_tested;

        if (hr.tri_id < 0) {
            double sky_t = fclamp(0.5 * (cur.d.y + 1.0), 0.0, 1.0);
            Vec3 sky = vlerp(v3(0.08, 0.09, 0.11), v3(0.20, 0.24, 0.32), sky_t);
            out.col = vadd(out.col, vmul(throughput, sky));
            break;
        }

        out.hits++;
        Material mat = get_material(sc->mat[hr.tri_id]);
        if (mat.emission.x > 0.0 || mat.emission.y > 0.0 || mat.emission.z > 0.0) {
            if (bounce == 0) {
                out.col = vadd(out.col, vmul(throughput, mat.emission));
            }
            break;
        }

        Vec3 hit_p = vadd(cur.o, vscale(cur.d, hr.t));
        Vec3 n = hr.nrm;
        Vec3 v = vscale(cur.d, -1.0);
        Vec3 orig = vadd(hit_p, vscale(n, 2.0e-4));

        /* Next-Event Estimation (NEE) toward overhead area light */
        double lu1 = rng_f64(rng);
        double lu2 = rng_f64(rng);
        Vec3 lp = v3(LIGHT_MIN_X + lu1 * LIGHT_SPAN, LIGHT_Y, LIGHT_MIN_Z + lu2 * LIGHT_SPAN);
        Vec3 to_l = vsub(lp, orig);
        double dist2 = vdot(to_l, to_l);
        double dist = sqrt(dist2);
        Vec3 ldir = vscale(to_l, 1.0 / (dist + 1.0e-12));
        double ndotl = vdot(n, ldir);
        double lcos = -ldir.y; /* Area light points downward (0, -1, 0) */
        if (ndotl > 1.0e-5 && lcos > 1.0e-5) {
            out.shadow_rays++;
            int64_t sn = 0, st = 0;
            int occ = bvh_occluded(sc, bvh, make_ray(orig, ldir), dist - 1.0e-3, &sn, &st);
            out.nodes_visited += sn;
            out.tris_tested += st;
            if (!occ) {
                Vec3 brdf = eval_cook_torrance(mat, n, v, ldir);
                double geom = (ndotl * lcos * LIGHT_AREA) / (dist2 + 1.0e-6);
                Vec3 le = v3(14.0, 13.0, 11.5);
                out.col = vadd(out.col, vmul(throughput, vscale(vmul(brdf, le), geom)));
            }
        }

        /* Indirect bounce: deterministic specular vs diffuse lobe selection */
        double spec_prob = fclamp(0.15 + 0.75 * mat.metallic + 0.35 * (1.0 - mat.roughness), 0.15, 0.90);
        double lobe_u = rng_f64(rng);
        double u1 = rng_f64(rng);
        double u2 = rng_f64(rng);
        double r = fclamp(mat.roughness, 0.06, 1.0);
        double alpha = r * r;
        Vec3 f0 = vlerp(v3(0.04, 0.04, 0.04), mat.albedo, mat.metallic);
        Vec3 next_d;

        if (lobe_u < spec_prob) {
            Vec3 h = sample_ggx_half(n, alpha, u1, u2);
            double vdoth = vdot(v, h);
            next_d = vnorm(vsub(vscale(h, 2.0 * vdoth), v));
            double ndotl2 = vdot(n, next_d);
            double ndotv = fmax2(vdot(n, v), 1.0e-5);
            double ndoth = fmax2(vdot(n, h), 1.0e-5);
            if (ndotl2 <= 1.0e-5 || vdoth <= 1.0e-5) break;
            double k = (r + 1.0) * (r + 1.0) * 0.125;
            double G = smith_g1(ndotv, k) * smith_g1(ndotl2, k);
            Vec3 F = fresnel_schlick(vdoth, f0);
            double w = fclamp((G * vdoth) / (ndotv * ndoth * spec_prob + 1.0e-7), 0.0, 4.0);
            throughput = vmul(throughput, vscale(F, w));
        } else {
            next_d = sample_cosine_hemi(n, u1, u2);
            double ndotl2 = vdot(n, next_d);
            if (ndotl2 <= 1.0e-5) break;
            Vec3 h = vnorm(vadd(v, next_d));
            Vec3 F = fresnel_schlick(fmax2(vdot(v, h), 0.0), f0);
            Vec3 kd = vscale(vsub(v3(1.0, 1.0, 1.0), F), 1.0 - mat.metallic);
            throughput = vmul(throughput, vscale(vmul(kd, mat.albedo), 1.0 / (1.0 - spec_prob)));
        }

        /* Russian roulette after bounce 1 */
        if (bounce >= 1) {
            double p_surv = fclamp(fmax2(throughput.x, fmax2(throughput.y, throughput.z)), 0.1, 0.95);
            if (rng_f64(rng) > p_surv) break;
            throughput = vscale(throughput, 1.0 / p_surv);
        }

        cur = make_ray(orig, next_d);
    }
    return out;
}

static inline double aces_tonemap(double x) {
    double v = fmax2(x, 0.0);
    return fclamp((v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14), 0.0, 1.0);
}

static inline int quantize_chan(double c) {
    double g = sqrt(aces_tonemap(c));
    int q = (int)(g * 255.0 + 0.5);
    if (q < 0) return 0;
    if (q > 255) return 255;
    return q;
}

static int parse_cli_scale(int argc, char **argv) {
    int sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            if (v > 0) sc = v;
            i++;
        } else if (i == 1) {
            int v = atoi(argv[i]);
            if (v > 0) sc = v;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int spp = BASE_SPP * scale;
    Scene sc;
    build_scene(&sc);
    Bvh bvh;
    build_bvh(&sc, &bvh);

    int pixels = IMG_W * IMG_H;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_spp = 1.0 / (double)spp;
    Vec3 cam_o = v3(0.0, 1.38, 3.65);

    int64_t total_rays = 0;
    int64_t total_hits = 0;
    int64_t total_shadow = 0;
    int64_t total_nodes = 0;
    int64_t total_tris = 0;
    int64_t rgb_sum = 0;
    uint64_t hash = 0xCBF29CE484222325ULL;

    for (int k = 0; k < pixels; k++) {
        int py = k / IMG_W;
        int px = k % IMG_W;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            uint64_t rng = rng_seed(k, s);
            double jx = rng_f64(&rng);
            double jy = rng_f64(&rng);
            double u = 2.0 * ((double)px + jx) * inv_w - 1.0;
            double v = 1.0 - 2.0 * ((double)py + jy) * inv_h;
            Vec3 rd = vnorm(v3(u * 1.18, v * 0.885 - 0.14, -1.85));
            TraceOut to = trace_path(&sc, &bvh, make_ray(cam_o, rd), &rng);
            acc = vadd(acc, to.col);
            total_rays += to.rays;
            total_hits += to.hits;
            total_shadow += to.shadow_rays;
            total_nodes += to.nodes_visited;
            total_tris += to.tris_tested;
        }
        Vec3 avg = vscale(acc, inv_spp);
        int ri = quantize_chan(avg.x);
        int gi = quantize_chan(avg.y);
        int bi = quantize_chan(avg.z);
        rgb_sum += ri + gi + bi;
        hash = fnv64_byte(hash, ri);
        hash = fnv64_byte(hash, gi);
        hash = fnv64_byte(hash, bi);
    }

    printf("render_pbr_pathtracer_bvh scale=%d tris=%d bvh_nodes=%d width=%d height=%d spp=%d "
           "rays=%lld hits=%lld shadow_rays=%lld nodes_visited=%lld tris_tested=%lld "
           "rgb_sum=%lld fnv64=%016llx\n",
           scale, sc.count, bvh.node_count, IMG_W, IMG_H, spp,
           (long long)total_rays, (long long)total_hits, (long long)total_shadow,
           (long long)total_nodes, (long long)total_tris, (long long)rgb_sum,
           (unsigned long long)hash);
    return 0;
}
