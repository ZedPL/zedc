/*
 * Physically-Based Microfacet GGX BRDF Raytracer with 8-Bin SAH BVH Traversal
 * over Deterministic Reflective/Dielectric Sphere + Triangle Scenes.
 *
 * Deterministic workload (fixed LCG seed, zero external inputs, scale=1..8):
 *   - Hybrid primitive scene: 8x8 tiled studio floor + 3 studio walls + 2 faceted
 *     octahedral crystals + hexagonal prism pedestal (triangles) + 28 PBR spheres
 *     (conductors, clear/tinted transmissive dielectrics, coated ceramics).
 *   - 8-bin Surface Area Heuristic (SAH) BVH builder (iterative stack, leaf <= 4).
 *   - Iterative near-child-first slab-AABB BVH traversal with Moller-Trumbore
 *     ray-triangle and analytic ray-sphere intersection.
 *   - Cook-Torrance microfacet GGX BRDF (Trowbridge-Reitz NDF, separable Smith-GGX
 *     masking-shadowing, Schlick Fresnel) + 3 studio lights with BVH shadow rays.
 *   - Iterative multi-bounce reflection & Snell dielectric refraction (handling
 *     Total Internal Reflection) up to depth 4, ACES filmic tone mapping, and
 *     64-bit FNV-1a RGB checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_NODES 2048
#define MAX_LEAF 4
#define N_BINS 8
#define STACK_CAP 64
#define WORK_CAP 16
#define MAX_DEPTH 4
#define IMG_W 96
#define BASE_H 64
#define INF_D 1.0e30
#define EPS_MT 1.0e-9
#define T_MIN 1.0e-4
#define C_TRAV 1.0
#define C_ISECT 1.5
#define PI_D 3.14159265358979323846
#define INV_PI_D 0.31830988618379067154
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
    double metallic;
    double roughness;
    double ior;
    double transmission;
} Material;

typedef struct {
    int *ptype;   /* 0 = triangle, 1 = sphere */
    int *mat;     /* material index */
    double *geom; /* stride 21 */
    int count;
    int cap;
} Scene;

typedef struct {
    double *bb; /* stride 6: mn.x,mn.y,mn.z,mx.x,mx.y,mx.z */
    int *tr;    /* stride 4: left, right, first, count */
    int *prim;
    int node_count;
} Bvh;

typedef struct {
    int axis;
    int bin;
    double cost;
    double cmin;
    double inv_ext;
} SahBest;

typedef struct {
    int prim_id;
    double t;
    Vec3 nrm;
    int nodes;
    int prims;
    int sp_hits;
    int tr_hits;
} HitRes;

typedef struct {
    int occluded;
    int nodes;
    int prims;
} ShadowRes;

typedef struct {
    Vec3 col;
    int s_rays;
    int nodes;
    int prims;
} DirectOut;

typedef struct {
    Vec3 col;
    int primary_rays;
    int shadow_rays;
    int bounce_rays;
    int sphere_hits;
    int tri_hits;
    int nodes;
    int prims;
} ShadeOut;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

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
static inline Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}
static inline Vec3 v3_norm(Vec3 a) {
    double len = sqrt(v3_dot(a, a));
    if (len <= 1.0e-12) return v3(0.0, 0.0, 0.0);
    double inv = 1.0 / len;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}
static inline double v3_maxc(Vec3 a) { return fmax2(a.x, fmax2(a.y, a.z)); }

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
    if (dx <= 0.0 && dy <= 0.0 && dz <= 0.0) return 0.0;
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

static inline double vec_axis(Vec3 v, int ax) {
    if (ax == 0) return v.x;
    if (ax == 1) return v.y;
    return v.z;
}

static void scene_ensure(Scene *sc, int need) {
    if (need <= sc->cap) return;
    int ncap = sc->cap == 0 ? 512 : sc->cap * 2;
    while (ncap < need) ncap *= 2;
    sc->ptype = (int *)realloc(sc->ptype, (size_t)ncap * sizeof(int));
    sc->mat = (int *)realloc(sc->mat, (size_t)ncap * sizeof(int));
    sc->geom = (double *)realloc(sc->geom, (size_t)ncap * 21 * sizeof(double));
    sc->cap = ncap;
}

static void scene_add_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, int mat_id) {
    scene_ensure(sc, sc->count + 1);
    int id = sc->count++;
    sc->ptype[id] = 0;
    sc->mat[id] = mat_id;
    Vec3 e1 = v3_sub(b, a);
    Vec3 e2 = v3_sub(c, a);
    Vec3 mn = v3_min(a, v3_min(b, c));
    Vec3 mx = v3_max(a, v3_max(b, c));
    Vec3 cen = v3_scale(v3_add(mn, mx), 0.5);
    Vec3 nrm = v3_norm(v3_cross(e1, e2));
    double *g = sc->geom + (size_t)id * 21;
    g[0] = a.x;   g[1] = a.y;   g[2] = a.z;
    g[3] = e1.x;  g[4] = e1.y;  g[5] = e1.z;
    g[6] = e2.x;  g[7] = e2.y;  g[8] = e2.z;
    g[9] = mn.x;  g[10] = mn.y; g[11] = mn.z;
    g[12] = mx.x; g[13] = mx.y; g[14] = mx.z;
    g[15] = cen.x; g[16] = cen.y; g[17] = cen.z;
    g[18] = nrm.x; g[19] = nrm.y; g[20] = nrm.z;
}

static void scene_add_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int mat_id) {
    scene_add_tri(sc, a, b, c, mat_id);
    scene_add_tri(sc, a, c, d, mat_id);
}

static void scene_add_sphere(Scene *sc, Vec3 center, double radius, int mat_id) {
    scene_ensure(sc, sc->count + 1);
    int id = sc->count++;
    sc->ptype[id] = 1;
    sc->mat[id] = mat_id;
    Vec3 rvec = v3(radius, radius, radius);
    Vec3 mn = v3_sub(center, rvec);
    Vec3 mx = v3_add(center, rvec);
    double *g = sc->geom + (size_t)id * 21;
    g[0] = center.x; g[1] = center.y; g[2] = center.z;
    g[3] = radius;   g[4] = radius * radius; g[5] = 1.0 / radius;
    g[6] = 0.0;      g[7] = 0.0;      g[8] = 0.0;
    g[9] = mn.x;     g[10] = mn.y;    g[11] = mn.z;
    g[12] = mx.x;    g[13] = mx.y;    g[14] = mx.z;
    g[15] = center.x; g[16] = center.y; g[17] = center.z;
    g[18] = 0.0;     g[19] = 0.0;     g[20] = 0.0;
}

static void add_subdiv_octahedron(Scene *sc, Vec3 center, double radius, int mat_id) {
    Vec3 px = v3(1.0, 0.0, 0.0), nx = v3(-1.0, 0.0, 0.0);
    Vec3 py = v3(0.0, 1.0, 0.0), ny = v3(0.0, -1.0, 0.0);
    Vec3 pz = v3(0.0, 0.0, 1.0), nz = v3(0.0, 0.0, -1.0);
    Vec3 faces[8][3] = {
        {py, pz, px}, {py, px, nz}, {py, nz, nx}, {py, nx, pz},
        {ny, px, pz}, {ny, nz, px}, {ny, nx, nz}, {ny, pz, nx}
    };
    for (int f = 0; f < 8; f++) {
        Vec3 v0 = faces[f][0], v1 = faces[f][1], v2 = faces[f][2];
        Vec3 m01 = v3_norm(v3_add(v0, v1));
        Vec3 m12 = v3_norm(v3_add(v1, v2));
        Vec3 m20 = v3_norm(v3_add(v2, v0));
        Vec3 p0 = v3_add(center, v3_scale(v0, radius));
        Vec3 p1 = v3_add(center, v3_scale(v1, radius));
        Vec3 p2 = v3_add(center, v3_scale(v2, radius));
        Vec3 q01 = v3_add(center, v3_scale(m01, radius));
        Vec3 q12 = v3_add(center, v3_scale(m12, radius));
        Vec3 q20 = v3_add(center, v3_scale(m20, radius));
        scene_add_tri(sc, p0, q01, q20, mat_id);
        scene_add_tri(sc, q01, p1, q12, mat_id);
        scene_add_tri(sc, q20, q12, p2, mat_id);
        scene_add_tri(sc, q01, q12, q20, mat_id);
    }
}

static void add_hex_pedestal(Scene *sc, Vec3 base_c, double r, double h, int mat_id) {
    double c60 = 0.5;
    double s60 = sqrt(3.0) * 0.5;
    double ux[6] = {1.0, c60, -c60, -1.0, -c60, c60};
    double uz[6] = {0.0, s60, s60, 0.0, -s60, -s60};
    Vec3 top_c = v3(base_c.x, base_c.y + h + r * 0.35, base_c.z);
    for (int i = 0; i < 6; i++) {
        int j = (i + 1) % 6;
        Vec3 b0 = v3(base_c.x + r * ux[i], base_c.y, base_c.z + r * uz[i]);
        Vec3 b1 = v3(base_c.x + r * ux[j], base_c.y, base_c.z + r * uz[j]);
        Vec3 t0 = v3(base_c.x + r * 0.85 * ux[i], base_c.y + h, base_c.z + r * 0.85 * uz[i]);
        Vec3 t1 = v3(base_c.x + r * 0.85 * ux[j], base_c.y + h, base_c.z + r * 0.85 * uz[j]);
        scene_add_quad(sc, b0, b1, t1, t0, mat_id);
        scene_add_tri(sc, t0, t1, top_c, mat_id);
    }
}

static uint64_t lcg_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static double lcg_unit(uint64_t s) {
    return (double)(s & 16777215ULL) / 16777216.0;
}

static Material get_material(int id) {
    Material m;
    switch (id) {
        case 0:
            m.albedo = v3(0.22, 0.24, 0.28); m.metallic = 0.12; m.roughness = 0.18;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 1:
            m.albedo = v3(0.74, 0.72, 0.67); m.metallic = 0.0; m.roughness = 0.68;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 2:
            m.albedo = v3(0.68, 0.69, 0.72); m.metallic = 0.0; m.roughness = 0.85;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 3:
            m.albedo = v3(0.76, 0.26, 0.20); m.metallic = 0.0; m.roughness = 0.80;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 4:
            m.albedo = v3(0.20, 0.38, 0.74); m.metallic = 0.0; m.roughness = 0.80;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 5:
            m.albedo = v3(0.95, 0.76, 0.34); m.metallic = 0.98; m.roughness = 0.20;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 6:
            m.albedo = v3(0.92, 0.94, 0.96); m.metallic = 1.00; m.roughness = 0.06;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 7:
            m.albedo = v3(0.92, 0.54, 0.38); m.metallic = 0.95; m.roughness = 0.28;
            m.ior = 1.50; m.transmission = 0.0; break;
        case 8:
            m.albedo = v3(0.96, 0.99, 0.98); m.metallic = 0.0; m.roughness = 0.04;
            m.ior = 1.52; m.transmission = 0.94; break;
        case 9:
            m.albedo = v3(0.72, 0.88, 0.98); m.metallic = 0.0; m.roughness = 0.05;
            m.ior = 1.62; m.transmission = 0.90; break;
        case 10:
            m.albedo = v3(0.16, 0.62, 0.42); m.metallic = 0.0; m.roughness = 0.24;
            m.ior = 1.50; m.transmission = 0.0; break;
        default:
            m.albedo = v3(0.78, 0.18, 0.24); m.metallic = 0.05; m.roughness = 0.32;
            m.ior = 1.50; m.transmission = 0.0; break;
    }
    return m;
}

static Scene build_scene(void) {
    Scene sc = {NULL, NULL, NULL, 0, 0};

    for (int gz = 0; gz < 8; gz++) {
        for (int gx = 0; gx < 8; gx++) {
            double x0 = -4.0 + (double)gx;
            double x1 = x0 + 1.0;
            double z0 = -5.5 + (double)gz;
            double z1 = z0 + 1.0;
            int mid = ((gx + gz) & 1) == 0 ? 0 : 1;
            scene_add_quad(&sc, v3(x0, -1.2, z0), v3(x0, -1.2, z1),
                           v3(x1, -1.2, z1), v3(x1, -1.2, z0), mid);
        }
    }

    scene_add_quad(&sc, v3(-4.0, -1.2, -5.5), v3(4.0, -1.2, -5.5),
                   v3(4.0, 3.6, -5.5), v3(-4.0, 3.6, -5.5), 2);
    scene_add_quad(&sc, v3(-4.0, -1.2, 2.5), v3(-4.0, -1.2, -5.5),
                   v3(-4.0, 3.6, -5.5), v3(-4.0, 3.6, 2.5), 3);
    scene_add_quad(&sc, v3(4.0, -1.2, -5.5), v3(4.0, -1.2, 2.5),
                   v3(4.0, 3.6, 2.5), v3(4.0, 3.6, -5.5), 4);

    add_subdiv_octahedron(&sc, v3(-1.55, -0.45, -2.55), 0.62, 5);
    add_subdiv_octahedron(&sc, v3(1.62, -0.50, -2.70), 0.58, 9);
    add_hex_pedestal(&sc, v3(0.0, -1.2, -3.55), 0.72, 0.55, 7);

    scene_add_sphere(&sc, v3(0.0, -0.22, -2.15), 0.78, 8);
    scene_add_sphere(&sc, v3(-1.35, -0.42, -1.35), 0.52, 6);
    scene_add_sphere(&sc, v3(1.30, -0.46, -1.45), 0.54, 5);

    uint64_t seed = 137438953ULL;
    for (int i = 0; i < 25; i++) {
        seed = lcg_next(seed);
        double u0 = lcg_unit(seed);
        seed = lcg_next(seed);
        double u1 = lcg_unit(seed);
        seed = lcg_next(seed);
        double u2 = lcg_unit(seed);
        int row = i / 5;
        int col = i % 5;
        double sx = -2.8 + (double)col * 1.40 + (u0 - 0.5) * 0.36;
        double sz = -4.6 + (double)row * 0.85 + (u1 - 0.5) * 0.24;
        double sr = 0.16 + u2 * 0.16;
        double sy = -1.2 + sr + (double)(i % 3) * 0.38;
        int mat_id = 5 + (i % 7);
        scene_add_sphere(&sc, v3(sx, sy, sz), sr, mat_id);
    }

    return sc;
}

static Aabb prim_aabb(const Scene *sc, int pid) {
    const double *g = sc->geom + (size_t)pid * 21;
    Aabb b;
    b.mn = v3(g[9], g[10], g[11]);
    b.mx = v3(g[12], g[13], g[14]);
    return b;
}

static Vec3 prim_cen(const Scene *sc, int pid) {
    const double *g = sc->geom + (size_t)pid * 21;
    return v3(g[15], g[16], g[17]);
}

static void bvh_set_node(Bvh *bvh, int nid, Aabb b, int left, int right, int first, int cnt) {
    double *bb = bvh->bb + (size_t)nid * 6;
    bb[0] = b.mn.x; bb[1] = b.mn.y; bb[2] = b.mn.z;
    bb[3] = b.mx.x; bb[4] = b.mx.y; bb[5] = b.mx.z;
    int *tr = bvh->tr + (size_t)nid * 4;
    tr[0] = left; tr[1] = right; tr[2] = first; tr[3] = cnt;
}

static SahBest find_best_sah(const Scene *sc, const int *prim, int first, int cnt,
                             Aabb pbox, Aabb cbox) {
    SahBest best;
    best.axis = -1;
    best.bin = 0;
    best.cost = C_ISECT * (double)cnt;
    best.cmin = 0.0;
    best.inv_ext = 0.0;
    double p_area = aabb_area(pbox);
    if (p_area <= 1.0e-12) return best;

    for (int ax = 0; ax < 3; ax++) {
        double cmin = vec_axis(cbox.mn, ax);
        double cmax = vec_axis(cbox.mx, ax);
        double ext = cmax - cmin;
        if (ext <= 1.0e-7) continue;
        double inv_ext = (double)N_BINS / ext;

        Aabb bin_bb[N_BINS];
        int bin_cnt[N_BINS];
        for (int i = 0; i < N_BINS; i++) {
            bin_bb[i] = aabb_empty();
            bin_cnt[i] = 0;
        }
        for (int i = 0; i < cnt; i++) {
            int pid = prim[first + i];
            double c = vec_axis(prim_cen(sc, pid), ax);
            int bi = (int)((c - cmin) * inv_ext);
            if (bi < 0) bi = 0;
            if (bi >= N_BINS) bi = N_BINS - 1;
            bin_bb[bi] = aabb_union(bin_bb[bi], prim_aabb(sc, pid));
            bin_cnt[bi]++;
        }

        double left_area[N_BINS - 1];
        int left_cnt[N_BINS - 1];
        Aabb lcur = aabb_empty();
        int lsum = 0;
        for (int i = 0; i < N_BINS - 1; i++) {
            lcur = aabb_union(lcur, bin_bb[i]);
            lsum += bin_cnt[i];
            left_area[i] = aabb_area(lcur);
            left_cnt[i] = lsum;
        }

        Aabb rcur = aabb_empty();
        int rsum = 0;
        for (int i = N_BINS - 2; i >= 0; i--) {
            rcur = aabb_union(rcur, bin_bb[i + 1]);
            rsum += bin_cnt[i + 1];
            if (left_cnt[i] > 0 && rsum > 0) {
                double cost = C_TRAV + C_ISECT *
                    (left_area[i] * (double)left_cnt[i] + aabb_area(rcur) * (double)rsum) / p_area;
                if (cost < best.cost) {
                    best.cost = cost;
                    best.axis = ax;
                    best.bin = i + 1;
                    best.cmin = cmin;
                    best.inv_ext = inv_ext;
                }
            }
        }
    }
    return best;
}

static Bvh build_bvh(const Scene *sc) {
    Bvh bvh;
    bvh.bb = (double *)calloc((size_t)MAX_NODES * 6, sizeof(double));
    bvh.tr = (int *)calloc((size_t)MAX_NODES * 4, sizeof(int));
    bvh.prim = (int *)malloc((size_t)sc->count * sizeof(int));
    for (int i = 0; i < sc->count; i++) bvh.prim[i] = i;
    bvh.node_count = 1;

    int st_nid[STACK_CAP];
    int st_first[STACK_CAP];
    int st_cnt[STACK_CAP];
    int sp = 0;
    st_nid[sp] = 0;
    st_first[sp] = 0;
    st_cnt[sp] = sc->count;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = st_nid[sp];
        int first = st_first[sp];
        int cnt = st_cnt[sp];

        Aabb pbox = aabb_empty();
        Aabb cbox = aabb_empty();
        for (int i = 0; i < cnt; i++) {
            int pid = bvh.prim[first + i];
            pbox = aabb_union(pbox, prim_aabb(sc, pid));
            Vec3 c = prim_cen(sc, pid);
            cbox.mn = v3_min(cbox.mn, c);
            cbox.mx = v3_max(cbox.mx, c);
        }

        if (cnt <= MAX_LEAF || bvh.node_count + 2 > MAX_NODES) {
            bvh_set_node(&bvh, nid, pbox, -1, -1, first, cnt);
            continue;
        }

        SahBest best = find_best_sah(sc, bvh.prim, first, cnt, pbox, cbox);
        int mid = first;
        if (best.axis >= 0) {
            int i = first;
            int j = first + cnt - 1;
            while (i <= j) {
                double c = vec_axis(prim_cen(sc, bvh.prim[i]), best.axis);
                int bi = (int)((c - best.cmin) * best.inv_ext);
                if (bi < 0) bi = 0;
                if (bi >= N_BINS) bi = N_BINS - 1;
                if (bi < best.bin) {
                    i++;
                } else {
                    int tmp = bvh.prim[i];
                    bvh.prim[i] = bvh.prim[j];
                    bvh.prim[j] = tmp;
                    j--;
                }
            }
            mid = i;
        }
        if (mid == first || mid == first + cnt) {
            mid = first + cnt / 2;
        }
        int lc = bvh.node_count++;
        int rc = bvh.node_count++;
        bvh_set_node(&bvh, nid, pbox, lc, rc, 0, 0);

        if (sp + 2 <= STACK_CAP) {
            st_nid[sp] = rc; st_first[sp] = mid; st_cnt[sp] = first + cnt - mid; sp++;
            st_nid[sp] = lc; st_first[sp] = first; st_cnt[sp] = mid - first; sp++;
        } else {
            bvh_set_node(&bvh, nid, pbox, -1, -1, first, cnt);
        }
    }
    return bvh;
}

static inline double aabb_slab_t(const Bvh *bvh, int nid, Ray r, double t_max) {
    const double *bb = bvh->bb + (size_t)nid * 6;
    double tx1 = (bb[0] - r.o.x) * r.inv.x;
    double tx2 = (bb[3] - r.o.x) * r.inv.x;
    double tmin = fmin2(tx1, tx2);
    double tmax = fmax2(tx1, tx2);

    double ty1 = (bb[1] - r.o.y) * r.inv.y;
    double ty2 = (bb[4] - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax = fmin2(tmax, fmax2(ty1, ty2));

    double tz1 = (bb[2] - r.o.z) * r.inv.z;
    double tz2 = (bb[5] - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax = fmin2(tmax, fmax2(tz1, tz2));

    if (tmax >= fmax2(T_MIN, tmin) && tmin < t_max) {
        return tmin > T_MIN ? tmin : T_MIN;
    }
    return INF_D;
}

static inline double isect_prim(const Scene *sc, int pid, Ray r, double t_max, Vec3 *out_nrm) {
    const double *g = sc->geom + (size_t)pid * 21;
    if (sc->ptype[pid] == 0) {
        Vec3 v0 = v3(g[0], g[1], g[2]);
        Vec3 e1 = v3(g[3], g[4], g[5]);
        Vec3 e2 = v3(g[6], g[7], g[8]);
        Vec3 pvec = v3_cross(r.d, e2);
        double det = v3_dot(e1, pvec);
        if (fabs_d(det) < EPS_MT) return INF_D;
        double inv_det = 1.0 / det;
        Vec3 tvec = v3_sub(r.o, v0);
        double u = v3_dot(tvec, pvec) * inv_det;
        if (u < 0.0 || u > 1.0) return INF_D;
        Vec3 qvec = v3_cross(tvec, e1);
        double v = v3_dot(r.d, qvec) * inv_det;
        if (v < 0.0 || u + v > 1.0) return INF_D;
        double t = v3_dot(e2, qvec) * inv_det;
        if (t > T_MIN && t < t_max) {
            *out_nrm = v3(g[18], g[19], g[20]);
            return t;
        }
        return INF_D;
    } else {
        Vec3 cen = v3(g[0], g[1], g[2]);
        double r2 = g[4];
        double inv_r = g[5];
        Vec3 oc = v3_sub(r.o, cen);
        double b = v3_dot(oc, r.d);
        double c = v3_dot(oc, oc) - r2;
        double disc = b * b - c;
        if (disc < 0.0) return INF_D;
        double s = sqrt(disc);
        double t = -b - s;
        if (t <= T_MIN) t = -b + s;
        if (t > T_MIN && t < t_max) {
            Vec3 hp = v3_add(r.o, v3_scale(r.d, t));
            *out_nrm = v3_scale(v3_sub(hp, cen), inv_r);
            return t;
        }
        return INF_D;
    }
}

static HitRes bvh_trace(const Scene *sc, const Bvh *bvh, Ray r) {
    HitRes hr;
    hr.prim_id = -1;
    hr.t = INF_D;
    hr.nrm = v3(0.0, 1.0, 0.0);
    hr.nodes = 0;
    hr.prims = 0;
    hr.sp_hits = 0;
    hr.tr_hits = 0;

    if (aabb_slab_t(bvh, 0, r, INF_D) >= INF_D) return hr;

    int st_id[STACK_CAP];
    double st_t[STACK_CAP];
    int sp = 0;
    st_id[sp] = 0;
    st_t[sp] = T_MIN;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = st_id[sp];
        double nt = st_t[sp];
        if (nt >= hr.t) continue;
        hr.nodes++;
        const int *tr = bvh->tr + (size_t)nid * 4;
        if (tr[3] > 0) {
            int first = tr[2];
            int cnt = tr[3];
            for (int i = 0; i < cnt; i++) {
                int pid = bvh->prim[first + i];
                hr.prims++;
                Vec3 hn = v3(0.0, 1.0, 0.0);
                double t = isect_prim(sc, pid, r, hr.t, &hn);
                if (t < hr.t) {
                    hr.t = t;
                    hr.prim_id = pid;
                    hr.nrm = hn;
                }
            }
        } else {
            int lc = tr[0], rc = tr[1];
            double tl = aabb_slab_t(bvh, lc, r, hr.t);
            double tr_t = aabb_slab_t(bvh, rc, r, hr.t);
            if (tl < INF_D && tr_t < INF_D) {
                if (tl < tr_t) {
                    if (sp < STACK_CAP) { st_id[sp] = rc; st_t[sp] = tr_t; sp++; }
                    if (sp < STACK_CAP) { st_id[sp] = lc; st_t[sp] = tl; sp++; }
                } else {
                    if (sp < STACK_CAP) { st_id[sp] = lc; st_t[sp] = tl; sp++; }
                    if (sp < STACK_CAP) { st_id[sp] = rc; st_t[sp] = tr_t; sp++; }
                }
            } else if (tl < INF_D) {
                if (sp < STACK_CAP) { st_id[sp] = lc; st_t[sp] = tl; sp++; }
            } else if (tr_t < INF_D) {
                if (sp < STACK_CAP) { st_id[sp] = rc; st_t[sp] = tr_t; sp++; }
            }
        }
    }
    if (hr.prim_id >= 0) {
        if (sc->ptype[hr.prim_id] == 1) hr.sp_hits = 1;
        else hr.tr_hits = 1;
    }
    return hr;
}

static ShadowRes bvh_shadow(const Scene *sc, const Bvh *bvh, Ray r, double max_t) {
    ShadowRes sr = {0, 0, 0};
    if (aabb_slab_t(bvh, 0, r, max_t) >= INF_D) return sr;
    int st_id[STACK_CAP];
    int sp = 0;
    st_id[sp++] = 0;
    while (sp > 0) {
        int nid = st_id[--sp];
        sr.nodes++;
        const int *tr = bvh->tr + (size_t)nid * 4;
        if (tr[3] > 0) {
            int first = tr[2], cnt = tr[3];
            for (int i = 0; i < cnt; i++) {
                int pid = bvh->prim[first + i];
                sr.prims++;
                Vec3 dummy = v3(0.0, 0.0, 0.0);
                double t = isect_prim(sc, pid, r, max_t, &dummy);
                if (t < max_t) {
                    sr.occluded = 1;
                    return sr;
                }
            }
        } else {
            int lc = tr[0], rc = tr[1];
            if (aabb_slab_t(bvh, rc, r, max_t) < INF_D && sp < STACK_CAP) st_id[sp++] = rc;
            if (aabb_slab_t(bvh, lc, r, max_t) < INF_D && sp < STACK_CAP) st_id[sp++] = lc;
        }
    }
    return sr;
}

static inline double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static inline Vec3 fresnel_schlick(double cos_theta, Vec3 f0) {
    double m = fclamp(1.0 - cos_theta, 0.0, 1.0);
    double p5 = pow5(m);
    return v3(f0.x + (1.0 - f0.x) * p5, f0.y + (1.0 - f0.y) * p5, f0.z + (1.0 - f0.z) * p5);
}

static inline double ggx_ndf(double ndh, double alpha) {
    double a2 = alpha * alpha;
    double denom = ndh * ndh * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * denom * denom + 1.0e-12);
}

static inline double smith_g1(double ndx, double k) {
    return ndx / (ndx * (1.0 - k) + k + 1.0e-12);
}

static Vec3 eval_ggx_brdf(Vec3 n, Vec3 v, Vec3 l, Material m) {
    double ndl = fmax2(v3_dot(n, l), 0.0);
    double ndv = fmax2(v3_dot(n, v), 1.0e-4);
    if (ndl <= 0.0) return v3(0.0, 0.0, 0.0);
    Vec3 h = v3_norm(v3_add(v, l));
    double ndh = fmax2(v3_dot(n, h), 0.0);
    double vdh = fmax2(v3_dot(v, h), 0.0);

    double r = fclamp(m.roughness, 0.04, 1.0);
    double alpha = r * r;
    double d_term = ggx_ndf(ndh, alpha);
    double k = (r + 1.0) * (r + 1.0) * 0.125;
    double g_term = smith_g1(ndv, k) * smith_g1(ndl, k);

    double f0_diel = (m.ior - 1.0) / (m.ior + 1.0);
    double f0_s = f0_diel * f0_diel;
    Vec3 f0 = v3_lerp(v3(f0_s, f0_s, f0_s), m.albedo, m.metallic);
    Vec3 f_term = fresnel_schlick(vdh, f0);

    double spec_den = 4.0 * ndv * ndl + 1.0e-5;
    Vec3 spec = v3_scale(f_term, (d_term * g_term) / spec_den);

    double kd_scale = (1.0 - m.metallic) * (1.0 - m.transmission) * INV_PI_D;
    Vec3 kd = v3((1.0 - f_term.x) * kd_scale,
                 (1.0 - f_term.y) * kd_scale,
                 (1.0 - f_term.z) * kd_scale);
    Vec3 diff = v3_mul(kd, m.albedo);
    return v3_scale(v3_add(diff, spec), ndl);
}

static Vec3 env_radiance(Vec3 d) {
    double t = fclamp(0.5 * (d.y + 1.0), 0.0, 1.0);
    Vec3 sky = v3_lerp(v3(0.18, 0.16, 0.15), v3(0.42, 0.60, 0.88), t);
    Vec3 sun_dir = v3_norm(v3(0.45, 0.72, 0.52));
    double sdot = fmax2(v3_dot(d, sun_dir), 0.0);
    double sun_p = pow5(sdot) * pow5(sdot);
    return v3_add(sky, v3_scale(v3(1.6, 1.45, 1.25), sun_p));
}

static DirectOut eval_direct_lights(const Scene *sc, const Bvh *bvh, Vec3 hp, Vec3 n, Vec3 v,
                                    Material m) {
    Vec3 lpos[3] = {
        v3(-2.4, 2.9, 0.6),
        v3(2.6, 2.5, 0.8),
        v3(0.0, 3.1, -3.4)
    };
    Vec3 lrad[3] = {
        v3(14.0, 12.5, 10.5),
        v3(8.5, 10.2, 13.5),
        v3(9.0, 9.0, 9.5)
    };
    DirectOut out;
    out.col = v3_scale(m.albedo, 0.035 * (1.0 - m.metallic) * (1.0 - m.transmission));
    out.s_rays = 0;
    out.nodes = 0;
    out.prims = 0;
    Vec3 so = v3_add(hp, v3_scale(n, 2.0e-4));
    for (int i = 0; i < 3; i++) {
        Vec3 to_l = v3_sub(lpos[i], hp);
        double d2 = v3_dot(to_l, to_l);
        double dist = sqrt(d2);
        Vec3 ldir = v3_scale(to_l, 1.0 / dist);
        if (v3_dot(n, ldir) <= 0.0) continue;
        out.s_rays++;
        ShadowRes sr = bvh_shadow(sc, bvh, make_ray(so, ldir), dist - 2.0e-3);
        out.nodes += sr.nodes;
        out.prims += sr.prims;
        if (!sr.occluded) {
            Vec3 brdf = eval_ggx_brdf(n, v, ldir, m);
            double atten = 1.0 / (d2 + 0.5);
            out.col = v3_add(out.col, v3_mul(brdf, v3_scale(lrad[i], atten)));
        }
    }
    return out;
}

static ShadeOut shade_pixel(const Scene *sc, const Bvh *bvh, Ray prim_ray) {
    ShadeOut out;
    out.col = v3(0.0, 0.0, 0.0);
    out.primary_rays = 1;
    out.shadow_rays = 0;
    out.bounce_rays = 0;
    out.sphere_hits = 0;
    out.tri_hits = 0;
    out.nodes = 0;
    out.prims = 0;

    Vec3 w_o[WORK_CAP], w_d[WORK_CAP], w_wt[WORK_CAP];
    int w_dep[WORK_CAP];
    int sp = 0;
    w_o[sp] = prim_ray.o;
    w_d[sp] = prim_ray.d;
    w_wt[sp] = v3(1.0, 1.0, 1.0);
    w_dep[sp] = 0;
    sp++;

    while (sp > 0) {
        sp--;
        Vec3 ro = w_o[sp], rd = w_d[sp], wt = w_wt[sp];
        int dep = w_dep[sp];
        Ray r = make_ray(ro, rd);
        HitRes hr = bvh_trace(sc, bvh, r);
        out.nodes += hr.nodes;
        out.prims += hr.prims;
        out.sphere_hits += hr.sp_hits;
        out.tri_hits += hr.tr_hits;

        if (hr.prim_id < 0) {
            out.col = v3_add(out.col, v3_mul(wt, env_radiance(rd)));
            continue;
        }

        Vec3 hp = v3_add(ro, v3_scale(rd, hr.t));
        int entering = v3_dot(rd, hr.nrm) < 0.0 ? 1 : 0;
        Vec3 n = entering ? hr.nrm : v3_scale(hr.nrm, -1.0);
        Vec3 v = v3_scale(rd, -1.0);
        Material m = get_material(sc->mat[hr.prim_id]);

        DirectOut dl = eval_direct_lights(sc, bvh, hp, n, v, m);
        out.col = v3_add(out.col, v3_mul(wt, dl.col));
        out.shadow_rays += dl.s_rays;
        out.nodes += dl.nodes;
        out.prims += dl.prims;

        if (dep >= MAX_DEPTH) continue;

        double cos_i = fclamp(v3_dot(v, n), 0.0, 1.0);
        Vec3 refl_d = v3_norm(v3_sub(rd, v3_scale(n, 2.0 * v3_dot(rd, n))));
        Vec3 refl_o = v3_add(hp, v3_scale(n, 2.0e-4));

        if (m.transmission > 0.0) {
            double eta = entering ? (1.0 / m.ior) : m.ior;
            double r0 = (m.ior - 1.0) / (m.ior + 1.0);
            double f0_s = r0 * r0;
            double fr = f0_s + (1.0 - f0_s) * pow5(1.0 - cos_i);
            double sin2_t = eta * eta * (1.0 - cos_i * cos_i);
            if (sin2_t >= 1.0) {
                Vec3 nw = v3_mul(wt, m.albedo);
                if (v3_maxc(nw) > 0.015 && sp < WORK_CAP) {
                    w_o[sp] = refl_o; w_d[sp] = refl_d; w_wt[sp] = nw; w_dep[sp] = dep + 1; sp++;
                    out.bounce_rays++;
                }
            } else {
                double cos_t = sqrt(1.0 - sin2_t);
                Vec3 refr_d = v3_norm(v3_add(v3_scale(rd, eta),
                                             v3_scale(n, eta * cos_i - cos_t)));
                Vec3 refr_o = v3_sub(hp, v3_scale(n, 2.0e-4));
                Vec3 wt_t = v3_mul(wt, v3_scale(m.albedo, (1.0 - fr) * m.transmission));
                Vec3 wt_r = v3_scale(wt, fr);
                if (v3_maxc(wt_t) > 0.015 && sp < WORK_CAP) {
                    w_o[sp] = refr_o; w_d[sp] = refr_d; w_wt[sp] = wt_t; w_dep[sp] = dep + 1; sp++;
                    out.bounce_rays++;
                }
                if (v3_maxc(wt_r) > 0.015 && sp < WORK_CAP) {
                    w_o[sp] = refl_o; w_d[sp] = refl_d; w_wt[sp] = wt_r; w_dep[sp] = dep + 1; sp++;
                    out.bounce_rays++;
                }
            }
        } else if (m.roughness < 0.55) {
            double r0 = (m.ior - 1.0) / (m.ior + 1.0);
            double f0_s = r0 * r0;
            Vec3 f0 = v3_lerp(v3(f0_s, f0_s, f0_s), m.albedo, m.metallic);
            Vec3 fr = fresnel_schlick(cos_i, f0);
            double rough_atten = 1.0 - 0.65 * m.roughness;
            Vec3 nw = v3_mul(wt, v3_scale(fr, rough_atten));
            if (v3_maxc(nw) > 0.015 && sp < WORK_CAP) {
                w_o[sp] = refl_o; w_d[sp] = refl_d; w_wt[sp] = nw; w_dep[sp] = dep + 1; sp++;
                out.bounce_rays++;
            }
        }
    }
    return out;
}

static inline int quantize_chan(double x) {
    double c = x < 0.0 ? 0.0 : x;
    double tm = (c * (2.51 * c + 0.03)) / (c * (2.43 * c + 0.59) + 0.14);
    double g = sqrt(fclamp(tm, 0.0, 1.0));
    int q = (int)(g * 255.0 + 0.5);
    if (q < 0) return 0;
    if (q > 255) return 255;
    return q;
}

static Hash64 fnv64_byte(Hash64 h, uint64_t b) {
    uint64_t lo0 = (h.lo ^ (b & 255ULL)) & U32_MASK;
    uint64_t hi0 = h.hi & U32_MASK;
    uint64_t p_lo = lo0 * 435ULL;
    uint64_t carry = p_lo >> 32;
    uint64_t lo1 = p_lo & U32_MASK;
    uint64_t hi1 = (hi0 * 435ULL + (lo0 << 8) + carry) & U32_MASK;
    Hash64 out = {hi1, lo1};
    return out;
}

static Hash64 fnv64_rgb(Hash64 h, int r, int g, int b) {
    h = fnv64_byte(h, (uint64_t)r);
    h = fnv64_byte(h, (uint64_t)g);
    h = fnv64_byte(h, (uint64_t)b);
    return h;
}

static int parse_scale(int argc, char **argv) {
    int sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            if (v >= 1 && v <= 8) sc = v;
        } else if (i == 1 && strcmp(argv[i], "--scale") != 0) {
            int v = atoi(argv[i]);
            if (v >= 1 && v <= 8) sc = v;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    Scene sc = build_scene();
    Bvh bvh = build_bvh(&sc);

    int img_h = BASE_H * scale;
    int pixels = IMG_W * img_h;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)img_h;
    Vec3 cam_o = v3(0.0, 0.35, 2.35);

    int64_t primary_rays = 0;
    int64_t shadow_rays = 0;
    int64_t bounce_rays = 0;
    int64_t sphere_hits = 0;
    int64_t tri_hits = 0;
    int64_t nodes_visited = 0;
    int64_t prims_tested = 0;
    int64_t rgb_sum = 0;
    Hash64 h = {FNV_HI, FNV_LO};

    for (int k = 0; k < pixels; k++) {
        int py = k / IMG_W;
        int px = k % IMG_W;
        double u = 2.0 * ((double)px + 0.5) * inv_w - 1.0;
        double v = 1.0 - 2.0 * ((double)py + 0.5) * inv_h;
        Vec3 rd = v3_norm(v3(u * 1.42, v * 0.96 - 0.16, -1.78));
        ShadeOut so = shade_pixel(&sc, &bvh, make_ray(cam_o, rd));
        int ri = quantize_chan(so.col.x);
        int gi = quantize_chan(so.col.y);
        int bi = quantize_chan(so.col.z);
        primary_rays += so.primary_rays;
        shadow_rays += so.shadow_rays;
        bounce_rays += so.bounce_rays;
        sphere_hits += so.sphere_hits;
        tri_hits += so.tri_hits;
        nodes_visited += so.nodes;
        prims_tested += so.prims;
        rgb_sum += ri + gi + bi;
        h = fnv64_rgb(h, ri, gi, bi);
    }

    printf("render_pbr_ggx_bvh_trace scale=%d prims=%d bvh_nodes=%d width=%d height=%d "
           "pixels=%d primary_rays=%lld shadow_rays=%lld bounce_rays=%lld "
           "sphere_hits=%lld tri_hits=%lld nodes_visited=%lld prims_tested=%lld "
           "rgb_sum=%lld fnv64=%08x%08x\n",
           scale, sc.count, bvh.node_count, IMG_W, img_h, pixels,
           (long long)primary_rays, (long long)shadow_rays, (long long)bounce_rays,
           (long long)sphere_hits, (long long)tri_hits, (long long)nodes_visited,
           (long long)prims_tested, (long long)rgb_sum,
           (unsigned)h.hi, (unsigned)h.lo);

    free(bvh.bb);
    free(bvh.tr);
    free(bvh.prim);
    free(sc.ptype);
    free(sc.mat);
    free(sc.geom);
    return 0;
}
