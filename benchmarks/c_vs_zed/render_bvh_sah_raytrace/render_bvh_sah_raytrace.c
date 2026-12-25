/*
 * SAH-BVH Triangle Mesh Raytracer with Moller-Trumbore Intersection & Diffuse/Specular Shading.
 *
 * Procedural 1,352-triangle multi-material Cornell-studio scene (4 studio walls + 3 level-2
 * icospheres + 16x12 tilted torus built with pure sqrt exact unit-circle tables), 8-bin SAH
 * BVH builder, iterative near-child-first slab-AABB traversal with distance-pruned stack,
 * Moller-Trumbore ray-triangle intersection, 2-light shadow-ray diffuse + Blinn-Phong specular
 * shading with 1-bounce glossy reflections, Reinhard + sqrt tone mapping, and 64-bit FNV-1a
 * pixel checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MAX_TRIS = 1536,
    MAX_NODES = 3072,
    MAX_LEAF = 4,
    N_BINS = 8,
    STACK_CAP = 64,
    IMG_W = 96,
    BASE_H = 64
};

static const double INF_D = 1.0e30;
static const double EPS_MT = 1.0e-9;
static const double T_MIN = 1.0e-4;
static const double C_TRAV = 1.0;
static const double C_ISECT = 1.5;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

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
    Vec3 kd;
    double ks;
    int shininess;
    double kr;
} Material;

typedef struct {
    double geom[MAX_TRIS * 21];
    int mat[MAX_TRIS];
    int count;
} Mesh;

typedef struct {
    double bb[MAX_NODES * 6];
    int tr[MAX_NODES * 4];
    int prim[MAX_TRIS];
    int node_count;
} Bvh;

typedef struct {
    int tri;
    double t;
    int64_t nodes;
    int64_t tris;
} HitRes;

typedef struct {
    int occluded;
    int64_t nodes;
    int64_t tris;
} ShadowRes;

typedef struct {
    int axis;
    int bin;
    double cost;
    double cmin;
    double inv_ext;
} SahBest;

typedef struct {
    Vec3 col;
    int primary_hit;
    int64_t shadow_rays;
    int64_t shadow_hits;
    int64_t refl_rays;
    int64_t nodes;
    int64_t tris;
} ShadeOut;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }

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
    if (len <= 1.0e-12) return v3(0.0, 0.0, 0.0);
    double inv = 1.0 / len;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static inline double safe_inv(double d) {
    if (d >= 0.0 && d < EPS_MT) return 1.0e9;
    if (d < 0.0 && d > -EPS_MT) return -1.0e9;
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
    Aabb b = {v3(INF_D, INF_D, INF_D), v3(-INF_D, -INF_D, -INF_D)};
    return b;
}

static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r = {v3_min(a.mn, b.mn), v3_max(a.mx, b.mx)};
    return r;
}

static inline double aabb_area(Aabb b) {
    double dx = b.mx.x - b.mn.x;
    double dy = b.mx.y - b.mn.y;
    double dz = b.mx.z - b.mn.z;
    if (dx < 0.0 || dy < 0.0 || dz < 0.0) return 0.0;
    return dx * dy + dy * dz + dz * dx;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    h ^= (uint64_t)((uint32_t)v);
    h *= FNV64_PRIME;
    return h;
}

static void push_tri(Mesh *m, Vec3 a, Vec3 b, Vec3 c, int mat_id) {
    int base = m->count * 21;
    Vec3 e1 = v3_sub(b, a);
    Vec3 e2 = v3_sub(c, a);
    Vec3 mn = v3_min(v3_min(a, b), c);
    Vec3 mx = v3_max(v3_max(a, b), c);
    Vec3 cen = v3(0.5 * (mn.x + mx.x), 0.5 * (mn.y + mx.y), 0.5 * (mn.z + mx.z));
    Vec3 nrm = v3_norm(v3_cross(e1, e2));
    double *g = &m->geom[base];
    g[0] = a.x; g[1] = a.y; g[2] = a.z;
    g[3] = e1.x; g[4] = e1.y; g[5] = e1.z;
    g[6] = e2.x; g[7] = e2.y; g[8] = e2.z;
    g[9] = mn.x; g[10] = mn.y; g[11] = mn.z;
    g[12] = mx.x; g[13] = mx.y; g[14] = mx.z;
    g[15] = cen.x; g[16] = cen.y; g[17] = cen.z;
    g[18] = nrm.x; g[19] = nrm.y; g[20] = nrm.z;
    m->mat[m->count] = mat_id;
    m->count++;
}

static void push_quad(Mesh *m, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int mat_id) {
    push_tri(m, a, b, c, mat_id);
    push_tri(m, a, c, d, mat_id);
}

static void add_studio_room(Mesh *m) {
    /* Floor (y = -1.0, mat 0) */
    push_quad(m, v3(-3.2, -1.0, 2.5), v3(3.2, -1.0, 2.5),
              v3(3.2, -1.0, -4.5), v3(-3.2, -1.0, -4.5), 0);
    /* Back wall (z = -4.5, mat 1) */
    push_quad(m, v3(-3.2, -1.0, -4.5), v3(3.2, -1.0, -4.5),
              v3(3.2, 3.2, -4.5), v3(-3.2, 3.2, -4.5), 1);
    /* Left wall (x = -3.2, mat 2) */
    push_quad(m, v3(-3.2, -1.0, 2.5), v3(-3.2, -1.0, -4.5),
              v3(-3.2, 3.2, -4.5), v3(-3.2, 3.2, 2.5), 2);
    /* Right wall (x = 3.2, mat 3) */
    push_quad(m, v3(3.2, -1.0, -4.5), v3(3.2, -1.0, 2.5),
              v3(3.2, 3.2, 2.5), v3(3.2, 3.2, -4.5), 3);
}

static inline Vec3 sphere_pt(Vec3 unit_v, Vec3 center, double radius) {
    return v3(unit_v.x * radius + center.x,
              unit_v.y * radius + center.y,
              unit_v.z * radius + center.z);
}

static void add_ico_sub1(Mesh *m, Vec3 a, Vec3 b, Vec3 c, Vec3 cen, double rad, int mat_id) {
    Vec3 ab = sphere_pt(v3_norm(v3_add(a, b)), cen, rad);
    Vec3 bc = sphere_pt(v3_norm(v3_add(b, c)), cen, rad);
    Vec3 ca = sphere_pt(v3_norm(v3_add(c, a)), cen, rad);
    Vec3 sa = sphere_pt(a, cen, rad);
    Vec3 sb = sphere_pt(b, cen, rad);
    Vec3 sc = sphere_pt(c, cen, rad);
    push_tri(m, sa, ab, ca, mat_id);
    push_tri(m, sb, bc, ab, mat_id);
    push_tri(m, sc, ca, bc, mat_id);
    push_tri(m, ab, bc, ca, mat_id);
}

static void add_icosphere(Mesh *m, Vec3 cen, double rad, int mat_id) {
    double phi = 0.5 * (1.0 + sqrt(5.0));
    Vec3 verts[12] = {
        v3_norm(v3(-1.0, phi, 0.0)), v3_norm(v3(1.0, phi, 0.0)),
        v3_norm(v3(-1.0, -phi, 0.0)), v3_norm(v3(1.0, -phi, 0.0)),
        v3_norm(v3(0.0, -1.0, phi)), v3_norm(v3(0.0, 1.0, phi)),
        v3_norm(v3(0.0, -1.0, -phi)), v3_norm(v3(0.0, 1.0, -phi)),
        v3_norm(v3(phi, 0.0, -1.0)), v3_norm(v3(phi, 0.0, 1.0)),
        v3_norm(v3(-phi, 0.0, -1.0)), v3_norm(v3(-phi, 0.0, 1.0))
    };
    static const int faces[60] = {
        0, 11, 5, 0, 5, 1, 0, 1, 7, 0, 7, 10, 0, 10, 11,
        1, 5, 9, 5, 11, 4, 11, 10, 2, 10, 7, 6, 7, 1, 8,
        3, 9, 4, 3, 4, 2, 3, 2, 6, 3, 6, 8, 3, 8, 9,
        4, 9, 5, 2, 4, 11, 6, 2, 10, 8, 6, 7, 9, 8, 1
    };
    for (int f = 0; f < 20; f++) {
        Vec3 a = verts[faces[f * 3]];
        Vec3 b = verts[faces[f * 3 + 1]];
        Vec3 c = verts[faces[f * 3 + 2]];
        Vec3 ab = v3_norm(v3_add(a, b));
        Vec3 bc = v3_norm(v3_add(b, c));
        Vec3 ca = v3_norm(v3_add(c, a));
        add_ico_sub1(m, a, ab, ca, cen, rad, mat_id);
        add_ico_sub1(m, b, bc, ab, cen, rad, mat_id);
        add_ico_sub1(m, c, ca, bc, cen, rad, mat_id);
        add_ico_sub1(m, ab, bc, ca, cen, rad, mat_id);
    }
}

static void build_circle16(double cs[16], double sn[16]) {
    double c45 = 0.5 * sqrt(2.0);
    double c225 = sqrt(0.5 * (1.0 + c45));
    double s225 = sqrt(0.5 * (1.0 - c45));
    double q_c[5] = {1.0, c225, c45, s225, 0.0};
    double q_s[5] = {0.0, s225, c45, c225, 1.0};
    for (int i = 0; i < 4; i++) {
        cs[i] = q_c[i];
        sn[i] = q_s[i];
        cs[4 + i] = -q_s[i];
        sn[4 + i] = q_c[i];
        cs[8 + i] = -q_c[i];
        sn[8 + i] = -q_s[i];
        cs[12 + i] = q_s[i];
        sn[12 + i] = -q_c[i];
    }
}

static void build_circle12(double cs[12], double sn[12]) {
    double h3 = 0.5 * sqrt(3.0);
    double q_c[3] = {1.0, h3, 0.5};
    double q_s[3] = {0.0, 0.5, h3};
    for (int i = 0; i < 3; i++) {
        cs[i] = q_c[i];
        sn[i] = q_s[i];
        cs[3 + i] = -q_s[i];
        sn[3 + i] = q_c[i];
        cs[6 + i] = -q_c[i];
        sn[6 + i] = -q_s[i];
        cs[9 + i] = q_s[i];
        sn[9 + i] = -q_c[i];
    }
}

static Vec3 torus_pt(double cu, double su, double cv, double sv) {
    double rr = 0.68 + 0.22 * cv;
    double px = rr * cu;
    double py0 = 0.22 * sv;
    double pz0 = rr * su;
    double ct = 0.5 * sqrt(3.0);
    double st = 0.5;
    double py = py0 * ct - pz0 * st - 0.62;
    double pz = py0 * st + pz0 * ct - 1.25;
    return v3(px, py, pz);
}

static void add_torus(Mesh *m, int mat_id) {
    double cu[16], su[16], cv[12], sv[12];
    build_circle16(cu, su);
    build_circle12(cv, sv);
    for (int i = 0; i < 16; i++) {
        int i1 = (i + 1) % 16;
        for (int j = 0; j < 12; j++) {
            int j1 = (j + 1) % 12;
            Vec3 p00 = torus_pt(cu[i], su[i], cv[j], sv[j]);
            Vec3 p10 = torus_pt(cu[i1], su[i1], cv[j], sv[j]);
            Vec3 p11 = torus_pt(cu[i1], su[i1], cv[j1], sv[j1]);
            Vec3 p01 = torus_pt(cu[i], su[i], cv[j1], sv[j1]);
            push_quad(m, p00, p10, p11, p01, mat_id);
        }
    }
}

static Aabb tri_aabb(const Mesh *m, int t_idx) {
    const double *g = &m->geom[t_idx * 21];
    Aabb b = {v3(g[9], g[10], g[11]), v3(g[12], g[13], g[14])};
    return b;
}

static inline double tri_cen_axis(const Mesh *m, int t_idx, int axis) {
    return m->geom[t_idx * 21 + 15 + axis];
}

static SahBest find_best_sah(const Mesh *m, const int *prim, int start, int count,
                             Aabb node_bb, Aabb cen_bb) {
    SahBest best = {-1, 0, C_ISECT * (double)count, 0.0, 0.0};
    double parent_area = aabb_area(node_bb);
    if (parent_area <= 1.0e-12) return best;
    double inv_parent = 1.0 / parent_area;

    double cmins[3] = {cen_bb.mn.x, cen_bb.mn.y, cen_bb.mn.z};
    double cmaxs[3] = {cen_bb.mx.x, cen_bb.mx.y, cen_bb.mx.z};

    for (int axis = 0; axis < 3; axis++) {
        double ext = cmaxs[axis] - cmins[axis];
        if (ext <= 1.0e-9) continue;
        double inv_ext = (double)N_BINS / ext;
        Aabb bin_bb[N_BINS];
        int bin_cnt[N_BINS];
        for (int b = 0; b < N_BINS; b++) {
            bin_bb[b] = aabb_empty();
            bin_cnt[b] = 0;
        }
        for (int k = 0; k < count; k++) {
            int ti = prim[start + k];
            double c = tri_cen_axis(m, ti, axis);
            int bi = (int)((c - cmins[axis]) * inv_ext);
            if (bi < 0) bi = 0;
            if (bi >= N_BINS) bi = N_BINS - 1;
            bin_bb[bi] = aabb_union(bin_bb[bi], tri_aabb(m, ti));
            bin_cnt[bi]++;
        }
        double left_area[N_BINS - 1];
        int left_cnt[N_BINS - 1];
        Aabb lacc = aabb_empty();
        int lcnt = 0;
        for (int b = 0; b < N_BINS - 1; b++) {
            if (bin_cnt[b] > 0) lacc = aabb_union(lacc, bin_bb[b]);
            lcnt += bin_cnt[b];
            left_area[b] = aabb_area(lacc);
            left_cnt[b] = lcnt;
        }
        Aabb racc = aabb_empty();
        int rcnt = 0;
        for (int b = N_BINS - 1; b >= 1; b--) {
            if (bin_cnt[b] > 0) racc = aabb_union(racc, bin_bb[b]);
            rcnt += bin_cnt[b];
            int lc = left_cnt[b - 1];
            if (lc > 0 && rcnt > 0) {
                double ra = aabb_area(racc);
                double cost = C_TRAV + C_ISECT * (left_area[b - 1] * (double)lc +
                                                  ra * (double)rcnt) * inv_parent;
                if (cost < best.cost) {
                    best.axis = axis;
                    best.bin = b;
                    best.cost = cost;
                    best.cmin = cmins[axis];
                    best.inv_ext = inv_ext;
                }
            }
        }
    }
    return best;
}

static void build_bvh(const Mesh *m, Bvh *bvh) {
    for (int i = 0; i < m->count; i++) bvh->prim[i] = i;
    bvh->node_count = 1;
    int stk_node[STACK_CAP];
    int stk_start[STACK_CAP];
    int stk_count[STACK_CAP];
    int sp = 0;
    stk_node[sp] = 0;
    stk_start[sp] = 0;
    stk_count[sp] = m->count;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = stk_node[sp];
        int start = stk_start[sp];
        int count = stk_count[sp];

        Aabb nbb = aabb_empty();
        Aabb cbb = aabb_empty();
        for (int k = 0; k < count; k++) {
            int ti = bvh->prim[start + k];
            Aabb tb = tri_aabb(m, ti);
            nbb = aabb_union(nbb, tb);
            Vec3 c = v3(m->geom[ti * 21 + 15], m->geom[ti * 21 + 16], m->geom[ti * 21 + 17]);
            cbb.mn = v3_min(cbb.mn, c);
            cbb.mx = v3_max(cbb.mx, c);
        }
        double *nb = &bvh->bb[nid * 6];
        nb[0] = nbb.mn.x; nb[1] = nbb.mn.y; nb[2] = nbb.mn.z;
        nb[3] = nbb.mx.x; nb[4] = nbb.mx.y; nb[5] = nbb.mx.z;

        if (count <= MAX_LEAF || bvh->node_count + 2 > MAX_NODES) {
            bvh->tr[nid * 4] = -1;
            bvh->tr[nid * 4 + 1] = -1;
            bvh->tr[nid * 4 + 2] = start;
            bvh->tr[nid * 4 + 3] = count;
            continue;
        }

        SahBest best = find_best_sah(m, bvh->prim, start, count, nbb, cbb);
        if (best.axis < 0) {
            bvh->tr[nid * 4] = -1;
            bvh->tr[nid * 4 + 1] = -1;
            bvh->tr[nid * 4 + 2] = start;
            bvh->tr[nid * 4 + 3] = count;
            continue;
        }

        int mid = start;
        for (int k = start; k < start + count; k++) {
            int ti = bvh->prim[k];
            double c = tri_cen_axis(m, ti, best.axis);
            int bi = (int)((c - best.cmin) * best.inv_ext);
            if (bi < 0) bi = 0;
            if (bi >= N_BINS) bi = N_BINS - 1;
            if (bi < best.bin) {
                int tmp = bvh->prim[mid];
                bvh->prim[mid] = ti;
                bvh->prim[k] = tmp;
                mid++;
            }
        }
        int lcnt = mid - start;
        if (lcnt <= 0 || lcnt >= count) {
            bvh->tr[nid * 4] = -1;
            bvh->tr[nid * 4 + 1] = -1;
            bvh->tr[nid * 4 + 2] = start;
            bvh->tr[nid * 4 + 3] = count;
            continue;
        }

        int left_id = bvh->node_count;
        int right_id = bvh->node_count + 1;
        bvh->node_count += 2;
        bvh->tr[nid * 4] = left_id;
        bvh->tr[nid * 4 + 1] = right_id;
        bvh->tr[nid * 4 + 2] = 0;
        bvh->tr[nid * 4 + 3] = 0;

        stk_node[sp] = right_id;
        stk_start[sp] = mid;
        stk_count[sp] = count - lcnt;
        sp++;
        stk_node[sp] = left_id;
        stk_start[sp] = start;
        stk_count[sp] = lcnt;
        sp++;
    }
}

static inline double slab_hit(const double *bb, int nid, Ray r, double t_max) {
    const double *b = &bb[nid * 6];
    double tx1 = (b[0] - r.o.x) * r.inv.x;
    double tx2 = (b[3] - r.o.x) * r.inv.x;
    double tmin = fmin2(tx1, tx2);
    double tmax = fmax2(tx1, tx2);

    double ty1 = (b[1] - r.o.y) * r.inv.y;
    double ty2 = (b[4] - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax = fmin2(tmax, fmax2(ty1, ty2));

    double tz1 = (b[2] - r.o.z) * r.inv.z;
    double tz2 = (b[5] - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax = fmin2(tmax, fmax2(tz1, tz2));

    if (tmax >= fmax2(tmin, T_MIN) && tmin < t_max) {
        return fmax2(tmin, T_MIN);
    }
    return INF_D;
}

static inline double mt_intersect(const double *geom, int ti, Ray r, double best_t) {
    const double *g = &geom[ti * 21];
    double e1x = g[3], e1y = g[4], e1z = g[5];
    double e2x = g[6], e2y = g[7], e2z = g[8];
    double px = r.d.y * e2z - r.d.z * e2y;
    double py = r.d.z * e2x - r.d.x * e2z;
    double pz = r.d.x * e2y - r.d.y * e2x;
    double det = e1x * px + e1y * py + e1z * pz;
    if (det > -EPS_MT && det < EPS_MT) return INF_D;
    double inv_det = 1.0 / det;
    double tx = r.o.x - g[0];
    double ty = r.o.y - g[1];
    double tz = r.o.z - g[2];
    double u = (tx * px + ty * py + tz * pz) * inv_det;
    if (u < 0.0 || u > 1.0) return INF_D;
    double qx = ty * e1z - tz * e1y;
    double qy = tz * e1x - tx * e1z;
    double qz = tx * e1y - ty * e1x;
    double v = (r.d.x * qx + r.d.y * qy + r.d.z * qz) * inv_det;
    if (v < 0.0 || u + v > 1.0) return INF_D;
    double t = (e2x * qx + e2y * qy + e2z * qz) * inv_det;
    if (t >= T_MIN && t < best_t) return t;
    return INF_D;
}

static HitRes trace_closest(const Mesh *m, const Bvh *bvh, Ray r) {
    HitRes res = {-1, INF_D, 0, 0};
    double root_t = slab_hit(bvh->bb, 0, r, INF_D);
    if (root_t >= INF_D) return res;

    int stk_n[STACK_CAP];
    double stk_t[STACK_CAP];
    int sp = 0;
    stk_n[sp] = 0;
    stk_t[sp] = root_t;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = stk_n[sp];
        double nt = stk_t[sp];
        if (nt >= res.t) continue;
        res.nodes++;
        int cnt = bvh->tr[nid * 4 + 3];
        if (cnt > 0) {
            int start = bvh->tr[nid * 4 + 2];
            for (int k = 0; k < cnt; k++) {
                int ti = bvh->prim[start + k];
                res.tris++;
                double ht = mt_intersect(m->geom, ti, r, res.t);
                if (ht < res.t) {
                    res.t = ht;
                    res.tri = ti;
                }
            }
        } else {
            int lch = bvh->tr[nid * 4];
            int rch = bvh->tr[nid * 4 + 1];
            double tl = slab_hit(bvh->bb, lch, r, res.t);
            double tr = slab_hit(bvh->bb, rch, r, res.t);
            if (tl < INF_D && tr < INF_D) {
                if (tl <= tr) {
                    stk_n[sp] = rch; stk_t[sp] = tr; sp++;
                    stk_n[sp] = lch; stk_t[sp] = tl; sp++;
                } else {
                    stk_n[sp] = lch; stk_t[sp] = tl; sp++;
                    stk_n[sp] = rch; stk_t[sp] = tr; sp++;
                }
            } else if (tl < INF_D) {
                stk_n[sp] = lch; stk_t[sp] = tl; sp++;
            } else if (tr < INF_D) {
                stk_n[sp] = rch; stk_t[sp] = tr; sp++;
            }
        }
    }
    return res;
}

static ShadowRes trace_shadow(const Mesh *m, const Bvh *bvh, Ray r, double t_max) {
    ShadowRes res = {0, 0, 0};
    double root_t = slab_hit(bvh->bb, 0, r, t_max);
    if (root_t >= INF_D) return res;

    int stk_n[STACK_CAP];
    int sp = 0;
    stk_n[sp++] = 0;

    while (sp > 0) {
        int nid = stk_n[--sp];
        res.nodes++;
        int cnt = bvh->tr[nid * 4 + 3];
        if (cnt > 0) {
            int start = bvh->tr[nid * 4 + 2];
            for (int k = 0; k < cnt; k++) {
                int ti = bvh->prim[start + k];
                res.tris++;
                double ht = mt_intersect(m->geom, ti, r, t_max);
                if (ht < t_max) {
                    res.occluded = 1;
                    return res;
                }
            }
        } else {
            int lch = bvh->tr[nid * 4];
            int rch = bvh->tr[nid * 4 + 1];
            double tl = slab_hit(bvh->bb, lch, r, t_max);
            double tr = slab_hit(bvh->bb, rch, r, t_max);
            if (tr < INF_D) stk_n[sp++] = rch;
            if (tl < INF_D) stk_n[sp++] = lch;
        }
    }
    return res;
}

static Material get_material(int id) {
    if (id == 0) { Material m = {v3(0.76, 0.73, 0.68), 0.12, 16, 0.08}; return m; }
    if (id == 1) { Material m = {v3(0.64, 0.68, 0.74), 0.06, 16, 0.00}; return m; }
    if (id == 2) { Material m = {v3(0.78, 0.28, 0.24), 0.08, 16, 0.00}; return m; }
    if (id == 3) { Material m = {v3(0.24, 0.66, 0.62), 0.08, 16, 0.00}; return m; }
    if (id == 4) { Material m = {v3(0.92, 0.72, 0.26), 0.55, 32, 0.28}; return m; }
    if (id == 5) { Material m = {v3(0.22, 0.44, 0.88), 0.50, 16, 0.22}; return m; }
    if (id == 6) { Material m = {v3(0.24, 0.76, 0.42), 0.45, 32, 0.18}; return m; }
    Material m = {v3(0.86, 0.46, 0.30), 0.60, 16, 0.24};
    return m;
}

static inline double pow_spec(double nh, int shininess) {
    double x2 = nh * nh;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    double x16 = x8 * x8;
    return shininess >= 32 ? (x16 * x16) : x16;
}

static inline Vec3 sky_color(Vec3 rd) {
    double t = 0.5 * (rd.y + 1.0);
    if (t < 0.0) t = 0.0;
    if (t > 1.0) t = 1.0;
    return v3(0.72 * (1.0 - t) + 0.14 * t,
              0.80 * (1.0 - t) + 0.24 * t,
              0.90 * (1.0 - t) + 0.45 * t);
}

static Vec3 shade_direct(const Mesh *m, const Bvh *bvh, Vec3 p, Vec3 n, Vec3 rd, Material mat,
                         int64_t *s_rays, int64_t *s_hits, int64_t *nodes, int64_t *tris) {
    double amb = 0.10 + 0.06 * (0.5 * n.y + 0.5);
    Vec3 col = v3_scale(mat.kd, amb);

    Vec3 lpos[2] = {v3(1.8, 2.6, 0.8), v3(-2.0, 1.9, 0.6)};
    Vec3 lcol[2] = {v3(1.35, 1.24, 1.08), v3(0.48, 0.60, 0.84)};

    for (int li = 0; li < 2; li++) {
        Vec3 to_l = v3_sub(lpos[li], p);
        double dist2 = v3_dot(to_l, to_l);
        double dist = sqrt(dist2);
        Vec3 ldir = v3_scale(to_l, 1.0 / dist);
        double nl = v3_dot(n, ldir);
        if (nl <= 0.0) continue;

        (*s_rays)++;
        Ray sr = make_ray(v3_add(p, v3_scale(n, 2.0e-4)), ldir);
        ShadowRes sh = trace_shadow(m, bvh, sr, dist - 4.0e-4);
        *nodes += sh.nodes;
        *tris += sh.tris;
        if (sh.occluded) {
            (*s_hits)++;
            continue;
        }
        double att = 1.0 / (1.0 + 0.06 * dist2);
        Vec3 diff = v3_scale(v3_mul(mat.kd, lcol[li]), nl * att);
        Vec3 hvec = v3_norm(v3_sub(ldir, rd));
        double nh = v3_dot(n, hvec);
        double sp_val = nh > 0.0 ? pow_spec(nh, mat.shininess) * mat.ks * att : 0.0;
        Vec3 spec = v3_scale(lcol[li], sp_val);
        col = v3_add(col, v3_add(diff, spec));
    }
    return col;
}

static ShadeOut shade_pixel(const Mesh *m, const Bvh *bvh, Ray r) {
    ShadeOut out = {v3(0.0, 0.0, 0.0), 0, 0, 0, 0, 0, 0};
    HitRes hit = trace_closest(m, bvh, r);
    out.nodes += hit.nodes;
    out.tris += hit.tris;
    if (hit.tri < 0) {
        out.col = sky_color(r.d);
        return out;
    }
    out.primary_hit = 1;
    Vec3 p = v3_add(r.o, v3_scale(r.d, hit.t));
    const double *g = &m->geom[hit.tri * 21];
    Vec3 n = v3(g[18], g[19], g[20]);
    if (v3_dot(n, r.d) > 0.0) n = v3_scale(n, -1.0);
    Material mat = get_material(m->mat[hit.tri]);

    Vec3 col = shade_direct(m, bvh, p, n, r.d, mat,
                            &out.shadow_rays, &out.shadow_hits, &out.nodes, &out.tris);

    if (mat.kr > 0.0) {
        out.refl_rays++;
        double dn = v3_dot(r.d, n);
        Vec3 rdir = v3_norm(v3_sub(r.d, v3_scale(n, 2.0 * dn)));
        Ray rray = make_ray(v3_add(p, v3_scale(n, 2.0e-4)), rdir);
        HitRes rhit = trace_closest(m, bvh, rray);
        out.nodes += rhit.nodes;
        out.tris += rhit.tris;
        Vec3 rcol;
        if (rhit.tri < 0) {
            rcol = sky_color(rdir);
        } else {
            Vec3 rp = v3_add(rray.o, v3_scale(rray.d, rhit.t));
            const double *rg = &m->geom[rhit.tri * 21];
            Vec3 rn = v3(rg[18], rg[19], rg[20]);
            if (v3_dot(rn, rray.d) > 0.0) rn = v3_scale(rn, -1.0);
            Material rmat = get_material(m->mat[rhit.tri]);
            rcol = shade_direct(m, bvh, rp, rn, rray.d, rmat,
                                &out.shadow_rays, &out.shadow_hits, &out.nodes, &out.tris);
        }
        col = v3_add(v3_scale(col, 1.0 - mat.kr), v3_scale(rcol, mat.kr));
    }
    out.col = col;
    return out;
}

static inline int quantize_chan(double c) {
    if (c < 0.0) c = 0.0;
    double tm = c / (1.0 + c);
    double gm = sqrt(tm);
    int v = (int)(gm * 255.0 + 0.5);
    if (v < 0) return 0;
    if (v > 255) return 255;
    return v;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int img_h = BASE_H * scale;
    int pixels = IMG_W * img_h;

    static Mesh mesh;
    static Bvh bvh;
    mesh.count = 0;
    add_studio_room(&mesh);
    add_icosphere(&mesh, v3(-0.95, -0.22, -1.65), 0.78, 4);
    add_icosphere(&mesh, v3(0.95, -0.35, -2.05), 0.65, 5);
    add_icosphere(&mesh, v3(0.02, 0.52, -2.55), 0.58, 6);
    add_torus(&mesh, 7);
    build_bvh(&mesh, &bvh);

    Vec3 cam_o = v3(0.0, 0.35, 1.45);
    int64_t primary_hits = 0;
    int64_t shadow_rays = 0;
    int64_t shadow_hits = 0;
    int64_t refl_rays = 0;
    int64_t nodes_visited = 0;
    int64_t tris_tested = 0;
    int64_t rgb_sum = 0;
    uint64_t h = FNV64_OFFSET;

    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)img_h;
    for (int py = 0; py < img_h; py++) {
        double v = 1.0 - 2.0 * ((double)py + 0.5) * inv_h;
        for (int px = 0; px < IMG_W; px++) {
            double u = 2.0 * ((double)px + 0.5) * inv_w - 1.0;
            Vec3 rd = v3_norm(v3(u * 1.40, v * 0.94 - 0.10, -1.75));
            Ray r = make_ray(cam_o, rd);
            ShadeOut so = shade_pixel(&mesh, &bvh, r);
            primary_hits += so.primary_hit;
            shadow_rays += so.shadow_rays;
            shadow_hits += so.shadow_hits;
            refl_rays += so.refl_rays;
            nodes_visited += so.nodes;
            tris_tested += so.tris;
            int ri = quantize_chan(so.col.x);
            int gi = quantize_chan(so.col.y);
            int bi = quantize_chan(so.col.z);
            rgb_sum += ri + gi + bi;
            int64_t rgb24 = ((int64_t)ri << 16) | ((int64_t)gi << 8) | (int64_t)bi;
            h = fnv64_step(h, rgb24);
        }
    }

    printf("render_bvh_sah_raytrace scale=%d tris=%d bvh_nodes=%d width=%d height=%d "
           "pixels=%d primary_hits=%lld shadow_rays=%lld shadow_hits=%lld refl_rays=%lld "
           "nodes_visited=%lld tris_tested=%lld rgb_sum=%lld fnv64=%016llx\n",
           scale, mesh.count, bvh.node_count, IMG_W, img_h, pixels,
           (long long)primary_hits, (long long)shadow_rays, (long long)shadow_hits,
           (long long)refl_rays, (long long)nodes_visited, (long long)tris_tested,
           (long long)rgb_sum, (unsigned long long)h);
    return 0;
}
