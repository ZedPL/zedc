/* VROOOM-style Tiled PBR Cook-Torrance GGX Deferred Shading + SAH BVH Shadow Raycast
 * + ACES Filmic Tone-Mapping Renderer (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RES_W 192
#define RES_H 192
#define N_PIX (RES_W * RES_H)
#define TILE_SZ 8
#define NTX (RES_W / TILE_SZ)
#define NTY (RES_H / TILE_SZ)
#define N_TILES (NTX * NTY)
#define MAX_TILE_TRIS 64
#define N_LIGHTS 12
#define MAX_TRIS 320
#define MAX_BVH_NODES 768
#define SAH_BINS 8
#define BVH_LEAF_MAX 4
#define TBUF_STRIDE 32
#define GB_STRIDE 12
#define BVH_TRI_STRIDE 18

static const double PI_V = 3.14159265358979323846;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    Vec3 p, fwd, rt, up;
} Cam;

typedef struct {
    double pos[MAX_TRIS * 9];
    double nrm[MAX_TRIS * 9];
    double mat[MAX_TRIS * 5];
    double btri[MAX_TRIS * BVH_TRI_STRIDE];
    int n_tris;
} Scene;

typedef struct {
    double bb[MAX_BVH_NODES * 6];
    int tr[MAX_BVH_NODES * 4];
    int prim[MAX_TRIS];
    int node_count;
} Bvh;

typedef struct {
    double tbuf[MAX_TRIS * TBUF_STRIDE];
    int tcnt[N_TILES];
    int tbins[N_TILES * MAX_TILE_TRIS];
    double lts[N_LIGHTS * 7];
    int fb[N_PIX];
    double dp[64];
    int occ[64];
    double gb[64 * GB_STRIDE];
    int al[N_LIGHTS];
    int stk[64];
    int64_t st[12];
    double en;
    uint64_t fbh;
    uint64_t th;
} Buf;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double cf(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static inline int ci(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline int64_t ri64(double v) { return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5); }
static inline int ti(double v) { return (int)v; }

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

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int q8(double v) { return ci((int)ri64(sqrt(cf(v, 0.0, 1.0)) * 255.0), 0, 255); }

static void push_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 na, Vec3 nb, Vec3 nc,
                     Vec3 alb, double met, double rgh) {
    int id = sc->n_tris;
    sc->n_tris = id + 1;
    int o9 = id * 9;
    sc->pos[o9 + 0] = a.x; sc->pos[o9 + 1] = a.y; sc->pos[o9 + 2] = a.z;
    sc->pos[o9 + 3] = b.x; sc->pos[o9 + 4] = b.y; sc->pos[o9 + 5] = b.z;
    sc->pos[o9 + 6] = c.x; sc->pos[o9 + 7] = c.y; sc->pos[o9 + 8] = c.z;
    sc->nrm[o9 + 0] = na.x; sc->nrm[o9 + 1] = na.y; sc->nrm[o9 + 2] = na.z;
    sc->nrm[o9 + 3] = nb.x; sc->nrm[o9 + 4] = nb.y; sc->nrm[o9 + 5] = nb.z;
    sc->nrm[o9 + 6] = nc.x; sc->nrm[o9 + 7] = nc.y; sc->nrm[o9 + 8] = nc.z;
    int o5 = id * 5;
    sc->mat[o5 + 0] = alb.x; sc->mat[o5 + 1] = alb.y; sc->mat[o5 + 2] = alb.z;
    sc->mat[o5 + 3] = met; sc->mat[o5 + 4] = rgh;
    Vec3 e1 = vsub(b, a);
    Vec3 e2 = vsub(c, a);
    Vec3 mn = vmin3(a, vmin3(b, c));
    Vec3 mx = vmax3(a, vmax3(b, c));
    Vec3 ct = vmul(vadd(mn, mx), 0.5);
    int ob = id * BVH_TRI_STRIDE;
    sc->btri[ob + 0] = a.x;  sc->btri[ob + 1] = a.y;  sc->btri[ob + 2] = a.z;
    sc->btri[ob + 3] = e1.x; sc->btri[ob + 4] = e1.y; sc->btri[ob + 5] = e1.z;
    sc->btri[ob + 6] = e2.x; sc->btri[ob + 7] = e2.y; sc->btri[ob + 8] = e2.z;
    sc->btri[ob + 9] = mn.x; sc->btri[ob + 10] = mn.y; sc->btri[ob + 11] = mn.z;
    sc->btri[ob + 12] = mx.x; sc->btri[ob + 13] = mx.y; sc->btri[ob + 14] = mx.z;
    sc->btri[ob + 15] = ct.x; sc->btri[ob + 16] = ct.y; sc->btri[ob + 17] = ct.z;
}

static void push_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, Vec3 alb, double met, double rgh) {
    Vec3 n = vnorm(vcross(vsub(b, a), vsub(c, a)));
    push_tri(sc, a, b, c, n, n, n, alb, met, rgh);
    push_tri(sc, a, c, d, n, n, n, alb, met, rgh);
}

static void push_box(Scene *sc, Vec3 mn, Vec3 mx, Vec3 alb, double met, double rgh) {
    Vec3 p000 = v3(mn.x, mn.y, mn.z), p100 = v3(mx.x, mn.y, mn.z);
    Vec3 p110 = v3(mx.x, mx.y, mn.z), p010 = v3(mn.x, mx.y, mn.z);
    Vec3 p001 = v3(mn.x, mn.y, mx.z), p101 = v3(mx.x, mn.y, mx.z);
    Vec3 p111 = v3(mx.x, mx.y, mx.z), p011 = v3(mn.x, mx.y, mx.z);
    push_quad(sc, p001, p101, p111, p011, alb, met, rgh);
    push_quad(sc, p100, p000, p010, p110, alb, met, rgh);
    push_quad(sc, p010, p011, p111, p110, alb, met, rgh);
    push_quad(sc, p000, p100, p101, p001, alb, met, rgh);
    push_quad(sc, p101, p100, p110, p111, alb, met, rgh);
    push_quad(sc, p000, p001, p011, p010, alb, met, rgh);
}

static void push_sphere_tri(Scene *sc, Vec3 ctr, double rad, Vec3 a, Vec3 b, Vec3 c,
                            Vec3 alb, double met, double rgh) {
    Vec3 na = vnorm(a), nb = vnorm(b), nc = vnorm(c);
    Vec3 ab = vnorm(vadd(na, nb));
    Vec3 bc = vnorm(vadd(nb, nc));
    Vec3 ca = vnorm(vadd(nc, na));
    Vec3 pa = vadd(ctr, vmul(na, rad)), pb = vadd(ctr, vmul(nb, rad)), pc = vadd(ctr, vmul(nc, rad));
    Vec3 pab = vadd(ctr, vmul(ab, rad)), pbc = vadd(ctr, vmul(bc, rad)), pca = vadd(ctr, vmul(ca, rad));
    push_tri(sc, pa, pab, pca, na, ab, ca, alb, met, rgh);
    push_tri(sc, pab, pb, pbc, ab, nb, bc, alb, met, rgh);
    push_tri(sc, pca, pbc, pc, ca, bc, nc, alb, met, rgh);
    push_tri(sc, pab, pbc, pca, ab, bc, ca, alb, met, rgh);
}

static void push_sphere(Scene *sc, Vec3 ctr, double rad, Vec3 alb, double met, double rgh) {
    Vec3 px = v3(1.0, 0.0, 0.0), nx = v3(-1.0, 0.0, 0.0);
    Vec3 py = v3(0.0, 1.0, 0.0), ny = v3(0.0, -1.0, 0.0);
    Vec3 pz = v3(0.0, 0.0, 1.0), nz = v3(0.0, 0.0, -1.0);
    push_sphere_tri(sc, ctr, rad, py, pz, px, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, py, px, nz, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, py, nz, nx, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, py, nx, pz, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, ny, px, pz, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, ny, nz, px, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, ny, nx, nz, alb, met, rgh);
    push_sphere_tri(sc, ctr, rad, ny, pz, nx, alb, met, rgh);
}

static void push_octa(Scene *sc, Vec3 ctr, double rx, double ry, Vec3 alb, double met, double rgh) {
    Vec3 px = vadd(ctr, v3(rx, 0.0, 0.0)), nx = vadd(ctr, v3(-rx, 0.0, 0.0));
    Vec3 py = vadd(ctr, v3(0.0, ry, 0.0)), ny = vadd(ctr, v3(0.0, -ry, 0.0));
    Vec3 pz = vadd(ctr, v3(0.0, 0.0, rx)), nz = vadd(ctr, v3(0.0, 0.0, -rx));
    Vec3 fs[8][3] = {
        {py, pz, px}, {py, px, nz}, {py, nz, nx}, {py, nx, pz},
        {ny, px, pz}, {ny, nz, px}, {ny, nx, nz}, {ny, pz, nx}
    };
    for (int i = 0; i < 8; i++) {
        Vec3 n = vnorm(vcross(vsub(fs[i][1], fs[i][0]), vsub(fs[i][2], fs[i][0])));
        push_tri(sc, fs[i][0], fs[i][1], fs[i][2], n, n, n, alb, met, rgh);
    }
}

static void build_scene(Scene *sc) {
    sc->n_tris = 0;
    for (int iz = 0; iz < 4; iz++) {
        for (int ix = 0; ix < 4; ix++) {
            double x0 = -6.0 + 3.0 * (double)ix;
            double x1 = x0 + 3.0;
            double z0 = -6.0 + 3.0 * (double)iz;
            double z1 = z0 + 3.0;
            int chk = (ix + iz) & 1;
            Vec3 alb = chk ? v3(0.32, 0.35, 0.40) : v3(0.56, 0.54, 0.50);
            double rgh = chk ? 0.62 : 0.78;
            push_quad(sc, v3(x0, -1.2, z1), v3(x1, -1.2, z1),
                      v3(x1, -1.2, z0), v3(x0, -1.2, z0), alb, 0.05, rgh);
        }
    }
    double px_arr[4] = {-2.8, 2.8, -2.8, 2.8};
    double pz_arr[4] = {-2.5, -2.5, 2.5, 2.5};
    for (int i = 0; i < 4; i++) {
        push_box(sc, v3(px_arr[i] - 0.35, -1.2, pz_arr[i] - 0.35),
                 v3(px_arr[i] + 0.35, 2.2, pz_arr[i] + 0.35),
                 v3(0.68, 0.64, 0.58), 0.08, 0.55);
    }
    push_sphere(sc, v3(0.0, -0.05, 0.0), 1.15, v3(0.95, 0.76, 0.32), 0.92, 0.22);
    push_sphere(sc, v3(-1.95, -0.45, 0.95), 0.75, v3(0.86, 0.89, 0.93), 0.95, 0.15);
    push_sphere(sc, v3(1.95, -0.40, -0.85), 0.80, v3(0.92, 0.52, 0.38), 0.88, 0.28);
    push_octa(sc, v3(-1.35, 1.35, -1.15), 0.48, 0.72, v3(0.28, 0.78, 0.92), 0.35, 0.18);
    push_octa(sc, v3(1.45, 1.45, 1.10), 0.45, 0.68, v3(0.88, 0.32, 0.68), 0.40, 0.20);
    push_box(sc, v3(-3.2, 2.2, -2.85), v3(3.2, 2.55, -2.15), v3(0.45, 0.46, 0.50), 0.25, 0.45);
    push_box(sc, v3(-3.2, 2.2, 2.15), v3(3.2, 2.55, 2.85), v3(0.45, 0.46, 0.50), 0.25, 0.45);
    push_box(sc, v3(-0.35, 2.35, -2.5), v3(0.35, 2.65, 2.5), v3(0.52, 0.48, 0.44), 0.30, 0.40);
    for (int ix = 0; ix < 4; ix++) {
        double x0 = -5.6 + 2.8 * (double)ix;
        double x1 = x0 + 2.8;
        Vec3 alb = (ix & 1) ? v3(0.42, 0.44, 0.48) : v3(0.52, 0.50, 0.47);
        push_quad(sc, v3(x0, -1.2, -4.6), v3(x1, -1.2, -4.6),
                  v3(x1, 3.2, -4.6), v3(x0, 3.2, -4.6), alb, 0.10, 0.70);
    }
}

static inline Aabb aabb_empty(void) {
    Aabb b = {v3(1.0e30, 1.0e30, 1.0e30), v3(-1.0e30, -1.0e30, -1.0e30)};
    return b;
}
static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r = {vmin3(a.mn, b.mn), vmax3(a.mx, b.mx)};
    return r;
}
static inline double aabb_area(Aabb b) {
    double dx = b.mx.x - b.mn.x, dy = b.mx.y - b.mn.y, dz = b.mx.z - b.mn.z;
    if (dx < 0.0 || dy < 0.0 || dz < 0.0) return 0.0;
    return dx * dy + dy * dz + dz * dx;
}
static inline Aabb tri_aabb(const Scene *sc, int p) {
    int ob = p * BVH_TRI_STRIDE;
    Aabb b = {v3(sc->btri[ob + 9], sc->btri[ob + 10], sc->btri[ob + 11]),
              v3(sc->btri[ob + 12], sc->btri[ob + 13], sc->btri[ob + 14])};
    return b;
}
static inline double tri_cent_axis(const Scene *sc, int p, int ax) {
    return sc->btri[p * BVH_TRI_STRIDE + 15 + ax];
}

static void build_bvh_node(const Scene *sc, Bvh *bvh, int nid, int start, int count) {
    Aabb nb = aabb_empty();
    for (int i = 0; i < count; i++) {
        nb = aabb_union(nb, tri_aabb(sc, bvh->prim[start + i]));
    }
    int bo = nid * 6;
    bvh->bb[bo + 0] = nb.mn.x; bvh->bb[bo + 1] = nb.mn.y; bvh->bb[bo + 2] = nb.mn.z;
    bvh->bb[bo + 3] = nb.mx.x; bvh->bb[bo + 4] = nb.mx.y; bvh->bb[bo + 5] = nb.mx.z;
    int to = nid * 4;
    if (count <= BVH_LEAF_MAX || bvh->node_count + 2 >= MAX_BVH_NODES) {
        bvh->tr[to + 0] = -1; bvh->tr[to + 1] = -1;
        bvh->tr[to + 2] = start; bvh->tr[to + 3] = count;
        return;
    }
    double parent_area = aabb_area(nb);
    int best_axis = -1;
    int best_bin = 0;
    double best_cost = (double)count * parent_area;
    double best_cmin = 0.0, best_inv_ext = 0.0;

    for (int ax = 0; ax < 3; ax++) {
        double cmin = 1.0e30, cmax = -1.0e30;
        for (int i = 0; i < count; i++) {
            double c = tri_cent_axis(sc, bvh->prim[start + i], ax);
            if (c < cmin) cmin = c;
            if (c > cmax) cmax = c;
        }
        double ext = cmax - cmin;
        if (ext <= 1.0e-7) continue;
        double inv_ext = (double)SAH_BINS / ext;
        int bc[SAH_BINS];
        Aabb bbs[SAH_BINS];
        for (int b = 0; b < SAH_BINS; b++) {
            bc[b] = 0;
            bbs[b] = aabb_empty();
        }
        for (int i = 0; i < count; i++) {
            int p = bvh->prim[start + i];
            int bi = ci(ti((tri_cent_axis(sc, p, ax) - cmin) * inv_ext), 0, SAH_BINS - 1);
            bc[bi]++;
            bbs[bi] = aabb_union(bbs[bi], tri_aabb(sc, p));
        }
        double larea[SAH_BINS - 1];
        int lc[SAH_BINS - 1];
        Aabb la = aabb_empty();
        int ln = 0;
        for (int b = 0; b < SAH_BINS - 1; b++) {
            la = aabb_union(la, bbs[b]);
            ln += bc[b];
            larea[b] = aabb_area(la);
            lc[b] = ln;
        }
        Aabb ra = aabb_empty();
        int rn = 0;
        for (int b = 0; b < SAH_BINS - 1; b++) {
            int rbi = SAH_BINS - 1 - b;
            int si_k = SAH_BINS - 2 - b;
            ra = aabb_union(ra, bbs[rbi]);
            rn += bc[rbi];
            if (lc[si_k] == 0 || rn == 0) continue;
            double cost = 0.25 * parent_area + (double)lc[si_k] * larea[si_k] +
                          (double)rn * aabb_area(ra);
            if (cost < best_cost) {
                best_cost = cost;
                best_axis = ax;
                best_bin = si_k;
                best_cmin = cmin;
                best_inv_ext = inv_ext;
            }
        }
    }
    int mid = start + count / 2;
    if (best_axis >= 0) {
        int i = start, j = start + count - 1;
        while (i <= j) {
            int p = bvh->prim[i];
            int bi = ci(ti((tri_cent_axis(sc, p, best_axis) - best_cmin) * best_inv_ext),
                        0, SAH_BINS - 1);
            if (bi <= best_bin) {
                i++;
            } else {
                int tmp = bvh->prim[i];
                bvh->prim[i] = bvh->prim[j];
                bvh->prim[j] = tmp;
                j--;
            }
        }
        if (i > start && i < start + count) mid = i;
    }
    int lch = bvh->node_count;
    int rch = lch + 1;
    bvh->node_count += 2;
    bvh->tr[to + 0] = lch; bvh->tr[to + 1] = rch;
    bvh->tr[to + 2] = 0; bvh->tr[to + 3] = 0;
    build_bvh_node(sc, bvh, lch, start, mid - start);
    build_bvh_node(sc, bvh, rch, mid, start + count - mid);
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    for (int i = 0; i < sc->n_tris; i++) bvh->prim[i] = i;
    bvh->node_count = 1;
    build_bvh_node(sc, bvh, 0, 0, sc->n_tris);
}

static inline int slab_hit(const double *bb, int nid, Vec3 o, Vec3 inv, double tmax) {
    int bo = nid * 6;
    double tx1 = (bb[bo + 0] - o.x) * inv.x;
    double tx2 = (bb[bo + 3] - o.x) * inv.x;
    double tmin = fmin2(tx1, tx2);
    double tmax_v = fmax2(tx1, tx2);
    double ty1 = (bb[bo + 1] - o.y) * inv.y;
    double ty2 = (bb[bo + 4] - o.y) * inv.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax_v = fmin2(tmax_v, fmax2(ty1, ty2));
    double tz1 = (bb[bo + 2] - o.z) * inv.z;
    double tz2 = (bb[bo + 5] - o.z) * inv.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax_v = fmin2(tmax_v, fmax2(tz1, tz2));
    return tmax_v >= fmax2(0.0, tmin) && tmin <= tmax;
}

static int shadow_occluded(const Scene *sc, const Bvh *bvh, Buf *b,
                           Vec3 o, Vec3 d, double tmax) {
    Vec3 inv = v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z));
    b->st[8]++;
    if (!slab_hit(bvh->bb, 0, o, inv, tmax)) return 0;
    int sp = 0;
    b->stk[sp++] = 0;
    while (sp > 0) {
        int nid = b->stk[--sp];
        b->st[10]++;
        int to = nid * 4;
        int cnt = bvh->tr[to + 3];
        if (cnt > 0) {
            int st_i = bvh->tr[to + 2];
            for (int k = 0; k < cnt; k++) {
                int p = bvh->prim[st_i + k];
                b->st[11]++;
                int ob = p * BVH_TRI_STRIDE;
                Vec3 v0 = v3(sc->btri[ob + 0], sc->btri[ob + 1], sc->btri[ob + 2]);
                Vec3 e1 = v3(sc->btri[ob + 3], sc->btri[ob + 4], sc->btri[ob + 5]);
                Vec3 e2 = v3(sc->btri[ob + 6], sc->btri[ob + 7], sc->btri[ob + 8]);
                Vec3 h = vcross(d, e2);
                double det = vdot(e1, h);
                if (det > -1.0e-9 && det < 1.0e-9) continue;
                double idet = 1.0 / det;
                Vec3 s = vsub(o, v0);
                double u = vdot(s, h) * idet;
                if (u < 0.0 || u > 1.0) continue;
                Vec3 q = vcross(s, e1);
                double v = vdot(d, q) * idet;
                if (v < 0.0 || u + v > 1.0) continue;
                double t = vdot(e2, q) * idet;
                if (t > 1.0e-4 && t < tmax) {
                    b->st[9]++;
                    return 1;
                }
            }
        } else {
            int lch = bvh->tr[to + 0];
            int rch = bvh->tr[to + 1];
            if (rch >= 0 && slab_hit(bvh->bb, rch, o, inv, tmax)) b->stk[sp++] = rch;
            if (lch >= 0 && slab_hit(bvh->bb, lch, o, inv, tmax)) b->stk[sp++] = lch;
        }
    }
    return 0;
}

static Cam make_cam(int f) {
    double ang = 0.35 + (double)f * 0.42;
    double rad = 6.2;
    Vec3 p = v3(rad * fsin(ang), 2.85 + 0.45 * fcos(ang * 1.3), rad * fcos(ang));
    Vec3 tgt = v3(0.0, 0.10, 0.0);
    Vec3 fwd = vnorm(vsub(tgt, p));
    Vec3 rt = vnorm(vcross(fwd, v3(0.0, 1.0, 0.0)));
    Vec3 up = vcross(rt, fwd);
    Cam c = {p, fwd, rt, up};
    return c;
}

static Vec3 project_pt(Cam c, Vec3 w) {
    Vec3 d = vsub(w, c.p);
    double vx = vdot(d, c.rt);
    double vy = vdot(d, c.up);
    double vz = vdot(d, c.fwd);
    double invz = 1.0 / fmax2(vz, 0.05);
    double fov = 1.35;
    double sx = (0.5 + 0.5 * (vx * fov * invz)) * (double)RES_W;
    double sy = (0.5 - 0.5 * (vy * fov * invz)) * (double)RES_H;
    double ndc_z = (vz - 0.2) / 24.8;
    return v3(sx, sy, ndc_z);
}

static void setup_and_bin(const Scene *sc, int f, Buf *b, Cam *out_cam) {
    Cam cam = make_cam(f);
    *out_cam = cam;
    for (int i = 0; i < N_TILES; i++) b->tcnt[i] = 0;
    for (int i = 0; i < N_LIGHTS; i++) {
        double a = (double)i * (2.0 * PI_V / (double)N_LIGHTS) + (double)f * 0.31;
        double rr = 2.6 + 1.4 * fsin((double)i * 1.7 + (double)f * 0.5);
        double ly = 0.35 + 1.45 * (0.5 + 0.5 * fcos((double)i * 2.1 + (double)f * 0.4));
        int lo = i * 7;
        b->lts[lo + 0] = rr * fcos(a);
        b->lts[lo + 1] = ly;
        b->lts[lo + 2] = rr * fsin(a);
        int ci_m = i % 3;
        b->lts[lo + 3] = ci_m == 0 ? 5.2 : (ci_m == 1 ? 1.8 : 2.8);
        b->lts[lo + 4] = ci_m == 0 ? 3.4 : (ci_m == 1 ? 4.8 : 2.2);
        b->lts[lo + 5] = ci_m == 0 ? 1.6 : (ci_m == 1 ? 5.5 : 5.4);
        b->lts[lo + 6] = 4.5;
    }
    int vis = 0;
    for (int i = 0; i < sc->n_tris; i++) {
        int o9 = i * 9;
        Vec3 w0 = v3(sc->pos[o9 + 0], sc->pos[o9 + 1], sc->pos[o9 + 2]);
        Vec3 w1 = v3(sc->pos[o9 + 3], sc->pos[o9 + 4], sc->pos[o9 + 5]);
        Vec3 w2 = v3(sc->pos[o9 + 6], sc->pos[o9 + 7], sc->pos[o9 + 8]);
        double z0 = vdot(vsub(w0, cam.p), cam.fwd);
        double z1 = vdot(vsub(w1, cam.p), cam.fwd);
        double z2 = vdot(vsub(w2, cam.p), cam.fwd);
        if (z0 <= 0.25 || z1 <= 0.25 || z2 <= 0.25) {
            b->st[1]++;
            continue;
        }
        Vec3 s0 = project_pt(cam, w0);
        Vec3 s1 = project_pt(cam, w1);
        Vec3 s2 = project_pt(cam, w2);
        double area = (s1.x - s0.x) * (s2.y - s0.y) - (s2.x - s0.x) * (s1.y - s0.y);
        double minx = fmin2(s0.x, fmin2(s1.x, s2.x));
        double maxx = fmax2(s0.x, fmax2(s1.x, s2.x));
        double miny = fmin2(s0.y, fmin2(s1.y, s2.y));
        double maxy = fmax2(s0.y, fmax2(s1.y, s2.y));
        if (area >= -1.0e-5 || maxx < 0.0 || minx >= (double)RES_W ||
            maxy < 0.0 || miny >= (double)RES_H) {
            b->st[1]++;
            continue;
        }
        int tx0 = ci(ti(minx) / TILE_SZ, 0, NTX - 1);
        int tx1 = ci(ti(maxx) / TILE_SZ, 0, NTX - 1);
        int ty0 = ci(ti(miny) / TILE_SZ, 0, NTY - 1);
        int ty1 = ci(ti(maxy) / TILE_SZ, 0, NTY - 1);
        int ob = vis * TBUF_STRIDE;
        b->tbuf[ob + 0] = s0.x; b->tbuf[ob + 1] = s0.y; b->tbuf[ob + 2] = s0.z;
        b->tbuf[ob + 3] = s1.x; b->tbuf[ob + 4] = s1.y; b->tbuf[ob + 5] = s1.z;
        b->tbuf[ob + 6] = s2.x; b->tbuf[ob + 7] = s2.y; b->tbuf[ob + 8] = s2.z;
        for (int k = 0; k < 9; k++) b->tbuf[ob + 9 + k] = sc->pos[o9 + k];
        for (int k = 0; k < 9; k++) b->tbuf[ob + 18 + k] = sc->nrm[o9 + k];
        int o5 = i * 5;
        for (int k = 0; k < 5; k++) b->tbuf[ob + 27 + k] = sc->mat[o5 + k];
        for (int ty = ty0; ty <= ty1; ty++) {
            for (int tx = tx0; tx <= tx1; tx++) {
                int tid = ty * NTX + tx;
                int c = b->tcnt[tid];
                if (c < MAX_TILE_TRIS) {
                    b->tbins[tid * MAX_TILE_TRIS + c] = vis;
                    b->tcnt[tid] = c + 1;
                    b->st[2]++;
                }
            }
        }
        vis++;
        b->st[0]++;
    }
}

static inline Vec3 eval_pbr(Vec3 n, Vec3 v, Vec3 l, Vec3 alb, double met, double rgh, Vec3 rad) {
    double ndl = fmax2(vdot(n, l), 0.0);
    if (ndl <= 0.0) return v3(0.0, 0.0, 0.0);
    double ndv = fmax2(vdot(n, v), 1.0e-4);
    Vec3 h = vnorm(vadd(v, l));
    double ndh = fmax2(vdot(n, h), 0.0);
    double hdv = fmax2(vdot(h, v), 0.0);
    double a = rgh * rgh;
    double a2 = a * a;
    double denom = ndh * ndh * (a2 - 1.0) + 1.0;
    double d_ggx = a2 / (PI_V * denom * denom + 1.0e-9);
    double k = (rgh + 1.0) * (rgh + 1.0) * 0.125;
    double gv = ndv / (ndv * (1.0 - k) + k);
    double gl = ndl / (ndl * (1.0 - k) + k);
    double g = gv * gl;
    double om = 1.0 - hdv;
    double om2 = om * om;
    double om5 = om2 * om2 * om;
    double f0r = 0.04 + (alb.x - 0.04) * met;
    double f0g = 0.04 + (alb.y - 0.04) * met;
    double f0b = 0.04 + (alb.z - 0.04) * met;
    double fr = f0r + (1.0 - f0r) * om5;
    double fg = f0g + (1.0 - f0g) * om5;
    double fb = f0b + (1.0 - f0b) * om5;
    double sp_d = (d_ggx * g) / (4.0 * ndv * ndl + 1.0e-5);
    double inv_pi = (1.0 - met) / PI_V;
    double rr = ((1.0 - fr) * alb.x * inv_pi + fr * sp_d) * rad.x * ndl;
    double rg = ((1.0 - fg) * alb.y * inv_pi + fg * sp_d) * rad.y * ndl;
    double rb = ((1.0 - fb) * alb.z * inv_pi + fb * sp_d) * rad.z * ndl;
    return v3(rr, rg, rb);
}

static inline double aces_ch(double x) {
    double v = fmax2(x * 1.15, 0.0);
    return cf((v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14), 0.0, 1.0);
}

static void proc_tile(const Scene *sc, const Bvh *bvh, int tid, Cam cam, Vec3 sdir, Buf *b) {
    int tx = tid % NTX;
    int ty = tid / NTX;
    int bx = tx * TILE_SZ;
    int by = ty * TILE_SZ;
    for (int i = 0; i < 64; i++) {
        b->dp[i] = 1.0;
        b->occ[i] = 0;
    }
    int nt = b->tcnt[tid];
    Vec3 tmn = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 tmx = v3(-1.0e30, -1.0e30, -1.0e30);
    int any_occ = 0;

    for (int ti_k = 0; ti_k < nt; ti_k++) {
        int vid = b->tbins[tid * MAX_TILE_TRIS + ti_k];
        int ob = vid * TBUF_STRIDE;
        double x0 = b->tbuf[ob + 0], y0 = b->tbuf[ob + 1], z0 = b->tbuf[ob + 2];
        double x1 = b->tbuf[ob + 3], y1 = b->tbuf[ob + 4], z1 = b->tbuf[ob + 5];
        double x2 = b->tbuf[ob + 6], y2 = b->tbuf[ob + 7], z2 = b->tbuf[ob + 8];
        double inv_a = 1.0 / ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0));
        for (int ly = 0; ly < TILE_SZ; ly++) {
            double py = (double)(by + ly) + 0.5;
            for (int lx = 0; lx < TILE_SZ; lx++) {
                double px = (double)(bx + lx) + 0.5;
                double w0 = ((x1 - px) * (y2 - py) - (x2 - px) * (y1 - py)) * inv_a;
                double w1 = ((x2 - px) * (y0 - py) - (x0 - px) * (y2 - py)) * inv_a;
                double w2 = 1.0 - w0 - w1;
                if (w0 < 0.0 || w1 < 0.0 || w2 < 0.0) continue;
                double z = w0 * z0 + w1 * z1 + w2 * z2;
                int lp = ly * TILE_SZ + lx;
                if (z < 0.0 || z > 1.0 || z >= b->dp[lp]) {
                    b->st[4]++;
                    continue;
                }
                b->dp[lp] = z;
                b->occ[lp] = 1;
                any_occ = 1;
                b->st[3]++;
                double wx = w0 * b->tbuf[ob + 9] + w1 * b->tbuf[ob + 12] + w2 * b->tbuf[ob + 15];
                double wy = w0 * b->tbuf[ob + 10] + w1 * b->tbuf[ob + 13] + w2 * b->tbuf[ob + 16];
                double wz = w0 * b->tbuf[ob + 11] + w1 * b->tbuf[ob + 14] + w2 * b->tbuf[ob + 17];
                Vec3 wn = vnorm(v3(
                    w0 * b->tbuf[ob + 18] + w1 * b->tbuf[ob + 21] + w2 * b->tbuf[ob + 24],
                    w0 * b->tbuf[ob + 19] + w1 * b->tbuf[ob + 22] + w2 * b->tbuf[ob + 25],
                    w0 * b->tbuf[ob + 20] + w1 * b->tbuf[ob + 23] + w2 * b->tbuf[ob + 26]));
                int go = lp * GB_STRIDE;
                b->gb[go + 0] = wx; b->gb[go + 1] = wy; b->gb[go + 2] = wz;
                b->gb[go + 3] = wn.x; b->gb[go + 4] = wn.y; b->gb[go + 5] = wn.z;
                b->gb[go + 6] = b->tbuf[ob + 27];
                b->gb[go + 7] = b->tbuf[ob + 28];
                b->gb[go + 8] = b->tbuf[ob + 29];
                b->gb[go + 9] = b->tbuf[ob + 30];
                b->gb[go + 10] = b->tbuf[ob + 31];
                if (wx < tmn.x) tmn.x = wx;
                if (wy < tmn.y) tmn.y = wy;
                if (wz < tmn.z) tmn.z = wz;
                if (wx > tmx.x) tmx.x = wx;
                if (wy > tmx.y) tmx.y = wy;
                if (wz > tmx.z) tmx.z = wz;
            }
        }
    }

    int nal = 0;
    if (any_occ) {
        b->st[5]++;
        for (int li = 0; li < N_LIGHTS; li++) {
            int lo = li * 7;
            double lx = b->lts[lo + 0], ly = b->lts[lo + 1], lz = b->lts[lo + 2];
            double lr = b->lts[lo + 6];
            double cx = cf(lx, tmn.x, tmx.x) - lx;
            double cy = cf(ly, tmn.y, tmx.y) - ly;
            double cz = cf(lz, tmn.z, tmx.z) - lz;
            if (cx * cx + cy * cy + cz * cz <= lr * lr) {
                b->al[nal++] = li;
                b->st[6]++;
            }
        }
    }

    int64_t tile_acc = 0;
    for (int ly = 0; ly < TILE_SZ; ly++) {
        int py = by + ly;
        for (int lx = 0; lx < TILE_SZ; lx++) {
            int px = bx + lx;
            int lp = ly * TILE_SZ + lx;
            Vec3 col;
            if (!b->occ[lp]) {
                double t_sky = (double)py / (double)RES_H;
                col = v3(0.05 + 0.08 * t_sky, 0.08 + 0.12 * t_sky, 0.16 + 0.18 * t_sky);
            } else {
                b->st[7]++;
                int go = lp * GB_STRIDE;
                Vec3 wp = v3(b->gb[go + 0], b->gb[go + 1], b->gb[go + 2]);
                Vec3 wn = v3(b->gb[go + 3], b->gb[go + 4], b->gb[go + 5]);
                Vec3 alb = v3(b->gb[go + 6], b->gb[go + 7], b->gb[go + 8]);
                double met = b->gb[go + 9], rgh = b->gb[go + 10];
                Vec3 v = vnorm(vsub(cam.p, wp));
                double amb_f = 0.07 * (0.5 + 0.5 * wn.y);
                col = v3(alb.x * amb_f, alb.y * amb_f, alb.z * amb_f);
                Vec3 so = vadd(wp, vmul(wn, 2.0e-3));
                if (vdot(wn, sdir) > 0.0) {
                    if (!shadow_occluded(sc, bvh, b, so, sdir, 40.0)) {
                        col = vadd(col, eval_pbr(wn, v, sdir, alb, met, rgh,
                                                 v3(2.8, 2.55, 2.2)));
                    }
                }
                for (int ai = 0; ai < nal; ai++) {
                    int li = b->al[ai];
                    int lo = li * 7;
                    Vec3 lp_v = v3(b->lts[lo + 0], b->lts[lo + 1], b->lts[lo + 2]);
                    Vec3 lvec = vsub(lp_v, wp);
                    double d2 = vdot(lvec, lvec);
                    double lr = b->lts[lo + 6];
                    if (d2 >= lr * lr || d2 <= 1.0e-8) continue;
                    double d = sqrt(d2);
                    Vec3 ld = vmul(lvec, 1.0 / d);
                    if (vdot(wn, ld) <= 0.0) continue;
                    double rf = 1.0 - d2 / (lr * lr);
                    double att = (rf * rf) / (1.0 + 0.15 * d + 0.08 * d2);
                    if (att <= 1.0e-4) continue;
                    if (!shadow_occluded(sc, bvh, b, so, ld, d - 3.0e-3)) {
                        Vec3 lrad = v3(b->lts[lo + 3] * att, b->lts[lo + 4] * att,
                                       b->lts[lo + 5] * att);
                        col = vadd(col, eval_pbr(wn, v, ld, alb, met, rgh, lrad));
                    }
                }
            }
            b->en += col.x + col.y + col.z;
            int rgb = (q8(aces_ch(col.x)) << 16) | (q8(aces_ch(col.y)) << 8) | q8(aces_ch(col.z));
            b->fb[py * RES_W + px] = rgb;
            tile_acc += (int64_t)rgb;
        }
    }
    b->th = fnv64_step(b->th, tile_acc);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = 4 * scale;
    Scene *sc = (Scene *)calloc(1, sizeof(Scene));
    Bvh *bvh = (Bvh *)calloc(1, sizeof(Bvh));
    Buf *b = (Buf *)calloc(1, sizeof(Buf));
    build_scene(sc);
    build_bvh(sc, bvh);
    Vec3 sdir = vnorm(v3(2.8, 5.2, 3.1));
    b->fbh = 14695981039346656037ULL;
    b->th = 14695981039346656037ULL;

    for (int f = 0; f < frames; f++) {
        Cam cam;
        setup_and_bin(sc, f, b, &cam);
        for (int tid = 0; tid < N_TILES; tid++) {
            proc_tile(sc, bvh, tid, cam, sdir, b);
        }
        for (int p = 0; p < N_PIX; p++) {
            b->fbh = fnv64_step(b->fbh, (int64_t)b->fb[p]);
        }
    }

    printf("vrooom_bvh_pbr_deferred_tile scale=%d res=%dx%d tile=%dx%d frames=%d tris=%d bvh_nodes=%d lights=%d\n",
           scale, RES_W, RES_H, TILE_SZ, TILE_SZ, frames, sc->n_tris, bvh->node_count, N_LIGHTS);
    printf("stats visible_tris=%lld culled_tris=%lld binned_refs=%lld gbuf_writes=%lld early_z_rej=%lld active_tiles=%lld light_tile_pairs=%lld shaded_px=%lld\n",
           (long long)b->st[0], (long long)b->st[1], (long long)b->st[2], (long long)b->st[3],
           (long long)b->st[4], (long long)b->st[5], (long long)b->st[6], (long long)b->st[7]);
    printf("shadows rays=%lld hits=%lld bvh_nodes=%lld bvh_tris=%lld\n",
           (long long)b->st[8], (long long)b->st[9], (long long)b->st[10], (long long)b->st[11]);
    printf("result hdr_energy_e4=%lld fb_fnv64=%016llx tile_fnv64=%016llx\n",
           (long long)ri64(b->en * 10000.0), (unsigned long long)b->fbh, (unsigned long long)b->th);

    free(sc);
    free(bvh);
    free(b);
    return 0;
}
