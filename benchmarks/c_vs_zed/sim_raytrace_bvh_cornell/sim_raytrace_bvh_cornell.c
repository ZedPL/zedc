/*
 * Deterministic BVH-Accelerated Path-Traced Cornell Box with AABB Slab Tests
 * and Deterministic xorshift64* Sampling (C99 Reference Implementation).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RES_W 48
#define RES_H 48
#define MAX_TRIS 128
#define MAX_NODES 256
#define MAX_DEPTH 5
#define LEAF_MAX 4
#define BVH_STACK 32

#define MAT_WHITE 0
#define MAT_RED 1
#define MAT_GREEN 2
#define MAT_LIGHT 3
#define MAT_GOLD 4
#define MAT_TEAL 5

static const double EPS = 1.0e-4;
static const double INF_T = 1.0e9;
static const double INV_SQRT2 = 0.7071067811865475;
static const double LIGHT_Y = 0.998;
static const double LIGHT_MIN = 0.34;
static const double LIGHT_SIZE = 0.32;
static const double LIGHT_AREA = 0.1024;
static const double LIGHT_ER = 18.0;
static const double LIGHT_EG = 16.0;
static const double LIGHT_EB = 13.0;
static const double INV_PI = 0.3183098861837907;
static const double INV_2P32 = 2.3283064365386962890625e-10;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

typedef struct {
    double v0x[MAX_TRIS], v0y[MAX_TRIS], v0z[MAX_TRIS];
    double e1x[MAX_TRIS], e1y[MAX_TRIS], e1z[MAX_TRIS];
    double e2x[MAX_TRIS], e2y[MAX_TRIS], e2z[MAX_TRIS];
    double nx[MAX_TRIS], ny[MAX_TRIS], nz[MAX_TRIS];
    double cx[MAX_TRIS], cy[MAX_TRIS], cz[MAX_TRIS];
    double bminx[MAX_TRIS], bminy[MAX_TRIS], bminz[MAX_TRIS];
    double bmaxx[MAX_TRIS], bmaxy[MAX_TRIS], bmaxz[MAX_TRIS];
    int mat[MAX_TRIS];
    int n_tris;
} Scene;

typedef struct {
    double minx[MAX_NODES], miny[MAX_NODES], minz[MAX_NODES];
    double maxx[MAX_NODES], maxy[MAX_NODES], maxz[MAX_NODES];
    int left[MAX_NODES], right[MAX_NODES], first[MAX_NODES], count[MAX_NODES];
    int idx[MAX_TRIS];
    int n_nodes;
} Bvh;

typedef struct {
    int64_t rays;
    int64_t aabb_tests;
    int64_t tri_tests;
} Stats;

static double dmin2(double a, double b) { return a < b ? a : b; }
static double dmax2(double a, double b) { return a > b ? a : b; }
static double dmin3(double a, double b, double c) { return dmin2(dmin2(a, b), c); }
static double dmax3(double a, double b, double c) { return dmax2(dmax2(a, b), c); }

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (size_t i = 0; ok && s[i] != '\0'; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b >= 0 && b <= 9 && acc <= 1000000) {
            acc = acc * 10 + b;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static U64 fnv64_byte(U64 h, uint8_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    U64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xFFFFFFFFULL)};
    return out;
}

static U64 rng_next(U64 s, double *out_u) {
    uint64_t x = ((uint64_t)s.hi << 32) | (uint64_t)s.lo;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    uint64_t m = x * 2685821657736338717ULL;
    *out_u = (double)(uint32_t)(m >> 32) * INV_2P32;
    U64 ns = {(uint32_t)(x >> 32), (uint32_t)(x & 0xFFFFFFFFULL)};
    return ns;
}

static void add_tri(
    Scene *sc,
    double x0, double y0, double z0,
    double x1, double y1, double z1,
    double x2, double y2, double z2,
    int mat
) {
    int i = sc->n_tris++;
    double e1x = x1 - x0, e1y = y1 - y0, e1z = z1 - z0;
    double e2x = x2 - x0, e2y = y2 - y0, e2z = z2 - z0;
    double nx = e1y * e2z - e1z * e2y;
    double ny = e1z * e2x - e1x * e2z;
    double nz = e1x * e2y - e1y * e2x;
    double nl = sqrt(nx * nx + ny * ny + nz * nz);
    double inv_nl = (nl > 1.0e-12) ? (1.0 / nl) : 1.0;
    sc->v0x[i] = x0; sc->v0y[i] = y0; sc->v0z[i] = z0;
    sc->e1x[i] = e1x; sc->e1y[i] = e1y; sc->e1z[i] = e1z;
    sc->e2x[i] = e2x; sc->e2y[i] = e2y; sc->e2z[i] = e2z;
    sc->nx[i] = nx * inv_nl; sc->ny[i] = ny * inv_nl; sc->nz[i] = nz * inv_nl;
    sc->cx[i] = (x0 + x1 + x2) * (1.0 / 3.0);
    sc->cy[i] = (y0 + y1 + y2) * (1.0 / 3.0);
    sc->cz[i] = (z0 + z1 + z2) * (1.0 / 3.0);
    sc->bminx[i] = dmin3(x0, x1, x2);
    sc->bminy[i] = dmin3(y0, y1, y2);
    sc->bminz[i] = dmin3(z0, z1, z2);
    sc->bmaxx[i] = dmax3(x0, x1, x2);
    sc->bmaxy[i] = dmax3(y0, y1, y2);
    sc->bmaxz[i] = dmax3(z0, z1, z2);
    sc->mat[i] = mat;
}

static void add_quad(
    Scene *sc,
    double x0, double y0, double z0,
    double x1, double y1, double z1,
    double x2, double y2, double z2,
    double x3, double y3, double z3,
    int mat
) {
    add_tri(sc, x0, y0, z0, x1, y1, z1, x2, y2, z2, mat);
    add_tri(sc, x0, y0, z0, x2, y2, z2, x3, y3, z3, mat);
}

static void add_rot_box(
    Scene *sc,
    double cx, double cy, double cz,
    double hx, double hy, double hz,
    double cs, double sn,
    int mat
) {
    double px[8], py[8], pz[8];
    for (int k = 0; k < 8; k++) {
        double lx = (k & 1) ? hx : -hx;
        double ly = (k & 2) ? hy : -hy;
        double lz = (k & 4) ? hz : -hz;
        px[k] = cx + lx * cs - lz * sn;
        py[k] = cy + ly;
        pz[k] = cz + lx * sn + lz * cs;
    }
    static const int faces[6][4] = {
        {0, 1, 3, 2}, {4, 6, 7, 5}, {0, 4, 5, 1},
        {2, 3, 7, 6}, {0, 2, 6, 4}, {1, 5, 7, 3}
    };
    for (int f = 0; f < 6; f++) {
        int a = faces[f][0], b = faces[f][1], c = faces[f][2], d = faces[f][3];
        add_quad(sc, px[a], py[a], pz[a], px[b], py[b], pz[b], px[c], py[c], pz[c], px[d], py[d], pz[d], mat);
    }
}

static void add_geodesic_sphere(Scene *sc, double cx, double cy, double cz, double r, int mat) {
    for (int oct = 0; oct < 8; oct++) {
        double sx = (oct & 1) ? 1.0 : -1.0;
        double sy = (oct & 2) ? 1.0 : -1.0;
        double sz = (oct & 4) ? 1.0 : -1.0;
        double ax = cx + r * sx, ay = cy, az = cz;
        double bx = cx, by = cy + r * sy, bz = cz;
        double gx = cx, gy = cy, gz = cz + r * sz;
        double abx = cx + r * sx * INV_SQRT2, aby = cy + r * sy * INV_SQRT2, abz = cz;
        double bcx = cx, bcy = cy + r * sy * INV_SQRT2, bcz = cz + r * sz * INV_SQRT2;
        double cax = cx + r * sx * INV_SQRT2, cay = cy, caz = cz + r * sz * INV_SQRT2;
        add_tri(sc, ax, ay, az, abx, aby, abz, cax, cay, caz, mat);
        add_tri(sc, abx, aby, abz, bx, by, bz, bcx, bcy, bcz, mat);
        add_tri(sc, cax, cay, caz, bcx, bcy, bcz, gx, gy, gz, mat);
        add_tri(sc, abx, aby, abz, bcx, bcy, bcz, cax, cay, caz, mat);
    }
}

static void build_scene(Scene *sc) {
    memset(sc, 0, sizeof(*sc));
    add_quad(sc, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 1.0, MAT_WHITE);
    add_quad(sc, 0.0, 1.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.0, MAT_WHITE);
    add_quad(sc, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 1.0, 1.0, MAT_WHITE);
    add_quad(sc, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, MAT_RED);
    add_quad(sc, 1.0, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 1.0, MAT_GREEN);
    add_quad(
        sc,
        LIGHT_MIN, LIGHT_Y, LIGHT_MIN,
        LIGHT_MIN, LIGHT_Y, LIGHT_MIN + LIGHT_SIZE,
        LIGHT_MIN + LIGHT_SIZE, LIGHT_Y, LIGHT_MIN + LIGHT_SIZE,
        LIGHT_MIN + LIGHT_SIZE, LIGHT_Y, LIGHT_MIN,
        MAT_LIGHT
    );
    add_rot_box(sc, 0.33, 0.30, 0.65, 0.14, 0.30, 0.14, 15.0 / 17.0, 8.0 / 17.0, MAT_WHITE);
    add_rot_box(sc, 0.68, 0.15, 0.38, 0.14, 0.15, 0.14, 12.0 / 13.0, -5.0 / 13.0, MAT_TEAL);
    add_geodesic_sphere(sc, 0.68, 0.43, 0.38, 0.13, MAT_GOLD);
    add_geodesic_sphere(sc, 0.32, 0.11, 0.28, 0.11, MAT_GOLD);
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    memset(bvh, 0, sizeof(*bvh));
    for (int i = 0; i < sc->n_tris; i++) {
        bvh->idx[i] = i;
    }
    bvh->n_nodes = 1;
    bvh->left[0] = -1;
    bvh->right[0] = -1;
    bvh->first[0] = 0;
    bvh->count[0] = sc->n_tris;
    int stk[MAX_NODES];
    int sp = 0;
    stk[sp++] = 0;
    while (sp > 0) {
        int nid = stk[--sp];
        int first = bvh->first[nid];
        int count = bvh->count[nid];
        double mn_x = INF_T, mn_y = INF_T, mn_z = INF_T;
        double mx_x = -INF_T, mx_y = -INF_T, mx_z = -INF_T;
        double cmn_x = INF_T, cmn_y = INF_T, cmn_z = INF_T;
        double cmx_x = -INF_T, cmx_y = -INF_T, cmx_z = -INF_T;
        for (int i = 0; i < count; i++) {
            int ti = bvh->idx[first + i];
            mn_x = dmin2(mn_x, sc->bminx[ti]);
            mn_y = dmin2(mn_y, sc->bminy[ti]);
            mn_z = dmin2(mn_z, sc->bminz[ti]);
            mx_x = dmax2(mx_x, sc->bmaxx[ti]);
            mx_y = dmax2(mx_y, sc->bmaxy[ti]);
            mx_z = dmax2(mx_z, sc->bmaxz[ti]);
            cmn_x = dmin2(cmn_x, sc->cx[ti]);
            cmn_y = dmin2(cmn_y, sc->cy[ti]);
            cmn_z = dmin2(cmn_z, sc->cz[ti]);
            cmx_x = dmax2(cmx_x, sc->cx[ti]);
            cmx_y = dmax2(cmx_y, sc->cy[ti]);
            cmx_z = dmax2(cmx_z, sc->cz[ti]);
        }
        bvh->minx[nid] = mn_x; bvh->miny[nid] = mn_y; bvh->minz[nid] = mn_z;
        bvh->maxx[nid] = mx_x; bvh->maxy[nid] = mx_y; bvh->maxz[nid] = mx_z;
        if (count <= LEAF_MAX) continue;
        double ex = cmx_x - cmn_x, ey = cmx_y - cmn_y, ez = cmx_z - cmn_z;
        int axis = (ey > ex && ey >= ez) ? 1 : ((ez > ex && ez > ey) ? 2 : 0);
        double mid = (axis == 0) ? (0.5 * (cmn_x + cmx_x))
                   : ((axis == 1) ? (0.5 * (cmn_y + cmx_y)) : (0.5 * (cmn_z + cmx_z)));
        int lo = first;
        int hi = first + count - 1;
        while (lo <= hi) {
            int ti = bvh->idx[lo];
            double cv = (axis == 0) ? sc->cx[ti] : ((axis == 1) ? sc->cy[ti] : sc->cz[ti]);
            if (cv < mid) {
                lo++;
            } else {
                int tmp = bvh->idx[lo];
                bvh->idx[lo] = bvh->idx[hi];
                bvh->idx[hi] = tmp;
                hi--;
            }
        }
        int lcnt = lo - first;
        if (lcnt == 0 || lcnt == count) lcnt = count / 2;
        int lc = bvh->n_nodes++;
        int rc = bvh->n_nodes++;
        bvh->left[nid] = lc;
        bvh->right[nid] = rc;
        bvh->count[nid] = 0;
        bvh->left[lc] = -1; bvh->right[lc] = -1; bvh->first[lc] = first; bvh->count[lc] = lcnt;
        bvh->left[rc] = -1; bvh->right[rc] = -1; bvh->first[rc] = first + lcnt; bvh->count[rc] = count - lcnt;
        stk[sp++] = rc;
        stk[sp++] = lc;
    }
}

static double safe_inv(double d) {
    if (d >= 0.0) return d < 1.0e-12 ? 1.0e12 : (1.0 / d);
    return d > -1.0e-12 ? -1.0e12 : (1.0 / d);
}

static double slab_hit(
    const Bvh *bvh, int nid,
    double ox, double oy, double oz,
    double ix, double iy, double iz,
    double tmax
) {
    double tx0 = (bvh->minx[nid] - ox) * ix;
    double tx1 = (bvh->maxx[nid] - ox) * ix;
    double tmin = dmax2(EPS, dmin2(tx0, tx1));
    double tmax1 = dmin2(tmax, dmax2(tx0, tx1));
    double ty0 = (bvh->miny[nid] - oy) * iy;
    double ty1 = (bvh->maxy[nid] - oy) * iy;
    double tmin2 = dmax2(tmin, dmin2(ty0, ty1));
    double tmax2 = dmin2(tmax1, dmax2(ty0, ty1));
    double tz0 = (bvh->minz[nid] - oz) * iz;
    double tz1 = (bvh->maxz[nid] - oz) * iz;
    double tmin3 = dmax2(tmin2, dmin2(tz0, tz1));
    double tmax3 = dmin2(tmax2, dmax2(tz0, tz1));
    return (tmax3 >= tmin3) ? tmin3 : -1.0;
}

static int intersect_bvh(
    const Scene *sc, const Bvh *bvh,
    double ox, double oy, double oz,
    double dx, double dy, double dz,
    double tmax_init, double *out_t,
    Stats *st
) {
    st->rays++;
    double ix = safe_inv(dx), iy = safe_inv(dy), iz = safe_inv(dz);
    st->aabb_tests++;
    if (slab_hit(bvh, 0, ox, oy, oz, ix, iy, iz, tmax_init) < 0.0) {
        *out_t = tmax_init;
        return -1;
    }
    int stk[BVH_STACK];
    int sp = 0;
    stk[sp++] = 0;
    double best_t = tmax_init;
    int best_tri = -1;
    while (sp > 0) {
        int nid = stk[--sp];
        int cnt = bvh->count[nid];
        if (cnt > 0) {
            int first = bvh->first[nid];
            for (int i = 0; i < cnt; i++) {
                int ti = bvh->idx[first + i];
                st->tri_tests++;
                double e1x = sc->e1x[ti], e1y = sc->e1y[ti], e1z = sc->e1z[ti];
                double e2x = sc->e2x[ti], e2y = sc->e2y[ti], e2z = sc->e2z[ti];
                double px = dy * e2z - dz * e2y;
                double py = dz * e2x - dx * e2z;
                double pz = dx * e2y - dy * e2x;
                double det = e1x * px + e1y * py + e1z * pz;
                if (det > 1.0e-12 || det < -1.0e-12) {
                    double inv_d = 1.0 / det;
                    double tx = ox - sc->v0x[ti];
                    double ty = oy - sc->v0y[ti];
                    double tz = oz - sc->v0z[ti];
                    double u = (tx * px + ty * py + tz * pz) * inv_d;
                    if (u >= 0.0 && u <= 1.0) {
                        double qx = ty * e1z - tz * e1y;
                        double qy = tz * e1x - tx * e1z;
                        double qz = tx * e1y - ty * e1x;
                        double v = (dx * qx + dy * qy + dz * qz) * inv_d;
                        if (v >= 0.0 && u + v <= 1.0) {
                            double t = (e2x * qx + e2y * qy + e2z * qz) * inv_d;
                            if (t > EPS && t < best_t) {
                                best_t = t;
                                best_tri = ti;
                            }
                        }
                    }
                }
            }
        } else {
            int lc = bvh->left[nid];
            int rc = bvh->right[nid];
            st->aabb_tests += 2;
            double tl = slab_hit(bvh, lc, ox, oy, oz, ix, iy, iz, best_t);
            double tr = slab_hit(bvh, rc, ox, oy, oz, ix, iy, iz, best_t);
            if (tl >= 0.0 && tr >= 0.0) {
                if (tl <= tr) {
                    stk[sp++] = rc;
                    stk[sp++] = lc;
                } else {
                    stk[sp++] = lc;
                    stk[sp++] = rc;
                }
            } else if (tl >= 0.0) {
                stk[sp++] = lc;
            } else if (tr >= 0.0) {
                stk[sp++] = rc;
            }
        }
    }
    *out_t = best_t;
    return best_tri;
}

static void mat_albedo(int mat, double *ar, double *ag, double *ab) {
    if (mat == MAT_RED) { *ar = 0.65; *ag = 0.08; *ab = 0.08; }
    else if (mat == MAT_GREEN) { *ar = 0.12; *ag = 0.48; *ab = 0.16; }
    else if (mat == MAT_GOLD) { *ar = 0.86; *ag = 0.68; *ab = 0.30; }
    else if (mat == MAT_TEAL) { *ar = 0.16; *ag = 0.42; *ab = 0.68; }
    else { *ar = 0.74; *ag = 0.74; *ab = 0.72; }
}

static U64 sample_cos_hemi(
    U64 rng, double nx, double ny, double nz,
    double *ox, double *oy, double *oz
) {
    double ux = 0.0, uy = 0.0, uz = 0.0;
    if (nx > -0.9 && nx < 0.9) {
        double l = sqrt(nz * nz + ny * ny);
        ux = 0.0; uy = -nz / l; uz = ny / l;
    } else {
        double l = sqrt(nz * nz + nx * nx);
        ux = nz / l; uy = 0.0; uz = -nx / l;
    }
    double vx = ny * uz - nz * uy;
    double vy = nz * ux - nx * uz;
    double vz = nx * uy - ny * ux;
    double du = 0.0, dv = 0.0, dz = 1.0;
    int got = 0;
    for (int k = 0; k < 8 && !got; k++) {
        double r1 = 0.0, r2 = 0.0;
        rng = rng_next(rng, &r1);
        rng = rng_next(rng, &r2);
        double a = 2.0 * r1 - 1.0;
        double b = 2.0 * r2 - 1.0;
        double r2s = a * a + b * b;
        if (r2s < 1.0 && r2s > 1.0e-12) {
            du = a; dv = b; dz = sqrt(1.0 - r2s);
            got = 1;
        }
    }
    *ox = ux * du + vx * dv + nx * dz;
    *oy = uy * du + vy * dv + ny * dz;
    *oz = uz * du + vz * dv + nz * dz;
    return rng;
}

static U64 trace_path(
    const Scene *sc, const Bvh *bvh, U64 rng,
    double rox, double roy, double roz,
    double rdx, double rdy, double rdz,
    double *out_r, double *out_g, double *out_b,
    Stats *st
) {
    double rr = 0.0, rg = 0.0, rb = 0.0;
    double tr = 1.0, tg = 1.0, tb = 1.0;
    int spec = 1;
    int alive = 1;
    for (int depth = 0; depth < MAX_DEPTH && alive; depth++) {
        double hit_t = INF_T;
        int ti = intersect_bvh(sc, bvh, rox, roy, roz, rdx, rdy, rdz, INF_T, &hit_t, st);
        if (ti < 0) {
            alive = 0;
        } else {
            int mat = sc->mat[ti];
            if (mat == MAT_LIGHT) {
                if (spec) {
                    rr += tr * LIGHT_ER;
                    rg += tg * LIGHT_EG;
                    rb += tb * LIGHT_EB;
                }
                alive = 0;
            } else {
                double hx = rox + rdx * hit_t;
                double hy = roy + rdy * hit_t;
                double hz = roz + rdz * hit_t;
                double nx = sc->nx[ti], ny = sc->ny[ti], nz = sc->nz[ti];
                if (nx * rdx + ny * rdy + nz * rdz > 0.0) {
                    nx = -nx; ny = -ny; nz = -nz;
                }
                double ox = hx + nx * EPS;
                double oy = hy + ny * EPS;
                double oz = hz + nz * EPS;
                double ar = 0.0, ag = 0.0, ab = 0.0;
                mat_albedo(mat, &ar, &ag, &ab);
                if (mat != MAT_GOLD) {
                    double u1 = 0.0, u2 = 0.0;
                    rng = rng_next(rng, &u1);
                    rng = rng_next(rng, &u2);
                    double lx = LIGHT_MIN + u1 * LIGHT_SIZE;
                    double lz = LIGHT_MIN + u2 * LIGHT_SIZE;
                    double ldx = lx - ox, ldy = (LIGHT_Y - EPS) - oy, ldz = lz - oz;
                    double d2 = ldx * ldx + ldy * ldy + ldz * ldz;
                    double dist = sqrt(d2);
                    double inv_dist = 1.0 / dist;
                    double sx = ldx * inv_dist, sy = ldy * inv_dist, sz = ldz * inv_dist;
                    double cos_s = nx * sx + ny * sy + nz * sz;
                    double cos_l = -sy;
                    if (cos_s > 0.0 && cos_l > 0.0) {
                        double sh_t = dist - EPS;
                        int sh_hit = intersect_bvh(sc, bvh, ox, oy, oz, sx, sy, sz, dist - EPS, &sh_t, st);
                        if (sh_hit < 0) {
                            double g = (LIGHT_AREA * cos_s * cos_l * INV_PI) / d2;
                            rr += tr * ar * LIGHT_ER * g;
                            rg += tg * ag * LIGHT_EG * g;
                            rb += tb * ab * LIGHT_EB * g;
                        }
                    }
                    double ndx = 0.0, ndy = 0.0, ndz = 0.0;
                    rng = sample_cos_hemi(rng, nx, ny, nz, &ndx, &ndy, &ndz);
                    tr *= ar; tg *= ag; tb *= ab;
                    rox = ox; roy = oy; roz = oz;
                    rdx = ndx; rdy = ndy; rdz = ndz;
                    spec = 0;
                } else {
                    double dn = rdx * nx + rdy * ny + rdz * nz;
                    double rx = rdx - 2.0 * dn * nx;
                    double ry = rdy - 2.0 * dn * ny;
                    double rz = rdz - 2.0 * dn * nz;
                    double hx2 = 0.0, hy2 = 0.0, hz2 = 0.0;
                    rng = sample_cos_hemi(rng, nx, ny, nz, &hx2, &hy2, &hz2);
                    double bx = rx + 0.12 * hx2, by = ry + 0.12 * hy2, bz = rz + 0.12 * hz2;
                    double bl = sqrt(bx * bx + by * by + bz * bz);
                    tr *= ar; tg *= ag; tb *= ab;
                    rox = ox; roy = oy; roz = oz;
                    rdx = bx / bl; rdy = by / bl; rdz = bz / bl;
                    spec = 1;
                }
                if (depth >= 2) {
                    double p = dmax3(tr, tg, tb);
                    p = dmin2(0.95, dmax2(0.10, p));
                    double ru = 0.0;
                    rng = rng_next(rng, &ru);
                    if (ru > p) {
                        alive = 0;
                    } else {
                        double inv_p = 1.0 / p;
                        tr *= inv_p; tg *= inv_p; tb *= inv_p;
                    }
                }
            }
        }
    }
    *out_r = rr; *out_g = rg; *out_b = rb;
    return rng;
}

static int to_u8(double c) {
    double cl = c < 0.0 ? 0.0 : (c > 1.0 ? 1.0 : c);
    int64_t q = round_i64(sqrt(cl) * 255.0);
    return q < 0 ? 0 : (q > 255 ? 255 : (int)q);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int spp = 4 * scale;
    Scene sc;
    Bvh bvh;
    build_scene(&sc);
    build_bvh(&sc, &bvh);
    Stats st = {0, 0, 0};
    U64 rng = {291529297U, 2654435761U};
    U64 h = {3421674724U, 2216829733U};
    double lum_sum = 0.0;
    double inv_spp = 1.0 / (double)spp;
    for (int py = 0; py < RES_H; py++) {
        for (int px = 0; px < RES_W; px++) {
            double pr = 0.0, pg = 0.0, pb = 0.0;
            for (int s = 0; s < spp; s++) {
                double jx = 0.0, jy = 0.0;
                rng = rng_next(rng, &jx);
                rng = rng_next(rng, &jy);
                double u = ((double)px + jx) / (double)RES_W - 0.5;
                double v = 0.5 - ((double)py + jy) / (double)RES_H;
                double dx = u * 0.85, dy = v * 0.85, dz = 1.0;
                double dl = sqrt(dx * dx + dy * dy + dz * dz);
                double sr = 0.0, sg = 0.0, sb = 0.0;
                rng = trace_path(&sc, &bvh, rng, 0.5, 0.5, -1.35, dx / dl, dy / dl, dz / dl, &sr, &sg, &sb, &st);
                pr += sr; pg += sg; pb += sb;
            }
            double cr = pr * inv_spp, cg = pg * inv_spp, cb = pb * inv_spp;
            lum_sum += 0.2126 * cr + 0.7152 * cg + 0.0722 * cb;
            int r8 = to_u8(cr), g8 = to_u8(cg), b8 = to_u8(cb);
            h = fnv64_byte(fnv64_byte(fnv64_byte(h, (uint8_t)r8), (uint8_t)g8), (uint8_t)b8);
        }
    }
    printf(
        "sim_raytrace_bvh_cornell scale=%d res=%dx%d spp=%d tris=%d bvh_nodes=%d\n",
        scale, RES_W, RES_H, spp, sc.n_tris, bvh.n_nodes
    );
    printf(
        "result rays=%lld aabb_tests=%lld tri_tests=%lld lum_e4=%lld rgb_fnv64=%08x%08x\n",
        (long long)st.rays,
        (long long)st.aabb_tests,
        (long long)st.tri_tests,
        (long long)round_i64(lum_sum * 10000.0),
        h.hi,
        h.lo
    );
    return 0;
}
