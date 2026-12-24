/*
 * Whitted + Microfacet GGX PBR Raytracer over a Deterministic Flat-Array BVH
 * (Analytical Spheres + Moller-Trumbore Triangles, Hard + Soft Shadow Rays,
 * Specular Reflections, ACES Rational Tonemapping, and Split-32 FNV-1a Checksum).
 *
 * Clean C99 reference implementation (bit-identical to Pure-Zed under -ffp-contract=off).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 96
#define IMG_H 64
#define PIX_COUNT (IMG_W * IMG_H)
#define MAX_PRIMS 24
#define MAX_NODES 64
#define MAX_DEPTH 4
#define SOFT_SAMPLES 4
#define PI_F64 3.14159265358979323846
#define INV_PI_F64 0.31830988618379067154

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double geo[MAX_PRIMS * 9];
    double mat[MAX_PRIMS * 6];
    int kind[MAX_PRIMS];
    int count;
} Scene;

typedef struct {
    double bb[MAX_NODES * 6];
    int tr[MAX_NODES * 3];
    int prim[MAX_PRIMS];
    int node_count;
} Bvh;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }

static double clamp01(double x) {
    if (x < 0.0) return 0.0;
    if (x > 1.0) return 1.0;
    return x;
}

static double safe_inv(double d) {
    if (d >= 0.0 && d < 1.0e-12) return 1.0e12;
    if (d < 0.0 && d > -1.0e-12) return -1.0e12;
    return 1.0 / d;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 v3_norm(Vec3 a) {
    double len = sqrt(v3_dot(a, a));
    if (len <= 1.0e-12) return v3(0.0, 0.0, 0.0);
    return v3_scale(a, 1.0 / len);
}

static double aces_tm(double x) {
    double c = x < 0.0 ? 0.0 : x;
    return clamp01((c * (2.51 * c + 0.03)) / (c * (2.43 * c + 0.59) + 0.14));
}

static int to_u8(double x) {
    return (int)(sqrt(aces_tm(x)) * 255.0 + 0.5);
}

static void fnv_byte(uint32_t *hi, uint32_t *lo, int b) {
    uint64_t xlo = (uint64_t)(*lo ^ (uint32_t)(b & 255));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (uint64_t)(*hi) * 435ULL + (plo >> 32) + ((xlo & 16777215ULL) << 8);
    *hi = (uint32_t)(nhi & 4294967295ULL);
    *lo = (uint32_t)(plo & 4294967295ULL);
}

static void add_sphere(Scene *sc, Vec3 c, double r, Vec3 alb, double met, double rgh, double rfl) {
    int idx = sc->count;
    int go = idx * 9;
    int mo = idx * 6;
    sc->geo[go] = c.x;
    sc->geo[go + 1] = c.y;
    sc->geo[go + 2] = c.z;
    sc->geo[go + 3] = r;
    sc->geo[go + 4] = 0.0;
    sc->geo[go + 5] = 0.0;
    sc->geo[go + 6] = 0.0;
    sc->geo[go + 7] = 0.0;
    sc->geo[go + 8] = 0.0;
    sc->mat[mo] = alb.x;
    sc->mat[mo + 1] = alb.y;
    sc->mat[mo + 2] = alb.z;
    sc->mat[mo + 3] = met;
    sc->mat[mo + 4] = rgh;
    sc->mat[mo + 5] = rfl;
    sc->kind[idx] = 0;
    sc->count = idx + 1;
}

static void add_tri(
    Scene *sc, Vec3 p0, Vec3 p1, Vec3 p2, Vec3 alb, double met, double rgh, double rfl
) {
    int idx = sc->count;
    int go = idx * 9;
    int mo = idx * 6;
    Vec3 e1 = v3_sub(p1, p0);
    Vec3 e2 = v3_sub(p2, p0);
    sc->geo[go] = p0.x;
    sc->geo[go + 1] = p0.y;
    sc->geo[go + 2] = p0.z;
    sc->geo[go + 3] = e1.x;
    sc->geo[go + 4] = e1.y;
    sc->geo[go + 5] = e1.z;
    sc->geo[go + 6] = e2.x;
    sc->geo[go + 7] = e2.y;
    sc->geo[go + 8] = e2.z;
    sc->mat[mo] = alb.x;
    sc->mat[mo + 1] = alb.y;
    sc->mat[mo + 2] = alb.z;
    sc->mat[mo + 3] = met;
    sc->mat[mo + 4] = rgh;
    sc->mat[mo + 5] = rfl;
    sc->kind[idx] = 1;
    sc->count = idx + 1;
}

static void init_scene(Scene *sc) {
    sc->count = 0;
    Vec3 fl_a = v3(0.48, 0.50, 0.54);
    add_tri(sc, v3(-4.5, 0.0, -6.5), v3(4.5, 0.0, -6.5), v3(4.5, 0.0, 3.5), fl_a, 0.0, 0.32, 0.22);
    add_tri(sc, v3(-4.5, 0.0, -6.5), v3(4.5, 0.0, 3.5), v3(-4.5, 0.0, 3.5), fl_a, 0.0, 0.32, 0.22);
    Vec3 bw_a = v3(0.72, 0.70, 0.66);
    add_tri(sc, v3(-4.5, 0.0, -6.0), v3(4.5, 0.0, -6.0), v3(4.5, 5.5, -6.0), bw_a, 0.0, 0.78, 0.05);
    add_tri(sc, v3(-4.5, 0.0, -6.0), v3(4.5, 5.5, -6.0), v3(-4.5, 5.5, -6.0), bw_a, 0.0, 0.78, 0.05);
    Vec3 lw_a = v3(0.68, 0.20, 0.18);
    add_tri(sc, v3(-4.2, 0.0, 2.5), v3(-4.2, 0.0, -6.0), v3(-4.2, 5.5, -6.0), lw_a, 0.0, 0.65, 0.08);
    add_tri(sc, v3(-4.2, 0.0, 2.5), v3(-4.2, 5.5, -6.0), v3(-4.2, 5.5, 2.5), lw_a, 0.0, 0.65, 0.08);
    Vec3 rw_a = v3(0.16, 0.52, 0.58);
    add_tri(sc, v3(4.2, 0.0, -6.0), v3(4.2, 0.0, 2.5), v3(4.2, 5.5, 2.5), rw_a, 0.0, 0.65, 0.08);
    add_tri(sc, v3(4.2, 0.0, -6.0), v3(4.2, 5.5, 2.5), v3(4.2, 5.5, -6.0), rw_a, 0.0, 0.65, 0.08);
    Vec3 pa = v3(-1.65, 1.35, -2.40);
    Vec3 pb0 = v3(-2.40, 0.0, -2.40);
    Vec3 pb1 = v3(-1.65, 0.0, -1.65);
    Vec3 pb2 = v3(-0.90, 0.0, -2.40);
    Vec3 pb3 = v3(-1.65, 0.0, -3.15);
    Vec3 py_a = v3(0.92, 0.64, 0.34);
    add_tri(sc, pb0, pb1, pa, py_a, 0.88, 0.22, 0.55);
    add_tri(sc, pb1, pb2, pa, py_a, 0.88, 0.22, 0.55);
    add_tri(sc, pb2, pb3, pa, py_a, 0.88, 0.22, 0.55);
    add_tri(sc, pb3, pb0, pa, py_a, 0.88, 0.22, 0.55);
    add_sphere(sc, v3(-0.15, 0.95, -2.60), 0.95, v3(0.95, 0.96, 0.98), 0.98, 0.07, 0.82);
    add_sphere(sc, v3(1.55, 0.75, -2.00), 0.75, v3(0.96, 0.76, 0.28), 0.95, 0.16, 0.68);
    add_sphere(sc, v3(-1.55, 0.55, -0.85), 0.55, v3(0.82, 0.32, 0.22), 0.00, 0.72, 0.06);
    add_sphere(sc, v3(0.65, 0.48, -0.75), 0.48, v3(0.14, 0.36, 0.86), 0.05, 0.18, 0.45);
    add_sphere(sc, v3(-0.45, 0.42, -0.55), 0.42, v3(0.18, 0.72, 0.42), 0.15, 0.28, 0.35);
    add_sphere(sc, v3(2.25, 0.60, -3.50), 0.60, v3(0.76, 0.78, 0.82), 0.85, 0.30, 0.50);
    add_sphere(sc, v3(-2.35, 0.58, -3.60), 0.58, v3(0.90, 0.48, 0.40), 0.90, 0.20, 0.60);
    add_sphere(sc, v3(1.70, 0.38, -0.50), 0.38, v3(0.90, 0.88, 0.84), 0.00, 0.14, 0.42);
    add_sphere(sc, v3(-0.95, 0.34, 0.35), 0.34, v3(0.08, 0.09, 0.11), 0.10, 0.10, 0.62);
    add_sphere(sc, v3(0.25, 0.32, 0.55), 0.32, v3(0.92, 0.58, 0.14), 0.25, 0.35, 0.28);
    add_sphere(sc, v3(-0.15, 2.35, -2.60), 0.36, v3(0.94, 0.95, 0.97), 0.96, 0.09, 0.78);
    add_sphere(sc, v3(1.10, 2.05, -2.90), 0.34, v3(0.68, 0.34, 0.88), 0.82, 0.24, 0.52);
}

static void prim_bounds(const Scene *sc, int p, Vec3 *bmin, Vec3 *bmax, Vec3 *cent) {
    int go = p * 9;
    if (sc->kind[p] == 0) {
        double cx = sc->geo[go];
        double cy = sc->geo[go + 1];
        double cz = sc->geo[go + 2];
        double r = sc->geo[go + 3];
        *bmin = v3(cx - r, cy - r, cz - r);
        *bmax = v3(cx + r, cy + r, cz + r);
        *cent = v3(cx, cy, cz);
    } else {
        double x0 = sc->geo[go], y0 = sc->geo[go + 1], z0 = sc->geo[go + 2];
        double x1 = x0 + sc->geo[go + 3], y1 = y0 + sc->geo[go + 4], z1 = z0 + sc->geo[go + 5];
        double x2 = x0 + sc->geo[go + 6], y2 = y0 + sc->geo[go + 7], z2 = z0 + sc->geo[go + 8];
        *bmin = v3(fmin2(fmin2(x0, x1), x2) - 1.0e-4, fmin2(fmin2(y0, y1), y2) - 1.0e-4,
                   fmin2(fmin2(z0, z1), z2) - 1.0e-4);
        *bmax = v3(fmax2(fmax2(x0, x1), x2) + 1.0e-4, fmax2(fmax2(y0, y1), y2) + 1.0e-4,
                   fmax2(fmax2(z0, z1), z2) + 1.0e-4);
        *cent = v3((x0 + x1 + x2) * (1.0 / 3.0), (y0 + y1 + y2) * (1.0 / 3.0),
                   (z0 + z1 + z2) * (1.0 / 3.0));
    }
}

static double prim_cent_ax(const Scene *sc, int p, int ax) {
    Vec3 bmin, bmax, cent;
    prim_bounds(sc, p, &bmin, &bmax, &cent);
    if (ax == 0) return cent.x;
    if (ax == 1) return cent.y;
    return cent.z;
}

static int partition_prims(const Scene *sc, int *prim, int st_i, int cnt, int ax, double mid) {
    int i = st_i;
    int j = st_i + cnt - 1;
    while (i <= j) {
        int p = prim[i];
        if (prim_cent_ax(sc, p, ax) < mid) {
            i++;
        } else {
            prim[i] = prim[j];
            prim[j] = p;
            j--;
        }
    }
    int lc = i - st_i;
    return (lc <= 0 || lc >= cnt) ? (cnt / 2) : lc;
}

static void build_node(const Scene *sc, Bvh *bvh, int st_i, int cnt) {
    int nid = bvh->node_count;
    Vec3 mn = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 mx = v3(-1.0e30, -1.0e30, -1.0e30);
    Vec3 cmn = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 cmx = v3(-1.0e30, -1.0e30, -1.0e30);
    for (int k = 0; k < cnt; k++) {
        Vec3 pb_min, pb_max, pc;
        prim_bounds(sc, bvh->prim[st_i + k], &pb_min, &pb_max, &pc);
        mn = v3(fmin2(mn.x, pb_min.x), fmin2(mn.y, pb_min.y), fmin2(mn.z, pb_min.z));
        mx = v3(fmax2(mx.x, pb_max.x), fmax2(mx.y, pb_max.y), fmax2(mx.z, pb_max.z));
        cmn = v3(fmin2(cmn.x, pc.x), fmin2(cmn.y, pc.y), fmin2(cmn.z, pc.z));
        cmx = v3(fmax2(cmx.x, pc.x), fmax2(cmx.y, pc.y), fmax2(cmx.z, pc.z));
    }
    int bo = nid * 6;
    int to = nid * 3;
    bvh->bb[bo] = mn.x;
    bvh->bb[bo + 1] = mn.y;
    bvh->bb[bo + 2] = mn.z;
    bvh->bb[bo + 3] = mx.x;
    bvh->bb[bo + 4] = mx.y;
    bvh->bb[bo + 5] = mx.z;
    if (cnt <= 2 || nid >= MAX_NODES - 2) {
        bvh->tr[to] = nid + 1;
        bvh->tr[to + 1] = st_i;
        bvh->tr[to + 2] = cnt;
        bvh->node_count = nid + 1;
        return;
    }
    double ex = cmx.x - cmn.x;
    double ey = cmx.y - cmn.y;
    double ez = cmx.z - cmn.z;
    int ax = (ex >= ey && ex >= ez) ? 0 : ((ey >= ez) ? 1 : 2);
    double mid = (ax == 0) ? 0.5 * (cmn.x + cmx.x)
                           : ((ax == 1) ? 0.5 * (cmn.y + cmx.y) : 0.5 * (cmn.z + cmx.z));
    int lcnt = partition_prims(sc, bvh->prim, st_i, cnt, ax, mid);
    bvh->node_count = nid + 1;
    build_node(sc, bvh, st_i, lcnt);
    build_node(sc, bvh, st_i + lcnt, cnt - lcnt);
    bvh->tr[to] = bvh->node_count;
    bvh->tr[to + 1] = st_i;
    bvh->tr[to + 2] = 0;
}

static int slab_hit(
    const double *bb, int nid, double ox, double oy, double oz,
    double ix, double iy, double iz, double bt
) {
    int o = nid * 6;
    double tx1 = (bb[o] - ox) * ix;
    double tx2 = (bb[o + 3] - ox) * ix;
    double ty1 = (bb[o + 1] - oy) * iy;
    double ty2 = (bb[o + 4] - oy) * iy;
    double tz1 = (bb[o + 2] - oz) * iz;
    double tz2 = (bb[o + 5] - oz) * iz;
    double tmin = fmax2(fmax2(fmin2(tx1, tx2), fmin2(ty1, ty2)), fmin2(tz1, tz2));
    double tmax = fmin2(fmin2(fmax2(tx1, tx2), fmax2(ty1, ty2)), fmax2(tz1, tz2));
    return tmax >= 1.0e-4 && tmin <= tmax && tmin < bt;
}

static double hit_prim(
    const Scene *sc, int p, double ox, double oy, double oz,
    double dx, double dy, double dz, double bt
) {
    int go = p * 9;
    if (sc->kind[p] == 0) {
        double ocx = sc->geo[go] - ox;
        double ocy = sc->geo[go + 1] - oy;
        double ocz = sc->geo[go + 2] - oz;
        double b = ocx * dx + ocy * dy + ocz * dz;
        double rr = sc->geo[go + 3];
        double det = b * b - (ocx * ocx + ocy * ocy + ocz * ocz) + rr * rr;
        if (det < 0.0) return -1.0;
        double sq = sqrt(det);
        double th = (b - sq > 1.0e-4) ? (b - sq) : ((b + sq > 1.0e-4) ? (b + sq) : -1.0);
        return (th > 0.0 && th < bt) ? th : -1.0;
    }
    double e1x = sc->geo[go + 3], e1y = sc->geo[go + 4], e1z = sc->geo[go + 5];
    double e2x = sc->geo[go + 6], e2y = sc->geo[go + 7], e2z = sc->geo[go + 8];
    double px = dy * e2z - dz * e2y;
    double py = dz * e2x - dx * e2z;
    double pz = dx * e2y - dy * e2x;
    double det = e1x * px + e1y * py + e1z * pz;
    if (det > -1.0e-10 && det < 1.0e-10) return -1.0;
    double inv_det = 1.0 / det;
    double tx = ox - sc->geo[go];
    double ty = oy - sc->geo[go + 1];
    double tz = oz - sc->geo[go + 2];
    double u = (tx * px + ty * py + tz * pz) * inv_det;
    if (u < 0.0 || u > 1.0) return -1.0;
    double qx = ty * e1z - tz * e1y;
    double qy = tz * e1x - tx * e1z;
    double qz = tx * e1y - ty * e1x;
    double v = (dx * qx + dy * qy + dz * qz) * inv_det;
    if (v < 0.0 || u + v > 1.0) return -1.0;
    double t = (e2x * qx + e2y * qy + e2z * qz) * inv_det;
    return (t > 1.0e-4 && t < bt) ? t : -1.0;
}

static void intersect_bvh(
    const Scene *sc, const Bvh *bvh, Vec3 ro, Vec3 rd, int *out_id, double *out_t
) {
    double ix = safe_inv(rd.x);
    double iy = safe_inv(rd.y);
    double iz = safe_inv(rd.z);
    int nid = 0;
    int best_id = -1;
    double best_t = 1.0e20;
    while (nid < bvh->node_count) {
        int o = nid * 3;
        if (!slab_hit(bvh->bb, nid, ro.x, ro.y, ro.z, ix, iy, iz, best_t)) {
            nid = bvh->tr[o];
        } else {
            int cnt = bvh->tr[o + 2];
            if (cnt > 0) {
                int s0 = bvh->tr[o + 1];
                for (int k = 0; k < cnt; k++) {
                    int p = bvh->prim[s0 + k];
                    double th = hit_prim(sc, p, ro.x, ro.y, ro.z, rd.x, rd.y, rd.z, best_t);
                    if (th > 0.0) {
                        best_t = th;
                        best_id = p;
                    }
                }
            }
            nid++;
        }
    }
    *out_id = best_id;
    *out_t = best_t;
}

static int occluded_bvh(const Scene *sc, const Bvh *bvh, Vec3 ro, Vec3 rd, double max_t) {
    double ix = safe_inv(rd.x);
    double iy = safe_inv(rd.y);
    double iz = safe_inv(rd.z);
    int nid = 0;
    while (nid < bvh->node_count) {
        int o = nid * 3;
        if (!slab_hit(bvh->bb, nid, ro.x, ro.y, ro.z, ix, iy, iz, max_t)) {
            nid = bvh->tr[o];
        } else {
            int cnt = bvh->tr[o + 2];
            if (cnt > 0) {
                int s0 = bvh->tr[o + 1];
                for (int k = 0; k < cnt; k++) {
                    int p = bvh->prim[s0 + k];
                    if (hit_prim(sc, p, ro.x, ro.y, ro.z, rd.x, rd.y, rd.z, max_t) > 0.0) {
                        return 1;
                    }
                }
            }
            nid++;
        }
    }
    return 0;
}

static Vec3 prim_normal(const Scene *sc, int p, Vec3 hp, Vec3 rd) {
    int go = p * 9;
    Vec3 n;
    if (sc->kind[p] == 0) {
        double inv_r = 1.0 / sc->geo[go + 3];
        n = v3((hp.x - sc->geo[go]) * inv_r, (hp.y - sc->geo[go + 1]) * inv_r,
               (hp.z - sc->geo[go + 2]) * inv_r);
    } else {
        Vec3 e1 = v3(sc->geo[go + 3], sc->geo[go + 4], sc->geo[go + 5]);
        Vec3 e2 = v3(sc->geo[go + 6], sc->geo[go + 7], sc->geo[go + 8]);
        n = v3_norm(v3_cross(e1, e2));
    }
    return v3_dot(n, rd) < 0.0 ? n : v3(-n.x, -n.y, -n.z);
}

static Vec3 fresnel_schlick(double cos_t, Vec3 f0) {
    double t = clamp01(1.0 - cos_t);
    double t2 = t * t;
    double t5 = t2 * t2 * t;
    return v3(f0.x + (1.0 - f0.x) * t5, f0.y + (1.0 - f0.y) * t5, f0.z + (1.0 - f0.z) * t5);
}

static Vec3 ggx_eval(
    Vec3 n, Vec3 v, Vec3 l, Vec3 alb, Vec3 f0, double met, double rgh, Vec3 rad
) {
    double ndotl = v3_dot(n, l);
    double ndotv = v3_dot(n, v);
    if (ndotl <= 1.0e-6 || ndotv <= 1.0e-6) return v3(0.0, 0.0, 0.0);
    Vec3 h = v3_norm(v3_add(v, l));
    double ndoth = clamp01(v3_dot(n, h));
    double hdotv = clamp01(v3_dot(h, v));
    double a = rgh * rgh;
    double a2 = a * a;
    double denom = ndoth * ndoth * (a2 - 1.0) + 1.0;
    double ndf = a2 / (PI_F64 * denom * denom + 1.0e-12);
    double rk = (rgh + 1.0) * (rgh + 1.0) * 0.125;
    double g = (ndotv / (ndotv * (1.0 - rk) + rk)) * (ndotl / (ndotl * (1.0 - rk) + rk));
    Vec3 f = fresnel_schlick(hdotv, f0);
    double sp_s = (ndf * g) / (4.0 * ndotv * ndotl + 1.0e-7);
    Vec3 spec = v3_scale(f, sp_s);
    double km = 1.0 - met;
    Vec3 diff = v3((1.0 - f.x) * km * alb.x * INV_PI_F64, (1.0 - f.y) * km * alb.y * INV_PI_F64,
                   (1.0 - f.z) * km * alb.z * INV_PI_F64);
    return v3_scale(v3_mul(v3_add(diff, spec), rad), ndotl);
}

static Vec3 shade_direct(
    const Scene *sc, const Bvh *bvh, Vec3 hp, Vec3 n, Vec3 v,
    Vec3 alb, Vec3 f0, double met, double rgh, int s_idx, int *out_sh
) {
    Vec3 orig = v3_add(hp, v3_scale(n, 1.0e-4));
    Vec3 acc = v3(0.0, 0.0, 0.0);
    int sh = 0;

    /* Light 0: warm point key light (hard shadow ray) */
    Vec3 l0_vec = v3_sub(v3(-2.6, 4.4, 1.8), orig);
    double d0_sq = v3_dot(l0_vec, l0_vec);
    double d0 = sqrt(d0_sq);
    Vec3 l0_dir = v3_scale(l0_vec, 1.0 / d0);
    if (v3_dot(n, l0_dir) > 1.0e-6) {
        sh++;
        if (!occluded_bvh(sc, bvh, orig, l0_dir, d0 - 2.0e-4)) {
            Vec3 rad0 = v3_scale(v3(26.0, 23.5, 20.0), 1.0 / (d0_sq + 1.0));
            acc = v3_add(acc, ggx_eval(n, v, l0_dir, alb, f0, met, rgh, rad0));
        }
    }

    /* Light 1: cool area fill light (4-sample soft shadow rays) */
    double jit = ((double)(s_idx & 7) - 3.5) * 0.035;
    for (int k = 0; k < SOFT_SAMPLES; k++) {
        double ox = ((k & 1) == 0 ? -0.35 : 0.35) + jit;
        double oz = (k < 2 ? -0.35 : 0.35) - jit;
        Vec3 l1_vec = v3_sub(v3(2.4 + ox, 4.1, 0.6 + oz), orig);
        double d1_sq = v3_dot(l1_vec, l1_vec);
        double d1 = sqrt(d1_sq);
        Vec3 l1_dir = v3_scale(l1_vec, 1.0 / d1);
        if (v3_dot(n, l1_dir) > 1.0e-6) {
            sh++;
            if (!occluded_bvh(sc, bvh, orig, l1_dir, d1 - 2.0e-4)) {
                Vec3 rad1 = v3_scale(v3(18.0, 20.5, 25.0), 0.25 / (d1_sq + 1.0));
                acc = v3_add(acc, ggx_eval(n, v, l1_dir, alb, f0, met, rgh, rad1));
            }
        }
    }

    double hemi = 0.5 * (n.y + 1.0);
    Vec3 amb_l = v3(0.08 + 0.07 * hemi, 0.09 + 0.09 * hemi, 0.11 + 0.13 * hemi);
    Vec3 amb = v3_scale(v3_mul(alb, amb_l), 1.0 - met * 0.65);
    *out_sh = sh;
    return v3_add(acc, amb);
}

static Vec3 trace_whitted(
    const Scene *sc, const Bvh *bvh, Vec3 ro0, Vec3 rd0, int s_idx,
    int *out_pr, int *out_sh, int *out_rf
) {
    Vec3 ro = ro0;
    Vec3 rd = rd0;
    Vec3 th = v3(1.0, 1.0, 1.0);
    Vec3 col = v3(0.0, 0.0, 0.0);
    int pr = 0;
    int sh = 0;
    int rf = 0;
    for (int depth = 0; depth < MAX_DEPTH; depth++) {
        int hid = -1;
        double ht = 0.0;
        intersect_bvh(sc, bvh, ro, rd, &hid, &ht);
        if (depth == 0) pr++; else rf++;
        if (hid < 0) {
            double sky_t = clamp01(0.5 * (rd.y + 1.0));
            Vec3 sky = v3(0.32 - 0.18 * sky_t, 0.42 - 0.12 * sky_t, 0.56 + 0.22 * sky_t);
            col = v3_add(col, v3_mul(th, sky));
            break;
        }
        Vec3 hp = v3_add(ro, v3_scale(rd, ht));
        Vec3 n = prim_normal(sc, hid, hp, rd);
        Vec3 v = v3(-rd.x, -rd.y, -rd.z);
        int mo = hid * 6;
        Vec3 alb = v3(sc->mat[mo], sc->mat[mo + 1], sc->mat[mo + 2]);
        double met = sc->mat[mo + 3];
        double rgh = sc->mat[mo + 4];
        double rfl = sc->mat[mo + 5];
        Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met, 0.04 + (alb.y - 0.04) * met,
                     0.04 + (alb.z - 0.04) * met);
        int sh_step = 0;
        Vec3 lit = shade_direct(sc, bvh, hp, n, v, alb, f0, met, rgh, s_idx, &sh_step);
        sh += sh_step;
        col = v3_add(col, v3_mul(th, lit));
        if (depth + 1 >= MAX_DEPTH || rfl <= 0.01) break;
        Vec3 fr = fresnel_schlick(clamp01(v3_dot(n, v)), f0);
        double r_w = rfl * (1.0 - rgh * 0.65);
        Vec3 nth = v3(th.x * fr.x * r_w, th.y * fr.y * r_w, th.z * fr.z * r_w);
        if (fmax2(fmax2(nth.x, nth.y), nth.z) <= 0.015) break;
        double d2n = 2.0 * v3_dot(rd, n);
        ro = v3_add(hp, v3_scale(n, 1.0e-4));
        rd = v3_norm(v3_sub(rd, v3_scale(n, d2n)));
        th = nth;
    }
    *out_pr = pr;
    *out_sh = sh;
    *out_rf = rf;
    return col;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= 48 && b <= 57 && acc * 10 + (b - 48) <= 1000000) {
            acc = acc * 10 + (b - 48);
        } else {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int spp = scale;
    Scene sc;
    init_scene(&sc);
    Bvh bvh;
    bvh.node_count = 0;
    for (int i = 0; i < MAX_PRIMS; i++) bvh.prim[i] = i;
    build_node(&sc, &bvh, 0, sc.count);

    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_spp = 1.0 / (double)spp;
    Vec3 cam_o = v3(0.0, 1.35, 4.4);
    int64_t tot_pr = 0;
    int64_t tot_sh = 0;
    int64_t tot_rf = 0;
    double lum_sum = 0.0;
    int64_t tm_chk = 0;
    uint32_t h_hi = 3421674724U;
    uint32_t h_lo = 2216829733U;

    for (int pix = 0; pix < PIX_COUNT; pix++) {
        int px = pix % IMG_W;
        int py = pix / IMG_W;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            double jx = (double)((pix * 73 + s * 37) % 16) * (1.0 / 16.0) + (1.0 / 32.0);
            double jy = (double)((pix * 131 + s * 53) % 16) * (1.0 / 16.0) + (1.0 / 32.0);
            double u = (((double)px + jx) * inv_w * 2.0 - 1.0) * 1.5;
            double v = 1.0 - ((double)py + jy) * inv_h * 2.0;
            Vec3 rd = v3_norm(v3(u, v - 0.16, -2.1));
            int pr = 0, sh = 0, rf = 0;
            Vec3 rad = trace_whitted(&sc, &bvh, cam_o, rd, s, &pr, &sh, &rf);
            acc = v3_add(acc, rad);
            tot_pr += pr;
            tot_sh += sh;
            tot_rf += rf;
        }
        double lr = acc.x * inv_spp;
        double lg = acc.y * inv_spp;
        double lb = acc.z * inv_spp;
        double lum = 0.2126 * lr + 0.7152 * lg + 0.0722 * lb;
        int r8 = to_u8(lr);
        int g8 = to_u8(lg);
        int b8 = to_u8(lb);
        lum_sum += lum;
        tm_chk = (tm_chk * 131 + (int64_t)r8 * 65536 + (int64_t)g8 * 256 + (int64_t)b8) % 2147483647;
        fnv_byte(&h_hi, &h_lo, r8);
        fnv_byte(&h_hi, &h_lo, g8);
        fnv_byte(&h_hi, &h_lo, b8);
    }

    int64_t lum_e6 = (int64_t)(lum_sum / (double)PIX_COUNT * 1.0e6 + 0.5);
    printf("raytrace_whitted_pbr scale=%d width=%d height=%d spp=%d prims=%d bvh_nodes=%d\n",
           scale, IMG_W, IMG_H, spp, sc.count, bvh.node_count);
    printf("result primary_rays=%lld shadow_rays=%lld refl_rays=%lld mean_lum_e6=%lld "
           "tonemap_chk=%lld fnv64=%08x%08x\n",
           (long long)tot_pr, (long long)tot_sh, (long long)tot_rf,
           (long long)lum_e6, (long long)tm_chk, h_hi, h_lo);
    return 0;
}
