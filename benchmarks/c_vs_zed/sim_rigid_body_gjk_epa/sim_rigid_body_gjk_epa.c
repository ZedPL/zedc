/* Deterministic 3D Rigid-Body Convex Polytope Collision Detection (GJK + EPA)
 * & Sequential-Impulse Contact Solver (C99).
 *
 * Bit-exact C99 counterpart to `sim_rigid_body_gjk_epa.zed`.
 * Compile with: gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 32
#define BASE_STEPS 240
#define SOLVER_ITERS 6
#define GJK_MAX_ITER 32
#define EPA_MAX_ITER 24
#define EPA_MAX_VERTS 48
#define EPA_MAX_FACES 96
#define EPA_MAX_EDGES 128
#define MAX_CONTACTS 512

#define DT 0.01
#define INV_DT 100.0
#define GRAV 9.81
#define LIN_DAMP 0.998
#define ANG_DAMP 0.996
#define BAUMGARTE 0.2
#define SLOP 0.005
#define RESTITUTION 0.28
#define REST_THRESH 0.6
#define MU 0.38
#define ARENA_XY 3.2
#define ARENA_Y 8.0
#define EPA_TOL 1.0e-5

#define M31 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint64_t h;
} Hash64;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static double lcg_unit(int64_t s) {
    return (double)((s >> 8) & 65535LL) / 65536.0;
}

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static double clamp_f(double v, double lo, double hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static double abs_f(double v) {
    return v < 0.0 ? (0.0 - v) : v;
}

static double wave_fn(double phase) {
    double p = phase + 1024.0;
    int64_t k = (int64_t)p;
    double u = p - (double)k;
    if (u < 0.5) {
        double s = u * 2.0;
        return 4.0 * s * (1.0 - s);
    } else {
        double s = (u - 0.5) * 2.0;
        return 0.0 - 4.0 * s * (1.0 - s);
    }
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static Vec3 v3_add(Vec3 a, Vec3 b) { return (Vec3){a.x + b.x, a.y + b.y, a.z + b.z}; }
static Vec3 v3_sub(Vec3 a, Vec3 b) { return (Vec3){a.x - b.x, a.y - b.y, a.z - b.z}; }
static Vec3 v3_neg(Vec3 a) { return (Vec3){0.0 - a.x, 0.0 - a.y, 0.0 - a.z}; }
static Vec3 v3_scale(Vec3 a, double s) { return (Vec3){a.x * s, a.y * s, a.z * s}; }
static double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return (Vec3){
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    };
}

static Vec3 v3_triple(Vec3 a, Vec3 b, Vec3 c) {
    return v3_cross(v3_cross(a, b), c);
}

static Vec3 quat_rot(double qx, double qy, double qz, double qw, Vec3 v) {
    double tx = 2.0 * (qy * v.z - qz * v.y);
    double ty = 2.0 * (qz * v.x - qx * v.z);
    double tz = 2.0 * (qx * v.y - qy * v.x);
    return (Vec3){
        v.x + qw * tx + (qy * tz - qz * ty),
        v.y + qw * ty + (qz * tx - qx * tz),
        v.z + qw * tz + (qx * ty - qy * tx)
    };
}

typedef struct {
    int v_off[N_BODIES];
    int v_cnt[N_BODIES];
    double inv_m[N_BODIES];
    double inv_ix[N_BODIES];
    double inv_iy[N_BODIES];
    double inv_iz[N_BODIES];
    double bound_r[N_BODIES];
    double lv_x[512];
    double lv_y[512];
    double lv_z[512];
    int total_verts;
} ShapeTable;

typedef struct {
    double px[N_BODIES], py[N_BODIES], pz[N_BODIES];
    double qx[N_BODIES], qy[N_BODIES], qz[N_BODIES], qw[N_BODIES];
    double vx[N_BODIES], vy[N_BODIES], vz[N_BODIES];
    double wx[N_BODIES], wy[N_BODIES], wz[N_BODIES];
    double wv_x[512], wv_y[512], wv_z[512];
    double ii00[N_BODIES], ii01[N_BODIES], ii02[N_BODIES];
    double ii11[N_BODIES], ii12[N_BODIES], ii22[N_BODIES];
    int64_t broad_pairs;
    int64_t gjk_hits;
    int64_t gjk_iters;
    int64_t epa_iters;
    int64_t total_contacts;
    double tot_imp;
} World;

static void add_local_vert(ShapeTable *st, double x, double y, double z) {
    int idx = st->total_verts;
    st->lv_x[idx] = x;
    st->lv_y[idx] = y;
    st->lv_z[idx] = z;
    st->total_verts = idx + 1;
}

static void init_world(ShapeTable *st, World *w) {
    memset(st, 0, sizeof(*st));
    memset(w, 0, sizeof(*w));
    int64_t s = 135792468LL;
    double phi = 1.618033988749895;
    double inv_ico = 1.0 / sqrt(1.0 + phi * phi);

    for (int i = 0; i < N_BODIES; i++) {
        int kind = i % 3;
        s = lcg_next(s);
        double sx = 0.34 + 0.16 * lcg_unit(s);
        s = lcg_next(s);
        double sy = 0.32 + 0.16 * lcg_unit(s);
        s = lcg_next(s);
        double sz = 0.34 + 0.16 * lcg_unit(s);

        st->v_off[i] = st->total_verts;
        if (kind == 0) {
            /* 8-vertex oriented box */
            for (int dx = -1; dx <= 1; dx += 2) {
                for (int dy = -1; dy <= 1; dy += 2) {
                    for (int dz = -1; dz <= 1; dz += 2) {
                        add_local_vert(st, (double)dx * sx, (double)dy * sy, (double)dz * sz);
                    }
                }
            }
            st->v_cnt[i] = 8;
        } else if (kind == 1) {
            /* 6-vertex octahedron */
            double rx = sx * 1.25;
            double ry = sy * 1.25;
            double rz = sz * 1.25;
            add_local_vert(st, rx, 0.0, 0.0);
            add_local_vert(st, 0.0 - rx, 0.0, 0.0);
            add_local_vert(st, 0.0, ry, 0.0);
            add_local_vert(st, 0.0, 0.0 - ry, 0.0);
            add_local_vert(st, 0.0, 0.0, rz);
            add_local_vert(st, 0.0, 0.0, 0.0 - rz);
            st->v_cnt[i] = 6;
        } else {
            /* 12-vertex icosahedron */
            double a = inv_ico;
            double b = phi * inv_ico;
            double rx = sx * 1.15;
            double ry = sy * 1.15;
            double rz = sz * 1.15;
            add_local_vert(st, 0.0, a * ry, b * rz);
            add_local_vert(st, 0.0, a * ry, 0.0 - b * rz);
            add_local_vert(st, 0.0, 0.0 - a * ry, b * rz);
            add_local_vert(st, 0.0, 0.0 - a * ry, 0.0 - b * rz);
            add_local_vert(st, a * rx, b * ry, 0.0);
            add_local_vert(st, a * rx, 0.0 - b * ry, 0.0);
            add_local_vert(st, 0.0 - a * rx, b * ry, 0.0);
            add_local_vert(st, 0.0 - a * rx, 0.0 - b * ry, 0.0);
            add_local_vert(st, b * rx, 0.0, a * rz);
            add_local_vert(st, 0.0 - b * rx, 0.0, a * rz);
            add_local_vert(st, b * rx, 0.0, 0.0 - a * rz);
            add_local_vert(st, 0.0 - b * rx, 0.0, 0.0 - a * rz);
            st->v_cnt[i] = 12;
        }

        double max_r2 = 0.0;
        for (int k = 0; k < st->v_cnt[i]; k++) {
            int vi = st->v_off[i] + k;
            double r2 = st->lv_x[vi] * st->lv_x[vi] + st->lv_y[vi] * st->lv_y[vi] + st->lv_z[vi] * st->lv_z[vi];
            if (r2 > max_r2) max_r2 = r2;
        }
        st->bound_r[i] = sqrt(max_r2) + 0.01;

        double vol = 8.0 * sx * sy * sz;
        double mass = 1.2 * vol;
        st->inv_m[i] = 1.0 / mass;
        double ix = mass * (sy * sy + sz * sz) / 3.0;
        double iy = mass * (sx * sx + sz * sz) / 3.0;
        double iz = mass * (sx * sx + sy * sy) / 3.0;
        st->inv_ix[i] = 1.0 / ix;
        st->inv_iy[i] = 1.0 / iy;
        st->inv_iz[i] = 1.0 / iz;

        /* 4x2x4 grid packed tightly so immediate multi-body collisions occur */
        int gx = i & 3;
        int gz = (i >> 2) & 3;
        int gy = i >> 4;
        s = lcg_next(s);
        double jx = (lcg_unit(s) - 0.5) * 0.18;
        s = lcg_next(s);
        double jz = (lcg_unit(s) - 0.5) * 0.18;
        w->px[i] = -1.65 + (double)gx * 1.1 + jx;
        w->py[i] = 0.72 + (double)gy * 0.95;
        w->pz[i] = -1.65 + (double)gz * 1.1 + jz;

        s = lcg_next(s);
        double qx0 = lcg_unit(s) - 0.5;
        s = lcg_next(s);
        double qy0 = lcg_unit(s) - 0.5;
        s = lcg_next(s);
        double qz0 = lcg_unit(s) - 0.5;
        double qw0 = 0.85;
        double qlen = sqrt(qx0 * qx0 + qy0 * qy0 + qz0 * qz0 + qw0 * qw0);
        w->qx[i] = qx0 / qlen;
        w->qy[i] = qy0 / qlen;
        w->qz[i] = qz0 / qlen;
        w->qw[i] = qw0 / qlen;

        s = lcg_next(s);
        w->vx[i] = (lcg_unit(s) - 0.5) * 2.4 - w->px[i] * 0.6;
        s = lcg_next(s);
        w->vy[i] = (lcg_unit(s) - 0.5) * 0.8;
        s = lcg_next(s);
        w->vz[i] = (lcg_unit(s) - 0.5) * 2.4 - w->pz[i] * 0.6;
        s = lcg_next(s);
        w->wx[i] = (lcg_unit(s) - 0.5) * 2.0;
        s = lcg_next(s);
        w->wy[i] = (lcg_unit(s) - 0.5) * 2.0;
        s = lcg_next(s);
        w->wz[i] = (lcg_unit(s) - 0.5) * 2.0;
    }
}

static void update_transforms(const ShapeTable *st, World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        double qx = w->qx[i], qy = w->qy[i], qz = w->qz[i], qw = w->qw[i];
        double r00 = 1.0 - 2.0 * (qy * qy + qz * qz);
        double r01 = 2.0 * (qx * qy - qz * qw);
        double r02 = 2.0 * (qx * qz + qy * qw);
        double r10 = 2.0 * (qx * qy + qz * qw);
        double r11 = 1.0 - 2.0 * (qx * qx + qz * qz);
        double r12 = 2.0 * (qy * qz - qx * qw);
        double r20 = 2.0 * (qx * qz - qy * qw);
        double r21 = 2.0 * (qy * qz + qx * qw);
        double r22 = 1.0 - 2.0 * (qx * qx + qy * qy);

        double ix = st->inv_ix[i], iy = st->inv_iy[i], iz = st->inv_iz[i];
        w->ii00[i] = r00 * r00 * ix + r01 * r01 * iy + r02 * r02 * iz;
        w->ii01[i] = r00 * r10 * ix + r01 * r11 * iy + r02 * r12 * iz;
        w->ii02[i] = r00 * r20 * ix + r01 * r21 * iy + r02 * r22 * iz;
        w->ii11[i] = r10 * r10 * ix + r11 * r11 * iy + r12 * r12 * iz;
        w->ii12[i] = r10 * r20 * ix + r11 * r21 * iy + r12 * r22 * iz;
        w->ii22[i] = r20 * r20 * ix + r21 * r21 * iy + r22 * r22 * iz;

        double px = w->px[i], py = w->py[i], pz = w->pz[i];
        int off = st->v_off[i];
        int cnt = st->v_cnt[i];
        for (int k = 0; k < cnt; k++) {
            int vi = off + k;
            Vec3 lv = {st->lv_x[vi], st->lv_y[vi], st->lv_z[vi]};
            Vec3 rv = quat_rot(qx, qy, qz, qw, lv);
            w->wv_x[vi] = px + rv.x;
            w->wv_y[vi] = py + rv.y;
            w->wv_z[vi] = pz + rv.z;
        }
    }
}

typedef struct {
    Vec3 p;
    Vec3 a;
    Vec3 b;
} SuppPt;

static Vec3 support_body(const ShapeTable *st, const World *w, int bi, Vec3 d) {
    int off = st->v_off[bi];
    int cnt = st->v_cnt[bi];
    int best = off;
    double best_d = w->wv_x[off] * d.x + w->wv_y[off] * d.y + w->wv_z[off] * d.z;
    for (int k = 1; k < cnt; k++) {
        int vi = off + k;
        double dot = w->wv_x[vi] * d.x + w->wv_y[vi] * d.y + w->wv_z[vi] * d.z;
        if (dot > best_d) {
            best_d = dot;
            best = vi;
        }
    }
    return (Vec3){w->wv_x[best], w->wv_y[best], w->wv_z[best]};
}

static SuppPt support_minkowski(const ShapeTable *st, const World *w, int a, int b, Vec3 d) {
    Vec3 pa = support_body(st, w, a, d);
    Vec3 pb = support_body(st, w, b, v3_neg(d));
    return (SuppPt){v3_sub(pa, pb), pa, pb};
}

typedef struct {
    SuppPt s[4];
    int n;
    int hit;
    int iters;
} GjkResult;

static GjkResult run_gjk(const ShapeTable *st, const World *w, int bi, int bj) {
    GjkResult res;
    res.n = 0;
    res.hit = 0;
    res.iters = 0;

    Vec3 d = {w->px[bi] - w->px[bj], w->py[bi] - w->py[bj], w->pz[bi] - w->pz[bj]};
    if (v3_dot(d, d) < 1.0e-12) d = (Vec3){1.0, 0.0, 0.0};

    res.s[0] = support_minkowski(st, w, bi, bj, d);
    res.n = 1;
    d = v3_neg(res.s[0].p);

    for (int it = 0; it < GJK_MAX_ITER; it++) {
        res.iters = it + 1;
        if (v3_dot(d, d) < 1.0e-14) {
            d = (Vec3){0.0, 1.0, 0.0};
        }
        SuppPt a = support_minkowski(st, w, bi, bj, d);
        if (v3_dot(a.p, d) <= 0.0) {
            res.hit = 0;
            return res;
        }
        res.s[res.n] = a;
        res.n += 1;

        if (res.n == 2) {
            Vec3 ab = v3_sub(res.s[0].p, a.p);
            Vec3 ao = v3_neg(a.p);
            if (v3_dot(ab, ao) > 0.0) {
                Vec3 nd = v3_triple(ab, ao, ab);
                if (v3_dot(nd, nd) < 1.0e-14) {
                    nd = v3_cross(ab, (Vec3){1.0, 0.0, 0.0});
                    if (v3_dot(nd, nd) < 1.0e-14) nd = v3_cross(ab, (Vec3){0.0, 1.0, 0.0});
                }
                d = nd;
            } else {
                res.s[0] = a;
                res.n = 1;
                d = ao;
            }
        } else if (res.n == 3) {
            /* s[2]=a, s[1]=b, s[0]=c */
            SuppPt b_pt = res.s[1];
            SuppPt c_pt = res.s[0];
            Vec3 ab = v3_sub(b_pt.p, a.p);
            Vec3 ac = v3_sub(c_pt.p, a.p);
            Vec3 ao = v3_neg(a.p);
            Vec3 abc = v3_cross(ab, ac);
            if (v3_dot(v3_cross(abc, ac), ao) > 0.0) {
                if (v3_dot(ac, ao) > 0.0) {
                    res.s[0] = c_pt;
                    res.s[1] = a;
                    res.n = 2;
                    d = v3_triple(ac, ao, ac);
                } else {
                    res.s[0] = a;
                    res.n = 1;
                    d = ao;
                }
            } else if (v3_dot(v3_cross(ab, abc), ao) > 0.0) {
                if (v3_dot(ab, ao) > 0.0) {
                    res.s[0] = b_pt;
                    res.s[1] = a;
                    res.n = 2;
                    d = v3_triple(ab, ao, ab);
                } else {
                    res.s[0] = a;
                    res.n = 1;
                    d = ao;
                }
            } else if (v3_dot(abc, ao) > 0.0) {
                d = abc;
            } else {
                res.s[0] = b_pt;
                res.s[1] = c_pt;
                res.s[2] = a;
                d = v3_neg(abc);
            }
        } else {
            /* n == 4: s[3]=a, s[2]=b, s[1]=c, s[0]=d */
            SuppPt b_pt = res.s[2];
            SuppPt c_pt = res.s[1];
            SuppPt d_pt = res.s[0];
            Vec3 ab = v3_sub(b_pt.p, a.p);
            Vec3 ac = v3_sub(c_pt.p, a.p);
            Vec3 ad = v3_sub(d_pt.p, a.p);
            Vec3 ao = v3_neg(a.p);

            Vec3 abc = v3_cross(ab, ac);
            Vec3 acd = v3_cross(ac, ad);
            Vec3 adb = v3_cross(ad, ab);

            if (v3_dot(abc, ad) > 0.0) abc = v3_neg(abc);
            if (v3_dot(acd, ab) > 0.0) acd = v3_neg(acd);
            if (v3_dot(adb, ac) > 0.0) adb = v3_neg(adb);

            if (v3_dot(abc, ao) > 0.0) {
                res.s[0] = c_pt;
                res.s[1] = b_pt;
                res.s[2] = a;
                res.n = 3;
                d = abc;
            } else if (v3_dot(acd, ao) > 0.0) {
                res.s[0] = d_pt;
                res.s[1] = c_pt;
                res.s[2] = a;
                res.n = 3;
                d = acd;
            } else if (v3_dot(adb, ao) > 0.0) {
                res.s[0] = b_pt;
                res.s[1] = d_pt;
                res.s[2] = a;
                res.n = 3;
                d = adb;
            } else {
                res.hit = 1;
                return res;
            }
        }
    }
    res.hit = 0;
    return res;
}

typedef struct {
    int ok;
    int iters;
    double depth;
    Vec3 normal;
    Vec3 cp;
} EpaResult;

static int make_epa_face(
    const SuppPt *verts,
    int i0, int i1, int i2,
    int *f_i0, int *f_i1, int *f_i2,
    Vec3 *f_n, double *f_d,
    int fi
) {
    Vec3 a = verts[i0].p;
    Vec3 b = verts[i1].p;
    Vec3 c = verts[i2].p;
    Vec3 ab = v3_sub(b, a);
    Vec3 ac = v3_sub(c, a);
    Vec3 n = v3_cross(ab, ac);
    double n2 = v3_dot(n, n);
    if (n2 < 1.0e-18) return 0;
    double inv_n = 1.0 / sqrt(n2);
    n = v3_scale(n, inv_n);
    double dist = v3_dot(n, a);
    if (dist < 0.0) {
        int tmp = i1;
        i1 = i2;
        i2 = tmp;
        n = v3_neg(n);
        dist = 0.0 - dist;
    }
    f_i0[fi] = i0;
    f_i1[fi] = i1;
    f_i2[fi] = i2;
    f_n[fi] = n;
    f_d[fi] = dist;
    return 1;
}

static Vec3 epa_witness_point(const SuppPt *verts, int i0, int i1, int i2, Vec3 n, double dist) {
    Vec3 a = verts[i0].p;
    Vec3 b = verts[i1].p;
    Vec3 c = verts[i2].p;
    Vec3 p = v3_scale(n, dist);
    Vec3 v0 = v3_sub(b, a);
    Vec3 v1 = v3_sub(c, a);
    Vec3 v2 = v3_sub(p, a);
    double d00 = v3_dot(v0, v0);
    double d01 = v3_dot(v0, v1);
    double d11 = v3_dot(v1, v1);
    double d20 = v3_dot(v2, v0);
    double d21 = v3_dot(v2, v1);
    double denom = d00 * d11 - d01 * d01;
    double bw = 1.0 / 3.0;
    double bv = 1.0 / 3.0;
    double bu = 1.0 / 3.0;
    if (abs_f(denom) > 1.0e-14) {
        bv = (d11 * d20 - d01 * d21) / denom;
        bw = (d00 * d21 - d01 * d20) / denom;
        bu = 1.0 - bv - bw;
        bu = clamp_f(bu, 0.0, 1.0);
        bv = clamp_f(bv, 0.0, 1.0);
        bw = clamp_f(bw, 0.0, 1.0);
        double s = bu + bv + bw;
        if (s > 1.0e-12) {
            bu /= s;
            bv /= s;
            bw /= s;
        } else {
            bu = 1.0 / 3.0;
            bv = 1.0 / 3.0;
            bw = 1.0 / 3.0;
        }
    }
    Vec3 ca = v3_add(v3_add(v3_scale(verts[i0].a, bu), v3_scale(verts[i1].a, bv)), v3_scale(verts[i2].a, bw));
    Vec3 cb = v3_add(v3_add(v3_scale(verts[i0].b, bu), v3_scale(verts[i1].b, bv)), v3_scale(verts[i2].b, bw));
    return v3_scale(v3_add(ca, cb), 0.5);
}

static EpaResult run_epa(const ShapeTable *st, const World *w, int bi, int bj, const GjkResult *gjk) {
    EpaResult er;
    er.ok = 0;
    er.iters = 0;
    er.depth = 0.0;
    er.normal = (Vec3){0.0, 1.0, 0.0};
    er.cp = (Vec3){0.0, 0.0, 0.0};

    SuppPt verts[EPA_MAX_VERTS];
    int nv = 4;
    for (int i = 0; i < 4; i++) verts[i] = gjk->s[i];

    int f_i0[EPA_MAX_FACES], f_i1[EPA_MAX_FACES], f_i2[EPA_MAX_FACES];
    Vec3 f_n[EPA_MAX_FACES];
    double f_d[EPA_MAX_FACES];
    int f_alive[EPA_MAX_FACES];
    int nf = 0;

    int init_tris[4][3] = {{0, 1, 2}, {0, 3, 1}, {0, 2, 3}, {1, 3, 2}};
    for (int t = 0; t < 4; t++) {
        if (make_epa_face(verts, init_tris[t][0], init_tris[t][1], init_tris[t][2],
                          f_i0, f_i1, f_i2, f_n, f_d, nf)) {
            f_alive[nf] = 1;
            nf += 1;
        }
    }
    if (nf < 3) return er;

    int e_u[EPA_MAX_EDGES], e_v[EPA_MAX_EDGES];
    int best = -1;

    for (int it = 0; it < EPA_MAX_ITER; it++) {
        er.iters = it + 1;
        best = -1;
        double best_d = 1.0e30;
        for (int f = 0; f < nf; f++) {
            if (f_alive[f] && f_d[f] < best_d) {
                best_d = f_d[f];
                best = f;
            }
        }
        if (best < 0) return er;

        Vec3 bn = f_n[best];
        SuppPt p = support_minkowski(st, w, bi, bj, bn);
        double pd = v3_dot(p.p, bn);
        if (pd - best_d < EPA_TOL || nv >= EPA_MAX_VERTS) {
            er.ok = 1;
            er.depth = best_d;
            er.normal = bn;
            er.cp = epa_witness_point(verts, f_i0[best], f_i1[best], f_i2[best], bn, best_d);
            return er;
        }

        int ne = 0;
        for (int f = 0; f < nf; f++) {
            if (!f_alive[f]) continue;
            Vec3 v0 = verts[f_i0[f]].p;
            if (v3_dot(f_n[f], v3_sub(p.p, v0)) > 1.0e-7) {
                f_alive[f] = 0;
                int tri[3] = {f_i0[f], f_i1[f], f_i2[f]};
                for (int e = 0; e < 3; e++) {
                    int u = tri[e];
                    int v = tri[(e + 1) % 3];
                    int rev = -1;
                    for (int k = 0; k < ne; k++) {
                        if (e_u[k] == v && e_v[k] == u) {
                            rev = k;
                            break;
                        }
                    }
                    if (rev >= 0) {
                        e_u[rev] = e_u[ne - 1];
                        e_v[rev] = e_v[ne - 1];
                        ne -= 1;
                    } else if (ne < EPA_MAX_EDGES) {
                        e_u[ne] = u;
                        e_v[ne] = v;
                        ne += 1;
                    }
                }
            }
        }

        if (ne == 0 || nf + ne > EPA_MAX_FACES) {
            er.ok = 1;
            er.depth = best_d;
            er.normal = bn;
            er.cp = epa_witness_point(verts, f_i0[best], f_i1[best], f_i2[best], bn, best_d);
            return er;
        }

        int pi = nv;
        verts[pi] = p;
        nv += 1;
        for (int k = 0; k < ne; k++) {
            if (nf < EPA_MAX_FACES) {
                if (make_epa_face(verts, e_u[k], e_v[k], pi, f_i0, f_i1, f_i2, f_n, f_d, nf)) {
                    f_alive[nf] = 1;
                    nf += 1;
                }
            }
        }
    }

    best = -1;
    double best_d = 1.0e30;
    for (int f = 0; f < nf; f++) {
        if (f_alive[f] && f_d[f] < best_d) {
            best_d = f_d[f];
            best = f;
        }
    }
    if (best >= 0) {
        er.ok = 1;
        er.depth = best_d;
        er.normal = f_n[best];
        er.cp = epa_witness_point(verts, f_i0[best], f_i1[best], f_i2[best], f_n[best], best_d);
    }
    return er;
}

typedef struct {
    int a, b; /* b == -1 for arena wall */
    Vec3 cp;
    Vec3 n;   /* normal pointing from b to a (pushing a along +n, b along -n) */
    Vec3 t1;
    Vec3 t2;
    double kn, kt1, kt2;
    double bias;
    double jn, jt1, jt2;
} Contact;

static Vec3 mul_inv_i(const World *w, int i, Vec3 v) {
    return (Vec3){
        w->ii00[i] * v.x + w->ii01[i] * v.y + w->ii02[i] * v.z,
        w->ii01[i] * v.x + w->ii11[i] * v.y + w->ii12[i] * v.z,
        w->ii02[i] * v.x + w->ii12[i] * v.y + w->ii22[i] * v.z
    };
}

static double eff_mass_axis(const ShapeTable *st, const World *w, int a, int b, Vec3 ra, Vec3 rb, Vec3 axis) {
    double k = st->inv_m[a];
    Vec3 rxa = v3_cross(ra, axis);
    k += v3_dot(rxa, mul_inv_i(w, a, rxa));
    if (b >= 0) {
        k += st->inv_m[b];
        Vec3 rxb = v3_cross(rb, axis);
        k += v3_dot(rxb, mul_inv_i(w, b, rxb));
    }
    return k > 1.0e-12 ? (1.0 / k) : 0.0;
}

static void add_contact(
    const ShapeTable *st, const World *w,
    Contact *cs, int *nc,
    int a, int b, Vec3 cp, Vec3 n, double depth
) {
    if (*nc >= MAX_CONTACTS) return;
    if (depth <= 0.0) return;
    Contact *c = &cs[*nc];
    c->a = a;
    c->b = b;
    c->cp = cp;
    c->n = n;

    Vec3 ref = (abs_f(n.x) < 0.8) ? (Vec3){1.0, 0.0, 0.0} : (Vec3){0.0, 1.0, 0.0};
    Vec3 t1 = v3_cross(n, ref);
    double t1l = sqrt(v3_dot(t1, t1));
    t1 = t1l > 1.0e-12 ? v3_scale(t1, 1.0 / t1l) : (Vec3){0.0, 0.0, 1.0};
    Vec3 t2 = v3_cross(n, t1);
    c->t1 = t1;
    c->t2 = t2;

    Vec3 ra = {cp.x - w->px[a], cp.y - w->py[a], cp.z - w->pz[a]};
    Vec3 rb = (b >= 0) ? (Vec3){cp.x - w->px[b], cp.y - w->py[b], cp.z - w->pz[b]} : (Vec3){0.0, 0.0, 0.0};

    c->kn = eff_mass_axis(st, w, a, b, ra, rb, n);
    c->kt1 = eff_mass_axis(st, w, a, b, ra, rb, t1);
    c->kt2 = eff_mass_axis(st, w, a, b, ra, rb, t2);

    Vec3 va = v3_add((Vec3){w->vx[a], w->vy[a], w->vz[a]}, v3_cross((Vec3){w->wx[a], w->wy[a], w->wz[a]}, ra));
    Vec3 vb = (b >= 0)
        ? v3_add((Vec3){w->vx[b], w->vy[b], w->vz[b]}, v3_cross((Vec3){w->wx[b], w->wy[b], w->wz[b]}, rb))
        : (Vec3){0.0, 0.0, 0.0};
    double vn = v3_dot(v3_sub(va, vb), n);
    double slop_pen = depth - SLOP;
    double baum = (slop_pen > 0.0) ? (BAUMGARTE * INV_DT * slop_pen) : 0.0;
    double rest = (vn < (0.0 - REST_THRESH)) ? ((0.0 - RESTITUTION) * vn) : 0.0;
    c->bias = baum + rest;
    c->jn = 0.0;
    c->jt1 = 0.0;
    c->jt2 = 0.0;
    *nc += 1;
}

static void step_world(const ShapeTable *st, World *w, int step_idx) {
    double shake_x = 4.2 * wave_fn((double)step_idx * 0.025);
    double shake_z = 3.6 * wave_fn((double)step_idx * 0.019 + 0.25);

    /* 1. Integrate velocities */
    for (int i = 0; i < N_BODIES; i++) {
        w->vx[i] = (w->vx[i] + shake_x * DT) * LIN_DAMP;
        w->vy[i] = (w->vy[i] - GRAV * DT) * LIN_DAMP;
        w->vz[i] = (w->vz[i] + shake_z * DT) * LIN_DAMP;
        w->wx[i] = w->wx[i] * ANG_DAMP;
        w->wy[i] = w->wy[i] * ANG_DAMP;
        w->wz[i] = w->wz[i] * ANG_DAMP;
    }

    update_transforms(st, w);

    /* 2. Broadphase + GJK + EPA body-body collisions */
    Contact contacts[MAX_CONTACTS];
    int nc = 0;
    for (int i = 0; i < N_BODIES; i++) {
        for (int j = i + 1; j < N_BODIES; j++) {
            double dx = w->px[i] - w->px[j];
            double dy = w->py[i] - w->py[j];
            double dz = w->pz[i] - w->pz[j];
            double rsum = st->bound_r[i] + st->bound_r[j];
            if (dx * dx + dy * dy + dz * dz <= rsum * rsum) {
                w->broad_pairs += 1;
                GjkResult gjk = run_gjk(st, w, i, j);
                w->gjk_iters += gjk.iters;
                if (gjk.hit) {
                    w->gjk_hits += 1;
                    EpaResult epa = run_epa(st, w, i, j, &gjk);
                    w->epa_iters += epa.iters;
                    if (epa.ok && epa.depth > 1.0e-6) {
                        /* EPA normal points outward from Minkowski A-B, so separating A from B moves A along +n */
                        Vec3 n = epa.normal;
                        if (v3_dot(n, (Vec3){dx, dy, dz}) < 0.0) n = v3_neg(n);
                        add_contact(st, w, contacts, &nc, i, j, epa.cp, n, epa.depth);
                    }
                }
            }
        }
    }

    /* 3. Body vs 6 arena walls (deepest vertex per plane) */
    for (int i = 0; i < N_BODIES; i++) {
        int off = st->v_off[i];
        int cnt = st->v_cnt[i];
        int b_y0 = -1, b_y1 = -1, b_x0 = -1, b_x1 = -1, b_z0 = -1, b_z1 = -1;
        double d_y0 = 0.0, d_y1 = 0.0, d_x0 = 0.0, d_x1 = 0.0, d_z0 = 0.0, d_z1 = 0.0;
        for (int k = 0; k < cnt; k++) {
            int vi = off + k;
            double vx = w->wv_x[vi], vy = w->wv_y[vi], vz = w->wv_z[vi];
            if (0.0 - vy > d_y0) { d_y0 = 0.0 - vy; b_y0 = vi; }
            if (vy - ARENA_Y > d_y1) { d_y1 = vy - ARENA_Y; b_y1 = vi; }
            if ((0.0 - ARENA_XY) - vx > d_x0) { d_x0 = (0.0 - ARENA_XY) - vx; b_x0 = vi; }
            if (vx - ARENA_XY > d_x1) { d_x1 = vx - ARENA_XY; b_x1 = vi; }
            if ((0.0 - ARENA_XY) - vz > d_z0) { d_z0 = (0.0 - ARENA_XY) - vz; b_z0 = vi; }
            if (vz - ARENA_XY > d_z1) { d_z1 = vz - ARENA_XY; b_z1 = vi; }
        }
        if (b_y0 >= 0) add_contact(st, w, contacts, &nc, i, -1, (Vec3){w->wv_x[b_y0], 0.0, w->wv_z[b_y0]}, (Vec3){0.0, 1.0, 0.0}, d_y0);
        if (b_y1 >= 0) add_contact(st, w, contacts, &nc, i, -1, (Vec3){w->wv_x[b_y1], ARENA_Y, w->wv_z[b_y1]}, (Vec3){0.0, -1.0, 0.0}, d_y1);
        if (b_x0 >= 0) add_contact(st, w, contacts, &nc, i, -1, (Vec3){0.0 - ARENA_XY, w->wv_y[b_x0], w->wv_z[b_x0]}, (Vec3){1.0, 0.0, 0.0}, d_x0);
        if (b_x1 >= 0) add_contact(st, w, contacts, &nc, i, -1, (Vec3){ARENA_XY, w->wv_y[b_x1], w->wv_z[b_x1]}, (Vec3){-1.0, 0.0, 0.0}, d_x1);
        if (b_z0 >= 0) add_contact(st, w, contacts, &nc, i, -1, (Vec3){w->wv_x[b_z0], w->wv_y[b_z0], 0.0 - ARENA_XY}, (Vec3){0.0, 0.0, 1.0}, d_z0);
        if (b_z1 >= 0) add_contact(st, w, contacts, &nc, i, -1, (Vec3){w->wv_x[b_z1], w->wv_y[b_z1], ARENA_XY}, (Vec3){0.0, 0.0, -1.0}, d_z1);
    }

    /* 4. Sequential impulse solver */
    for (int it = 0; it < SOLVER_ITERS; it++) {
        for (int ci = 0; ci < nc; ci++) {
            Contact *c = &contacts[ci];
            int a = c->a, b = c->b;
            Vec3 ra = {c->cp.x - w->px[a], c->cp.y - w->py[a], c->cp.z - w->pz[a]};
            Vec3 rb = (b >= 0) ? (Vec3){c->cp.x - w->px[b], c->cp.y - w->py[b], c->cp.z - w->pz[b]} : (Vec3){0.0, 0.0, 0.0};

            Vec3 va = v3_add((Vec3){w->vx[a], w->vy[a], w->vz[a]}, v3_cross((Vec3){w->wx[a], w->wy[a], w->wz[a]}, ra));
            Vec3 vb = (b >= 0)
                ? v3_add((Vec3){w->vx[b], w->vy[b], w->vz[b]}, v3_cross((Vec3){w->wx[b], w->wy[b], w->wz[b]}, rb))
                : (Vec3){0.0, 0.0, 0.0};
            double vn = v3_dot(v3_sub(va, vb), c->n);
            double jn_old = c->jn;
            double jn_new = jn_old + c->kn * (c->bias - vn);
            if (jn_new < 0.0) jn_new = 0.0;
            double djn = jn_new - jn_old;
            c->jn = jn_new;

            Vec3 imp = v3_scale(c->n, djn);
            double ima = st->inv_m[a];
            w->vx[a] += ima * imp.x;
            w->vy[a] += ima * imp.y;
            w->vz[a] += ima * imp.z;
            Vec3 dwa = mul_inv_i(w, a, v3_cross(ra, imp));
            w->wx[a] += dwa.x;
            w->wy[a] += dwa.y;
            w->wz[a] += dwa.z;
            if (b >= 0) {
                double imb = st->inv_m[b];
                w->vx[b] -= imb * imp.x;
                w->vy[b] -= imb * imp.y;
                w->vz[b] -= imb * imp.z;
                Vec3 dwb = mul_inv_i(w, b, v3_cross(rb, imp));
                w->wx[b] -= dwb.x;
                w->wy[b] -= dwb.y;
                w->wz[b] -= dwb.z;
            }

            /* Friction tangent 1 */
            double max_f = MU * c->jn;
            va = v3_add((Vec3){w->vx[a], w->vy[a], w->vz[a]}, v3_cross((Vec3){w->wx[a], w->wy[a], w->wz[a]}, ra));
            vb = (b >= 0)
                ? v3_add((Vec3){w->vx[b], w->vy[b], w->vz[b]}, v3_cross((Vec3){w->wx[b], w->wy[b], w->wz[b]}, rb))
                : (Vec3){0.0, 0.0, 0.0};
            double vt1 = v3_dot(v3_sub(va, vb), c->t1);
            double jt1_old = c->jt1;
            double jt1_new = clamp_f(jt1_old - c->kt1 * vt1, 0.0 - max_f, max_f);
            double djt1 = jt1_new - jt1_old;
            c->jt1 = jt1_new;
            Vec3 f1 = v3_scale(c->t1, djt1);
            w->vx[a] += ima * f1.x;
            w->vy[a] += ima * f1.y;
            w->vz[a] += ima * f1.z;
            Vec3 dw1a = mul_inv_i(w, a, v3_cross(ra, f1));
            w->wx[a] += dw1a.x;
            w->wy[a] += dw1a.y;
            w->wz[a] += dw1a.z;
            if (b >= 0) {
                double imb = st->inv_m[b];
                w->vx[b] -= imb * f1.x;
                w->vy[b] -= imb * f1.y;
                w->vz[b] -= imb * f1.z;
                Vec3 dw1b = mul_inv_i(w, b, v3_cross(rb, f1));
                w->wx[b] -= dw1b.x;
                w->wy[b] -= dw1b.y;
                w->wz[b] -= dw1b.z;
            }

            /* Friction tangent 2 */
            va = v3_add((Vec3){w->vx[a], w->vy[a], w->vz[a]}, v3_cross((Vec3){w->wx[a], w->wy[a], w->wz[a]}, ra));
            vb = (b >= 0)
                ? v3_add((Vec3){w->vx[b], w->vy[b], w->vz[b]}, v3_cross((Vec3){w->wx[b], w->wy[b], w->wz[b]}, rb))
                : (Vec3){0.0, 0.0, 0.0};
            double vt2 = v3_dot(v3_sub(va, vb), c->t2);
            double jt2_old = c->jt2;
            double jt2_new = clamp_f(jt2_old - c->kt2 * vt2, 0.0 - max_f, max_f);
            double djt2 = jt2_new - jt2_old;
            c->jt2 = jt2_new;
            Vec3 f2 = v3_scale(c->t2, djt2);
            w->vx[a] += ima * f2.x;
            w->vy[a] += ima * f2.y;
            w->vz[a] += ima * f2.z;
            Vec3 dw2a = mul_inv_i(w, a, v3_cross(ra, f2));
            w->wx[a] += dw2a.x;
            w->wy[a] += dw2a.y;
            w->wz[a] += dw2a.z;
            if (b >= 0) {
                double imb = st->inv_m[b];
                w->vx[b] -= imb * f2.x;
                w->vy[b] -= imb * f2.y;
                w->vz[b] -= imb * f2.z;
                Vec3 dw2b = mul_inv_i(w, b, v3_cross(rb, f2));
                w->wx[b] -= dw2b.x;
                w->wy[b] -= dw2b.y;
                w->wz[b] -= dw2b.z;
            }
        }
    }

    for (int ci = 0; ci < nc; ci++) {
        w->tot_imp += contacts[ci].jn;
    }
    w->total_contacts += nc;

    /* 5. Integrate positions & orientations (quaternion) */
    for (int i = 0; i < N_BODIES; i++) {
        w->px[i] += w->vx[i] * DT;
        w->py[i] += w->vy[i] * DT;
        w->pz[i] += w->vz[i] * DT;

        double qx = w->qx[i], qy = w->qy[i], qz = w->qz[i], qw = w->qw[i];
        double wx = w->wx[i], wy = w->wy[i], wz = w->wz[i];
        double dqx = 0.5 * DT * (wx * qw + wy * qz - wz * qy);
        double dqy = 0.5 * DT * (wy * qw + wz * qx - wx * qz);
        double dqz = 0.5 * DT * (wz * qw + wx * qy - wy * qx);
        double dqw = 0.5 * DT * (0.0 - wx * qx - wy * qy - wz * qz);
        double nqx = qx + dqx, nqy = qy + dqy, nqz = qz + dqz, nqw = qw + dqw;
        double qlen = sqrt(nqx * nqx + nqy * nqy + nqz * nqz + nqw * nqw);
        if (qlen > 1.0e-12) {
            w->qx[i] = nqx / qlen;
            w->qy[i] = nqy / qlen;
            w->qz[i] = nqz / qlen;
            w->qw[i] = nqw / qlen;
        }
    }
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) return 0;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) return 0;
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) return v;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = BASE_STEPS * scale;

    ShapeTable st;
    World w;
    init_world(&st, &w);
    for (int s = 0; s < steps; s++) {
        step_world(&st, &w, s);
    }

    uint64_t h = 14695981039346656037ULL;
    double ke = 0.0;
    int finite_ok = 1;
    for (int i = 0; i < N_BODIES; i++) {
        if (!isfinite(w.px[i]) || !isfinite(w.py[i]) || !isfinite(w.pz[i]) ||
            !isfinite(w.vx[i]) || !isfinite(w.vy[i]) || !isfinite(w.vz[i]) ||
            !isfinite(w.qw[i])) {
            finite_ok = 0;
        }
        double m = 1.0 / st.inv_m[i];
        double v2 = w.vx[i] * w.vx[i] + w.vy[i] * w.vy[i] + w.vz[i] * w.vz[i];
        double w2 = w.wx[i] * w.wx[i] + w.wy[i] * w.wy[i] + w.wz[i] * w.wz[i];
        ke += 0.5 * m * v2 + 0.5 * (1.0 / st.inv_iy[i]) * w2;
        h = fnv64_i64(h, round_i64(w.px[i] * 100000.0));
        h = fnv64_i64(h, round_i64(w.py[i] * 100000.0));
        h = fnv64_i64(h, round_i64(w.pz[i] * 100000.0));
        h = fnv64_i64(h, round_i64(w.qx[i] * 10000.0));
        h = fnv64_i64(h, round_i64(w.qy[i] * 10000.0));
        h = fnv64_i64(h, round_i64(w.qz[i] * 10000.0));
        h = fnv64_i64(h, round_i64(w.qw[i] * 10000.0));
    }

    int64_t imp_e4 = round_i64(w.tot_imp * 10000.0);
    int64_t ke_e4 = round_i64(ke * 10000.0);
    h = fnv64_i64(h, w.broad_pairs);
    h = fnv64_i64(h, w.gjk_hits);
    h = fnv64_i64(h, w.gjk_iters);
    h = fnv64_i64(h, w.epa_iters);
    h = fnv64_i64(h, w.total_contacts);
    h = fnv64_i64(h, imp_e4);
    h = fnv64_i64(h, ke_e4);

    int ok = finite_ok && w.broad_pairs > 0 && w.gjk_hits > 0 && w.epa_iters > 0 &&
             w.total_contacts > 0 && imp_e4 > 0 && ke_e4 >= 0;

    printf("sim_rigid_body_gjk_epa scale=%d bodies=%d steps=%d broad=%lld gjk_hits=%lld gjk_iters=%lld epa_iters=%lld contacts=%lld imp_e4=%lld ke_e4=%lld ok=%d checksum=%016llx\n",
           scale, N_BODIES, steps,
           (long long)w.broad_pairs, (long long)w.gjk_hits, (long long)w.gjk_iters,
           (long long)w.epa_iters, (long long)w.total_contacts,
           (long long)imp_e4, (long long)ke_e4, ok, (unsigned long long)h);
    return ok ? 0 : 1;
}
