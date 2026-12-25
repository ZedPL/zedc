// 3D Rigid-Body Physics Engine with Convex Polyhedron GJK Intersection,
// EPA Penetration-Depth Solver, and Sequential-Impulse Contact Resolution (C99 Reference).

#include <stdint.h>
#include <stdio.h>

#define N_BODIES 48
#define BASE_STEPS 100
#define SOLVER_ITERS 8
#define MAX_CONTACTS 512
#define MAX_GJK_ITERS 24
#define MAX_EPA_ITERS 20
#define MAX_EPA_VERTS 48
#define MAX_EPA_FACES 96
#define MAX_EPA_EDGES 64
#define MAX_VERTS_TOTAL 384

#define ARENA_HALF 2.4
#define GRAV_Y (-9.81)
#define DT 0.01
#define BAUMGARTE 0.2
#define SLOP 0.005
#define RESTITUTION 0.25
#define MU 0.4
#define LIN_DAMP 0.999
#define ANG_DAMP 0.998
#define EPA_TOL 1.0e-4

typedef struct {
    double x, y, z;
} V3;

typedef struct {
    V3 s, a, b;
} Sup;

typedef struct {
    int n;
    Sup a, b, c, d;
} Simplex;

typedef struct {
    int hit;
    Simplex s;
} GjkRes;

typedef struct {
    int ok;
    V3 n, p;
    double depth;
    int iters;
} EpaRes;

typedef struct {
    int v_off[N_BODIES];
    int v_cnt[N_BODIES];
    double verts[MAX_VERTS_TOTAL * 3];
    double inv_m[N_BODIES];
    double ix[N_BODIES], iy[N_BODIES], iz[N_BODIES];
    double rad[N_BODIES];
} BodyGeom;

typedef struct {
    double bf[N_BODIES * 22];
    int ci[MAX_CONTACTS * 2];
    double cf[MAX_CONTACTS * 23];
    int c_cnt;
    double ev[MAX_EPA_VERTS * 9];
    double ef[MAX_EPA_FACES * 4];
    int efi[MAX_EPA_FACES * 4];
    int eh[MAX_EPA_EDGES * 2];
    int64_t total_pairs;
    int64_t total_gjk_hits;
    int64_t total_epa_iters;
    int64_t total_contacts;
} SimState;

static double abs_f64(double v) { return (v < 0.0) ? -v : v; }

static double clamp_f64(double v, double lo, double hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static double sqrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double g = (x >= 1.0) ? (x * 0.5) : 1.0;
    for (int k = 0; k < 24; k++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        int64_t nxt = acc * 10 + (int64_t)(s[i] - '0');
        if (nxt > 1000000) return def_val;
        acc = nxt;
    }
    return (acc > 0) ? acc : def_val;
}

static V3 v3(double x, double y, double z) {
    V3 r = {x, y, z};
    return r;
}

static V3 vadd(V3 a, V3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static V3 vsub(V3 a, V3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static V3 vmul(V3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static V3 vneg(V3 a) { return v3(-a.x, -a.y, -a.z); }
static double vdot(V3 a, V3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static V3 vcross(V3 a, V3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static double vlen2(V3 a) { return vdot(a, a); }

static V3 vnorm(V3 a) {
    double l2 = vlen2(a);
    if (l2 <= 1.0e-24) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt_f64(l2);
    return vmul(a, inv);
}

static V3 rot_w(const double *bf, int bo, V3 v) {
    int r = bo + 13;
    return v3(
        bf[r] * v.x + bf[r + 1] * v.y + bf[r + 2] * v.z,
        bf[r + 3] * v.x + bf[r + 4] * v.y + bf[r + 5] * v.z,
        bf[r + 6] * v.x + bf[r + 7] * v.y + bf[r + 8] * v.z
    );
}

static V3 rot_l(const double *bf, int bo, V3 v) {
    int r = bo + 13;
    return v3(
        bf[r] * v.x + bf[r + 3] * v.y + bf[r + 6] * v.z,
        bf[r + 1] * v.x + bf[r + 4] * v.y + bf[r + 7] * v.z,
        bf[r + 2] * v.x + bf[r + 5] * v.y + bf[r + 8] * v.z
    );
}

static V3 inv_i_mul(const BodyGeom *g, const double *bf, int idx, V3 v) {
    int bo = idx * 22;
    V3 vl = rot_l(bf, bo, v);
    V3 vs = v3(vl.x * g->ix[idx], vl.y * g->iy[idx], vl.z * g->iz[idx]);
    return rot_w(bf, bo, vs);
}

static void quat_to_mat(double *bf, int bo, double qw, double qx, double qy, double qz) {
    double xx = qx * qx, yy = qy * qy, zz = qz * qz;
    double xy = qx * qy, xz = qx * qz, yz = qy * qz;
    double wx = qw * qx, wy = qw * qy, wz = qw * qz;
    int r = bo + 13;
    bf[r] = 1.0 - 2.0 * (yy + zz);
    bf[r + 1] = 2.0 * (xy - wz);
    bf[r + 2] = 2.0 * (xz + wy);
    bf[r + 3] = 2.0 * (xy + wz);
    bf[r + 4] = 1.0 - 2.0 * (xx + zz);
    bf[r + 5] = 2.0 * (yz - wx);
    bf[r + 6] = 2.0 * (xz - wy);
    bf[r + 7] = 2.0 * (yz + wx);
    bf[r + 8] = 1.0 - 2.0 * (xx + yy);
}

static void set_v(double *verts, int idx, double x, double y, double z) {
    verts[idx * 3] = x;
    verts[idx * 3 + 1] = y;
    verts[idx * 3 + 2] = z;
}

static void init_scene(BodyGeom *g, SimState *st) {
    int v_cur = 0;
    for (int i = 0; i < N_BODIES; i++) {
        int gx = i % 4;
        int gz = (i / 4) % 3;
        int gy = i / 12;
        double r1 = (double)((i * 37 + 13) % 100) * 0.01;
        double r2 = (double)((i * 53 + 29) % 100) * 0.01;
        double r3 = (double)((i * 71 + 41) % 100) * 0.01;
        double hx = 0.28 + r1 * 0.14;
        double hy = 0.24 + r2 * 0.14;
        double hz = 0.26 + r3 * 0.14;
        int shape = i % 3;
        g->v_off[i] = v_cur;
        int cnt = 0;
        if (shape == 0) {
            cnt = 8;
            for (int k = 0; k < 8; k++) {
                double sx = (k & 1) ? hx : -hx;
                double sy = (k & 2) ? hy : -hy;
                double sz = (k & 4) ? hz : -hz;
                set_v(g->verts, v_cur + k, sx, sy, sz);
            }
        } else if (shape == 1) {
            cnt = 6;
            double ox = hx * 1.25, oy = hy * 1.25, oz = hz * 1.25;
            set_v(g->verts, v_cur + 0, ox, 0.0, 0.0);
            set_v(g->verts, v_cur + 1, -ox, 0.0, 0.0);
            set_v(g->verts, v_cur + 2, 0.0, oy, 0.0);
            set_v(g->verts, v_cur + 3, 0.0, -oy, 0.0);
            set_v(g->verts, v_cur + 4, 0.0, 0.0, oz);
            set_v(g->verts, v_cur + 5, 0.0, 0.0, -oz);
        } else {
            cnt = 4;
            double tx = hx * 1.15, ty = hy * 1.15, tz = hz * 1.15;
            set_v(g->verts, v_cur + 0, tx, ty, tz);
            set_v(g->verts, v_cur + 1, tx, -ty, -tz);
            set_v(g->verts, v_cur + 2, -tx, ty, -tz);
            set_v(g->verts, v_cur + 3, -tx, -ty, tz);
        }
        g->v_cnt[i] = cnt;
        v_cur += cnt;
        g->rad[i] = 1.25 * sqrt_f64(hx * hx + hy * hy + hz * hz);
        double vol = 8.0 * hx * hy * hz * (shape == 0 ? 1.0 : (shape == 1 ? 0.45 : 0.4));
        double m = vol * 2.5;
        g->inv_m[i] = 1.0 / m;
        g->ix[i] = 1.0 / (m * (hy * hy + hz * hz) / 3.0);
        g->iy[i] = 1.0 / (m * (hx * hx + hz * hz) / 3.0);
        g->iz[i] = 1.0 / (m * (hx * hx + hy * hy) / 3.0);
        int bo = i * 22;
        st->bf[bo] = -1.5 + (double)gx * 1.0 + (r1 - 0.5) * 0.22;
        st->bf[bo + 1] = 0.45 + (double)gy * 0.72 + (r2 - 0.5) * 0.10;
        st->bf[bo + 2] = -1.0 + (double)gz * 1.0 + (r3 - 0.5) * 0.22;
        double qw = 1.0;
        double qx = (r1 - 0.5) * 0.8;
        double qy = (r2 - 0.5) * 0.8;
        double qz = (r3 - 0.5) * 0.8;
        double qinv = 1.0 / sqrt_f64(qw * qw + qx * qx + qy * qy + qz * qz);
        qw *= qinv; qx *= qinv; qy *= qinv; qz *= qinv;
        st->bf[bo + 3] = qw;
        st->bf[bo + 4] = qx;
        st->bf[bo + 5] = qy;
        st->bf[bo + 6] = qz;
        st->bf[bo + 7] = (r2 - 0.5) * 2.4;
        st->bf[bo + 8] = (r3 - 0.5) * 1.0;
        st->bf[bo + 9] = (r1 - 0.5) * 2.4;
        st->bf[bo + 10] = (r3 - 0.5) * 3.0;
        st->bf[bo + 11] = (r1 - 0.5) * 3.0;
        st->bf[bo + 12] = (r2 - 0.5) * 3.0;
        quat_to_mat(st->bf, bo, qw, qx, qy, qz);
    }
    st->c_cnt = 0;
    st->total_pairs = 0;
    st->total_gjk_hits = 0;
    st->total_epa_iters = 0;
    st->total_contacts = 0;
}

static V3 support_body(const BodyGeom *g, const double *bf, int idx, V3 dir) {
    int bo = idx * 22;
    V3 ldir = rot_l(bf, bo, dir);
    int off = g->v_off[idx];
    int cnt = g->v_cnt[idx];
    int best_o = off * 3;
    double best_d = g->verts[best_o] * ldir.x + g->verts[best_o + 1] * ldir.y
                    + g->verts[best_o + 2] * ldir.z;
    for (int k = 1; k < cnt; k++) {
        int o = (off + k) * 3;
        double d = g->verts[o] * ldir.x + g->verts[o + 1] * ldir.y + g->verts[o + 2] * ldir.z;
        if (d > best_d) {
            best_d = d;
            best_o = o;
        }
    }
    V3 lv = v3(g->verts[best_o], g->verts[best_o + 1], g->verts[best_o + 2]);
    return vadd(v3(bf[bo], bf[bo + 1], bf[bo + 2]), rot_w(bf, bo, lv));
}

static Sup support_ab(const BodyGeom *g, const double *bf, int a, int b, V3 dir) {
    V3 pa = support_body(g, bf, a, dir);
    V3 pb = support_body(g, bf, b, vneg(dir));
    Sup r = {vsub(pa, pb), pa, pb};
    return r;
}

static void gjk_line(Simplex *s, V3 *dir) {
    V3 ab = vsub(s->b.s, s->a.s);
    V3 ao = vneg(s->a.s);
    if (vdot(ab, ao) > 0.0) {
        *dir = vcross(vcross(ab, ao), ab);
    } else {
        s->n = 1;
        *dir = ao;
    }
}

static void gjk_tri(Simplex *s, V3 *dir) {
    V3 ab = vsub(s->b.s, s->a.s);
    V3 ac = vsub(s->c.s, s->a.s);
    V3 ao = vneg(s->a.s);
    V3 abc = vcross(ab, ac);
    if (vdot(vcross(abc, ac), ao) > 0.0) {
        if (vdot(ac, ao) > 0.0) {
            s->b = s->c;
            s->n = 2;
            *dir = vcross(vcross(ac, ao), ac);
        } else {
            s->n = 2;
            gjk_line(s, dir);
        }
    } else if (vdot(vcross(ab, abc), ao) > 0.0) {
        s->n = 2;
        gjk_line(s, dir);
    } else if (vdot(abc, ao) > 0.0) {
        *dir = abc;
    } else {
        Sup tmp = s->b;
        s->b = s->c;
        s->c = tmp;
        *dir = vneg(abc);
    }
}

static int gjk_tet(Simplex *s, V3 *dir) {
    V3 ab = vsub(s->b.s, s->a.s);
    V3 ac = vsub(s->c.s, s->a.s);
    V3 ad = vsub(s->d.s, s->a.s);
    V3 ao = vneg(s->a.s);
    if (vdot(vcross(ab, ac), ao) > 0.0) {
        s->n = 3;
        gjk_tri(s, dir);
        return 0;
    }
    if (vdot(vcross(ac, ad), ao) > 0.0) {
        s->b = s->c;
        s->c = s->d;
        s->n = 3;
        gjk_tri(s, dir);
        return 0;
    }
    if (vdot(vcross(ad, ab), ao) > 0.0) {
        s->c = s->b;
        s->b = s->d;
        s->n = 3;
        gjk_tri(s, dir);
        return 0;
    }
    return 1;
}

static GjkRes gjk_intersect(const BodyGeom *g, const double *bf, int ia, int ib) {
    GjkRes res;
    res.hit = 0;
    int boa = ia * 22, bob = ib * 22;
    V3 dir = v3(bf[bob] - bf[boa], bf[bob + 1] - bf[boa + 1], bf[bob + 2] - bf[boa + 2]);
    if (vlen2(dir) < 1.0e-18) dir = v3(1.0, 0.0, 0.0);
    Sup s0 = support_ab(g, bf, ia, ib, dir);
    if (vdot(s0.s, dir) <= 0.0) return res;
    res.s.n = 1;
    res.s.a = s0;
    dir = vneg(s0.s);
    for (int it = 0; it < MAX_GJK_ITERS; it++) {
        if (vlen2(dir) < 1.0e-18) return res;
        Sup sn = support_ab(g, bf, ia, ib, dir);
        if (vdot(sn.s, dir) <= 0.0) return res;
        res.s.d = res.s.c;
        res.s.c = res.s.b;
        res.s.b = res.s.a;
        res.s.a = sn;
        res.s.n += 1;
        if (res.s.n == 2) {
            gjk_line(&res.s, &dir);
        } else if (res.s.n == 3) {
            gjk_tri(&res.s, &dir);
        } else {
            if (gjk_tet(&res.s, &dir)) {
                res.hit = 1;
                return res;
            }
        }
    }
    return res;
}

static void epa_set_v(double *ev, int idx, Sup p) {
    int o = idx * 9;
    ev[o] = p.s.x; ev[o + 1] = p.s.y; ev[o + 2] = p.s.z;
    ev[o + 3] = p.a.x; ev[o + 4] = p.a.y; ev[o + 5] = p.a.z;
    ev[o + 6] = p.b.x; ev[o + 7] = p.b.y; ev[o + 8] = p.b.z;
}

static V3 epa_vs(const double *ev, int idx) {
    int o = idx * 9;
    return v3(ev[o], ev[o + 1], ev[o + 2]);
}

static int epa_add_face(SimState *st, int nf, int i0, int i1, int i2) {
    if (nf >= MAX_EPA_FACES) return nf;
    V3 v0 = epa_vs(st->ev, i0);
    V3 v1 = epa_vs(st->ev, i1);
    V3 v2 = epa_vs(st->ev, i2);
    V3 cr = vcross(vsub(v1, v0), vsub(v2, v0));
    double l2 = vlen2(cr);
    if (l2 <= 1.0e-22) return nf;
    V3 n = vmul(cr, 1.0 / sqrt_f64(l2));
    double d = vdot(n, v0);
    if (d < 0.0) {
        int t = i1; i1 = i2; i2 = t;
        n = vneg(n);
        d = -d;
    }
    int fo = nf * 4;
    st->ef[fo] = n.x; st->ef[fo + 1] = n.y; st->ef[fo + 2] = n.z; st->ef[fo + 3] = d;
    st->efi[fo] = i0; st->efi[fo + 1] = i1; st->efi[fo + 2] = i2; st->efi[fo + 3] = 1;
    return nf + 1;
}

static int epa_add_edge(int *eh, int ne, int u, int v) {
    for (int k = 0; k < ne; k++) {
        if (eh[k * 2] == v && eh[k * 2 + 1] == u) {
            eh[k * 2] = eh[(ne - 1) * 2];
            eh[k * 2 + 1] = eh[(ne - 1) * 2 + 1];
            return ne - 1;
        }
    }
    if (ne < MAX_EPA_EDGES) {
        eh[ne * 2] = u;
        eh[ne * 2 + 1] = v;
        return ne + 1;
    }
    return ne;
}

static EpaRes epa_solve(const BodyGeom *g, SimState *st, int ia, int ib, Simplex s) {
    EpaRes out;
    out.ok = 0;
    out.iters = 0;
    epa_set_v(st->ev, 0, s.a);
    epa_set_v(st->ev, 1, s.b);
    epa_set_v(st->ev, 2, s.c);
    epa_set_v(st->ev, 3, s.d);
    int nv = 4;
    int nf = 0;
    nf = epa_add_face(st, nf, 0, 1, 2);
    nf = epa_add_face(st, nf, 0, 2, 3);
    nf = epa_add_face(st, nf, 0, 3, 1);
    nf = epa_add_face(st, nf, 1, 3, 2);
    int best_f = -1;
    for (int it = 0; it < MAX_EPA_ITERS; it++) {
        best_f = -1;
        double best_d = 1.0e30;
        for (int f = 0; f < nf; f++) {
            int fo = f * 4;
            if (st->efi[fo + 3] == 1 && st->ef[fo + 3] < best_d) {
                best_d = st->ef[fo + 3];
                best_f = f;
            }
        }
        if (best_f < 0) break;
        out.iters = it + 1;
        int bfo = best_f * 4;
        V3 bn = v3(st->ef[bfo], st->ef[bfo + 1], st->ef[bfo + 2]);
        Sup p = support_ab(g, st->bf, ia, ib, bn);
        double d_new = vdot(p.s, bn);
        if (d_new - best_d < EPA_TOL || nv >= MAX_EPA_VERTS || nf + 16 >= MAX_EPA_FACES) break;
        int ne = 0;
        for (int f = 0; f < nf; f++) {
            int fo = f * 4;
            if (st->efi[fo + 3] == 1) {
                V3 fn = v3(st->ef[fo], st->ef[fo + 1], st->ef[fo + 2]);
                V3 fv0 = epa_vs(st->ev, st->efi[fo]);
                if (vdot(fn, vsub(p.s, fv0)) > 1.0e-9) {
                    st->efi[fo + 3] = 0;
                    int i0 = st->efi[fo], i1 = st->efi[fo + 1], i2 = st->efi[fo + 2];
                    ne = epa_add_edge(st->eh, ne, i0, i1);
                    ne = epa_add_edge(st->eh, ne, i1, i2);
                    ne = epa_add_edge(st->eh, ne, i2, i0);
                }
            }
        }
        epa_set_v(st->ev, nv, p);
        int p_idx = nv;
        nv += 1;
        int nf0 = nf;
        for (int e = 0; e < ne; e++) {
            nf = epa_add_face(st, nf, st->eh[e * 2], st->eh[e * 2 + 1], p_idx);
        }
        if (nf == nf0) break;
    }
    if (best_f < 0) return out;
    int bfo = best_f * 4;
    double depth = st->ef[bfo + 3];
    if (depth <= 1.0e-9) return out;
    V3 n = v3(st->ef[bfo], st->ef[bfo + 1], st->ef[bfo + 2]);
    int i0 = st->efi[bfo], i1 = st->efi[bfo + 1], i2 = st->efi[bfo + 2];
    V3 a0 = epa_vs(st->ev, i0), a1 = epa_vs(st->ev, i1), a2 = epa_vs(st->ev, i2);
    V3 proj = vmul(n, depth);
    V3 e0 = vsub(a1, a0), e1 = vsub(a2, a0), ep = vsub(proj, a0);
    double d00 = vdot(e0, e0), d01 = vdot(e0, e1), d11 = vdot(e1, e1);
    double d20 = vdot(ep, e0), d21 = vdot(ep, e1);
    double denom = d00 * d11 - d01 * d01;
    double bw = 1.0 / 3.0, bv = 1.0 / 3.0;
    if (abs_f64(denom) > 1.0e-18) {
        bv = clamp_f64((d11 * d20 - d01 * d21) / denom, 0.0, 1.0);
        bw = clamp_f64((d00 * d21 - d01 * d20) / denom, 0.0, 1.0 - bv);
    }
    double bu = 1.0 - bv - bw;
    int o0 = i0 * 9, o1 = i1 * 9, o2 = i2 * 9;
    V3 pa = v3(
        bu * st->ev[o0 + 3] + bv * st->ev[o1 + 3] + bw * st->ev[o2 + 3],
        bu * st->ev[o0 + 4] + bv * st->ev[o1 + 4] + bw * st->ev[o2 + 4],
        bu * st->ev[o0 + 5] + bv * st->ev[o1 + 5] + bw * st->ev[o2 + 5]
    );
    V3 pb = v3(
        bu * st->ev[o0 + 6] + bv * st->ev[o1 + 6] + bw * st->ev[o2 + 6],
        bu * st->ev[o0 + 7] + bv * st->ev[o1 + 7] + bw * st->ev[o2 + 7],
        bu * st->ev[o0 + 8] + bv * st->ev[o1 + 8] + bw * st->ev[o2 + 8]
    );
    out.ok = 1;
    out.n = n;
    out.p = vmul(vadd(pa, pb), 0.5);
    out.depth = depth;
    return out;
}

static void add_contact(SimState *st, int a, int b, V3 p, V3 n, double pen) {
    int k = st->c_cnt;
    if (k >= MAX_CONTACTS) return;
    st->ci[k * 2] = a;
    st->ci[k * 2 + 1] = b;
    int o = k * 23;
    st->cf[o] = p.x; st->cf[o + 1] = p.y; st->cf[o + 2] = p.z;
    st->cf[o + 3] = n.x; st->cf[o + 4] = n.y; st->cf[o + 5] = n.z;
    st->cf[o + 6] = pen;
    st->c_cnt = k + 1;
}

static void collide_walls(const BodyGeom *g, SimState *st, int i) {
    V3 pf = support_body(g, st->bf, i, v3(0.0, -1.0, 0.0));
    if (pf.y < 0.0) add_contact(st, i, -1, v3(pf.x, 0.0, pf.z), v3(0.0, -1.0, 0.0), -pf.y);
    V3 pl = support_body(g, st->bf, i, v3(-1.0, 0.0, 0.0));
    if (pl.x < -ARENA_HALF) add_contact(st, i, -1, v3(-ARENA_HALF, pl.y, pl.z), v3(-1.0, 0.0, 0.0), -ARENA_HALF - pl.x);
    V3 pr = support_body(g, st->bf, i, v3(1.0, 0.0, 0.0));
    if (pr.x > ARENA_HALF) add_contact(st, i, -1, v3(ARENA_HALF, pr.y, pr.z), v3(1.0, 0.0, 0.0), pr.x - ARENA_HALF);
    V3 pb = support_body(g, st->bf, i, v3(0.0, 0.0, -1.0));
    if (pb.z < -ARENA_HALF) add_contact(st, i, -1, v3(pb.x, pb.y, -ARENA_HALF), v3(0.0, 0.0, -1.0), -ARENA_HALF - pb.z);
    V3 pfr = support_body(g, st->bf, i, v3(0.0, 0.0, 1.0));
    if (pfr.z > ARENA_HALF) add_contact(st, i, -1, v3(pfr.x, pfr.y, ARENA_HALF), v3(0.0, 0.0, 1.0), pfr.z - ARENA_HALF);
}

static void collide_all(const BodyGeom *g, SimState *st) {
    st->c_cnt = 0;
    for (int i = 0; i < N_BODIES; i++) {
        collide_walls(g, st, i);
    }
    for (int i = 0; i < N_BODIES; i++) {
        int boi = i * 22;
        double xi = st->bf[boi], yi = st->bf[boi + 1], zi = st->bf[boi + 2];
        double ri = g->rad[i];
        for (int j = i + 1; j < N_BODIES; j++) {
            int boj = j * 22;
            double dx = st->bf[boj] - xi;
            double dy = st->bf[boj + 1] - yi;
            double dz = st->bf[boj + 2] - zi;
            double rsum = ri + g->rad[j];
            if (dx * dx + dy * dy + dz * dz <= rsum * rsum) {
                st->total_pairs += 1;
                GjkRes gr = gjk_intersect(g, st->bf, i, j);
                if (gr.hit) {
                    st->total_gjk_hits += 1;
                    EpaRes er = epa_solve(g, st, i, j, gr.s);
                    st->total_epa_iters += er.iters;
                    if (er.ok) {
                        add_contact(st, i, j, er.p, er.n, er.depth);
                    }
                }
            }
        }
    }
    st->total_contacts += st->c_cnt;
}

static double eff_mass_inv(const BodyGeom *g, const double *bf, int a, int b, V3 ra, V3 rb, V3 u) {
    double im = g->inv_m[a];
    V3 rxa = vcross(ra, u);
    double ang = vdot(rxa, inv_i_mul(g, bf, a, rxa));
    if (b >= 0) {
        im += g->inv_m[b];
        V3 rxb = vcross(rb, u);
        ang += vdot(rxb, inv_i_mul(g, bf, b, rxb));
    }
    return im + ang;
}

static void solve_constraints(const BodyGeom *g, SimState *st) {
    int n = st->c_cnt;
    for (int k = 0; k < n; k++) {
        int a = st->ci[k * 2], b = st->ci[k * 2 + 1];
        int o = k * 23;
        V3 p = v3(st->cf[o], st->cf[o + 1], st->cf[o + 2]);
        V3 nv = v3(st->cf[o + 3], st->cf[o + 4], st->cf[o + 5]);
        double pen = st->cf[o + 6];
        V3 ref = (abs_f64(nv.x) < 0.7) ? v3(1.0, 0.0, 0.0) : v3(0.0, 1.0, 0.0);
        V3 t1 = vnorm(vcross(nv, ref));
        V3 t2 = vcross(nv, t1);
        int boa = a * 22;
        V3 ra = vsub(p, v3(st->bf[boa], st->bf[boa + 1], st->bf[boa + 2]));
        V3 va = v3(st->bf[boa + 7], st->bf[boa + 8], st->bf[boa + 9]);
        V3 wa = v3(st->bf[boa + 10], st->bf[boa + 11], st->bf[boa + 12]);
        V3 rb = v3(0.0, 0.0, 0.0);
        V3 vrel = vneg(vadd(va, vcross(wa, ra)));
        if (b >= 0) {
            int bob = b * 22;
            rb = vsub(p, v3(st->bf[bob], st->bf[bob + 1], st->bf[bob + 2]));
            V3 vb = v3(st->bf[bob + 7], st->bf[bob + 8], st->bf[bob + 9]);
            V3 wb = v3(st->bf[bob + 10], st->bf[bob + 11], st->bf[bob + 12]);
            vrel = vadd(vadd(vb, vcross(wb, rb)), vrel);
        }
        double vn0 = vdot(vrel, nv);
        double pen_err = (pen > SLOP) ? (pen - SLOP) : 0.0;
        double rest = (vn0 < -1.0) ? (-RESTITUTION * vn0) : 0.0;
        double bias = (BAUMGARTE / DT) * pen_err + rest;
        double kn = 1.0 / eff_mass_inv(g, st->bf, a, b, ra, rb, nv);
        double kt1 = 1.0 / eff_mass_inv(g, st->bf, a, b, ra, rb, t1);
        double kt2 = 1.0 / eff_mass_inv(g, st->bf, a, b, ra, rb, t2);
        st->cf[o] = t1.x; st->cf[o + 1] = t1.y; st->cf[o + 2] = t1.z;
        st->cf[o + 6] = t2.x; st->cf[o + 7] = t2.y; st->cf[o + 8] = t2.z;
        st->cf[o + 9] = ra.x; st->cf[o + 10] = ra.y; st->cf[o + 11] = ra.z;
        st->cf[o + 12] = rb.x; st->cf[o + 13] = rb.y; st->cf[o + 14] = rb.z;
        st->cf[o + 15] = kn; st->cf[o + 16] = kt1; st->cf[o + 17] = kt2;
        st->cf[o + 18] = bias;
        st->cf[o + 19] = 0.0; st->cf[o + 20] = 0.0; st->cf[o + 21] = 0.0;
    }
    for (int it = 0; it < SOLVER_ITERS; it++) {
        for (int k = 0; k < n; k++) {
            int a = st->ci[k * 2], b = st->ci[k * 2 + 1];
            int o = k * 23;
            V3 t1 = v3(st->cf[o], st->cf[o + 1], st->cf[o + 2]);
            V3 nv = v3(st->cf[o + 3], st->cf[o + 4], st->cf[o + 5]);
            V3 t2 = v3(st->cf[o + 6], st->cf[o + 7], st->cf[o + 8]);
            V3 ra = v3(st->cf[o + 9], st->cf[o + 10], st->cf[o + 11]);
            V3 rb = v3(st->cf[o + 12], st->cf[o + 13], st->cf[o + 14]);
            double kn = st->cf[o + 15], kt1 = st->cf[o + 16], kt2 = st->cf[o + 17];
            double bias = st->cf[o + 18];
            double jn0 = st->cf[o + 19], jt10 = st->cf[o + 20], jt20 = st->cf[o + 21];
            int boa = a * 22;
            V3 va = v3(st->bf[boa + 7], st->bf[boa + 8], st->bf[boa + 9]);
            V3 wa = v3(st->bf[boa + 10], st->bf[boa + 11], st->bf[boa + 12]);
            V3 vb = v3(0.0, 0.0, 0.0), wb = v3(0.0, 0.0, 0.0);
            if (b >= 0) {
                int bob = b * 22;
                vb = v3(st->bf[bob + 7], st->bf[bob + 8], st->bf[bob + 9]);
                wb = v3(st->bf[bob + 10], st->bf[bob + 11], st->bf[bob + 12]);
            }
            V3 vrel = vsub(vadd(vb, vcross(wb, rb)), vadd(va, vcross(wa, ra)));
            double djn = (-vdot(vrel, nv) + bias) * kn;
            double jn1 = (jn0 + djn > 0.0) ? (jn0 + djn) : 0.0;
            double djn_a = jn1 - jn0;
            V3 imp_n = vmul(nv, djn_a);
            va = vsub(va, vmul(imp_n, g->inv_m[a]));
            wa = vsub(wa, inv_i_mul(g, st->bf, a, vcross(ra, imp_n)));
            if (b >= 0) {
                vb = vadd(vb, vmul(imp_n, g->inv_m[b]));
                wb = vadd(wb, inv_i_mul(g, st->bf, b, vcross(rb, imp_n)));
            }
            vrel = vsub(vadd(vb, vcross(wb, rb)), vadd(va, vcross(wa, ra)));
            double maxf = MU * jn1;
            double jt11 = clamp_f64(jt10 - vdot(vrel, t1) * kt1, -maxf, maxf);
            double djt1 = jt11 - jt10;
            double jt21 = clamp_f64(jt20 - vdot(vrel, t2) * kt2, -maxf, maxf);
            double djt2 = jt21 - jt20;
            V3 imp_t = vadd(vmul(t1, djt1), vmul(t2, djt2));
            va = vsub(va, vmul(imp_t, g->inv_m[a]));
            wa = vsub(wa, inv_i_mul(g, st->bf, a, vcross(ra, imp_t)));
            st->bf[boa + 7] = va.x; st->bf[boa + 8] = va.y; st->bf[boa + 9] = va.z;
            st->bf[boa + 10] = wa.x; st->bf[boa + 11] = wa.y; st->bf[boa + 12] = wa.z;
            if (b >= 0) {
                int bob = b * 22;
                vb = vadd(vb, vmul(imp_t, g->inv_m[b]));
                wb = vadd(wb, inv_i_mul(g, st->bf, b, vcross(rb, imp_t)));
                st->bf[bob + 7] = vb.x; st->bf[bob + 8] = vb.y; st->bf[bob + 9] = vb.z;
                st->bf[bob + 10] = wb.x; st->bf[bob + 11] = wb.y; st->bf[bob + 12] = wb.z;
            }
            st->cf[o + 19] = jn1; st->cf[o + 20] = jt11; st->cf[o + 21] = jt21;
        }
    }
}

static void step_sim(const BodyGeom *g, SimState *st) {
    for (int i = 0; i < N_BODIES; i++) {
        int bo = i * 22;
        st->bf[bo + 7] *= LIN_DAMP;
        st->bf[bo + 8] = (st->bf[bo + 8] + GRAV_Y * DT) * LIN_DAMP;
        st->bf[bo + 9] *= LIN_DAMP;
        st->bf[bo + 10] *= ANG_DAMP;
        st->bf[bo + 11] *= ANG_DAMP;
        st->bf[bo + 12] *= ANG_DAMP;
    }
    collide_all(g, st);
    solve_constraints(g, st);
    for (int i = 0; i < N_BODIES; i++) {
        int bo = i * 22;
        st->bf[bo] += st->bf[bo + 7] * DT;
        st->bf[bo + 1] += st->bf[bo + 8] * DT;
        st->bf[bo + 2] += st->bf[bo + 9] * DT;
        double qw = st->bf[bo + 3], qx = st->bf[bo + 4], qy = st->bf[bo + 5], qz = st->bf[bo + 6];
        double wx = st->bf[bo + 10], wy = st->bf[bo + 11], wz = st->bf[bo + 12];
        double hdt = 0.5 * DT;
        double nqw = qw + hdt * (-wx * qx - wy * qy - wz * qz);
        double nqx = qx + hdt * (wx * qw + wy * qz - wz * qy);
        double nqy = qy + hdt * (wy * qw + wz * qx - wx * qz);
        double nqz = qz + hdt * (wz * qw + wx * qy - wy * qx);
        double qinv = 1.0 / sqrt_f64(nqw * nqw + nqx * nqx + nqy * nqy + nqz * nqz);
        nqw *= qinv; nqx *= qinv; nqy *= qinv; nqz *= qinv;
        st->bf[bo + 3] = nqw; st->bf[bo + 4] = nqx; st->bf[bo + 5] = nqy; st->bf[bo + 6] = nqz;
        quat_to_mat(st->bf, bo, nqw, nqx, nqy, nqz);
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = scale * BASE_STEPS;
    BodyGeom geom;
    SimState st;
    init_scene(&geom, &st);
    for (int64_t s = 0; s < steps; s++) {
        step_sim(&geom, &st);
    }
    double ke = 0.0;
    uint64_t pos_h = 14695981039346656037ULL;
    for (int i = 0; i < N_BODIES; i++) {
        int bo = i * 22;
        double m = 1.0 / geom.inv_m[i];
        V3 v = v3(st.bf[bo + 7], st.bf[bo + 8], st.bf[bo + 9]);
        V3 wl = rot_l(st.bf, bo, v3(st.bf[bo + 10], st.bf[bo + 11], st.bf[bo + 12]));
        double rot_ke = 0.5 * (wl.x * wl.x / geom.ix[i] + wl.y * wl.y / geom.iy[i]
                               + wl.z * wl.z / geom.iz[i]);
        ke += 0.5 * m * vlen2(v) + rot_ke;
        pos_h = fnv64_i64(pos_h, round_i64(st.bf[bo] * 1.0e6));
        pos_h = fnv64_i64(pos_h, round_i64(st.bf[bo + 1] * 1.0e6));
        pos_h = fnv64_i64(pos_h, round_i64(st.bf[bo + 2] * 1.0e6));
    }
    printf("sim_rigid_body_gjk_epa_3d scale=%lld bodies=%d steps=%lld iters=%d\n",
           (long long)scale, N_BODIES, (long long)steps, SOLVER_ITERS);
    printf("result ke_e6=%lld pairs=%lld gjk_hits=%lld epa_iters=%lld contacts=%lld pos_checksum=%016llx\n",
           (long long)round_i64(ke * 1.0e6),
           (long long)st.total_pairs,
           (long long)st.total_gjk_hits,
           (long long)st.total_epa_iters,
           (long long)st.total_contacts,
           (unsigned long long)pos_h);
    return 0;
}
