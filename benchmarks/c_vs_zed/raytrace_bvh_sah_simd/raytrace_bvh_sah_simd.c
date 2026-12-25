/*
 * SAH Binned BVH + 4-Ray Packet Traversal + Cook-Torrance Microfacet PBR Shading
 * Reference C99 implementation matching raytrace_bvh_sah_simd.zed bit-for-bit.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_PRIMS 512
#define MAX_NODES 1024
#define PI_F64 3.14159265358979323846

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    int type;       /* 0 = sphere, 1 = triangle */
    Vec3 v0;        /* sphere center / tri a */
    Vec3 v1;        /* sphere (r, r^2, 1/r) / tri e1 */
    Vec3 v2;        /* tri e2 */
    Vec3 norm;      /* tri unit normal */
    Vec3 bmin;
    Vec3 bmax;
    Vec3 cent;
    Vec3 albedo;
    double rough;
    double metal;
} Prim;

typedef struct {
    Prim prims[MAX_PRIMS];
    int count;
    int n_spheres;
    int n_tris;
} Scene;

typedef struct {
    double bb[MAX_NODES * 6];
    int tr[MAX_NODES * 4];
    int prim[MAX_PRIMS];
    int nc;
} Bvh;

typedef struct {
    int ax;
    int bin;
    double cost;
    double cmn;
    double ie;
} Sah;

static inline double mn2(double a, double b) { return a < b ? a : b; }
static inline double mx2(double a, double b) { return a > b ? a : b; }

static inline double sinv(double d) {
    if (d * d < 1.0e-24) {
        return d < 0.0 ? -1.0e12 : 1.0e12;
    }
    return 1.0 / d;
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 va(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vs(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vm(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vd(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 vx(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 vn(Vec3 a) {
    double l = sqrt(vd(a, a));
    return l > 1.0e-15 ? vm(a, 1.0 / l) : v3(0.0, 1.0, 0.0);
}

static inline Aabb ab0(void) {
    Aabb b = {v3(1.0e30, 1.0e30, 1.0e30), v3(-1.0e30, -1.0e30, -1.0e30)};
    return b;
}

static inline Aabb abu(Aabb a, Aabb b) {
    Aabb r = {
        v3(mn2(a.mn.x, b.mn.x), mn2(a.mn.y, b.mn.y), mn2(a.mn.z, b.mn.z)),
        v3(mx2(a.mx.x, b.mx.x), mx2(a.mx.y, b.mx.y), mx2(a.mx.z, b.mx.z))
    };
    return r;
}

static inline double aba(Aabb b) {
    Vec3 d = vs(b.mx, b.mn);
    return 2.0 * (mx2(0.0, d.x) * mx2(0.0, d.y) + mx2(0.0, d.y) * mx2(0.0, d.z) +
                  mx2(0.0, d.z) * mx2(0.0, d.x));
}

static inline uint64_t fnv1a_u32(uint64_t h, int64_t v) {
    uint64_t x = h ^ (uint64_t)(uint32_t)(v & 0xFFFFFFFFLL);
    return x * 1099511628211ULL;
}

static void push_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, const double m[5]) {
    Prim *p = &sc->prims[sc->count++];
    Vec3 e1 = vs(b, a);
    Vec3 e2 = vs(c, a);
    p->type = 1;
    p->v0 = a;
    p->v1 = e1;
    p->v2 = e2;
    p->norm = vn(vx(e1, e2));
    p->bmin = v3(mn2(mn2(a.x, b.x), c.x), mn2(mn2(a.y, b.y), c.y), mn2(mn2(a.z, b.z), c.z));
    p->bmax = v3(mx2(mx2(a.x, b.x), c.x), mx2(mx2(a.y, b.y), c.y), mx2(mx2(a.z, b.z), c.z));
    p->cent = vm(va(p->bmin, p->bmax), 0.5);
    p->albedo = v3(m[0], m[1], m[2]);
    p->rough = m[3];
    p->metal = m[4];
    sc->n_tris++;
}

static void push_sph(Scene *sc, Vec3 c, double rad, const double m[5]) {
    Prim *p = &sc->prims[sc->count++];
    Vec3 rv = v3(rad, rad, rad);
    p->type = 0;
    p->v0 = c;
    p->v1 = v3(rad, rad * rad, 1.0 / rad);
    p->v2 = v3(0.0, 0.0, 0.0);
    p->norm = v3(0.0, 1.0, 0.0);
    p->bmin = vs(c, rv);
    p->bmax = va(c, rv);
    p->cent = vm(va(p->bmin, p->bmax), 0.5);
    p->albedo = v3(m[0], m[1], m[2]);
    p->rough = m[3];
    p->metal = m[4];
    sc->n_spheres++;
}

static inline Vec3 fpt(double x, double z) {
    return v3(x, -1.2 + 0.14 * (x * x - z * z) / (1.0 + 0.12 * (x * x + z * z)), z);
}

static void build_scene(Scene *sc) {
    sc->count = 0;
    sc->n_spheres = 0;
    sc->n_tris = 0;
    static const double m0[5] = {0.82, 0.78, 0.72, 0.35, 0.0};
    static const double m1[5] = {0.14, 0.17, 0.22, 0.18, 0.25};
    for (int k = 0; k < 144; k++) {
        double x0 = -5.4 + (double)(k % 12) * 0.9;
        double z0 = -5.4 + (double)(k / 12) * 0.9;
        const double *mt = (((k % 12) + (k / 12)) & 1) == 0 ? m0 : m1;
        Vec3 p00 = fpt(x0, z0);
        Vec3 p11 = fpt(x0 + 0.9, z0 + 0.9);
        push_tri(sc, p00, p11, fpt(x0 + 0.9, z0), mt);
        push_tri(sc, p00, fpt(x0, z0 + 0.9), p11, mt);
    }
    static const double ox[8] = {1.15, 0.81, 0.0, -0.81, -1.15, -0.81, 0.0, 0.81};
    static const double oz[8] = {-0.4, 0.41, 0.75, 0.41, -0.4, -1.21, -1.55, -1.21};
    static const double mc0[5] = {0.95, 0.76, 0.34, 0.14, 0.95};
    static const double mc1[5] = {0.88, 0.45, 0.30, 0.22, 0.90};
    for (int f = 0; f < 8; f++) {
        Vec3 a = v3(ox[f], 0.55, oz[f]);
        Vec3 b = v3(ox[(f + 1) % 8], 0.55, oz[(f + 1) % 8]);
        const double *mt = (f & 1) == 0 ? mc0 : mc1;
        push_tri(sc, a, v3(0.0, 1.85, -0.4), b, mt);
        push_tri(sc, b, v3(0.0, -0.75, -0.4), a, mt);
    }
    int64_t rng = 987654321LL;
    for (int i = 0; i < 64; i++) {
        int64_t s1 = (rng * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t s2 = (s1 * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t s3 = (s2 * 1103515245LL + 12345LL) & 2147483647LL;
        rng = s3;
        double u1 = (double)((s1 >> 8) & 65535LL) / 65536.0;
        double u2 = (double)((s2 >> 8) & 65535LL) / 65536.0;
        double u3 = (double)((s3 >> 8) & 65535LL) / 65536.0;
        double rn = 1.65 + (double)(i % 4) * 0.72 + u1 * 0.25;
        double rad = 0.16 + u2 * 0.26;
        double cx = ((double)((i * 7) % 16) / 7.5 - 1.0) * rn;
        double cz = ((double)((i * 11) % 16) / 7.5 - 1.0) * rn - 0.35;
        Vec3 c = v3(cx, -0.95 + rad + u3 * 1.85, cz);
        double met = (i % 3 == 0) ? 0.95 : (i % 3 == 1 ? 0.45 : 0.0);
        double mt[5] = {
            0.15 + 0.80 * u1, 0.15 + 0.80 * u2, 0.15 + 0.80 * u3, 0.08 + 0.80 * u1, met
        };
        push_sph(sc, c, rad, mt);
    }
}

static inline double cent_axis(const Prim *p, int ax) {
    return ax == 0 ? p->cent.x : (ax == 1 ? p->cent.y : p->cent.z);
}

static Sah eval_sah(const Scene *sc, const int *pr, int st, int cnt, int ax,
                    double cmn, double cmx, Sah cur) {
    if (cmx - cmn <= 1.0e-9) {
        return cur;
    }
    double ie = 1.0 / (cmx - cmn);
    int bc[8] = {0};
    Aabb bb[8];
    for (int i = 0; i < 8; i++) {
        bb[i] = ab0();
    }
    for (int k = 0; k < cnt; k++) {
        const Prim *p = &sc->prims[pr[st + k]];
        int b0 = (int)((cent_axis(p, ax) - cmn) * ie * 8.0);
        int b = b0 < 0 ? 0 : (b0 >= 8 ? 7 : b0);
        bc[b]++;
        Aabb pb = {p->bmin, p->bmax};
        bb[b] = abu(bb[b], pb);
    }
    int lc[7];
    double la[7];
    int ac = 0;
    Aabb ab = ab0();
    for (int i = 0; i < 7; i++) {
        ac += bc[i];
        ab = abu(ab, bb[i]);
        lc[i] = ac;
        la[i] = ac > 0 ? aba(ab) : 0.0;
    }
    Sah best = cur;
    ac = 0;
    ab = ab0();
    for (int j = 0; j < 7; j++) {
        int i = 7 - j;
        ac += bc[i];
        ab = abu(ab, bb[i]);
        double c = (lc[i - 1] > 0 && ac > 0)
                       ? ((double)lc[i - 1] * la[i - 1] + (double)ac * aba(ab))
                       : 1.0e30;
        if (c < best.cost) {
            best.ax = ax;
            best.bin = i - 1;
            best.cost = c;
            best.cmn = cmn;
            best.ie = ie;
        }
    }
    return best;
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    int n = sc->count;
    for (int i = 0; i < n; i++) {
        bvh->prim[i] = i;
    }
    bvh->nc = 1;
    int stk[192];
    stk[0] = 0;
    stk[1] = 0;
    stk[2] = n;
    int top = 1;
    while (top > 0) {
        top--;
        int nid = stk[top * 3];
        int st = stk[top * 3 + 1];
        int cnt = stk[top * 3 + 2];
        Aabb nb = ab0();
        Aabb cb = ab0();
        for (int k = 0; k < cnt; k++) {
            const Prim *p = &sc->prims[bvh->prim[st + k]];
            Aabb pb = {p->bmin, p->bmax};
            Aabb cp = {p->cent, p->cent};
            nb = abu(nb, pb);
            cb = abu(cb, cp);
        }
        int bo = nid * 6;
        bvh->bb[bo] = nb.mn.x;
        bvh->bb[bo + 1] = nb.mn.y;
        bvh->bb[bo + 2] = nb.mn.z;
        bvh->bb[bo + 3] = nb.mx.x;
        bvh->bb[bo + 4] = nb.mx.y;
        bvh->bb[bo + 5] = nb.mx.z;
        int to = nid * 4;
        if (cnt <= 4) {
            bvh->tr[to] = -1;
            bvh->tr[to + 1] = -1;
            bvh->tr[to + 2] = st;
            bvh->tr[to + 3] = cnt;
        } else {
            Sah s = {-1, 0, 1.0e30, 0.0, 0.0};
            s = eval_sah(sc, bvh->prim, st, cnt, 0, cb.mn.x, cb.mx.x, s);
            s = eval_sah(sc, bvh->prim, st, cnt, 1, cb.mn.y, cb.mx.y, s);
            s = eval_sah(sc, bvh->prim, st, cnt, 2, cb.mn.z, cb.mx.z, s);
            int i = st;
            int j = st + cnt - 1;
            while (i <= j && s.ax >= 0) {
                int pv = bvh->prim[i];
                double x = (cent_axis(&sc->prims[pv], s.ax) - s.cmn) * s.ie * 8.0;
                int b0 = (int)x;
                int b = b0 < 0 ? 0 : (b0 >= 8 ? 7 : b0);
                if (b <= s.bin) {
                    i++;
                } else {
                    bvh->prim[i] = bvh->prim[j];
                    bvh->prim[j] = pv;
                    j--;
                }
            }
            int ln = (s.ax >= 0 && i - st > 0 && i - st < cnt) ? (i - st) : (cnt / 2);
            int lc = bvh->nc;
            int rc = bvh->nc + 1;
            bvh->nc += 2;
            bvh->tr[to] = lc;
            bvh->tr[to + 1] = rc;
            bvh->tr[to + 2] = 0;
            bvh->tr[to + 3] = 0;
            stk[top * 3] = rc;
            stk[top * 3 + 1] = st + ln;
            stk[top * 3 + 2] = cnt - ln;
            stk[(top + 1) * 3] = lc;
            stk[(top + 1) * 3 + 1] = st;
            stk[(top + 1) * 3 + 2] = ln;
            top += 2;
        }
    }
}

static inline double slab1(const double *bb, int nid, Vec3 o, Vec3 inv, double ct) {
    int bo = nid * 6;
    double tx0 = (bb[bo] - o.x) * inv.x;
    double tx1 = (bb[bo + 3] - o.x) * inv.x;
    double ty0 = (bb[bo + 1] - o.y) * inv.y;
    double ty1 = (bb[bo + 4] - o.y) * inv.y;
    double tz0 = (bb[bo + 2] - o.z) * inv.z;
    double tz1 = (bb[bo + 5] - o.z) * inv.z;
    double lo = mx2(mx2(mx2(mn2(tx0, tx1), mn2(ty0, ty1)), mn2(tz0, tz1)), 1.0e-6);
    double hi = mn2(mn2(mx2(tx0, tx1), mx2(ty0, ty1)), mx2(tz0, tz1));
    return (hi >= lo && lo < ct) ? lo : -1.0;
}

static inline int slab4(const double *bb, int nid, Vec3 o, const Vec3 iv[4],
                        const double ts[4], double *best_t) {
    int c = 0;
    double bt = 1.0e30;
    for (int k = 0; k < 4; k++) {
        double lo = slab1(bb, nid, o, iv[k], ts[k]);
        if (lo >= 0.0) {
            c++;
            bt = mn2(bt, lo);
        }
    }
    *best_t = bt;
    return c;
}

static inline double isect1(const Scene *sc, int pid, Vec3 o, Vec3 d, double ct) {
    const Prim *p = &sc->prims[pid];
    Vec3 tv = vs(o, p->v0);
    if (p->type == 0) {
        double b = vd(tv, d);
        double disc = b * b - (vd(tv, tv) - p->v1.y);
        if (disc < 0.0) {
            return -1.0;
        }
        double sd = sqrt(disc);
        double th = (-b - sd <= 1.0e-6) ? (-b + sd) : (-b - sd);
        return (th > 1.0e-6 && th < ct) ? th : -1.0;
    } else {
        Vec3 pv = vx(d, p->v2);
        double det = vd(p->v1, pv);
        if (det <= 1.0e-9 && det >= -1.0e-9) {
            return -1.0;
        }
        double id = 1.0 / det;
        double u = vd(tv, pv) * id;
        Vec3 qv = vx(tv, p->v1);
        double v = vd(d, qv) * id;
        double th = vd(p->v2, qv) * id;
        return (u >= 0.0 && u <= 1.0 && v >= 0.0 && u + v <= 1.0 && th > 1.0e-6 && th < ct)
                   ? th
                   : -1.0;
    }
}

static void trace_pkt4(const Scene *sc, const Bvh *bvh, Vec3 o, const Vec3 ds[4],
                       const Vec3 iv[4], double ts[4], int ps[4], int64_t *nd,
                       int64_t *ah, int64_t *pt) {
    for (int k = 0; k < 4; k++) {
        ts[k] = 1.0e30;
        ps[k] = -1;
    }
    double rt0 = 0.0;
    int rc0 = slab4(bvh->bb, 0, o, iv, ts, &rt0);
    *ah += rc0;
    int stk[64];
    stk[0] = 0;
    int top = rc0 > 0 ? 1 : 0;
    while (top > 0) {
        top--;
        int nid = stk[top];
        (*nd)++;
        int lc = bvh->tr[nid * 4];
        if (lc < 0) {
            int st = bvh->tr[nid * 4 + 2];
            int cnt = bvh->tr[nid * 4 + 3];
            for (int jk = 0; jk < cnt * 4; jk++) {
                int k = jk & 3;
                int pid = bvh->prim[st + (jk >> 2)];
                double th = isect1(sc, pid, o, ds[k], ts[k]);
                if (th > 0.0) {
                    ts[k] = th;
                    ps[k] = pid;
                }
            }
            *pt += (int64_t)cnt * 4;
        } else {
            int rc = bvh->tr[nid * 4 + 1];
            double lt = 0.0, rt = 0.0;
            int lc2 = slab4(bvh->bb, lc, o, iv, ts, &lt);
            int rc2 = slab4(bvh->bb, rc, o, iv, ts, &rt);
            *ah += lc2 + rc2;
            int c0 = lt <= rt ? rc : lc;
            int c1 = lt <= rt ? lc : rc;
            if (lc2 > 0 && rc2 > 0) {
                stk[top] = c0;
                stk[top + 1] = c1;
                top += 2;
            } else if (lc2 > 0) {
                stk[top++] = lc;
            } else if (rc2 > 0) {
                stk[top++] = rc;
            }
        }
    }
}

static int trace_sh(const Scene *sc, const Bvh *bvh, Vec3 o, Vec3 d, Vec3 inv, double mt) {
    int stk[64];
    stk[0] = 0;
    int top = 1;
    while (top > 0) {
        top--;
        int nid = stk[top];
        int lc = bvh->tr[nid * 4];
        if (slab1(bvh->bb, nid, o, inv, mt) < 0.0) {
            continue;
        }
        if (lc < 0) {
            int st = bvh->tr[nid * 4 + 2];
            int cnt = bvh->tr[nid * 4 + 3];
            for (int j = 0; j < cnt; j++) {
                if (isect1(sc, bvh->prim[st + j], o, d, mt) > 0.0) {
                    return 1;
                }
            }
        } else {
            stk[top] = bvh->tr[nid * 4 + 1];
            stk[top + 1] = lc;
            top += 2;
        }
    }
    return 0;
}

static Vec3 shade_ray(const Scene *sc, const Bvh *bvh, Vec3 o, Vec3 d, int pid, double th,
                      int64_t *sr_out, int64_t *so_out) {
    if (pid < 0) {
        double t = 0.5 * (d.y + 1.0);
        return v3(0.08 + 0.18 * (1.0 - t), 0.12 + 0.28 * (1.0 - t), 0.24 + 0.42 * t);
    }
    const Prim *pr = &sc->prims[pid];
    Vec3 p = va(o, vm(d, th));
    Vec3 n = pr->type == 0 ? vm(vs(p, pr->v0), pr->v1.z)
                           : (vd(pr->norm, d) > 0.0 ? vm(pr->norm, -1.0) : pr->norm);
    Vec3 alb = pr->albedo;
    double r = pr->rough;
    double met = pr->metal;
    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met, 0.04 + (alb.y - 0.04) * met,
                 0.04 + (alb.z - 0.04) * met);
    Vec3 lo = v3(0.0, 0.0, 0.0);
    for (int li = 0; li < 2; li++) {
        Vec3 lpos = li == 0 ? v3(3.8, 5.2, 3.4) : v3(-4.2, 3.6, -2.8);
        Vec3 tl = vs(lpos, p);
        double d2 = vd(tl, tl);
        double dist = sqrt(d2);
        Vec3 l = vm(tl, 1.0 / dist);
        double ndl = vd(n, l);
        if (ndl > 1.0e-5) {
            (*sr_out)++;
            Vec3 iv = v3(sinv(l.x), sinv(l.y), sinv(l.z));
            if (trace_sh(sc, bvh, va(p, vm(n, 1.0e-4)), l, iv, dist - 1.0e-3)) {
                (*so_out)++;
            } else {
                Vec3 v = vm(d, -1.0);
                double ndv = mx2(vd(n, v), 1.0e-4);
                Vec3 h = vn(va(v, l));
                double a2 = r * r * (r * r);
                double dd = mx2(vd(n, h), 0.0) * mx2(vd(n, h), 0.0) * (a2 - 1.0) + 1.0;
                double k = (r + 1.0) * (r + 1.0) * 0.125;
                double g = ndv / (ndv * (1.0 - k) + k) * (ndl / (ndl * (1.0 - k) + k));
                double u = 1.0 - mx2(vd(h, v), 0.0);
                double u5 = u * u * (u * u) * u;
                Vec3 f = v3(f0.x + (1.0 - f0.x) * u5, f0.y + (1.0 - f0.y) * u5,
                            f0.z + (1.0 - f0.z) * u5);
                double sps = a2 / (PI_F64 * dd * dd) * g / (4.0 * ndv * ndl + 1.0e-6);
                double kds = (1.0 - met) / PI_F64;
                double att = ndl / (1.0 + 0.08 * d2);
                Vec3 lc = li == 0 ? v3(26.0, 23.0, 19.0) : v3(14.0, 18.0, 26.0);
                double rx = ((1.0 - f.x) * kds * alb.x + f.x * sps) * lc.x * att;
                double ry = ((1.0 - f.y) * kds * alb.y + f.y * sps) * lc.y * att;
                double rz = ((1.0 - f.z) * kds * alb.z + f.z * sps) * lc.z * att;
                lo = va(lo, v3(rx, ry, rz));
            }
        }
    }
    return va(lo, vm(alb, (0.04 + 0.08 * (0.5 * (n.y + 1.0))) * (1.0 - 0.5 * met)));
}

static inline int aces(double c) {
    double x = mx2(c, 0.0);
    double tm = mn2(mx2(x * (2.51 * x + 0.03) / (x * (2.43 * x + 0.59) + 0.14), 0.0), 1.0);
    return (int)(sqrt(tm) * 255.0 + 0.5);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc > 100000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    Scene sc;
    Bvh bvh;
    build_scene(&sc);
    build_bvh(&sc, &bvh);

    int h_img = 64 * scale;
    int n_pkts = 32 * (h_img / 2);
    Vec3 cam_o = v3(0.0, 1.35, 4.6);

    int64_t hits = 0, pkt_nodes = 0, aabb_hits = 0, prim_tests = 0;
    int64_t shadow_rays = 0, shadow_occ = 0;
    int64_t r_sum = 0, g_sum = 0, b_sum = 0, t_sum_e6 = 0;
    uint64_t fh = 14695981039346656037ULL;

    for (int k = 0; k < n_pkts; k++) {
        Vec3 ds[4], iv[4];
        for (int j = 0; j < 4; j++) {
            double u = ((double)((k % 32) * 2 + (j & 1)) + 0.5) / 64.0 * 2.0 - 1.0;
            double v = 1.0 - ((double)((k / 32) * 2 + (j >> 1)) + 0.5) / (double)h_img * 2.0;
            ds[j] = vn(v3(u * 1.35, v * 0.95 - 0.16, -1.75));
            iv[j] = v3(sinv(ds[j].x), sinv(ds[j].y), sinv(ds[j].z));
        }
        double ts[4];
        int ps[4];
        trace_pkt4(&sc, &bvh, cam_o, ds, iv, ts, ps, &pkt_nodes, &aabb_hits, &prim_tests);
        for (int j = 0; j < 4; j++) {
            int pid = ps[j];
            double th = ts[j];
            Vec3 col = shade_ray(&sc, &bvh, cam_o, ds[j], pid, th, &shadow_rays, &shadow_occ);
            int qr = aces(col.x);
            int qg = aces(col.y);
            int qb = aces(col.z);
            int64_t qt = pid >= 0 ? (int64_t)(th * 1000000.0 + 0.5) : 0;
            if (pid >= 0) {
                hits++;
            }
            r_sum += qr;
            g_sum += qg;
            b_sum += qb;
            t_sum_e6 += qt;
            fh = fnv1a_u32(fh, pid + 1);
            fh = fnv1a_u32(fh, qt);
            fh = fnv1a_u32(fh, (int64_t)(qr * 65536 + qg * 256 + qb));
        }
    }

    printf("raytrace_bvh_sah_simd scale=%d prims=%d spheres=%d tris=%d bvh_nodes=%d "
           "packets=%d rays=%d\n"
           "result hits=%lld pkt_nodes=%lld aabb_hits=%lld prim_tests=%lld "
           "shadow_rays=%lld shadow_occ=%lld rgb_sum=%lld,%lld,%lld t_sum_e6=%lld "
           "fnv64=%016llx\n",
           scale, sc.count, sc.n_spheres, sc.n_tris, bvh.nc, n_pkts, 64 * h_img,
           (long long)hits, (long long)pkt_nodes, (long long)aabb_hits,
           (long long)prim_tests, (long long)shadow_rays, (long long)shadow_occ,
           (long long)r_sum, (long long)g_sum, (long long)b_sum, (long long)t_sum_e6,
           (unsigned long long)fh);
    return 0;
}
