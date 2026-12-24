/* SAH-BVH Monte Carlo PBR Path Tracer (GGX Microfacet + Cosine Hemisphere).
 * ISO C99 reference implementation bit-identical to pbr_path_bvh.zed. */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint64_t hi, lo, inc;
} Rng;

typedef struct {
    Vec3 geo[47 * 6];
    int meta[47 * 2];
    int n_prims;
} Scene;

typedef struct {
    Vec3 bb[512];
    int tr[768];
    int prim[47];
    int node_count;
} Bvh;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static Vec3 vmul3(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 vc(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 vmin3(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}

static Vec3 vmax3(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}

static double vax(Vec3 v, int ax) { return ax == 0 ? v.x : (ax == 1 ? v.y : v.z); }

static Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static double b_area(Vec3 a, Vec3 b) {
    Vec3 d = vsub(b, a);
    if (d.x < 0.0 || d.y < 0.0 || d.z < 0.0) return 0.0;
    return d.x * d.y + d.y * d.z + d.z * d.x;
}

static Vec3 fres(Vec3 f0, double om) {
    double f5 = om * om * (om * om) * om;
    return v3(f0.x + (1.0 - f0.x) * f5, f0.y + (1.0 - f0.y) * f5, f0.z + (1.0 - f0.z) * f5);
}

static double g1(double nd, double a2) {
    return 2.0 * nd / (nd + sqrt(a2 + (1.0 - a2) * nd * nd));
}

static double sinv(double d) {
    if (d * d < 1e-24) return d < 0.0 ? -1e12 : 1e12;
    return 1.0 / d;
}

static Vec3 onb_dir(Vec3 n, double sx, double sy, double sz) {
    Vec3 up = (n.x > 0.1 || n.x < -0.1) ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 u = vnorm(vc(up, n));
    Vec3 v = vc(n, u);
    return vadd(vadd(vmul(u, sx), vmul(v, sy)), vmul(n, sz));
}

static void mat_props(int id, Vec3 *alb, Vec3 *em, double *met, double *rgh) {
    *em = v3(0.0, 0.0, 0.0);
    if (id == 1) {
        *alb = v3(0.65, 0.08, 0.08); *met = 0.0; *rgh = 0.90;
    } else if (id == 2) {
        *alb = v3(0.12, 0.45, 0.15); *met = 0.0; *rgh = 0.90;
    } else if (id == 3) {
        *alb = v3(0.0, 0.0, 0.0); *em = v3(15.0, 13.5, 11.0); *met = 0.0; *rgh = 1.0;
    } else if (id == 4) {
        *alb = v3(0.95, 0.76, 0.34); *met = 0.95; *rgh = 0.18;
    } else if (id == 5) {
        *alb = v3(0.22, 0.46, 0.85); *met = 0.08; *rgh = 0.16;
    } else if (id == 6) {
        *alb = v3(0.86, 0.48, 0.32); *met = 0.88; *rgh = 0.28;
    } else {
        *alb = v3(0.73, 0.73, 0.73); *met = 0.0; *rgh = 0.90;
    }
}

static double pcg_draw(Rng *r) {
    uint64_t a = (r->lo ^ ((r->lo >> 18) | ((r->hi & 262143ULL) << 14))) >> 27;
    uint64_t xs = a | (((r->hi ^ (r->hi >> 18)) & 134217727ULL) << 5);
    uint64_t rot = r->hi >> 27;
    uint64_t lrot = (32ULL - rot) & 31ULL;
    uint64_t u32 = (xs >> rot) | ((xs & (4294967295ULL >> lrot)) << lrot);
    uint64_t p0 = r->lo * 32557ULL + r->inc;
    uint64_t mid = (p0 >> 16) + r->lo * 19605ULL;
    uint64_t q0 = r->lo * 62509ULL + r->hi * 32557ULL + (mid >> 16);
    uint64_t q1 = (r->lo & 65535ULL) * 22609ULL + (r->hi & 65535ULL) * 19605ULL;
    r->hi = (q0 + ((q1 & 65535ULL) << 16)) & 4294967295ULL;
    r->lo = (p0 & 65535ULL) + ((mid & 65535ULL) << 16);
    return (double)u32 * (1.0 / 4294967296.0);
}

static void sample_disk(Rng *rng, double *ox, double *oy) {
    *ox = 0.0;
    *oy = 0.0;
    for (int i = 0; i < 64; i++) {
        double u0 = pcg_draw(rng);
        double u1 = pcg_draw(rng);
        double dx = 2.0 * u0 - 1.0;
        double dy = 2.0 * u1 - 1.0;
        if (dx * dx + dy * dy > 1.0e-12 && dx * dx + dy * dy < 1.0) {
            *ox = dx;
            *oy = dy;
            return;
        }
    }
}

static void pt(Scene *sc, Vec3 a, Vec3 b, Vec3 c, int m) {
    int p = sc->n_prims;
    int o = p * 6;
    Vec3 mn = vmin3(vmin3(a, b), c);
    Vec3 mx = vmax3(vmax3(a, b), c);
    sc->geo[o + 0] = a;
    sc->geo[o + 1] = vsub(b, a);
    sc->geo[o + 2] = vsub(c, a);
    sc->geo[o + 3] = mn;
    sc->geo[o + 4] = mx;
    sc->geo[o + 5] = vmul(vadd(mn, mx), 0.5);
    sc->meta[p * 2 + 0] = 0;
    sc->meta[p * 2 + 1] = m;
    sc->n_prims = p + 1;
}

static void pq(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int m) {
    pt(sc, a, b, c, m);
    pt(sc, a, c, d, m);
}

static void ps(Scene *sc, Vec3 c, double rad, int m) {
    int p = sc->n_prims;
    int o = p * 6;
    Vec3 rv = v3(rad, rad, rad);
    sc->geo[o + 0] = c;
    sc->geo[o + 1] = v3(rad, 0.0, 0.0);
    sc->geo[o + 2] = v3(0.0, 0.0, 0.0);
    sc->geo[o + 3] = vsub(c, rv);
    sc->geo[o + 4] = vadd(c, rv);
    sc->geo[o + 5] = c;
    sc->meta[p * 2 + 0] = 1;
    sc->meta[p * 2 + 1] = m;
    sc->n_prims = p + 1;
}

static Vec3 oct_v(Vec3 v) {
    return v3(v.x * 0.34375 + 0.375, v.y * 0.3125 + 0.34375, v.z * 0.375 + 0.375);
}

static void build_scene(Scene *sc) {
    sc->n_prims = 0;
    pq(sc, v3(-1.0, 0.0, -1.0), v3(1.0, 0.0, -1.0), v3(1.0, 0.0, 1.0), v3(-1.0, 0.0, 1.0), 0);
    pq(sc, v3(-1.0, 2.0, 1.0), v3(1.0, 2.0, 1.0), v3(1.0, 2.0, -1.0), v3(-1.0, 2.0, -1.0), 0);
    pq(sc, v3(-1.0, 0.0, -1.0), v3(-1.0, 2.0, -1.0), v3(1.0, 2.0, -1.0), v3(1.0, 0.0, -1.0), 0);
    pq(sc, v3(-1.0, 0.0, 1.0), v3(-1.0, 2.0, 1.0), v3(-1.0, 2.0, -1.0), v3(-1.0, 0.0, -1.0), 1);
    pq(sc, v3(1.0, 0.0, -1.0), v3(1.0, 2.0, -1.0), v3(1.0, 2.0, 1.0), v3(1.0, 0.0, 1.0), 2);
    double e = 0.38;
    double ly = 1.995;
    pq(sc, v3(-e, ly, -e), v3(e, ly, -e), v3(e, ly, e), v3(-e, ly, e), 3);
    for (int i = 0; i < 8; i++) {
        Vec3 a = v3((i & 1) == 0 ? 1.0 : -1.0, 0.0, 0.0);
        Vec3 b = v3(0.0, (i & 2) == 0 ? 1.0 : -1.0, 0.0);
        Vec3 c = v3(0.0, 0.0, (i & 4) == 0 ? 1.0 : -1.0);
        Vec3 ab = oct_v(vnorm(vadd(a, b)));
        Vec3 bc = oct_v(vnorm(vadd(b, c)));
        Vec3 ca = oct_v(vnorm(vadd(c, a)));
        pt(sc, oct_v(a), ab, ca, 6);
        pt(sc, oct_v(b), bc, ab, 6);
        pt(sc, oct_v(c), ca, bc, 6);
        pt(sc, ab, bc, ca, 6);
    }
    ps(sc, v3(0.38, 1.24, -0.34), 0.32, 4);
    ps(sc, v3(-0.42, 0.28, 0.32), 0.28, 5);
    ps(sc, v3(-0.52, 0.22, -0.40), 0.22, 4);
}

static void best_sah(const Vec3 *geo, const int *prim, int st_i, int cnt, Vec3 cmn, Vec3 cmx,
                     int *out_ax, int *out_bin, double *out_cm, double *out_ie) {
    Vec3 hi = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 lo = v3(-1.0e30, -1.0e30, -1.0e30);
    int bax = -1, bbin = 0;
    double bcost = 1.0e30, bcm = 0.0, bie = 0.0;
    for (int ax = 0; ax < 3; ax++) {
        double cmin = vax(cmn, ax);
        double ext = vax(cmx, ax) - cmin;
        if (ext > 1.0e-9) {
            double ie = 1.0 / ext;
            int bc[8];
            Vec3 bmn[8], bmx[8];
            for (int i = 0; i < 8; i++) {
                bc[i] = 0; bmn[i] = hi; bmx[i] = lo;
            }
            for (int k = 0; k < cnt; k++) {
                int p = prim[st_i + k];
                int b0 = (int)((vax(geo[p * 6 + 5], ax) - cmin) * ie * 8.0);
                int b = b0 < 0 ? 0 : (b0 >= 8 ? 7 : b0);
                bc[b] += 1;
                bmn[b] = vmin3(bmn[b], geo[p * 6 + 3]);
                bmx[b] = vmax3(bmx[b], geo[p * 6 + 4]);
            }
            for (int j = 0; j < 7; j++) {
                int sp = 7 - j;
                int lc = 0, rc = 0;
                Vec3 lmn = hi, lmx = lo, rmn = hi, rmx = lo;
                for (int k = 0; k < 8; k++) {
                    if (k < sp) {
                        lc += bc[k];
                        lmn = vmin3(lmn, bmn[k]);
                        lmx = vmax3(lmx, bmx[k]);
                    } else {
                        rc += bc[k];
                        rmn = vmin3(rmn, bmn[k]);
                        rmx = vmax3(rmx, bmx[k]);
                    }
                }
                double cost = (double)lc * b_area(lmn, lmx) + (double)rc * b_area(rmn, rmx);
                if (lc > 0 && rc > 0 && cost < bcost) {
                    bax = ax; bbin = sp - 1; bcost = cost; bcm = cmin; bie = ie;
                }
            }
        }
    }
    *out_ax = bax;
    *out_bin = bbin;
    *out_cm = bcm;
    *out_ie = bie;
}

static void build_node(const Vec3 *geo, Bvh *bvh, int st_i, int cnt) {
    int nid = bvh->node_count;
    Vec3 nmn = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 nmx = v3(-1.0e30, -1.0e30, -1.0e30);
    Vec3 cmn = nmn, cmx = nmx;
    for (int k = 0; k < cnt; k++) {
        int p = bvh->prim[st_i + k];
        Vec3 c = geo[p * 6 + 5];
        nmn = vmin3(nmn, geo[p * 6 + 3]);
        nmx = vmax3(nmx, geo[p * 6 + 4]);
        cmn = vmin3(cmn, c);
        cmx = vmax3(cmx, c);
    }
    bvh->bb[nid * 2] = nmn;
    bvh->bb[nid * 2 + 1] = nmx;
    int to = nid * 3;
    if (cnt <= 2 || nid >= 250) {
        bvh->tr[to] = nid + 1;
        bvh->tr[to + 1] = st_i;
        bvh->tr[to + 2] = cnt;
        bvh->node_count = nid + 1;
        return;
    }
    int ax, bbin;
    double cmin, ie;
    best_sah(geo, bvh->prim, st_i, cnt, cmn, cmx, &ax, &bbin, &cmin, &ie);
    int lcnt;
    if (ax < 0) {
        lcnt = cnt / 2;
    } else {
        int i = st_i, j = st_i + cnt - 1;
        while (i <= j) {
            int p = bvh->prim[i];
            int b0 = (int)((vax(geo[p * 6 + 5], ax) - cmin) * ie * 8.0);
            int b = b0 < 0 ? 0 : (b0 >= 8 ? 7 : b0);
            if (b <= bbin) {
                i++;
            } else {
                bvh->prim[i] = bvh->prim[j];
                bvh->prim[j] = p;
                j--;
            }
        }
        int lc0 = i - st_i;
        lcnt = (lc0 <= 0 || lc0 >= cnt) ? (cnt / 2) : lc0;
    }
    bvh->node_count = nid + 1;
    build_node(geo, bvh, st_i, lcnt);
    build_node(geo, bvh, st_i + lcnt, cnt - lcnt);
    bvh->tr[to] = bvh->node_count;
    bvh->tr[to + 1] = st_i;
    bvh->tr[to + 2] = 0;
}

static double hit_prim(const Scene *sc, int p, Vec3 ro, Vec3 rd, double best_t) {
    int o = p * 6;
    Vec3 v0 = sc->geo[o];
    if (sc->meta[p * 2] == 0) {
        Vec3 e1 = sc->geo[o + 1];
        Vec3 e2 = sc->geo[o + 2];
        Vec3 pv = vc(rd, e2);
        double det = vdot(e1, pv);
        if (det < 1.0e-9 && det > -1.0e-9) return -1.0;
        double inv = 1.0 / det;
        Vec3 tv = vsub(ro, v0);
        double u = vdot(tv, pv) * inv;
        if (u < 0.0 || u > 1.0) return -1.0;
        Vec3 qv = vc(tv, e1);
        double v = vdot(rd, qv) * inv;
        double t = (v < 0.0 || u + v > 1.0) ? -1.0 : vdot(e2, qv) * inv;
        return (t > 1.0e-5 && t < best_t) ? t : -1.0;
    } else {
        Vec3 oc = vsub(ro, v0);
        double b = vdot(oc, rd);
        double rad = sc->geo[o + 1].x;
        double disc = b * b - (vdot(oc, oc) - rad * rad);
        if (disc <= 0.0) return -1.0;
        double s = sqrt(disc);
        double t0 = -b - s;
        double t1 = -b + s;
        if (t0 > 1.0e-5 && t0 < best_t) return t0;
        if (t1 > 1.0e-5 && t1 < best_t) return t1;
        return -1.0;
    }
}

static void trace_ray(const Scene *sc, const Bvh *bvh, Vec3 ro, Vec3 rd,
                      int *out_hp, double *out_ht, Vec3 *out_hn, int *out_bt, int *out_pt) {
    Vec3 iv = v3(sinv(rd.x), sinv(rd.y), sinv(rd.z));
    int nid = 0, hp = -1, bt = 0, pt_cnt = 0;
    double ht = 1.0e30;
    while (nid < bvh->node_count) {
        Vec3 t1 = vmul3(vsub(bvh->bb[nid * 2], ro), iv);
        Vec3 t2 = vmul3(vsub(bvh->bb[nid * 2 + 1], ro), iv);
        Vec3 mn = vmin3(t1, t2);
        Vec3 mx = vmax3(t1, t2);
        double tmin = fmax2(fmax2(mn.x, mn.y), mn.z);
        double tmax = fmin2(fmin2(mx.x, mx.y), mx.z);
        int to = nid * 3;
        bt += 1;
        if (!(tmax >= 1.0e-5 && tmin <= tmax && tmin < ht)) {
            nid = bvh->tr[to];
        } else {
            int cnt = bvh->tr[to + 2];
            int s0 = bvh->tr[to + 1];
            if (cnt > 0) {
                for (int k = 0; k < cnt; k++) {
                    int p = bvh->prim[s0 + k];
                    double th = hit_prim(sc, p, ro, rd, ht);
                    if (th > 0.0 && th < ht) {
                        ht = th;
                        hp = p;
                    }
                }
            }
            pt_cnt += cnt;
            nid += 1;
        }
    }
    Vec3 hn = v3(0.0, 0.0, 0.0);
    if (hp >= 0) {
        int po = hp * 6;
        Vec3 n0 = (sc->meta[hp * 2] == 0)
            ? vnorm(vc(sc->geo[po + 1], sc->geo[po + 2]))
            : vnorm(vsub(vadd(ro, vmul(rd, ht)), sc->geo[po]));
        hn = vdot(n0, rd) > 0.0 ? vmul(n0, -1.0) : n0;
    }
    *out_hp = hp;
    *out_ht = ht;
    *out_hn = hn;
    *out_bt = bt;
    *out_pt = pt_cnt;
}

static int scatter_b(Vec3 hp, Vec3 n, Vec3 rd, int mid, Vec3 tp, Rng *rng,
                     Vec3 *out_ro, Vec3 *out_rd, Vec3 *out_tp) {
    Vec3 alb, em;
    double met, rgh;
    mat_props(mid, &alb, &em, &met, &rgh);
    Vec3 vo = vmul(rd, -1.0);
    double ndotv = fmax2(vdot(n, vo), 1.0e-5);
    double a = fmax2(rgh * rgh, 0.04);
    double a2 = a * a;
    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met, 0.04 + (alb.y - 0.04) * met,
                 0.04 + (alb.z - 0.04) * met);
    Vec3 fv = fres(f0, 1.0 - ndotv);
    double spec_p = clamp_d(0.5 * (met + 0.2126 * fv.x + 0.7152 * fv.y + 0.0722 * fv.z), 0.15, 0.92);
    double u_lobe = pcg_draw(rng);
    Vec3 nro = vadd(hp, vmul(n, 1.0e-4));
    *out_ro = nro;
    *out_rd = rd;
    *out_tp = tp;
    if (u_lobe < spec_p) {
        double u1 = pcg_draw(rng);
        double cos_th = sqrt((1.0 - u1) / (1.0 + (a2 - 1.0) * u1));
        double sin_th = sqrt(fmax2(0.0, 1.0 - cos_th * cos_th));
        double dx, dy;
        sample_disk(rng, &dx, &dy);
        double dr = sqrt(dx * dx + dy * dy);
        double cp = dr > 1.0e-12 ? dx / dr : 1.0;
        double sp = dr > 1.0e-12 ? dy / dr : 0.0;
        Vec3 hv = onb_dir(n, sin_th * cp, sin_th * sp, cos_th);
        double vdoth = vdot(vo, hv);
        if (vdoth <= 1.0e-6) return 0;
        Vec3 ld = vnorm(vsub(vmul(hv, 2.0 * vdoth), vo));
        double ndotl = vdot(n, ld);
        if (ndotl <= 1.0e-6) return 0;
        double w = g1(ndotv, a2) * g1(ndotl, a2) * vdoth /
                   (ndotv * fmax2(vdot(n, hv), 1.0e-6) * spec_p);
        *out_rd = ld;
        *out_tp = vmul3(tp, vmul(fres(f0, 1.0 - clamp_d(vdoth, 0.0, 1.0)), w));
        return 1;
    } else {
        double dx, dy;
        sample_disk(rng, &dx, &dy);
        Vec3 ld = onb_dir(n, dx, dy, sqrt(fmax2(0.0, 1.0 - dx * dx - dy * dy)));
        *out_rd = ld;
        *out_tp = vmul3(tp, vmul(alb, (1.0 - met) / (1.0 - spec_p)));
        return 1;
    }
}

static Vec3 trace_path(const Scene *sc, const Bvh *bvh, Vec3 ro, Vec3 rd, Rng *rng,
                       int64_t *rays, int64_t *boxes, int64_t *prims, int64_t *rr) {
    Vec3 tp = v3(1.0, 1.0, 1.0);
    Vec3 rad = v3(0.0, 0.0, 0.0);
    for (int b = 0; b < 6; b++) {
        int hp_id, bt, pt_cnt;
        double ht;
        Vec3 hn;
        trace_ray(sc, bvh, ro, rd, &hp_id, &ht, &hn, &bt, &pt_cnt);
        *rays += 1;
        *boxes += bt;
        *prims += pt_cnt;
        if (hp_id < 0) break;
        int mid = sc->meta[hp_id * 2 + 1];
        Vec3 alb, em;
        double met, rgh;
        mat_props(mid, &alb, &em, &met, &rgh);
        rad = vadd(rad, vmul3(tp, em));
        if (em.x + em.y + em.z > 0.0) break;
        Vec3 nro, nrd, ntp;
        int ok = scatter_b(vadd(ro, vmul(rd, ht)), hn, rd, mid, tp, rng, &nro, &nrd, &ntp);
        if (!ok) break;
        if (b >= 2) {
            double p_surv = clamp_d(fmax2(ntp.x, fmax2(ntp.y, ntp.z)), 0.05, 0.95);
            double u_rr = pcg_draw(rng);
            if (u_rr >= p_surv) {
                *rr += 1;
                break;
            }
            ro = nro;
            rd = nrd;
            tp = vmul(ntp, 1.0 / p_surv);
        } else {
            ro = nro;
            rd = nrd;
            tp = ntp;
        }
    }
    return rad;
}

static int to_u8(double c) {
    double x = fmax2(c, 0.0);
    double t = clamp_d(x * (2.51 * x + 0.03) / (x * (2.43 * x + 0.59) + 0.14), 0.0, 1.0);
    int q = (int)(sqrt(t) * 255.0 + 0.5);
    return q < 0 ? 0 : (q > 255 ? 255 : q);
}

static void fnv_b(uint64_t *hi, uint64_t *lo, int b) {
    uint64_t xlo = *lo ^ (uint64_t)(b & 255);
    uint64_t plo = xlo * 435ULL;
    *hi = (*hi * 435ULL + (plo >> 32) + ((xlo & 16777215ULL) << 8)) & 4294967295ULL;
    *lo = plo & 4294967295ULL;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') return 1;
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int spp = scale * 4;
    Scene sc;
    build_scene(&sc);
    Bvh bvh;
    for (int i = 0; i < 512; i++) bvh.bb[i] = v3(0.0, 0.0, 0.0);
    for (int i = 0; i < 768; i++) bvh.tr[i] = 0;
    for (int i = 0; i < sc.n_prims; i++) bvh.prim[i] = i;
    bvh.node_count = 0;
    build_node(sc.geo, &bvh, 0, sc.n_prims);

    Vec3 cam_o = v3(0.0, 1.0, 2.75);
    Vec3 cw = vnorm(v3(0.0, -0.08, -2.75));
    Vec3 cu = vnorm(vc(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = vc(cu, cw);
    double inv_spp = 1.0 / (double)spp;

    int64_t rays = 0, boxes = 0, prims = 0, rr = 0;
    double lum = 0.0;
    uint64_t h_hi = 3421674724ULL, h_lo = 2216829733ULL;

    for (int pix = 0; pix < 1600; pix++) {
        int py = pix / 40;
        int px = pix - py * 40;
        Rng rng = {0ULL, 0ULL, (uint64_t)(pix * 2 + 3)};
        (void)pcg_draw(&rng);
        uint64_t slo = rng.lo + (((uint64_t)pix * 747796405ULL + 2891336453ULL) & 4294967295ULL);
        rng.hi = (rng.hi + (slo >> 32)) & 4294967295ULL;
        rng.lo = slo & 4294967295ULL;
        (void)pcg_draw(&rng);
        double sh0 = pcg_draw(&rng);
        double sh1 = pcg_draw(&rng);

        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            uint32_t x = (uint32_t)(s & 65535);
            uint32_t r0 = 0, r1 = 0, v = 32768U;
            for (int i = 0; i < 16; i++) {
                uint32_t b0 = x & 1U;
                r0 = (r0 << 1) | b0;
                if (b0 != 0U) r1 ^= v;
                x >>= 1;
                v ^= (v >> 1);
            }
            double j0 = (double)r0 * (1.0 / 65536.0) + sh0;
            double j1 = (double)r1 * (1.0 / 65536.0) + sh1;
            double u = 2.0 * (((double)px + (j0 >= 1.0 ? j0 - 1.0 : j0)) * 0.025) - 1.0;
            double vcoord = 1.0 - 2.0 * (((double)py + (j1 >= 1.0 ? j1 - 1.0 : j1)) * 0.025);
            Vec3 rd = vnorm(vadd(vadd(vmul(cu, u), vmul(cv, vcoord)), vmul(cw, 1.65)));
            Vec3 rad = trace_path(&sc, &bvh, cam_o, rd, &rng, &rays, &boxes, &prims, &rr);
            acc = vadd(acc, rad);
        }
        int r8 = to_u8(acc.x * inv_spp);
        int g8 = to_u8(acc.y * inv_spp);
        int b8 = to_u8(acc.z * inv_spp);
        fnv_b(&h_hi, &h_lo, r8);
        fnv_b(&h_hi, &h_lo, g8);
        fnv_b(&h_hi, &h_lo, b8);
        lum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
    }

    int64_t mean_lum_e6 = (int64_t)(lum / 1600.0 * 1.0e6 + 0.5);
    printf("pbr_path_bvh scale=%d width=40 height=40 spp=%d prims=%d bvh_nodes=%d\n",
           scale, spp, sc.n_prims, bvh.node_count);
    printf("result rays=%lld box_tests=%lld prim_tests=%lld rr_terms=%lld mean_lum_e6=%lld fnv64=%08llx%08llx\n",
           (long long)rays, (long long)boxes, (long long)prims, (long long)rr,
           (long long)mean_lum_e6, (unsigned long long)h_hi, (unsigned long long)h_lo);
    return 0;
}
