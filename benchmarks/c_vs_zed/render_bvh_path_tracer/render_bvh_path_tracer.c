/*
 * SAH-BVH Monte Carlo Path Tracer Benchmark (C99 Reference).
 *
 * Traces camera rays through a SAH-built BVH of spheres and axis-aligned boxes
 * using cosine-weighted hemisphere sampling (Malley's method), Russian roulette,
 * and a deterministic xorshift64* PRNG. Prints mean RGB radiance and pixel FNV-1a
 * 64-bit checksum for bit-exact parity against Pure Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    IMG_W = 48,
    IMG_H = 32,
    BASE_SPP = 4,
    MAX_BOUNCES = 6,
    N_PRIMS = 48,
    SAH_BINS = 8,
    MAX_NODES = 128
};

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    int kind; /* 0 = sphere, 1 = box */
    Vec3 p0;  /* sphere center or box min */
    Vec3 p1;  /* (r, r*r, 1/r) or box max */
    Vec3 alb;
    Vec3 emit;
    Vec3 bmin;
    Vec3 bmax;
    Vec3 cent;
} Prim;

typedef struct {
    Vec3 bmin[MAX_NODES];
    Vec3 bmax[MAX_NODES];
    int miss[MAX_NODES];
    int first[MAX_NODES];
    int count[MAX_NODES];
    int prim[N_PRIMS];
    int node_count;
} Bvh;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fabs_d(double x) { return x < 0.0 ? 0.0 - x : x; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline Vec3 v3(double x, double y, double z) {
    Vec3 v = {x, y, z};
    return v;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 vmul3(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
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
static inline double vax(Vec3 v, int ax) { return ax == 0 ? v.x : (ax == 1 ? v.y : v.z); }

static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static inline double sinv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) {
        return d < 0.0 ? -1.0e12 : 1.0e12;
    }
    return 1.0 / d;
}

static inline double b_area(Vec3 a, Vec3 b) {
    Vec3 d = vsub(b, a);
    if (d.x < 0.0 || d.y < 0.0 || d.z < 0.0) {
        return 0.0;
    }
    return d.x * d.y + d.y * d.z + d.z * d.x;
}

static inline uint64_t xs64s_step(uint64_t *st) {
    uint64_t x = *st;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *st = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static inline double rng_f64(uint64_t *st) {
    uint64_t v = xs64s_step(st);
    return (double)(v >> 32) * (1.0 / 4294967296.0);
}

static inline uint64_t fnv_b(uint64_t h, int byte_val) {
    return (h ^ (uint64_t)(byte_val & 255)) * 1099511628211ULL;
}

static inline int to_u8(double v) {
    double c = v < 0.0 ? 0.0 : v;
    double tm = c / (1.0 + c);
    double g = sqrt(clamp_d(tm, 0.0, 1.0));
    int iv = (int)(g * 255.0 + 0.5);
    return iv < 0 ? 0 : (iv > 255 ? 255 : iv);
}

static Prim make_sphere(Vec3 ctr, double r, Vec3 alb, Vec3 emit) {
    Prim p;
    p.kind = 0;
    p.p0 = ctr;
    p.p1 = v3(r, r * r, 1.0 / r);
    p.alb = alb;
    p.emit = emit;
    p.bmin = v3(ctr.x - r, ctr.y - r, ctr.z - r);
    p.bmax = v3(ctr.x + r, ctr.y + r, ctr.z + r);
    p.cent = ctr;
    return p;
}

static Prim make_box(Vec3 bmin, Vec3 bmax, Vec3 alb, Vec3 emit) {
    Prim p;
    p.kind = 1;
    p.p0 = bmin;
    p.p1 = bmax;
    p.alb = alb;
    p.emit = emit;
    p.bmin = bmin;
    p.bmax = bmax;
    p.cent = vmul(vadd(bmin, bmax), 0.5);
    return p;
}

static void build_scene(Prim prims[N_PRIMS]) {
    Vec3 z0 = v3(0.0, 0.0, 0.0);
    prims[0] = make_box(v3(-3.0, -0.2, -3.0), v3(3.0, 0.0, 3.0), v3(0.73, 0.73, 0.73), z0);
    prims[1] = make_box(v3(-3.0, 4.0, -3.0), v3(3.0, 4.2, 3.0), v3(0.73, 0.73, 0.73), z0);
    prims[2] = make_box(v3(-3.0, 0.0, -3.2), v3(3.0, 4.0, -3.0), v3(0.72, 0.74, 0.78), z0);
    prims[3] = make_box(v3(-3.2, 0.0, -3.0), v3(-3.0, 4.0, 3.0), v3(0.75, 0.18, 0.16), z0);
    prims[4] = make_box(v3(3.0, 0.0, -3.0), v3(3.2, 4.0, 3.0), v3(0.16, 0.72, 0.22), z0);
    prims[5] = make_box(v3(-1.1, 3.88, -1.1), v3(1.1, 4.0, 1.1), v3(0.95, 0.95, 0.95),
                        v3(11.5, 10.8, 9.6));

    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < 42; ++i) {
        int gx = i % 7;
        int gz = i / 7;
        double jx = (rng_f64(&rng) - 0.5) * 0.28;
        double jz = (rng_f64(&rng) - 0.5) * 0.28;
        double cx = -2.25 + (double)gx * 0.75 + jx;
        double cz = -2.20 + (double)gz * 0.76 + jz;
        double r0 = 0.22 + rng_f64(&rng) * 0.16;
        double cr = 0.22 + rng_f64(&rng) * 0.68;
        double cg = 0.22 + rng_f64(&rng) * 0.68;
        double cb = 0.22 + rng_f64(&rng) * 0.68;
        Vec3 alb = v3(cr, cg, cb);
        Vec3 em = (i == 10 || i == 31) ? v3(3.2, 2.4, 1.4) : z0;
        if ((i & 1) == 0) {
            double cy = r0 + (double)(i % 3) * 0.34;
            prims[6 + i] = make_sphere(v3(cx, cy, cz), r0, alb, em);
        } else {
            double hy = 0.24 + rng_f64(&rng) * 0.52;
            double hx = r0 * 0.92;
            double hz = r0 * 0.88;
            prims[6 + i] = make_box(v3(cx - hx, 0.0, cz - hz), v3(cx + hx, 2.0 * hy, cz + hz),
                                    alb, em);
        }
    }
}

static void best_sah(const Prim prims[N_PRIMS], const int prim_idx[N_PRIMS], int st, int cnt,
                     Vec3 cmn, Vec3 cmx, int *out_ax, int *out_bin, double *out_cmin,
                     double *out_ie) {
    double best_c = 1.0e30;
    int bax = -1, bbin = 0;
    double bcmin = 0.0, bie = 0.0;
    Vec3 hi = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 lo = v3(-1.0e30, -1.0e30, -1.0e30);

    for (int ax = 0; ax < 3; ++ax) {
        double cmin = vax(cmn, ax);
        double ext = vax(cmx, ax) - cmin;
        if (ext <= 1.0e-7) {
            continue;
        }
        double ie = 1.0 / ext;
        Vec3 bmn[SAH_BINS], bmx[SAH_BINS];
        int bc[SAH_BINS];
        for (int b = 0; b < SAH_BINS; ++b) {
            bmn[b] = hi;
            bmx[b] = lo;
            bc[b] = 0;
        }
        for (int k = 0; k < cnt; ++k) {
            int p = prim_idx[st + k];
            int b = (int)((vax(prims[p].cent, ax) - cmin) * ie * 8.0);
            if (b < 0) b = 0;
            if (b >= SAH_BINS) b = SAH_BINS - 1;
            bmn[b] = vmin3(bmn[b], prims[p].bmin);
            bmx[b] = vmax3(bmx[b], prims[p].bmax);
            bc[b] += 1;
        }
        Vec3 lmn[SAH_BINS - 1], lmx[SAH_BINS - 1];
        int lc[SAH_BINS - 1];
        Vec3 amn = hi, amx = lo;
        int ac = 0;
        for (int b = 0; b < SAH_BINS - 1; ++b) {
            if (bc[b] > 0) {
                amn = vmin3(amn, bmn[b]);
                amx = vmax3(amx, bmx[b]);
                ac += bc[b];
            }
            lmn[b] = amn;
            lmx[b] = amx;
            lc[b] = ac;
        }
        amn = hi;
        amx = lo;
        ac = 0;
        for (int b = SAH_BINS - 2; b >= 0; --b) {
            if (bc[b + 1] > 0) {
                amn = vmin3(amn, bmn[b + 1]);
                amx = vmax3(amx, bmx[b + 1]);
                ac += bc[b + 1];
            }
            if (lc[b] > 0 && ac > 0) {
                double cost = b_area(lmn[b], lmx[b]) * (double)lc[b] +
                              b_area(amn, amx) * (double)ac;
                if (cost < best_c) {
                    best_c = cost;
                    bax = ax;
                    bbin = b;
                    bcmin = cmin;
                    bie = ie;
                }
            }
        }
    }
    *out_ax = bax;
    *out_bin = bbin;
    *out_cmin = bcmin;
    *out_ie = bie;
}

static void build_bvh_node(const Prim prims[N_PRIMS], Bvh *bvh, int st, int cnt) {
    int nid = bvh->node_count;
    bvh->node_count = nid + 1;
    Vec3 nmn = v3(1.0e30, 1.0e30, 1.0e30), nmx = v3(-1.0e30, -1.0e30, -1.0e30);
    Vec3 cmn = nmn, cmx = nmx;
    for (int k = 0; k < cnt; ++k) {
        int p = bvh->prim[st + k];
        nmn = vmin3(nmn, prims[p].bmin);
        nmx = vmax3(nmx, prims[p].bmax);
        cmn = vmin3(cmn, prims[p].cent);
        cmx = vmax3(cmx, prims[p].cent);
    }
    bvh->bmin[nid] = nmn;
    bvh->bmax[nid] = nmx;
    if (cnt <= 2 || nid >= MAX_NODES - 4) {
        bvh->miss[nid] = bvh->node_count;
        bvh->first[nid] = st;
        bvh->count[nid] = cnt;
        return;
    }
    int ax = -1, bbin = 0;
    double cmin = 0.0, ie = 0.0;
    best_sah(prims, bvh->prim, st, cnt, cmn, cmx, &ax, &bbin, &cmin, &ie);
    int lcnt = cnt / 2;
    if (ax >= 0) {
        int i = st, j = st + cnt - 1;
        while (i <= j) {
            int p = bvh->prim[i];
            int b = (int)((vax(prims[p].cent, ax) - cmin) * ie * 8.0);
            if (b < 0) b = 0;
            if (b >= SAH_BINS) b = SAH_BINS - 1;
            if (b <= bbin) {
                i += 1;
            } else {
                bvh->prim[i] = bvh->prim[j];
                bvh->prim[j] = p;
                j -= 1;
            }
        }
        int lc0 = i - st;
        if (lc0 > 0 && lc0 < cnt) {
            lcnt = lc0;
        }
    }
    build_bvh_node(prims, bvh, st, lcnt);
    build_bvh_node(prims, bvh, st + lcnt, cnt - lcnt);
    bvh->miss[nid] = bvh->node_count;
    bvh->first[nid] = st;
    bvh->count[nid] = 0;
}

static double hit_prim(const Prim *pr, Vec3 ro, Vec3 rd, Vec3 iv, double best_t) {
    if (pr->kind == 0) {
        Vec3 oc = vsub(ro, pr->p0);
        double b = vdot(oc, rd);
        double disc = b * b - (vdot(oc, oc) - pr->p1.y);
        if (disc <= 0.0) {
            return -1.0;
        }
        double s = sqrt(disc);
        double t0 = -b - s;
        if (t0 > 1.0e-5 && t0 < best_t) {
            return t0;
        }
        double t1 = -b + s;
        return (t1 > 1.0e-5 && t1 < best_t) ? t1 : -1.0;
    } else {
        Vec3 t1 = vmul3(vsub(pr->p0, ro), iv);
        Vec3 t2 = vmul3(vsub(pr->p1, ro), iv);
        Vec3 mn = vmin3(t1, t2);
        Vec3 mx = vmax3(t1, t2);
        double tmin = fmax2(fmax2(mn.x, mn.y), mn.z);
        double tmax = fmin2(fmin2(mx.x, mx.y), mx.z);
        if (tmax < 1.0e-5 || tmin > tmax) {
            return -1.0;
        }
        double t = tmin > 1.0e-5 ? tmin : tmax;
        return (t > 1.0e-5 && t < best_t) ? t : -1.0;
    }
}

static Vec3 prim_normal(const Prim *pr, Vec3 hp, Vec3 rd) {
    Vec3 n0;
    if (pr->kind == 0) {
        n0 = vmul(vsub(hp, pr->p0), pr->p1.z);
    } else {
        double dx0 = fabs_d(hp.x - pr->p0.x);
        double dx1 = fabs_d(hp.x - pr->p1.x);
        double dy0 = fabs_d(hp.y - pr->p0.y);
        double dy1 = fabs_d(hp.y - pr->p1.y);
        double dz0 = fabs_d(hp.z - pr->p0.z);
        double dz1 = fabs_d(hp.z - pr->p1.z);
        double md = dx0;
        n0 = v3(-1.0, 0.0, 0.0);
        if (dx1 < md) { md = dx1; n0 = v3(1.0, 0.0, 0.0); }
        if (dy0 < md) { md = dy0; n0 = v3(0.0, -1.0, 0.0); }
        if (dy1 < md) { md = dy1; n0 = v3(0.0, 1.0, 0.0); }
        if (dz0 < md) { md = dz0; n0 = v3(0.0, 0.0, -1.0); }
        if (dz1 < md) { n0 = v3(0.0, 0.0, 1.0); }
    }
    return vdot(n0, rd) > 0.0 ? vmul(n0, -1.0) : n0;
}

static int trace_bvh(const Prim prims[N_PRIMS], const Bvh *bvh, Vec3 ro, Vec3 rd, double *out_t,
                     Vec3 *out_n, int64_t *bt_acc, int64_t *pt_acc) {
    Vec3 iv = v3(sinv(rd.x), sinv(rd.y), sinv(rd.z));
    int hp = -1;
    double ht = 1.0e30;
    int64_t bt = 0, pt = 0;
    int nid = 0;
    while (nid < bvh->node_count) {
        bt += 1;
        Vec3 t1 = vmul3(vsub(bvh->bmin[nid], ro), iv);
        Vec3 t2 = vmul3(vsub(bvh->bmax[nid], ro), iv);
        Vec3 mn = vmin3(t1, t2);
        Vec3 mx = vmax3(t1, t2);
        double tmin = fmax2(fmax2(mn.x, mn.y), mn.z);
        double tmax = fmin2(fmin2(mx.x, mx.y), mx.z);
        if (!(tmax >= 1.0e-5 && tmin <= tmax && tmin < ht)) {
            nid = bvh->miss[nid];
        } else {
            int cnt = bvh->count[nid];
            int s0 = bvh->first[nid];
            if (cnt > 0) {
                pt += cnt;
                for (int k = 0; k < cnt; ++k) {
                    int p = bvh->prim[s0 + k];
                    double th = hit_prim(&prims[p], ro, rd, iv, ht);
                    if (th > 0.0 && th < ht) {
                        hp = p;
                        ht = th;
                    }
                }
            }
            nid += 1;
        }
    }
    *bt_acc += bt;
    *pt_acc += pt;
    if (hp >= 0) {
        *out_t = ht;
        *out_n = prim_normal(&prims[hp], vadd(ro, vmul(rd, ht)), rd);
    }
    return hp;
}

static Vec3 sample_cosine_hemi(Vec3 n, uint64_t *rng) {
    double dx = 0.0, dy = 0.0;
    for (int it = 0; it < 16; ++it) {
        double u = 2.0 * rng_f64(rng) - 1.0;
        double v = 2.0 * rng_f64(rng) - 1.0;
        if (u * u + v * v < 1.0) {
            dx = u;
            dy = v;
            break;
        }
    }
    double dz = sqrt(fmax2(0.0, 1.0 - dx * dx - dy * dy));
    Vec3 up = fabs_d(n.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 t = vnorm(vcross(up, n));
    Vec3 b = vcross(n, t);
    return vnorm(vadd(vadd(vmul(t, dx), vmul(b, dy)), vmul(n, dz)));
}

static Vec3 trace_path(const Prim prims[N_PRIMS], const Bvh *bvh, Vec3 ro, Vec3 rd, uint64_t *rng,
                       int64_t *rays, int64_t *bt, int64_t *pt, int64_t *rr_kills) {
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 tp = v3(1.0, 1.0, 1.0);
    for (int depth = 0; depth < MAX_BOUNCES; ++depth) {
        *rays += 1;
        double ht = 0.0;
        Vec3 hn = v3(0.0, 0.0, 0.0);
        int hp = trace_bvh(prims, bvh, ro, rd, &ht, &hn, bt, pt);
        if (hp < 0) {
            double sky = clamp_d(0.5 * (rd.y + 1.0), 0.0, 1.0);
            Vec3 bg = v3(0.08 + 0.12 * sky, 0.10 + 0.16 * sky, 0.14 + 0.24 * sky);
            rad = vadd(rad, vmul3(tp, bg));
            break;
        }
        rad = vadd(rad, vmul3(tp, prims[hp].emit));
        tp = vmul3(tp, prims[hp].alb);
        if (depth >= 2) {
            double p_surv = clamp_d(fmax2(tp.x, fmax2(tp.y, tp.z)), 0.05, 0.95);
            if (rng_f64(rng) >= p_surv) {
                *rr_kills += 1;
                break;
            }
            tp = vmul(tp, 1.0 / p_surv);
        }
        Vec3 hit_p = vadd(ro, vmul(rd, ht));
        ro = vadd(hit_p, vmul(hn, 1.0e-4));
        rd = sample_cosine_hemi(hn, rng);
    }
    return rad;
}

static int parse_scale(const char *s) {
    int acc = 0;
    int ok = s != NULL && s[0] != '\0';
    for (int i = 0; ok && s[i] != '\0'; ++i) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc * 10 + d <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int spp = BASE_SPP * scale;

    Prim prims[N_PRIMS];
    build_scene(prims);

    Bvh bvh;
    bvh.node_count = 0;
    for (int i = 0; i < N_PRIMS; ++i) {
        bvh.prim[i] = i;
    }
    build_bvh_node(prims, &bvh, 0, N_PRIMS);

    Vec3 cam_o = v3(0.0, 2.05, 5.15);
    Vec3 cw = vnorm(vsub(v3(0.0, 1.45, 0.0), cam_o));
    Vec3 cu = vnorm(vcross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = vcross(cu, cw);
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_s = 1.0 / (double)spp;
    double aspect = (double)IMG_W / (double)IMG_H;

    int64_t rays = 0, bt = 0, pt = 0, rr_kills = 0;
    Vec3 rad_sum = v3(0.0, 0.0, 0.0);
    uint64_t fnv = 14695981039346656037ULL;

    int n_pix = IMG_W * IMG_H;
    for (int pix = 0; pix < n_pix; ++pix) {
        int py = pix / IMG_W;
        int px = pix - py * IMG_W;
        uint64_t s_hi = ((uint64_t)(px + 1) * 73856093ULL) ^ ((uint64_t)(py + 1) * 19349663ULL) ^ 0x243F6A88ULL;
        uint64_t s_lo = ((uint64_t)(px + 17) * 83492791ULL) ^ ((uint64_t)(py + 31) * 2971215073ULL) ^ 0x85A308D3ULL;
        uint64_t rng = ((s_hi & 0xFFFFFFFFULL) << 32) | ((s_lo & 0xFFFFFFFFULL) | 1ULL);
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; ++s) {
            double jx = rng_f64(&rng);
            double jy = rng_f64(&rng);
            double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
            double vv = 1.0 - 2.0 * (((double)py + jy) * inv_h);
            Vec3 rd = vnorm(vadd(vadd(vmul(cu, u), vmul(cv, vv)), vmul(cw, 1.75)));
            acc = vadd(acc, trace_path(prims, &bvh, cam_o, rd, &rng, &rays, &bt, &pt, &rr_kills));
        }
        Vec3 pcol = vmul(acc, inv_s);
        rad_sum = vadd(rad_sum, pcol);
        int r8 = to_u8(pcol.x);
        int g8 = to_u8(pcol.y);
        int b8 = to_u8(pcol.z);
        fnv = fnv_b(fnv_b(fnv_b(fnv, r8), g8), b8);
    }

    double inv_pix = 1.0 / (double)n_pix;
    int64_t mr = (int64_t)(rad_sum.x * inv_pix * 1.0e6 + 0.5);
    int64_t mg = (int64_t)(rad_sum.y * inv_pix * 1.0e6 + 0.5);
    int64_t mb = (int64_t)(rad_sum.z * inv_pix * 1.0e6 + 0.5);

    printf("render_bvh_path_tracer scale=%d width=%d height=%d spp=%d prims=%d bvh_nodes=%d\n",
           scale, IMG_W, IMG_H, spp, N_PRIMS, bvh.node_count);
    printf("stats rays=%lld box_tests=%lld prim_tests=%lld rr_kills=%lld\n",
           (long long)rays, (long long)bt, (long long)pt, (long long)rr_kills);
    printf("radiance mean_r_e6=%lld mean_g_e6=%lld mean_b_e6=%lld fnv64=%016llx\n",
           (long long)mr, (long long)mg, (long long)mb, (unsigned long long)fnv);
    return 0;
}
