/*
 * 2D Quadtree Barnes-Hut / Complex Multipole (p=3) N-Body Gravitational Solver (C99).
 *
 * Deterministic seeded twin-cluster N-body simulation (zero external inputs):
 *   - N=1024 bodies in two counter-rotating gravitational clusters
 *   - Flat-array adaptive quadtree (LEAF_CAP=8, MAX_DEPTH=14, MAX_NODES=4096)
 *   - Bottom-up P2M + M2M complex multipole expansion (order p=3: M0, M1, M2, M3)
 *   - Top-down explicit-stack force traversal (MAC s^2 < theta^2 * r^2, theta=0.5)
 *   - Step-0 direct O(N^2) spot-check over 32 bodies verifying multipole accuracy
 *   - Symplectic Velocity-Verlet (Kick-Drift-Kick) leapfrog integration
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off) and FNV-1a 64-bit hash
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BODIES = 1024,
    LEAF_CAP = 8,
    MAX_DEPTH = 14,
    MAX_NODES = 4096,
    STK_CAP = 256,
    BASE_STEPS = 48,
    SPOT_N = 32,
    INIT_SEED = 20260417
};

static const double G_CONST = 0.25;
static const double EPS2 = 1.0e-3;
static const double THETA2 = 0.25;
static const double DT = 0.01;
static const double HALF_DT = 0.005;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double px[N_BODIES];
    double py[N_BODIES];
    double vx[N_BODIES];
    double vy[N_BODIES];
    double mass[N_BODIES];
    double ax[N_BODIES];
    double ay[N_BODIES];
    int next[N_BODIES];
} Bodies;

typedef struct {
    double cx[MAX_NODES];
    double cy[MAX_NODES];
    double side[MAX_NODES];
    int c0[MAX_NODES];
    int c1[MAX_NODES];
    int c2[MAX_NODES];
    int c3[MAX_NODES];
    int is_leaf[MAX_NODES];
    int head[MAX_NODES];
    int cnt[MAX_NODES];
    int depth[MAX_NODES];
    double m0[MAX_NODES];
    double m1r[MAX_NODES];
    double m1i[MAX_NODES];
    double m2r[MAX_NODES];
    double m2i[MAX_NODES];
    double m3r[MAX_NODES];
    double m3i[MAX_NODES];
    int stk[STK_CAP];
    int nn;
} QuadTree;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) return 0.0;
    double m = x;
    double sc = 1.0;
    while (m >= 2.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    while (m < 0.5) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    double cur = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        cur = 0.5 * (cur + m / cur);
    }
    return cur * sc;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static void f64_bits_hl(double x, uint32_t *whi, uint32_t *wlo) {
    if (x == 0.0) {
        *whi = 0u;
        *wlo = 0u;
        return;
    }
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? (ax * 1024.0) : ax;
    int e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    uint32_t mhi = ((uint32_t)(int64_t)t) & 1048575u;
    *whi = (x < 0.0 ? 2147483648u : 0u) + (uint32_t)e * 1048576u + mhi;
    *wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295LL);
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_slice(Hash64 h, const double *buf, int n) {
    for (int i = 0; i < n; i++) {
        uint32_t whi = 0u, wlo = 0u;
        f64_bits_hl(buf[i], &whi, &wlo);
        h = fnv64_mix(h, whi, wlo);
    }
    return h;
}

static void init_bodies(Bodies *b) {
    int64_t s = INIT_SEED;
    const double inv_mod = 1.0 / 2147483648.0;
    for (int i = 0; i < N_BODIES; i++) {
        s = lcg_next(s);
        double u1 = (double)s * inv_mod;
        s = lcg_next(s);
        double u2 = (double)s * inv_mod;
        s = lcg_next(s);
        double u3 = (double)s * inv_mod;

        double t = 2.0 * u1 - 1.0;
        double inv = 1.0 / (1.0 + t * t);
        double sign = ((i & 1) == 0) ? 1.0 : -1.0;
        double ux = sign * (1.0 - t * t) * inv;
        double uy = sign * (2.0 * t) * inv;

        double rad = 0.25 + 2.2 * u2 * u2;
        int cl = (i >= N_BODIES / 2) ? 1 : 0;
        double ccx = cl == 0 ? -2.5 : 2.5;
        double ccy = cl == 0 ? -0.8 : 0.8;
        double bvx = cl == 0 ? 0.35 : -0.35;
        double bvy = cl == 0 ? -0.15 : 0.15;
        double spin = cl == 0 ? 1.0 : -1.0;

        double vtan = 0.65 * rad / (0.4 + rad * rad);
        b->px[i] = ccx + rad * ux;
        b->py[i] = ccy + rad * uy;
        b->vx[i] = bvx + spin * (0.0 - uy) * vtan;
        b->vy[i] = bvy + spin * ux * vtan;
        b->mass[i] = 0.5 + 1.5 * u3;
        b->ax[i] = 0.0;
        b->ay[i] = 0.0;
        b->next[i] = -1;
    }
}

static void init_node(QuadTree *t, int idx, double cx, double cy, double side, int dep) {
    t->cx[idx] = cx;
    t->cy[idx] = cy;
    t->side[idx] = side;
    t->c0[idx] = -1;
    t->c1[idx] = -1;
    t->c2[idx] = -1;
    t->c3[idx] = -1;
    t->is_leaf[idx] = 1;
    t->head[idx] = -1;
    t->cnt[idx] = 0;
    t->depth[idx] = dep;
    t->m0[idx] = 0.0;
    t->m1r[idx] = 0.0;
    t->m1i[idx] = 0.0;
    t->m2r[idx] = 0.0;
    t->m2i[idx] = 0.0;
    t->m3r[idx] = 0.0;
    t->m3i[idx] = 0.0;
}

static int get_or_alloc_child(QuadTree *t, int nd, int q) {
    int ch = -1;
    if (q == 0) ch = t->c0[nd];
    else if (q == 1) ch = t->c1[nd];
    else if (q == 2) ch = t->c2[nd];
    else ch = t->c3[nd];

    if (ch >= 0) return ch;
    int nid = t->nn;
    t->nn = nid + 1;
    double hs = t->side[nd] * 0.5;
    double qs = hs * 0.5;
    double ox = ((q & 1) != 0) ? qs : (0.0 - qs);
    double oy = ((q & 2) != 0) ? qs : (0.0 - qs);
    init_node(t, nid, t->cx[nd] + ox, t->cy[nd] + oy, hs, t->depth[nd] + 1);
    if (q == 0) t->c0[nd] = nid;
    else if (q == 1) t->c1[nd] = nid;
    else if (q == 2) t->c2[nd] = nid;
    else t->c3[nd] = nid;
    return nid;
}

static void insert_body(Bodies *b, QuadTree *t, int body_idx) {
    int nd = 0;
    double bx = b->px[body_idx];
    double by = b->py[body_idx];
    for (;;) {
        if (t->is_leaf[nd] == 0) {
            int q = (bx >= t->cx[nd] ? 1 : 0) + (by >= t->cy[nd] ? 2 : 0);
            nd = get_or_alloc_child(t, nd, q);
        } else if (t->cnt[nd] < LEAF_CAP || t->depth[nd] >= MAX_DEPTH || t->nn + 4 > MAX_NODES) {
            b->next[body_idx] = t->head[nd];
            t->head[nd] = body_idx;
            t->cnt[nd] = t->cnt[nd] + 1;
            return;
        } else {
            int old_h = t->head[nd];
            t->is_leaf[nd] = 0;
            t->head[nd] = -1;
            t->cnt[nd] = 0;
            int p = old_h;
            while (p >= 0) {
                int nxt = b->next[p];
                int pq = (b->px[p] >= t->cx[nd] ? 1 : 0) + (b->py[p] >= t->cy[nd] ? 2 : 0);
                int ch = get_or_alloc_child(t, nd, pq);
                b->next[p] = t->head[ch];
                t->head[ch] = p;
                t->cnt[ch] = t->cnt[ch] + 1;
                p = nxt;
            }
            int q = (bx >= t->cx[nd] ? 1 : 0) + (by >= t->cy[nd] ? 2 : 0);
            nd = get_or_alloc_child(t, nd, q);
        }
    }
}

static void build_quadtree(Bodies *b, QuadTree *t) {
    double minx = b->px[0], maxx = b->px[0];
    double miny = b->py[0], maxy = b->py[0];
    for (int i = 1; i < N_BODIES; i++) {
        double x = b->px[i];
        double y = b->py[i];
        if (x < minx) minx = x;
        if (x > maxx) maxx = x;
        if (y < miny) miny = y;
        if (y > maxy) maxy = y;
    }
    double span_x = maxx - minx;
    double span_y = maxy - miny;
    double span = (span_x > span_y ? span_x : span_y) * 1.02 + 1.0e-4;
    t->nn = 1;
    init_node(t, 0, 0.5 * (minx + maxx), 0.5 * (miny + maxy), span, 0);
    for (int i = 0; i < N_BODIES; i++) {
        b->next[i] = -1;
        insert_body(b, t, i);
    }
}

static void compute_multipoles(const Bodies *b, QuadTree *t) {
    for (int nd = t->nn - 1; nd >= 0; nd--) {
        if (t->is_leaf[nd] == 1) {
            double m0 = 0.0, m1r = 0.0, m1i = 0.0;
            double m2r = 0.0, m2i = 0.0, m3r = 0.0, m3i = 0.0;
            double ncx = t->cx[nd];
            double ncy = t->cy[nd];
            int p = t->head[nd];
            while (p >= 0) {
                double mp = b->mass[p];
                double dx = b->px[p] - ncx;
                double dy = b->py[p] - ncy;
                double z2r = dx * dx - dy * dy;
                double z2i = 2.0 * dx * dy;
                double z3r = z2r * dx - z2i * dy;
                double z3i = z2r * dy + z2i * dx;
                m0 = m0 + mp;
                m1r = m1r + mp * dx;
                m1i = m1i + mp * dy;
                m2r = m2r + mp * z2r;
                m2i = m2i + mp * z2i;
                m3r = m3r + mp * z3r;
                m3i = m3i + mp * z3i;
                p = b->next[p];
            }
            t->m0[nd] = m0;
            t->m1r[nd] = m1r;
            t->m1i[nd] = m1i;
            t->m2r[nd] = m2r;
            t->m2i[nd] = m2i;
            t->m3r[nd] = m3r;
            t->m3i[nd] = m3i;
        } else {
            double m0 = 0.0, m1r = 0.0, m1i = 0.0;
            double m2r = 0.0, m2i = 0.0, m3r = 0.0, m3i = 0.0;
            double pcx = t->cx[nd];
            double pcy = t->cy[nd];
            int kids[4] = {t->c0[nd], t->c1[nd], t->c2[nd], t->c3[nd]};
            for (int k = 0; k < 4; k++) {
                int ch = kids[k];
                if (ch < 0) continue;
                double dr = t->cx[ch] - pcx;
                double di = t->cy[ch] - pcy;
                double d2r = dr * dr - di * di;
                double d2i = 2.0 * dr * di;
                double d3r = d2r * dr - d2i * di;
                double d3i = d2r * di + d2i * dr;

                double cm0 = t->m0[ch];
                double cm1r = t->m1r[ch];
                double cm1i = t->m1i[ch];
                double cm2r = t->m2r[ch];
                double cm2i = t->m2i[ch];
                double cm3r = t->m3r[ch];
                double cm3i = t->m3i[ch];

                m0 = m0 + cm0;
                m1r = m1r + cm1r + dr * cm0;
                m1i = m1i + cm1i + di * cm0;
                m2r = m2r + cm2r + 2.0 * (dr * cm1r - di * cm1i) + d2r * cm0;
                m2i = m2i + cm2i + 2.0 * (dr * cm1i + di * cm1r) + d2i * cm0;
                m3r = m3r + cm3r + 3.0 * (dr * cm2r - di * cm2i) + 3.0 * (d2r * cm1r - d2i * cm1i) + d3r * cm0;
                m3i = m3i + cm3i + 3.0 * (dr * cm2i + di * cm2r) + 3.0 * (d2r * cm1i + d2i * cm1r) + d3i * cm0;
            }
            t->m0[nd] = m0;
            t->m1r[nd] = m1r;
            t->m1i[nd] = m1i;
            t->m2r[nd] = m2r;
            t->m2i[nd] = m2i;
            t->m3r[nd] = m3r;
            t->m3i[nd] = m3i;
        }
    }
}

static void eval_forces(Bodies *b, QuadTree *t, int64_t *m2p_out, int64_t *p2p_out) {
    int64_t m2p = 0;
    int64_t p2p = 0;
    for (int i = 0; i < N_BODIES; i++) {
        double ix = b->px[i];
        double iy = b->py[i];
        double fx = 0.0;
        double fy = 0.0;
        int top = 1;
        t->stk[0] = 0;
        while (top > 0) {
            top = top - 1;
            int nd = t->stk[top];
            if (t->is_leaf[nd] == 1) {
                int p = t->head[nd];
                while (p >= 0) {
                    if (p != i) {
                        double dx = b->px[p] - ix;
                        double dy = b->py[p] - iy;
                        double inv_r2 = b->mass[p] / (dx * dx + dy * dy + EPS2);
                        fx = fx + dx * inv_r2;
                        fy = fy + dy * inv_r2;
                        p2p = p2p + 1;
                    }
                    p = b->next[p];
                }
            } else {
                double dx = ix - t->cx[nd];
                double dy = iy - t->cy[nd];
                double r2 = dx * dx + dy * dy;
                double s = t->side[nd];
                if (s * s < THETA2 * r2) {
                    double inv = 1.0 / (r2 + EPS2);
                    double wr = dx * inv;
                    double wi = (0.0 - dy) * inv;

                    double ar = t->m3r[nd];
                    double ai = t->m3i[nd];
                    double br = ar * wr - ai * wi + t->m2r[nd];
                    double bi = ar * wi + ai * wr + t->m2i[nd];
                    double cr = br * wr - bi * wi + t->m1r[nd];
                    double ci = br * wi + bi * wr + t->m1i[nd];
                    double dr = cr * wr - ci * wi + t->m0[nd];
                    double di = cr * wi + ci * wr;
                    double sr = dr * wr - di * wi;
                    double si = dr * wi + di * wr;

                    fx = fx - sr;
                    fy = fy + si;
                    m2p = m2p + 1;
                } else {
                    int k3 = t->c3[nd];
                    int k2 = t->c2[nd];
                    int k1 = t->c1[nd];
                    int k0 = t->c0[nd];
                    if (k3 >= 0 && top < STK_CAP) { t->stk[top] = k3; top = top + 1; }
                    if (k2 >= 0 && top < STK_CAP) { t->stk[top] = k2; top = top + 1; }
                    if (k1 >= 0 && top < STK_CAP) { t->stk[top] = k1; top = top + 1; }
                    if (k0 >= 0 && top < STK_CAP) { t->stk[top] = k0; top = top + 1; }
                }
            }
        }
        b->ax[i] = G_CONST * fx;
        b->ay[i] = G_CONST * fy;
    }
    *m2p_out = m2p;
    *p2p_out = p2p;
}

static void verify_direct_spotcheck(const Bodies *b, double *max_err_out, int *ok_out) {
    double max_err = 0.0;
    for (int i = 0; i < SPOT_N; i++) {
        double ix = b->px[i];
        double iy = b->py[i];
        double fx = 0.0;
        double fy = 0.0;
        for (int j = 0; j < N_BODIES; j++) {
            if (j != i) {
                double dx = b->px[j] - ix;
                double dy = b->py[j] - iy;
                double inv_r2 = b->mass[j] / (dx * dx + dy * dy + EPS2);
                fx = fx + dx * inv_r2;
                fy = fy + dy * inv_r2;
            }
        }
        double ex = G_CONST * fx;
        double ey = G_CONST * fy;
        double erx = b->ax[i] - ex;
        double ery = b->ay[i] - ey;
        double rel = fast_sqrt(erx * erx + ery * ery) / (fast_sqrt(ex * ex + ey * ey) + 1.0e-12);
        if (rel > max_err) max_err = rel;
    }
    *max_err_out = max_err;
    *ok_out = (max_err < 2.0e-3) ? 1 : 0;
}

static void kick_drift(Bodies *b) {
    for (int i = 0; i < N_BODIES; i++) {
        double nvx = b->vx[i] + HALF_DT * b->ax[i];
        double nvy = b->vy[i] + HALF_DT * b->ay[i];
        b->vx[i] = nvx;
        b->vy[i] = nvy;
        b->px[i] = b->px[i] + DT * nvx;
        b->py[i] = b->py[i] + DT * nvy;
    }
}

static void kick_half(Bodies *b) {
    for (int i = 0; i < N_BODIES; i++) {
        b->vx[i] = b->vx[i] + HALF_DT * b->ax[i];
        b->vy[i] = b->vy[i] + HALF_DT * b->ay[i];
    }
}

static void compute_diag(const Bodies *b, double *ke_out, double *lz_out) {
    double ke = 0.0;
    double lz = 0.0;
    for (int i = 0; i < N_BODIES; i++) {
        double m = b->mass[i];
        double vx = b->vx[i];
        double vy = b->vy[i];
        ke = ke + 0.5 * m * (vx * vx + vy * vy);
        lz = lz + m * (b->px[i] * vy - b->py[i] * vx);
    }
    *ke_out = ke;
    *lz_out = lz;
}

static int parse_pos_int(const char *s, int def_v) {
    if (!s || !s[0]) return def_v;
    int v = 0;
    int any = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') {
            v = v * 10 + (s[i] - '0');
            any = 1;
        } else if ((s[i] == 'x' || s[i] == 'X') && s[i + 1] == '\0' && any) {
            break;
        } else {
            return def_v;
        }
    }
    return (any && v > 0) ? v : def_v;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    if (strcmp(argv[1], "--scale") == 0 && argc > 2) {
        return parse_pos_int(argv[2], 1);
    }
    return parse_pos_int(argv[1], 1);
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = BASE_STEPS * scale;

    Bodies *b = (Bodies *)malloc(sizeof(Bodies));
    QuadTree *t = (QuadTree *)malloc(sizeof(QuadTree));
    if (!b || !t) return 1;

    init_bodies(b);
    build_quadtree(b, t);
    compute_multipoles(b, t);
    int64_t m2p_total = 0;
    int64_t p2p_total = 0;
    eval_forces(b, t, &m2p_total, &p2p_total);

    double spot_err = 0.0;
    int spot_ok = 0;
    verify_direct_spotcheck(b, &spot_err, &spot_ok);

    double ke0 = 0.0, lz0 = 0.0;
    compute_diag(b, &ke0, &lz0);

    int64_t nodes_total = t->nn;
    for (int step = 0; step < steps; step++) {
        kick_drift(b);
        build_quadtree(b, t);
        compute_multipoles(b, t);
        int64_t dm = 0, dp = 0;
        eval_forces(b, t, &dm, &dp);
        kick_half(b);
        nodes_total = nodes_total + t->nn;
        m2p_total = m2p_total + dm;
        p2p_total = p2p_total + dp;
    }

    double ke1 = 0.0, lz1 = 0.0;
    compute_diag(b, &ke1, &lz1);

    Hash64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    h = fnv64_slice(h, b->px, N_BODIES);
    h = fnv64_slice(h, b->py, N_BODIES);
    h = fnv64_slice(h, b->vx, N_BODIES);
    h = fnv64_slice(h, b->vy, N_BODIES);

    uint32_t ke1_hi = 0u, ke1_lo = 0u;
    f64_bits_hl(ke1, &ke1_hi, &ke1_lo);

    printf(
        "sim_nbody_fmm2d scale=%d n=%d steps=%d p=3 leaf_cap=%d theta_e2=50 "
        "nodes=%lld m2p=%lld p2p=%lld spot_err_e6=%lld ok=%d "
        "ke0_e6=%lld lz0_e6=%lld ke1_e6=%lld lz1_e6=%lld ke1_bits=%08x%08x checksum=%08x%08x\n",
        scale,
        N_BODIES,
        steps,
        LEAF_CAP,
        (long long)nodes_total,
        (long long)m2p_total,
        (long long)p2p_total,
        (long long)round_i64(spot_err * 1.0e6),
        spot_ok,
        (long long)round_i64(ke0 * 1.0e6),
        (long long)round_i64(lz0 * 1.0e6),
        (long long)round_i64(ke1 * 1.0e6),
        (long long)round_i64(lz1 * 1.0e6),
        ke1_hi,
        ke1_lo,
        h.hi,
        h.lo
    );

    free(t);
    free(b);
    return 0;
}
