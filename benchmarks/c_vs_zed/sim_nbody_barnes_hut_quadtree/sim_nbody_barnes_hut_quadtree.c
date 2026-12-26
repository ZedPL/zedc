// 2D Barnes-Hut O(N log N) Quadtree N-Body Gravity Simulation Benchmark (C99).
//
// Twin rotating Plummer-like disk galaxies (N = 1024 bodies), flat-array iterative
// quadtree construction with bottom-up center-of-mass multipoles, explicit-stack
// Barnes-Hut traversal (theta = 0.5, Plummer softening eps^2 = 0.0025), 8 Velocity
// Verlet timesteps per round (4 seeded rounds per scale unit), and deterministic
// FNV-1a position/energy checksum.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BODIES = 1024,
    MAX_NODES = 8192,
    MAX_DEPTH = 24,
    STEPS_PER_ROUND = 8,
    BASE_ROUNDS = 4,
    STACK_CAP = 128
};

static const double THETA2 = 0.25;
static const double EPS2 = 0.0025;
static const double DT = 0.01;
static const double HALF_DT = 0.005;
static const double HALF_DT2 = 0.00005;
static const int64_t LCG_MASK = 2147483647LL;
static const uint64_t U32_MASK = 4294967295ULL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double *cx;
    double *cy;
    double *half;
    double *mass;
    double *cmx;
    double *cmy;
    int *ch;
    int *body;
    int n_nodes;
} QuadTree;

typedef struct {
    double *px;
    double *py;
    double *pm;
    double *vx;
    double *vy;
    double *ax;
    double *ay;
    double *phi;
} Bodies;

static double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static int64_t round_i64(double x) {
    return x >= 0.0 ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out = {(uint32_t)hi, (uint32_t)lo};
    return out;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int b = (int)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || acc > 100) {
            return def_val;
        }
        acc = acc * 10 + b;
    }
    return (acc >= 1 && acc <= 64) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) {
        return parse_scale_arg(argv[1], 1);
    }
    return 1;
}

static void init_bodies(Bodies *bd, int64_t seed) {
    int64_t s = seed & LCG_MASK;
    double inv_m = 1.0 / 2147483648.0;
    for (int i = 0; i < N_BODIES; i++) {
        double ux = 1.0;
        double uy = 0.0;
        double r2 = 1.0;
        for (int tries = 0; tries < 32; tries++) {
            s = lcg_next(s);
            double tx = (double)s * inv_m * 2.0 - 1.0;
            s = lcg_next(s);
            double ty = (double)s * inv_m * 2.0 - 1.0;
            double tr2 = tx * tx + ty * ty;
            if (tr2 > 0.01 && tr2 <= 1.0) {
                ux = tx;
                uy = ty;
                r2 = tr2;
                break;
            }
        }
        double inv_r = 1.0 / sqrt(r2);
        double dirx = ux * inv_r;
        double diry = uy * inv_r;

        s = lcg_next(s);
        double u_rad = (double)s * inv_m;
        double rad = 0.08 + 1.65 * sqrt(u_rad);
        s = lcg_next(s);
        double mass = 0.0005 + 0.0015 * ((double)s * inv_m);

        int cluster = i & 1;
        double gx = cluster == 0 ? -1.4 : 1.4;
        double gy = cluster == 0 ? -0.35 : 0.35;
        double dvx = cluster == 0 ? 0.14 : -0.14;
        double dvy = cluster == 0 ? 0.08 : -0.08;
        double spin = cluster == 0 ? 1.0 : -1.0;

        double m_enc = 0.55 * (rad * rad) / (rad * rad + 0.35);
        double v_circ = sqrt(m_enc / sqrt(rad * rad + 0.05));

        bd->px[i] = gx + dirx * rad;
        bd->py[i] = gy + diry * rad;
        bd->pm[i] = mass;
        bd->vx[i] = dvx - spin * diry * v_circ;
        bd->vy[i] = dvy + spin * dirx * v_circ;
        bd->ax[i] = 0.0;
        bd->ay[i] = 0.0;
        bd->phi[i] = 0.0;
    }
}

static int qt_alloc_node(QuadTree *qt, double cx, double cy, double half) {
    int id = qt->n_nodes;
    qt->n_nodes = id + 1;
    qt->cx[id] = cx;
    qt->cy[id] = cy;
    qt->half[id] = half;
    qt->mass[id] = 0.0;
    qt->cmx[id] = 0.0;
    qt->cmy[id] = 0.0;
    qt->body[id] = -1;
    int base = id * 4;
    qt->ch[base] = -1;
    qt->ch[base + 1] = -1;
    qt->ch[base + 2] = -1;
    qt->ch[base + 3] = -1;
    return id;
}

static int qt_quad(double x, double y, double cx, double cy) {
    int qx = x >= cx ? 1 : 0;
    int qy = y >= cy ? 2 : 0;
    return qx + qy;
}

static int qt_get_or_create_child(QuadTree *qt, int nd, int q) {
    int slot = nd * 4 + q;
    int cid = qt->ch[slot];
    if (cid >= 0) {
        return cid;
    }
    double nh = qt->half[nd] * 0.5;
    double ncx = qt->cx[nd] + ((q & 1) != 0 ? nh : -nh);
    double ncy = qt->cy[nd] + ((q & 2) != 0 ? nh : -nh);
    cid = qt_alloc_node(qt, ncx, ncy, nh);
    qt->ch[slot] = cid;
    return cid;
}

static void qt_insert_body(QuadTree *qt, int bi, const double *px, const double *py,
                           const double *pm) {
    int cur = 0;
    int depth = 0;
    double bx = px[bi];
    double by = py[bi];
    double bm = pm[bi];
    while (depth < MAX_DEPTH) {
        int b = qt->body[cur];
        if (b == -1) {
            qt->body[cur] = bi;
            qt->mass[cur] = bm;
            qt->cmx[cur] = bx;
            qt->cmy[cur] = by;
            return;
        }
        if (b >= 0) {
            if (qt->n_nodes + 4 >= MAX_NODES) {
                double m_tot = qt->mass[cur] + bm;
                qt->cmx[cur] = (qt->cmx[cur] * qt->mass[cur] + bx * bm) / m_tot;
                qt->cmy[cur] = (qt->cmy[cur] * qt->mass[cur] + by * bm) / m_tot;
                qt->mass[cur] = m_tot;
                return;
            }
            int old_b = b;
            qt->body[cur] = -2;
            qt->mass[cur] = 0.0;
            qt->cmx[cur] = 0.0;
            qt->cmy[cur] = 0.0;
            int oq = qt_quad(px[old_b], py[old_b], qt->cx[cur], qt->cy[cur]);
            int oc = qt_get_or_create_child(qt, cur, oq);
            qt->body[oc] = old_b;
            qt->mass[oc] = pm[old_b];
            qt->cmx[oc] = px[old_b];
            qt->cmy[oc] = py[old_b];
        }
        if (qt->n_nodes + 4 >= MAX_NODES) {
            double m_tot = qt->mass[cur] + bm;
            if (m_tot > 0.0) {
                qt->cmx[cur] = (qt->cmx[cur] * qt->mass[cur] + bx * bm) / m_tot;
                qt->cmy[cur] = (qt->cmy[cur] * qt->mass[cur] + by * bm) / m_tot;
                qt->mass[cur] = m_tot;
            }
            return;
        }
        int q = qt_quad(bx, by, qt->cx[cur], qt->cy[cur]);
        cur = qt_get_or_create_child(qt, cur, q);
        depth++;
    }
    double m_tot = qt->mass[cur] + bm;
    if (m_tot > 0.0) {
        qt->cmx[cur] = (qt->cmx[cur] * qt->mass[cur] + bx * bm) / m_tot;
        qt->cmy[cur] = (qt->cmy[cur] * qt->mass[cur] + by * bm) / m_tot;
        qt->mass[cur] = m_tot;
    }
}

static void build_quadtree(QuadTree *qt, const double *px, const double *py, const double *pm) {
    double min_x = px[0];
    double max_x = px[0];
    double min_y = py[0];
    double max_y = py[0];
    for (int i = 1; i < N_BODIES; i++) {
        if (px[i] < min_x) min_x = px[i];
        if (px[i] > max_x) max_x = px[i];
        if (py[i] < min_y) min_y = py[i];
        if (py[i] > max_y) max_y = py[i];
    }
    double span_x = max_x - min_x;
    double span_y = max_y - min_y;
    double span = span_x > span_y ? span_x : span_y;
    double half = span * 0.5 + 0.05;
    double cx = (min_x + max_x) * 0.5;
    double cy = (min_y + max_y) * 0.5;

    qt->n_nodes = 0;
    qt_alloc_node(qt, cx, cy, half);
    for (int i = 0; i < N_BODIES; i++) {
        qt_insert_body(qt, i, px, py, pm);
    }

    for (int nd = qt->n_nodes - 1; nd >= 0; nd--) {
        if (qt->body[nd] == -2) {
            double mt = 0.0;
            double wx = 0.0;
            double wy = 0.0;
            int base = nd * 4;
            for (int q = 0; q < 4; q++) {
                int cid = qt->ch[base + q];
                if (cid >= 0) {
                    double cm = qt->mass[cid];
                    mt += cm;
                    wx += qt->cmx[cid] * cm;
                    wy += qt->cmy[cid] * cm;
                }
            }
            if (mt > 0.0) {
                qt->mass[nd] = mt;
                qt->cmx[nd] = wx / mt;
                qt->cmy[nd] = wy / mt;
            }
        }
    }
}

static void eval_forces(const QuadTree *qt, const double *px, const double *py, double *ax,
                        double *ay, double *phi, int *stk, int64_t *visits_out,
                        int64_t *multipoles_out) {
    int64_t visits = 0;
    int64_t multipoles = 0;
    for (int i = 0; i < N_BODIES; i++) {
        double bx = px[i];
        double by = py[i];
        double fx = 0.0;
        double fy = 0.0;
        double pot = 0.0;
        int sp = 0;
        stk[sp++] = 0;
        while (sp > 0) {
            int nd = stk[--sp];
            visits++;
            int b = qt->body[nd];
            double m = qt->mass[nd];
            if (m <= 0.0) {
                continue;
            }
            if (b >= 0) {
                if (b != i) {
                    double dx = qt->cmx[nd] - bx;
                    double dy = qt->cmy[nd] - by;
                    double r2 = dx * dx + dy * dy + EPS2;
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r3 = inv_r * inv_r * inv_r;
                    double f = m * inv_r3;
                    fx += dx * f;
                    fy += dy * f;
                    pot -= m * inv_r;
                }
            } else if (b == -2) {
                double dx = qt->cmx[nd] - bx;
                double dy = qt->cmy[nd] - by;
                double d2 = dx * dx + dy * dy;
                double s = 2.0 * qt->half[nd];
                if (s * s < THETA2 * d2) {
                    double r2 = d2 + EPS2;
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r3 = inv_r * inv_r * inv_r;
                    double f = m * inv_r3;
                    fx += dx * f;
                    fy += dy * f;
                    pot -= m * inv_r;
                    multipoles++;
                } else {
                    int base = nd * 4;
                    for (int q = 0; q < 4; q++) {
                        int cid = qt->ch[base + q];
                        if (cid >= 0 && sp < STACK_CAP) {
                            stk[sp++] = cid;
                        }
                    }
                }
            }
        }
        ax[i] = fx;
        ay[i] = fy;
        phi[i] = pot;
    }
    *visits_out = visits;
    *multipoles_out = multipoles;
}

static void compute_energy(const Bodies *bd, double *ke_out, double *pe_out) {
    double ke = 0.0;
    double pe = 0.0;
    for (int i = 0; i < N_BODIES; i++) {
        double m = bd->pm[i];
        double vx = bd->vx[i];
        double vy = bd->vy[i];
        ke += 0.5 * m * (vx * vx + vy * vy);
        pe += 0.5 * m * bd->phi[i];
    }
    *ke_out = ke;
    *pe_out = pe;
}

static Hash64 hash_round(Hash64 h, const Bodies *bd, int64_t ke0_e6, int64_t pe0_e6,
                         int64_t ke1_e6, int64_t pe1_e6, int64_t nt, int64_t vt, int64_t mt) {
    for (int i = 0; i < N_BODIES; i++) {
        h = fnv64_i64(h, round_i64(bd->px[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(bd->py[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(bd->vx[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(bd->vy[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(bd->phi[i] * 1.0e6));
    }
    h = fnv64_i64(h, ke0_e6);
    h = fnv64_i64(h, pe0_e6);
    h = fnv64_i64(h, ke1_e6);
    h = fnv64_i64(h, pe1_e6);
    h = fnv64_i64(h, nt);
    h = fnv64_i64(h, vt);
    h = fnv64_i64(h, mt);
    return h;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int rounds = BASE_ROUNDS * scale;

    Bodies bd;
    bd.px = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.py = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.pm = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.vx = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.vy = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.ax = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.ay = (double *)calloc((size_t)N_BODIES, sizeof(double));
    bd.phi = (double *)calloc((size_t)N_BODIES, sizeof(double));
    double *ax_next = (double *)calloc((size_t)N_BODIES, sizeof(double));
    double *ay_next = (double *)calloc((size_t)N_BODIES, sizeof(double));

    QuadTree qt;
    qt.cx = (double *)calloc((size_t)MAX_NODES, sizeof(double));
    qt.cy = (double *)calloc((size_t)MAX_NODES, sizeof(double));
    qt.half = (double *)calloc((size_t)MAX_NODES, sizeof(double));
    qt.mass = (double *)calloc((size_t)MAX_NODES, sizeof(double));
    qt.cmx = (double *)calloc((size_t)MAX_NODES, sizeof(double));
    qt.cmy = (double *)calloc((size_t)MAX_NODES, sizeof(double));
    qt.ch = (int *)calloc((size_t)(MAX_NODES * 4), sizeof(int));
    qt.body = (int *)calloc((size_t)MAX_NODES, sizeof(int));
    qt.n_nodes = 0;

    int *stk = (int *)calloc((size_t)STACK_CAP, sizeof(int));

    int64_t nodes_total = 0;
    int64_t visits_total = 0;
    int64_t multipoles_total = 0;
    int64_t last_ke0_e6 = 0;
    int64_t last_pe0_e6 = 0;
    int64_t last_ke1_e6 = 0;
    int64_t last_pe1_e6 = 0;
    double max_drift = 0.0;
    Hash64 h = {3421674724U, 2216829733U};

    for (int rnd = 0; rnd < rounds; rnd++) {
        init_bodies(&bd, 135792468LL + (int64_t)rnd * 104729LL);
        build_quadtree(&qt, bd.px, bd.py, bd.pm);
        int64_t vis0 = 0;
        int64_t mul0 = 0;
        eval_forces(&qt, bd.px, bd.py, bd.ax, bd.ay, bd.phi, stk, &vis0, &mul0);

        double ke0 = 0.0;
        double pe0 = 0.0;
        compute_energy(&bd, &ke0, &pe0);

        int64_t r_nt = qt.n_nodes;
        int64_t r_vt = vis0;
        int64_t r_mt = mul0;

        for (int step = 0; step < STEPS_PER_ROUND; step++) {
            for (int i = 0; i < N_BODIES; i++) {
                bd.px[i] = bd.px[i] + bd.vx[i] * DT + bd.ax[i] * HALF_DT2;
                bd.py[i] = bd.py[i] + bd.vy[i] * DT + bd.ay[i] * HALF_DT2;
            }
            build_quadtree(&qt, bd.px, bd.py, bd.pm);
            int64_t vis = 0;
            int64_t mul = 0;
            eval_forces(&qt, bd.px, bd.py, ax_next, ay_next, bd.phi, stk, &vis, &mul);
            for (int i = 0; i < N_BODIES; i++) {
                bd.vx[i] = bd.vx[i] + (bd.ax[i] + ax_next[i]) * HALF_DT;
                bd.vy[i] = bd.vy[i] + (bd.ay[i] + ay_next[i]) * HALF_DT;
                bd.ax[i] = ax_next[i];
                bd.ay[i] = ay_next[i];
            }
            r_nt += qt.n_nodes;
            r_vt += vis;
            r_mt += mul;
        }

        double ke1 = 0.0;
        double pe1 = 0.0;
        compute_energy(&bd, &ke1, &pe1);
        double drift = fabs_d((ke1 + pe1) - (ke0 + pe0));
        if (drift > max_drift) max_drift = drift;

        last_ke0_e6 = round_i64(ke0 * 1.0e6);
        last_pe0_e6 = round_i64(pe0 * 1.0e6);
        last_ke1_e6 = round_i64(ke1 * 1.0e6);
        last_pe1_e6 = round_i64(pe1 * 1.0e6);

        nodes_total += r_nt;
        visits_total += r_vt;
        multipoles_total += r_mt;
        h = hash_round(h, &bd, last_ke0_e6, last_pe0_e6, last_ke1_e6, last_pe1_e6, r_nt, r_vt,
                       r_mt);
    }

    int64_t max_drift_e6 = round_i64(max_drift * 1.0e6);
    int64_t direct_ops =
        (int64_t)rounds * (int64_t)(STEPS_PER_ROUND + 1) * (int64_t)N_BODIES * (int64_t)N_BODIES;
    int ok =
        (nodes_total > 0 && multipoles_total > 0 && visits_total < direct_ops && max_drift < 1.0)
            ? 1
            : 0;

    printf("sim_nbody_barnes_hut_quadtree scale=%d n=%d steps=%d rounds=%d theta_e2=50 nodes=%lld"
           " visits=%lld multipoles=%lld ke0_e6=%lld pe0_e6=%lld ke1_e6=%lld pe1_e6=%lld"
           " max_drift_e6=%lld ok=%d checksum=%08x%08x\n",
           scale, N_BODIES, STEPS_PER_ROUND, rounds, (long long)nodes_total,
           (long long)visits_total, (long long)multipoles_total, (long long)last_ke0_e6,
           (long long)last_pe0_e6, (long long)last_ke1_e6, (long long)last_pe1_e6,
           (long long)max_drift_e6, ok, h.hi, h.lo);

    free(bd.px);
    free(bd.py);
    free(bd.pm);
    free(bd.vx);
    free(bd.vy);
    free(bd.ax);
    free(bd.ay);
    free(bd.phi);
    free(ax_next);
    free(ay_next);
    free(qt.cx);
    free(qt.cy);
    free(qt.half);
    free(qt.mass);
    free(qt.cmx);
    free(qt.cmy);
    free(qt.ch);
    free(qt.body);
    free(stk);
    return ok ? 0 : 1;
}
