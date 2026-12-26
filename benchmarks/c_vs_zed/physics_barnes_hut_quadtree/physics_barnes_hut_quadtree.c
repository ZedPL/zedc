/* 2D Barnes-Hut Quadtree Multipole N-Body Gravity + Symplectic Leapfrog Integrator Benchmark.
 *
 * Simulates N=1024 gravitating particles in two colliding rotating Plummer-like disks over
 * 24 * scale Kick-Drift-Kick (Velocity Verlet) steps using a flat-array lazy-allocated quadtree
 * with bottom-up monopole + quadrupole (2nd-order) moments and iterative stack traversal.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_BODIES = 1024,
    BASE_STEPS = 24,
    MAX_NODES = 8192,
    MAX_DEPTH = 28,
    STACK_CAP = 64
};

static const double DT = 0.0125;
static const double HALF_DT = 0.00625;
static const double THETA2 = 0.3025;
static const double SOFT2 = 0.04;
static const double G_CONST = 1.0;

typedef struct {
    double px[N_BODIES];
    double py[N_BODIES];
    double vx[N_BODIES];
    double vy[N_BODIES];
    double ax[N_BODIES];
    double ay[N_BODIES];
    double mass[N_BODIES];

    int q_child[MAX_NODES * 4];
    int q_body[MAX_NODES];
    double q_cx[MAX_NODES];
    double q_cy[MAX_NODES];
    double q_hs[MAX_NODES];
    double q_mass[MAX_NODES];
    double q_comx[MAX_NODES];
    double q_comy[MAX_NODES];
    double q_qxx[MAX_NODES];
    double q_qxy[MAX_NODES];
    double q_qyy[MAX_NODES];

    int stk[STACK_CAP];
    int node_count;
    int64_t total_nodes_built;
    int64_t total_visits;
    int64_t total_multipoles;
    int64_t total_leaves;
} Sim;

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static double lcg_unit(uint32_t s) {
    return (double)s / 4294967296.0;
}

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (u >> (k * 8)) & 255ULL;
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

static void init_bodies(Sim *sim) {
    uint32_t rng = 0x5EED1234U;
    for (int i = 0; i < N_BODIES; i++) {
        int half = N_BODIES / 2;
        int gal = (i < half) ? 0 : 1;
        double gcx = (gal == 0) ? -4.5 : 4.5;
        double gcy = (gal == 0) ? -1.5 : 1.5;
        double gvx = (gal == 0) ? 0.45 : -0.45;
        double gvy = (gal == 0) ? 0.18 : -0.18;

        rng = lcg_next(rng);
        double u1 = lcg_unit(rng);
        rng = lcg_next(rng);
        double u2 = lcg_unit(rng);
        rng = lcg_next(rng);
        double u3 = lcg_unit(rng);

        /* Rational unit-circle parameterization (purely algebraic, bit-exact across platforms). */
        double t = (u1 - 0.5) * 4.0;
        double t2 = t * t;
        double inv_d = 1.0 / (1.0 + t2);
        double cs = (1.0 - t2) * inv_d;
        double sn = (2.0 * t) * inv_d;
        if ((i & 1) != 0) {
            cs = -cs;
            sn = -sn;
        }

        double rad = 0.35 + 3.2 * sqrt(u2);
        double dx = rad * cs;
        double dy = rad * sn;
        double v_circ = sqrt(18.0 / sqrt(rad * rad + 0.64));
        double spin = (gal == 0) ? 1.0 : -1.0;

        sim->px[i] = gcx + dx;
        sim->py[i] = gcy + dy;
        sim->vx[i] = gvx - spin * v_circ * sn;
        sim->vy[i] = gvy + spin * v_circ * cs;
        sim->ax[i] = 0.0;
        sim->ay[i] = 0.0;
        sim->mass[i] = 0.05 + 0.15 * u3;
    }
}

static int alloc_node(Sim *sim, double cx, double cy, double hs) {
    int idx = sim->node_count;
    sim->node_count = idx + 1;
    int base = idx * 4;
    sim->q_child[base] = -1;
    sim->q_child[base + 1] = -1;
    sim->q_child[base + 2] = -1;
    sim->q_child[base + 3] = -1;
    sim->q_body[idx] = -1;
    sim->q_cx[idx] = cx;
    sim->q_cy[idx] = cy;
    sim->q_hs[idx] = hs;
    sim->q_mass[idx] = 0.0;
    sim->q_comx[idx] = 0.0;
    sim->q_comy[idx] = 0.0;
    sim->q_qxx[idx] = 0.0;
    sim->q_qxy[idx] = 0.0;
    sim->q_qyy[idx] = 0.0;
    return idx;
}

static int ensure_child(Sim *sim, int node, int q) {
    int slot = node * 4 + q;
    int c = sim->q_child[slot];
    if (c >= 0) return c;
    double nhs = sim->q_hs[node] * 0.5;
    double ncx = sim->q_cx[node] + (((q & 1) != 0) ? nhs : -nhs);
    double ncy = sim->q_cy[node] + (((q & 2) != 0) ? nhs : -nhs);
    int nc = alloc_node(sim, ncx, ncy, nhs);
    sim->q_child[slot] = nc;
    return nc;
}

static void insert_body(Sim *sim, int b) {
    double bx = sim->px[b];
    double by = sim->py[b];
    int cur = 0;
    int depth = 0;
    while (depth < MAX_DEPTH) {
        int existing = sim->q_body[cur];
        if (existing == -1) {
            sim->q_body[cur] = b;
            return;
        }
        if (existing >= 0) {
            if (sim->node_count + 2 >= MAX_NODES) return;
            sim->q_body[cur] = -2;
            int oq = ((sim->px[existing] >= sim->q_cx[cur]) ? 1 : 0)
                   + ((sim->py[existing] >= sim->q_cy[cur]) ? 2 : 0);
            int oc = ensure_child(sim, cur, oq);
            sim->q_body[oc] = existing;
        }
        if (sim->node_count + 1 >= MAX_NODES) return;
        int q = ((bx >= sim->q_cx[cur]) ? 1 : 0) + ((by >= sim->q_cy[cur]) ? 2 : 0);
        cur = ensure_child(sim, cur, q);
        depth++;
    }
}

static void compute_moments(Sim *sim) {
    /* Bottom-up monopole + quadrupole accumulation (reverse index order is valid post-order). */
    for (int n = sim->node_count - 1; n >= 0; n--) {
        int b = sim->q_body[n];
        if (b >= 0) {
            sim->q_mass[n] = sim->mass[b];
            sim->q_comx[n] = sim->px[b];
            sim->q_comy[n] = sim->py[b];
        } else if (b == -2) {
            int base = n * 4;
            double mtot = 0.0;
            double wx = 0.0;
            double wy = 0.0;
            for (int q = 0; q < 4; q++) {
                int c = sim->q_child[base + q];
                if (c >= 0) {
                    double cm = sim->q_mass[c];
                    mtot += cm;
                    wx += cm * sim->q_comx[c];
                    wy += cm * sim->q_comy[c];
                }
            }
            if (mtot > 0.0) {
                double inv_m = 1.0 / mtot;
                double cx = wx * inv_m;
                double cy = wy * inv_m;
                double qxx = 0.0;
                double qxy = 0.0;
                double qyy = 0.0;
                for (int q = 0; q < 4; q++) {
                    int c = sim->q_child[base + q];
                    if (c >= 0) {
                        double cm = sim->q_mass[c];
                        double dx = sim->q_comx[c] - cx;
                        double dy = sim->q_comy[c] - cy;
                        qxx += sim->q_qxx[c] + cm * dx * dx;
                        qxy += sim->q_qxy[c] + cm * dx * dy;
                        qyy += sim->q_qyy[c] + cm * dy * dy;
                    }
                }
                sim->q_mass[n] = mtot;
                sim->q_comx[n] = cx;
                sim->q_comy[n] = cy;
                sim->q_qxx[n] = qxx;
                sim->q_qxy[n] = qxy;
                sim->q_qyy[n] = qyy;
            }
        }
    }
    sim->total_nodes_built += (int64_t)sim->node_count;
}

static void build_quadtree(Sim *sim) {
    double minx = sim->px[0], maxx = sim->px[0];
    double miny = sim->py[0], maxy = sim->py[0];
    for (int i = 1; i < N_BODIES; i++) {
        double x = sim->px[i];
        double y = sim->py[i];
        if (x < minx) minx = x;
        if (x > maxx) maxx = x;
        if (y < miny) miny = y;
        if (y > maxy) maxy = y;
    }
    double rcx = 0.5 * (minx + maxx);
    double rcy = 0.5 * (miny + maxy);
    double sx = maxx - minx;
    double sy = maxy - miny;
    double hs = 0.5 * ((sx > sy) ? sx : sy) + 0.0625;

    sim->node_count = 0;
    alloc_node(sim, rcx, rcy, hs);
    for (int i = 0; i < N_BODIES; i++) {
        insert_body(sim, i);
    }
    compute_moments(sim);
}

static void eval_forces(Sim *sim) {
    int64_t visits = 0;
    int64_t multipoles = 0;
    int64_t leaves = 0;
    for (int i = 0; i < N_BODIES; i++) {
        double ix = sim->px[i];
        double iy = sim->py[i];
        double fx = 0.0;
        double fy = 0.0;
        int sp = 1;
        sim->stk[0] = 0;
        while (sp > 0) {
            sp--;
            int n = sim->stk[sp];
            visits++;
            int b = sim->q_body[n];
            if (b >= 0) {
                if (b != i) {
                    double dx = sim->q_comx[n] - ix;
                    double dy = sim->q_comy[n] - iy;
                    double r2 = dx * dx + dy * dy + SOFT2;
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r3 = inv_r / r2;
                    double f = G_CONST * sim->q_mass[n] * inv_r3;
                    fx += f * dx;
                    fy += f * dy;
                    leaves++;
                }
            } else if (b == -2) {
                double dx = sim->q_comx[n] - ix;
                double dy = sim->q_comy[n] - iy;
                double r2 = dx * dx + dy * dy + SOFT2;
                double sz = 2.0 * sim->q_hs[n];
                if (sz * sz < THETA2 * r2) {
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r2 = 1.0 / r2;
                    double inv_r3 = inv_r * inv_r2;
                    double inv_r5 = inv_r3 * inv_r2;
                    double fm = G_CONST * sim->q_mass[n] * inv_r3;

                    double qxx = sim->q_qxx[n];
                    double qxy = sim->q_qxy[n];
                    double qyy = sim->q_qyy[n];
                    double qdx = qxx * dx + qxy * dy;
                    double qdy = qxy * dx + qyy * dy;
                    double qd = dx * qdx + dy * qdy;
                    double trq = qxx + qyy;
                    double coeff = 7.5 * qd * inv_r2 - 1.5 * trq;

                    fx += fm * dx + G_CONST * inv_r5 * (-3.0 * qdx + coeff * dx);
                    fy += fm * dy + G_CONST * inv_r5 * (-3.0 * qdy + coeff * dy);
                    multipoles++;
                } else {
                    int base = n * 4;
                    for (int q = 0; q < 4; q++) {
                        int c = sim->q_child[base + q];
                        if (c >= 0 && sp < STACK_CAP) {
                            sim->stk[sp] = c;
                            sp++;
                        }
                    }
                }
            }
        }
        sim->ax[i] = fx;
        sim->ay[i] = fy;
    }
    sim->total_visits += visits;
    sim->total_multipoles += multipoles;
    sim->total_leaves += leaves;
}

static void step_leapfrog(Sim *sim) {
    for (int i = 0; i < N_BODIES; i++) {
        double nvx = sim->vx[i] + HALF_DT * sim->ax[i];
        double nvy = sim->vy[i] + HALF_DT * sim->ay[i];
        sim->vx[i] = nvx;
        sim->vy[i] = nvy;
        sim->px[i] += DT * nvx;
        sim->py[i] += DT * nvy;
    }
    build_quadtree(sim);
    eval_forces(sim);
    for (int i = 0; i < N_BODIES; i++) {
        sim->vx[i] += HALF_DT * sim->ax[i];
        sim->vy[i] += HALF_DT * sim->ay[i];
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int steps = BASE_STEPS * scale;
    Sim *sim = (Sim *)calloc(1, sizeof(Sim));
    if (sim == NULL) return 1;

    init_bodies(sim);
    build_quadtree(sim);
    eval_forces(sim);
    for (int s = 0; s < steps; s++) {
        step_leapfrog(sim);
    }

    double ke = 0.0;
    double momx = 0.0;
    double momy = 0.0;
    double rg2 = 0.0;
    double mtot = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N_BODIES; i++) {
        double m = sim->mass[i];
        double x = sim->px[i];
        double y = sim->py[i];
        double vx = sim->vx[i];
        double vy = sim->vy[i];
        ke += 0.5 * m * (vx * vx + vy * vy);
        momx += m * vx;
        momy += m * vy;
        rg2 += m * (x * x + y * y);
        mtot += m;
        h = fnv64_step(h, round_i64(x * 100000.0));
        h = fnv64_step(h, round_i64(y * 100000.0));
        h = fnv64_step(h, round_i64(vx * 100000.0));
        h = fnv64_step(h, round_i64(vy * 100000.0));
    }
    double rgyr = sqrt(rg2 / mtot);
    double pmag = sqrt(momx * momx + momy * momy);

    printf("physics_barnes_hut_quadtree scale=%d bodies=%d steps=%d\n", scale, N_BODIES, steps);
    printf("tree nodes_built=%lld visits=%lld multipoles=%lld leaves=%lld\n",
           (long long)sim->total_nodes_built, (long long)sim->total_visits,
           (long long)sim->total_multipoles, (long long)sim->total_leaves);
    printf("result ke_e4=%lld rgyr_e4=%lld pmag_e4=%lld state_fnv64=%016llx\n",
           (long long)round_i64(ke * 10000.0), (long long)round_i64(rgyr * 10000.0),
           (long long)round_i64(pmag * 10000.0), (unsigned long long)h);

    free(sim);
    return 0;
}
