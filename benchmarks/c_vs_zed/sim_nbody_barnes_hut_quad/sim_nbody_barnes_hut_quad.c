/*
 * 2D Barnes-Hut Quadtree N-Body Gravitational Force + Leapfrog Integration Benchmark (C99).
 *
 * Twin colliding exponential-disk galaxies with central cores (N = 1024 bodies), iterative flat-array
 * quadtree construction, bottom-up center-of-mass multipoles with child compaction, explicit-stack
 * Barnes-Hut opening-angle traversal (theta = 0.5, Plummer softening eps2 = 2.5e-3), symplectic
 * kick-drift-kick leapfrog integration, energy & angular-momentum diagnostics, and IEEE-754 FNV-1a.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 1024
#define MAX_NODES 8192
#define MAX_DEPTH 24
#define BASE_STEPS 16
#define STACK_CAP 128

#define THETA2 0.25
#define EPS2 0.0025
#define DT 0.0125
#define HALF_DT 0.00625

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 0x7FFFFFFFLL;
}

static Fnv64 fnv64_step(Fnv64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t xhi = (uint64_t)(h.hi ^ whi);
    uint64_t nhi = (xhi * 435ULL + (xlo & 0xFFFFFFULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Fnv64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static Fnv64 fnv64_f64(Fnv64 h, double x) {
    if (x == 0.0) {
        return fnv64_step(h, 0U, 0U);
    }
    double ax = x < 0.0 ? (0.0 - x) : x;
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? (ax * 1024.0) : ax;
    int e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e += 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e -= 1;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    uint32_t mhi = ((uint32_t)(int64_t)t) & 0xFFFFFU;
    uint32_t sign_bit = x < 0.0 ? 2147483648U : 0U;
    uint32_t whi = sign_bit + ((uint32_t)e) * 1048576U + mhi;
    uint32_t wlo = (uint32_t)((uint64_t)(int64_t)((t - (double)mhi) * 4294967296.0) & 0xFFFFFFFFULL);
    return fnv64_step(h, whi, wlo);
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 1000) {
            return 0;
        }
        acc = acc * 10 + (int)(c - '0');
    }
    return (acc > 0 && acc <= 1000) ? acc : 0;
}

static int parse_scale_args(int argc, char **argv) {
    int scale = 1;
    int expect_val = 0;
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (expect_val) {
            int v = parse_pos_int(arg);
            if (v > 0) {
                scale = v;
            }
            expect_val = 0;
        } else if (strcmp(arg, "--scale") == 0) {
            expect_val = 1;
        } else if (strncmp(arg, "--scale=", 8) == 0) {
            int v = parse_pos_int(arg + 8);
            if (v > 0) {
                scale = v;
            }
        } else {
            int v = parse_pos_int(arg);
            if (v > 0) {
                scale = v;
            }
        }
    }
    return scale;
}

static void sample_unit_dir(int64_t *seed_io, double *ux_out, double *uy_out) {
    int64_t s = *seed_io;
    double ux = 1.0;
    double uy = 0.0;
    double s2 = 0.0;
    while (s2 <= 0.01 || s2 > 1.0) {
        int64_t s1 = lcg_next(s);
        int64_t s2s = lcg_next(s1);
        double nx = (double)(s1 & 65535LL) / 32768.0 - 1.0;
        double ny = (double)(s2s & 65535LL) / 32768.0 - 1.0;
        ux = nx;
        uy = ny;
        s2 = nx * nx + ny * ny;
        s = s2s;
    }
    double inv = 1.0 / sqrt(s2);
    *ux_out = ux * inv;
    *uy_out = uy * inv;
    *seed_io = s;
}

static void init_twin_galaxies(double *px, double *py, double *pm, double *vx, double *vy) {
    int64_t seed = 20261225LL;
    double inv_n = 1.0 / (double)N_BODIES;
    int half_n = N_BODIES / 2;
    for (int i = 0; i < N_BODIES; ++i) {
        int g = (i < half_n) ? 0 : 1;
        double gx = (g == 0) ? -1.45 : 1.45;
        double gy = (g == 0) ? -0.35 : 0.35;
        double gvx = (g == 0) ? 0.24 : -0.24;
        double gvy = (g == 0) ? 0.18 : -0.18;
        double spin = (g == 0) ? 1.0 : -1.0;

        if (i == 0 || i == half_n) {
            px[i] = gx;
            py[i] = gy;
            pm[i] = 0.12;
            vx[i] = gvx;
            vy[i] = gvy;
        } else {
            int64_t s1 = lcg_next(seed);
            double u = 0.03 + 0.94 * ((double)(s1 & 65535LL) / 65536.0);
            double r = 0.14 + 1.35 * (u / (1.0 - 0.55 * u));
            double ux = 1.0;
            double uy = 0.0;
            seed = s1;
            sample_unit_dir(&seed, &ux, &uy);
            double rx = r * ux;
            double ry = r * uy;

            int64_t s2 = lcg_next(seed);
            int64_t s3 = lcg_next(s2);
            int64_t s4 = lcg_next(s3);
            double m_enc = 0.12 + 0.44 * (r * r / (r * r + 0.64));
            double v_circ = sqrt(m_enc / sqrt(r * r + 0.08));
            double jitter_r = ((double)(s2 & 65535LL) / 32768.0 - 1.0) * 0.08 * v_circ;
            double jitter_t = ((double)(s3 & 65535LL) / 32768.0 - 1.0) * 0.06 * v_circ;
            double tx = -spin * uy;
            double ty = spin * ux;

            px[i] = gx + rx;
            py[i] = gy + ry;
            pm[i] = (0.65 + 0.70 * ((double)(s4 & 65535LL) / 65536.0)) * inv_n;
            vx[i] = gvx + (v_circ + jitter_t) * tx + jitter_r * ux;
            vy[i] = gvy + (v_circ + jitter_t) * ty + jitter_r * uy;
            seed = s4;
        }
    }
}

typedef struct {
    double cx[MAX_NODES];
    double cy[MAX_NODES];
    double half[MAX_NODES];
    double mass[MAX_NODES];
    double cmx[MAX_NODES];
    double cmy[MAX_NODES];
    int ch[MAX_NODES * 4];
    int ch_cnt[MAX_NODES];
    int body[MAX_NODES];
    int n_nodes;
} QuadTree;

static void init_node(QuadTree *qt, int nid, double x, double y, double h, int bv) {
    qt->cx[nid] = x;
    qt->cy[nid] = y;
    qt->half[nid] = h;
    qt->mass[nid] = 0.0;
    qt->cmx[nid] = 0.0;
    qt->cmy[nid] = 0.0;
    int b = nid * 4;
    qt->ch[b] = -1;
    qt->ch[b + 1] = -1;
    qt->ch[b + 2] = -1;
    qt->ch[b + 3] = -1;
    qt->ch_cnt[nid] = 0;
    qt->body[nid] = bv;
}

static int quad_of(const QuadTree *qt, int nid, double x, double y) {
    return (x >= qt->cx[nid] ? 1 : 0) + (y >= qt->cy[nid] ? 2 : 0);
}

static int spawn_child(QuadTree *qt, int parent, int q, int bv) {
    int nid = qt->n_nodes;
    double nh = qt->half[parent] * 0.5;
    double nx = qt->cx[parent] + ((q & 1) != 0 ? nh : (0.0 - nh));
    double ny = qt->cy[parent] + ((q & 2) != 0 ? nh : (0.0 - nh));
    init_node(qt, nid, nx, ny, nh, bv);
    qt->ch[parent * 4 + q] = nid;
    qt->n_nodes = nid + 1;
    return nid;
}

static void insert_body(QuadTree *qt, const double *px, const double *py, const double *pm, int i) {
    double x = px[i];
    double y = py[i];
    double m = pm[i];
    int cur = 0;
    int dp = 0;
    int done = 0;
    while (!done) {
        int b = qt->body[cur];
        if (b == -1) {
            qt->body[cur] = i;
            done = 1;
        } else if (b == -2) {
            int q = quad_of(qt, cur, x, y);
            int c = qt->ch[cur * 4 + q];
            if (c < 0) {
                if (qt->n_nodes < MAX_NODES) {
                    (void)spawn_child(qt, cur, q, i);
                }
                done = 1;
            } else {
                cur = c;
                dp += 1;
            }
        } else if (b == -3) {
            qt->mass[cur] = qt->mass[cur] + m;
            qt->cmx[cur] = qt->cmx[cur] + x * m;
            qt->cmy[cur] = qt->cmy[cur] + y * m;
            done = 1;
        } else {
            if (dp >= MAX_DEPTH || qt->n_nodes + 2 > MAX_NODES) {
                double om = pm[b];
                qt->mass[cur] = om + m;
                qt->cmx[cur] = px[b] * om + x * m;
                qt->cmy[cur] = py[b] * om + y * m;
                qt->body[cur] = -3;
                done = 1;
            } else {
                qt->body[cur] = -2;
                int qo = quad_of(qt, cur, px[b], py[b]);
                int qn = quad_of(qt, cur, x, y);
                int co = spawn_child(qt, cur, qo, b);
                if (qo != qn) {
                    (void)spawn_child(qt, cur, qn, i);
                    done = 1;
                } else {
                    cur = co;
                    dp += 1;
                }
            }
        }
    }
}

static void build_quadtree(QuadTree *qt, const double *px, const double *py, const double *pm) {
    double min_x = px[0];
    double max_x = px[0];
    double min_y = py[0];
    double max_y = py[0];
    for (int i = 1; i < N_BODIES; ++i) {
        if (px[i] < min_x) min_x = px[i];
        if (px[i] > max_x) max_x = px[i];
        if (py[i] < min_y) min_y = py[i];
        if (py[i] > max_y) max_y = py[i];
    }
    double rcx = 0.5 * (min_x + max_x);
    double rcy = 0.5 * (min_y + max_y);
    double span_x = max_x - min_x;
    double span_y = max_y - min_y;
    double span = span_x > span_y ? span_x : span_y;
    double rhalf = 0.5 * span * 1.02 + 0.001;

    init_node(qt, 0, rcx, rcy, rhalf, -1);
    qt->n_nodes = 1;
    for (int i = 0; i < N_BODIES; ++i) {
        insert_body(qt, px, py, pm, i);
    }

    for (int nid = qt->n_nodes - 1; nid >= 0; --nid) {
        int b = qt->body[nid];
        if (b >= 0) {
            qt->mass[nid] = pm[b];
            qt->cmx[nid] = px[b];
            qt->cmy[nid] = py[b];
            qt->ch_cnt[nid] = 0;
        } else if (b == -3) {
            double tm = qt->mass[nid];
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                qt->cmx[nid] = qt->cmx[nid] * inv_m;
                qt->cmy[nid] = qt->cmy[nid] * inv_m;
            }
            qt->ch_cnt[nid] = 0;
        } else if (b == -2) {
            int base = nid * 4;
            double tm = 0.0;
            double wx = 0.0;
            double wy = 0.0;
            int cnt = 0;
            for (int q = 0; q < 4; ++q) {
                int c = qt->ch[base + q];
                if (c >= 0) {
                    double cm = qt->mass[c];
                    tm = tm + cm;
                    wx = wx + qt->cmx[c] * cm;
                    wy = wy + qt->cmy[c] * cm;
                    qt->ch[base + cnt] = c;
                    cnt += 1;
                }
            }
            qt->mass[nid] = tm;
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                qt->cmx[nid] = wx * inv_m;
                qt->cmy[nid] = wy * inv_m;
            }
            qt->ch_cnt[nid] = cnt;
        }
    }
}

static void eval_forces(
    const QuadTree *qt,
    const double *px,
    const double *py,
    double *ax,
    double *ay,
    double *phi,
    int64_t *visits_out,
    int64_t *multipoles_out
) {
    int stk[STACK_CAP];
    int64_t visits = 0;
    int64_t multipoles = 0;

    for (int i = 0; i < N_BODIES; ++i) {
        double ix = px[i];
        double iy = py[i];
        double fx = 0.0;
        double fy = 0.0;
        double ph = 0.0;
        int sp = 1;
        stk[0] = 0;

        while (sp > 0) {
            sp -= 1;
            int nid = stk[sp];
            int b = qt->body[nid];
            if (b != -1 && b != i) {
                double dx = qt->cmx[nid] - ix;
                double dy = qt->cmy[nid] - iy;
                double d2 = dx * dx + dy * dy;
                double s = 2.0 * qt->half[nid];
                int accept = (b >= 0 || b == -3 || (s * s < THETA2 * d2));
                if (accept) {
                    double r2 = d2 + EPS2;
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r3 = inv_r * inv_r * inv_r;
                    double m = qt->mass[nid];
                    double f = m * inv_r3;
                    fx = fx + f * dx;
                    fy = fy + f * dy;
                    ph = ph - m * inv_r;
                    visits += 1;
                    if (b == -2) {
                        multipoles += 1;
                    }
                } else {
                    int base = nid * 4;
                    int cnt = qt->ch_cnt[nid];
                    for (int k = 0; k < cnt; ++k) {
                        if (sp < STACK_CAP) {
                            stk[sp] = qt->ch[base + k];
                            sp += 1;
                        }
                    }
                }
            }
        }
        ax[i] = fx;
        ay[i] = fy;
        phi[i] = ph;
    }

    *visits_out = visits;
    *multipoles_out = multipoles;
}

static void compute_diagnostics(
    const double *px,
    const double *py,
    const double *pm,
    const double *vx,
    const double *vy,
    const double *phi,
    double *ke_out,
    double *pe_out,
    double *lz_out
) {
    double ke = 0.0;
    double pe = 0.0;
    double lz = 0.0;
    for (int i = 0; i < N_BODIES; ++i) {
        double m = pm[i];
        ke = ke + 0.5 * m * (vx[i] * vx[i] + vy[i] * vy[i]);
        pe = pe + 0.5 * m * phi[i];
        lz = lz + m * (px[i] * vy[i] - py[i] * vx[i]);
    }
    *ke_out = ke;
    *pe_out = pe;
    *lz_out = lz;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int steps = BASE_STEPS * scale;

    static double px[N_BODIES];
    static double py[N_BODIES];
    static double pm[N_BODIES];
    static double vx[N_BODIES];
    static double vy[N_BODIES];
    static double ax[N_BODIES];
    static double ay[N_BODIES];
    static double phi[N_BODIES];
    static QuadTree qt;

    init_twin_galaxies(px, py, pm, vx, vy);
    build_quadtree(&qt, px, py, pm);
    int64_t vis0 = 0;
    int64_t mul0 = 0;
    eval_forces(&qt, px, py, ax, ay, phi, &vis0, &mul0);

    double ke0 = 0.0, pe0 = 0.0, lz0 = 0.0;
    compute_diagnostics(px, py, pm, vx, vy, phi, &ke0, &pe0, &lz0);

    int64_t nodes_total = qt.n_nodes;
    int64_t visits_total = vis0;
    int64_t multipoles_total = mul0;

    for (int step = 0; step < steps; ++step) {
        for (int i = 0; i < N_BODIES; ++i) {
            vx[i] = vx[i] + HALF_DT * ax[i];
            vy[i] = vy[i] + HALF_DT * ay[i];
            px[i] = px[i] + DT * vx[i];
            py[i] = py[i] + DT * vy[i];
        }
        build_quadtree(&qt, px, py, pm);
        int64_t vis = 0;
        int64_t mul = 0;
        eval_forces(&qt, px, py, ax, ay, phi, &vis, &mul);
        for (int i = 0; i < N_BODIES; ++i) {
            vx[i] = vx[i] + HALF_DT * ax[i];
            vy[i] = vy[i] + HALF_DT * ay[i];
        }
        nodes_total += qt.n_nodes;
        visits_total += vis;
        multipoles_total += mul;
    }

    double ke1 = 0.0, pe1 = 0.0, lz1 = 0.0;
    compute_diagnostics(px, py, pm, vx, vy, phi, &ke1, &pe1, &lz1);
    double drift = fabs((ke1 + pe1) - (ke0 + pe0));
    double lz_drift = fabs(lz1 - lz0);

    Fnv64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    for (int i = 0; i < N_BODIES; ++i) {
        h = fnv64_f64(h, px[i]);
        h = fnv64_f64(h, py[i]);
        h = fnv64_f64(h, vx[i]);
        h = fnv64_f64(h, vy[i]);
        h = fnv64_f64(h, ax[i]);
        h = fnv64_f64(h, ay[i]);
        h = fnv64_f64(h, phi[i]);
    }

    printf(
        "sim_nbody_barnes_hut_quad scale=%d n=%d steps=%d theta_e2=50 eps2_e4=25\n"
        "tree nodes_total=%lld visits_total=%lld multipoles_total=%lld\n"
        "energy ke0_e6=%lld pe0_e6=%lld ke1_e6=%lld pe1_e6=%lld drift_e6=%lld lz1_e6=%lld lz_drift_e6=%lld\n"
        "checksum fnv64=%08x%08x\n",
        scale,
        N_BODIES,
        steps,
        (long long)nodes_total,
        (long long)visits_total,
        (long long)multipoles_total,
        (long long)round_i64(ke0 * 1.0e6),
        (long long)round_i64(pe0 * 1.0e6),
        (long long)round_i64(ke1 * 1.0e6),
        (long long)round_i64(pe1 * 1.0e6),
        (long long)round_i64(drift * 1.0e6),
        (long long)round_i64(lz1 * 1.0e6),
        (long long)round_i64(lz_drift * 1.0e6),
        h.hi,
        h.lo
    );
    return 0;
}
