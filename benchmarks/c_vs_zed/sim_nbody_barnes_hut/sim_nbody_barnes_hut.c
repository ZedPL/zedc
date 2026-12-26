/*
 * 2D Barnes-Hut Quadtree N-Body Gravitational Force + Leapfrog Integration Benchmark (C99).
 *
 * 4x4 grid of 16 interacting exponential-disk star clusters with central cores (N = 4096 bodies,
 * theta = 0.5, 20 kick-drift-kick leapfrog steps at scale=1), iterative flat-array quadtree
 * construction, bottom-up center-of-mass multipole aggregation, preorder skip-threaded packed
 * tree compaction for zero-stack force traversal, Plummer softening (eps2 = 0.01), exact
 * kinetic/potential energy and linear/angular momentum diagnostics, and IEEE-754 FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 4096
#define MAX_NODES 32768
#define MAX_DEPTH 24
#define BASE_STEPS 20
#define STACK_CAP 128

#define INV_THETA2 4.0
#define EPS2 0.01
#define DT 0.005
#define HALF_DT 0.0025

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
    for (int tries = 0; tries < 32; ++tries) {
        s = lcg_next(s);
        double a = (double)s / 1073741824.0 - 1.0;
        s = lcg_next(s);
        double b = (double)s / 1073741824.0 - 1.0;
        double r2 = a * a + b * b;
        if (r2 > 0.0001 && r2 <= 1.0) {
            double inv_r = 1.0 / sqrt(r2);
            ux = a * inv_r;
            uy = b * inv_r;
            break;
        }
    }
    *seed_io = s;
    *ux_out = ux;
    *uy_out = uy;
}

typedef struct {
    double cx[MAX_NODES];
    double cy[MAX_NODES];
    double half[MAX_NODES];
    double mass[MAX_NODES];
    double cmx[MAX_NODES];
    double cmy[MAX_NODES];
    int ch[MAX_NODES * 4];
    int body[MAX_NODES];
    int sub_sz[MAX_NODES];
    double p_f[MAX_NODES * 4];
    int p_i[MAX_NODES * 2];
    int stk[STACK_CAP];
    int n_nodes;
    int p_count;
} QuadTree;

static void init_node(QuadTree *qt, int nid, double cx, double cy, double half, int b) {
    qt->cx[nid] = cx;
    qt->cy[nid] = cy;
    qt->half[nid] = half;
    qt->mass[nid] = 0.0;
    qt->cmx[nid] = 0.0;
    qt->cmy[nid] = 0.0;
    int base = nid * 4;
    qt->ch[base] = -1;
    qt->ch[base + 1] = -1;
    qt->ch[base + 2] = -1;
    qt->ch[base + 3] = -1;
    qt->body[nid] = b;
}

static int child_quad(double x, double y, double cx, double cy) {
    int qx = x >= cx ? 1 : 0;
    int qy = y >= cy ? 2 : 0;
    return qx + qy;
}

static void insert_body(QuadTree *qt, const double *px, const double *py, const double *pm, int bi) {
    double bx = px[bi];
    double by = py[bi];
    int cur = 0;
    int depth = 0;
    while (1) {
        int b = qt->body[cur];
        if (b == -1) {
            qt->body[cur] = bi;
            return;
        }
        if (b == -3) {
            double m_bi = pm[bi];
            qt->mass[cur] += m_bi;
            qt->cmx[cur] += bx * m_bi;
            qt->cmy[cur] += by * m_bi;
            return;
        }
        if (b >= 0) {
            if (depth >= MAX_DEPTH || qt->n_nodes + 2 >= MAX_NODES) {
                double m_old = pm[b];
                double m_new = pm[bi];
                qt->body[cur] = -3;
                qt->mass[cur] = m_old + m_new;
                qt->cmx[cur] = px[b] * m_old + bx * m_new;
                qt->cmy[cur] = py[b] * m_old + by * m_new;
                return;
            }
            int old_b = b;
            qt->body[cur] = -2;
            int q_old = child_quad(px[old_b], py[old_b], qt->cx[cur], qt->cy[cur]);
            double hh = 0.5 * qt->half[cur];
            double ncx = qt->cx[cur] + ((q_old & 1) ? hh : (0.0 - hh));
            double ncy = qt->cy[cur] + ((q_old & 2) ? hh : (0.0 - hh));
            int child_old = qt->n_nodes;
            qt->n_nodes += 1;
            init_node(qt, child_old, ncx, ncy, hh, old_b);
            qt->ch[cur * 4 + q_old] = child_old;
        }
        int q = child_quad(bx, by, qt->cx[cur], qt->cy[cur]);
        int slot = cur * 4 + q;
        int nxt = qt->ch[slot];
        if (nxt == -1) {
            if (qt->n_nodes >= MAX_NODES) {
                return;
            }
            double hh = 0.5 * qt->half[cur];
            double ncx = qt->cx[cur] + ((q & 1) ? hh : (0.0 - hh));
            double ncy = qt->cy[cur] + ((q & 2) ? hh : (0.0 - hh));
            int child_new = qt->n_nodes;
            qt->n_nodes += 1;
            init_node(qt, child_new, ncx, ncy, hh, bi);
            qt->ch[slot] = child_new;
            return;
        }
        cur = nxt;
        depth += 1;
    }
}

static void build_quadtree(QuadTree *qt, const double *px, const double *py, const double *pm) {
    double min_x = px[0];
    double max_x = px[0];
    double min_y = py[0];
    double max_y = py[0];
    for (int i = 1; i < N_BODIES; ++i) {
        double x = px[i];
        double y = py[i];
        if (x < min_x) min_x = x;
        if (x > max_x) max_x = x;
        if (y < min_y) min_y = y;
        if (y > max_y) max_y = y;
    }
    double rcx = 0.5 * (min_x + max_x);
    double rcy = 0.5 * (min_y + max_y);
    double span_x = max_x - min_x;
    double span_y = max_y - min_y;
    double span = span_x > span_y ? span_x : span_y;
    double rhalf = 0.5 * span * 1.02 + 0.001;

    qt->n_nodes = 1;
    init_node(qt, 0, rcx, rcy, rhalf, -1);
    for (int i = 0; i < N_BODIES; ++i) {
        insert_body(qt, px, py, pm, i);
    }

    for (int nid = qt->n_nodes - 1; nid >= 0; --nid) {
        int b = qt->body[nid];
        if (b >= 0) {
            qt->mass[nid] = pm[b];
            qt->cmx[nid] = px[b];
            qt->cmy[nid] = py[b];
            qt->sub_sz[nid] = 1;
        } else if (b == -3) {
            double tm = qt->mass[nid];
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                qt->cmx[nid] *= inv_m;
                qt->cmy[nid] *= inv_m;
            }
            qt->sub_sz[nid] = 1;
        } else if (b == -2) {
            int base = nid * 4;
            double tm = 0.0;
            double wx = 0.0;
            double wy = 0.0;
            int sz = 1;
            for (int q = 0; q < 4; ++q) {
                int c = qt->ch[base + q];
                if (c >= 0) {
                    double cm = qt->mass[c];
                    tm += cm;
                    wx += qt->cmx[c] * cm;
                    wy += qt->cmy[c] * cm;
                    sz += qt->sub_sz[c];
                }
            }
            qt->mass[nid] = tm;
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                qt->cmx[nid] = wx * inv_m;
                qt->cmy[nid] = wy * inv_m;
            }
            qt->sub_sz[nid] = sz;
        } else {
            qt->sub_sz[nid] = 0;
        }
    }

    int sp = 1;
    qt->stk[0] = 0;
    int pc = 0;
    while (sp > 0) {
        sp -= 1;
        int nid = qt->stk[sp];
        int b = qt->body[nid];
        if (b == -1) {
            continue;
        }
        double s = 2.0 * qt->half[nid];
        double s2_th2 = (b == -2) ? (s * s * INV_THETA2) : -1.0;
        int fb = pc * 4;
        int ib = pc * 2;
        qt->p_f[fb] = qt->cmx[nid];
        qt->p_f[fb + 1] = qt->cmy[nid];
        qt->p_f[fb + 2] = qt->mass[nid];
        qt->p_f[fb + 3] = s2_th2;
        qt->p_i[ib] = b;
        qt->p_i[ib + 1] = pc + qt->sub_sz[nid];
        pc += 1;
        if (b == -2) {
            int base = nid * 4;
            for (int q = 3; q >= 0; --q) {
                int c = qt->ch[base + q];
                if (c >= 0 && sp < STACK_CAP) {
                    qt->stk[sp] = c;
                    sp += 1;
                }
            }
        }
    }
    qt->p_count = pc;
}

static void eval_forces(
    const double *p_f,
    const int *p_i,
    int p_count,
    const double *px,
    const double *py,
    double *ax,
    double *ay,
    double *phi,
    int64_t *visits_out,
    int64_t *multipoles_out
) {
    int64_t visits = 0;
    int64_t multipoles = 0;

    for (int i = 0; i < N_BODIES; ++i) {
        double ix = px[i];
        double iy = py[i];
        double fx = 0.0;
        double fy = 0.0;
        double ph = 0.0;
        int p = 0;
        while (p < p_count) {
            int ib = p * 2;
            int b = p_i[ib];
            if (b == i) {
                p += 1;
            } else {
                int fb = p * 4;
                double dx = p_f[fb] - ix;
                double dy = p_f[fb + 1] - iy;
                double d2 = dx * dx + dy * dy;
                if (p_f[fb + 3] < d2) {
                    double r2 = d2 + EPS2;
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r3 = inv_r * inv_r * inv_r;
                    double m = p_f[fb + 2];
                    double f = m * inv_r3;
                    fx += f * dx;
                    fy += f * dy;
                    ph -= m * inv_r;
                    visits += 1;
                    if (b == -2) {
                        multipoles += 1;
                    }
                    p = p_i[ib + 1];
                } else {
                    p += 1;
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

static void init_galaxies(double *px, double *py, double *pm, double *vx, double *vy) {
    int64_t seed = 133742091LL;
    int per_cluster = N_BODIES / 16;
    double tot_m = 0.0;
    double mvx = 0.0;
    double mvy = 0.0;
    for (int i = 0; i < N_BODIES; ++i) {
        int g = i / per_cluster;
        int local_idx = i - g * per_cluster;
        int col = g & 3;
        int row = g >> 2;
        double gx = ((double)col - 1.5) * 14.0;
        double gy = ((double)row - 1.5) * 14.0;
        double gvx = (row < 2 ? 0.24 : -0.24) * (col == 0 || col == 3 ? 1.15 : 0.85);
        double gvy = (col < 2 ? -0.18 : 0.18) * (row == 0 || row == 3 ? 1.15 : 0.85);
        double core_m = ((col + row) & 1) == 0 ? 1.1 : 0.9;
        if (local_idx == 0) {
            px[i] = gx;
            py[i] = gy;
            pm[i] = core_m;
            vx[i] = gvx;
            vy[i] = gvy;
        } else {
            double ux = 1.0;
            double uy = 0.0;
            sample_unit_dir(&seed, &ux, &uy);
            seed = lcg_next(seed);
            double u_r = (double)seed / 2147483648.0;
            double rad = 0.20 + 1.5 * u_r;
            seed = lcg_next(seed);
            double u_m = (double)seed / 2147483648.0;
            double m = 0.0005 + 0.0010 * u_m;
            double m_enc = core_m + 0.35 * (rad / (rad + 0.6));
            double v_orb = sqrt(m_enc / (rad + 0.15)) * 0.82;
            double spin = (g & 1) == 0 ? 1.0 : -1.0;
            px[i] = gx + rad * ux;
            py[i] = gy + rad * uy;
            pm[i] = m;
            vx[i] = gvx - spin * v_orb * uy;
            vy[i] = gvy + spin * v_orb * ux;
        }
        tot_m += pm[i];
        mvx += pm[i] * vx[i];
        mvy += pm[i] * vy[i];
    }
    double cm_vx = mvx / tot_m;
    double cm_vy = mvy / tot_m;
    for (int i = 0; i < N_BODIES; ++i) {
        vx[i] -= cm_vx;
        vy[i] -= cm_vy;
    }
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
    double *px_mom_out,
    double *py_mom_out,
    double *lz_out
) {
    double ke = 0.0;
    double pe = 0.0;
    double mom_x = 0.0;
    double mom_y = 0.0;
    double lz = 0.0;
    for (int i = 0; i < N_BODIES; ++i) {
        double m = pm[i];
        double vxi = vx[i];
        double vyi = vy[i];
        ke += 0.5 * m * (vxi * vxi + vyi * vyi);
        pe += 0.5 * m * phi[i];
        mom_x += m * vxi;
        mom_y += m * vyi;
        lz += m * (px[i] * vyi - py[i] * vxi);
    }
    *ke_out = ke;
    *pe_out = pe;
    *px_mom_out = mom_x;
    *py_mom_out = mom_y;
    *lz_out = lz;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int steps = BASE_STEPS * scale;

    double *px = (double *)calloc(N_BODIES, sizeof(double));
    double *py = (double *)calloc(N_BODIES, sizeof(double));
    double *pm = (double *)calloc(N_BODIES, sizeof(double));
    double *vx = (double *)calloc(N_BODIES, sizeof(double));
    double *vy = (double *)calloc(N_BODIES, sizeof(double));
    double *ax = (double *)calloc(N_BODIES, sizeof(double));
    double *ay = (double *)calloc(N_BODIES, sizeof(double));
    double *phi = (double *)calloc(N_BODIES, sizeof(double));
    QuadTree *qt = (QuadTree *)calloc(1, sizeof(QuadTree));

    init_galaxies(px, py, pm, vx, vy);
    build_quadtree(qt, px, py, pm);
    int64_t vis0 = 0;
    int64_t mul0 = 0;
    eval_forces(qt->p_f, qt->p_i, qt->p_count, px, py, ax, ay, phi, &vis0, &mul0);

    double ke0 = 0.0, pe0 = 0.0, mx0 = 0.0, my0 = 0.0, lz0 = 0.0;
    compute_diagnostics(px, py, pm, vx, vy, phi, &ke0, &pe0, &mx0, &my0, &lz0);

    int64_t nodes_total = qt->n_nodes;
    int64_t visits_total = vis0;
    int64_t multipoles_total = mul0;

    for (int step = 0; step < steps; ++step) {
        for (int i = 0; i < N_BODIES; ++i) {
            double nvx = vx[i] + HALF_DT * ax[i];
            double nvy = vy[i] + HALF_DT * ay[i];
            vx[i] = nvx;
            vy[i] = nvy;
            px[i] += DT * nvx;
            py[i] += DT * nvy;
        }
        build_quadtree(qt, px, py, pm);
        int64_t vis = 0;
        int64_t mul = 0;
        eval_forces(qt->p_f, qt->p_i, qt->p_count, px, py, ax, ay, phi, &vis, &mul);
        for (int i = 0; i < N_BODIES; ++i) {
            vx[i] += HALF_DT * ax[i];
            vy[i] += HALF_DT * ay[i];
        }
        nodes_total += qt->n_nodes;
        visits_total += vis;
        multipoles_total += mul;
    }

    double ke1 = 0.0, pe1 = 0.0, mx1 = 0.0, my1 = 0.0, lz1 = 0.0;
    compute_diagnostics(px, py, pm, vx, vy, phi, &ke1, &pe1, &mx1, &my1, &lz1);

    Fnv64 h = { 3421674724U, 2216829733U };
    for (int i = 0; i < N_BODIES; ++i) {
        h = fnv64_f64(h, px[i]);
        h = fnv64_f64(h, py[i]);
        h = fnv64_f64(h, vx[i]);
        h = fnv64_f64(h, vy[i]);
        h = fnv64_f64(h, ax[i]);
        h = fnv64_f64(h, ay[i]);
        h = fnv64_f64(h, phi[i]);
    }
    h = fnv64_f64(h, ke1);
    h = fnv64_f64(h, pe1);
    h = fnv64_f64(h, mx1);
    h = fnv64_f64(h, my1);
    h = fnv64_f64(h, lz1);

    double drift = (ke1 + pe1) - (ke0 + pe0);
    if (drift < 0.0) drift = 0.0 - drift;
    double lz_drift = lz1 - lz0;
    if (lz_drift < 0.0) lz_drift = 0.0 - lz_drift;
    double mom_mag = sqrt(mx1 * mx1 + my1 * my1);

    printf(
        "sim_nbody_barnes_hut scale=%d n=%d steps=%d theta_e2=50 eps2_e4=100\n"
        "tree nodes_total=%lld visits_total=%lld multipoles_total=%lld\n"
        "energy ke0_e6=%lld pe0_e6=%lld ke1_e6=%lld pe1_e6=%lld drift_e6=%lld\n"
        "momentum px1_e6=%lld py1_e6=%lld pmag1_e6=%lld lz1_e6=%lld lz_drift_e6=%lld\n"
        "checksum fnv64=%08x%08x\n",
        scale, N_BODIES, steps,
        (long long)nodes_total, (long long)visits_total, (long long)multipoles_total,
        (long long)round_i64(ke0 * 1.0e6), (long long)round_i64(pe0 * 1.0e6),
        (long long)round_i64(ke1 * 1.0e6), (long long)round_i64(pe1 * 1.0e6),
        (long long)round_i64(drift * 1.0e6),
        (long long)round_i64(mx1 * 1.0e6), (long long)round_i64(my1 * 1.0e6),
        (long long)round_i64(mom_mag * 1.0e6),
        (long long)round_i64(lz1 * 1.0e6), (long long)round_i64(lz_drift * 1.0e6),
        h.hi, h.lo
    );

    free(qt);
    free(phi);
    free(ay);
    free(ax);
    free(vy);
    free(vx);
    free(pm);
    free(py);
    free(px);
    return 0;
}
