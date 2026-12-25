#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/*
 * 2D Barnes-Hut / Fast Multipole Method (p=4 Complex Multipole Expansion)
 * Gravitational N-Body Symplectic Leapfrog Integration Benchmark
 *
 * Flat-array bucketed quadtree (LEAF_CAP=8, MAX_DEPTH=14, MAX_NODES=4096):
 *   1. Deterministic twin-disk galaxy initialization (LCG + algebraic radial/angular sampling)
 *   2. Iterative flat-array quadtree construction with dynamic bounding box
 *   3. Bottom-up P2M (Particle-to-Multipole) & M2M (Multipole-to-Multipole) complex p=4 moments:
 *        M_k = sum_j m_j (z_j - z_c)^k,   k = 0..4
 *   4. Explicit-stack top-down force evaluation with Barnes-Hut MAC (s^2 < theta^2 * d^2):
 *        - Far-field M2P via complex Horner evaluation of sum_{k=0}^4 M_k / (z - z_c)^{k+1}
 *        - Near-field P2P direct softened 2D logarithmic gravity (eps^2 = 1e-4)
 *   5. Symplectic Kick-Drift-Kick (Velocity-Verlet) leapfrog time integration
 *   6. Deterministic energy, angular momentum, interaction counts, and FNV-1a 64-bit state hash
 */

#define N_BODIES 1024
#define LEAF_CAP 8
#define MAX_DEPTH 14
#define MAX_NODES 4096
#define STK_CAP 256
#define BASE_STEPS 96

static const double G_CONST = 1.0;
static const double EPS2 = 1.0e-4;
static const double THETA2 = 0.3025; /* theta = 0.55 */
static const double DT = 0.005;
static const double HALF_DT = 0.0025;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    double px[N_BODIES];
    double py[N_BODIES];
    double vx[N_BODIES];
    double vy[N_BODIES];
    double mass[N_BODIES];
    double ax[N_BODIES];
    double ay[N_BODIES];
    int next_body[N_BODIES];

    double cx[MAX_NODES];
    double cy[MAX_NODES];
    double hs[MAX_NODES];
    double mp[MAX_NODES * 9];
    int ch[MAX_NODES * 4];
    int is_leaf[MAX_NODES];
    int head[MAX_NODES];
    int count[MAX_NODES];
    int stk[STK_CAP];
    int nn;
} Sim;

static inline int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static inline uint32_t lcg_next(uint32_t s) {
    uint64_t n = (uint64_t)s * 1664525ULL + 1013904223ULL;
    return (uint32_t)(n & 0xffffffffULL);
}

static Fnv64 fnv64_init(void) {
    Fnv64 h;
    h.hi = 0xcbf29ce4U;
    h.lo = 0x84222325U;
    return h;
}

static Fnv64 fnv64_byte(Fnv64 h, uint32_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (b & 0xffU));
    uint64_t hi = (uint64_t)h.hi;
    /* Multiply 64-bit (hi:lo) by 0x00000100_000001b3 */
    uint64_t p_lo = lo * 435ULL;
    uint64_t p_hi = (hi * 435ULL) + (lo * 256ULL) + (p_lo >> 32);
    Fnv64 out;
    out.hi = (uint32_t)(p_hi & 0xffffffffULL);
    out.lo = (uint32_t)(p_lo & 0xffffffffULL);
    return out;
}

static Fnv64 fnv64_i64(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h = fnv64_byte(h, (uint32_t)((u >> (i * 8)) & 0xffULL));
    }
    return h;
}

static void init_bodies(Sim *sim) {
    uint32_t seed = 20261225U;
    double inv_n = 1.0 / (double)N_BODIES;
    for (int i = 0; i < N_BODIES; i++) {
        double ux = 1.0;
        double uy = 0.0;
        double r2 = 0.0;
        while (r2 <= 0.04 || r2 > 1.0) {
            seed = lcg_next(seed);
            uint32_t s1 = seed;
            seed = lcg_next(seed);
            uint32_t s2 = seed;
            ux = ((double)((s1 >> 8) & 65535U) / 32768.0) - 1.0;
            uy = ((double)((s2 >> 8) & 65535U) / 32768.0) - 1.0;
            r2 = ux * ux + uy * uy;
        }
        double r = sqrt(r2);
        double inv_r = 1.0 / r;
        double dx = ux * inv_r;
        double dy = uy * inv_r;

        seed = lcg_next(seed);
        double rad = 0.15 + 1.45 * ((double)((seed >> 8) & 65535U) / 65536.0);
        seed = lcg_next(seed);
        double m = (0.7 + 0.6 * ((double)((seed >> 8) & 65535U) / 65536.0)) * inv_n;

        int cluster = i & 1;
        double ox = (cluster == 0) ? -1.8 : 1.8;
        double oy = (cluster == 0) ? -0.35 : 0.35;
        double ovx = (cluster == 0) ? 0.18 : -0.18;
        double ovy = (cluster == 0) ? 0.32 : -0.32;

        double lx = rad * dx;
        double ly = rad * dy;
        double v_circ = sqrt(0.45 / (rad + 0.25));
        double dir = (cluster == 0) ? 1.0 : -1.0;

        sim->px[i] = ox + lx;
        sim->py[i] = oy + ly;
        sim->vx[i] = ovx - dir * v_circ * dy;
        sim->vy[i] = ovy + dir * v_circ * dx;
        sim->mass[i] = m;
        sim->ax[i] = 0.0;
        sim->ay[i] = 0.0;
        sim->next_body[i] = -1;
    }
}

static void init_node(Sim *sim, int u, double cx, double cy, double hs) {
    sim->cx[u] = cx;
    sim->cy[u] = cy;
    sim->hs[u] = hs;
    sim->is_leaf[u] = 1;
    sim->head[u] = -1;
    sim->count[u] = 0;
    int cb = u * 4;
    sim->ch[cb + 0] = -1;
    sim->ch[cb + 1] = -1;
    sim->ch[cb + 2] = -1;
    sim->ch[cb + 3] = -1;
    int mb = u * 9;
    for (int k = 0; k < 9; k++) {
        sim->mp[mb + k] = 0.0;
    }
}

static void build_quadtree(Sim *sim) {
    double min_x = sim->px[0];
    double max_x = sim->px[0];
    double min_y = sim->py[0];
    double max_y = sim->py[0];
    for (int i = 1; i < N_BODIES; i++) {
        double x = sim->px[i];
        double y = sim->py[i];
        if (x < min_x) min_x = x;
        if (x > max_x) max_x = x;
        if (y < min_y) min_y = y;
        if (y > max_y) max_y = y;
    }
    double rcx = 0.5 * (min_x + max_x);
    double rcy = 0.5 * (min_y + max_y);
    double span_x = max_x - min_x;
    double span_y = max_y - min_y;
    double span = (span_x > span_y) ? span_x : span_y;
    double rhs = 0.5 * span * 1.02 + 1.0e-3;

    init_node(sim, 0, rcx, rcy, rhs);
    int nn = 1;

    for (int i = 0; i < N_BODIES; i++) {
        double bx = sim->px[i];
        double by = sim->py[i];
        int u = 0;
        int depth = 0;
        for (;;) {
            if (sim->is_leaf[u] == 1) {
                if (sim->count[u] < LEAF_CAP || depth >= MAX_DEPTH || nn + 4 > MAX_NODES) {
                    sim->next_body[i] = sim->head[u];
                    sim->head[u] = i;
                    sim->count[u] = sim->count[u] + 1;
                    break;
                }
                /* Split leaf u into 4 children */
                double ucx = sim->cx[u];
                double ucy = sim->cy[u];
                double chs = sim->hs[u] * 0.5;
                int c0 = nn;
                int c1 = nn + 1;
                int c2 = nn + 2;
                int c3 = nn + 3;
                nn += 4;
                init_node(sim, c0, ucx - chs, ucy - chs, chs);
                init_node(sim, c1, ucx + chs, ucy - chs, chs);
                init_node(sim, c2, ucx - chs, ucy + chs, chs);
                init_node(sim, c3, ucx + chs, ucy + chs, chs);
                sim->ch[u * 4 + 0] = c0;
                sim->ch[u * 4 + 1] = c1;
                sim->ch[u * 4 + 2] = c2;
                sim->ch[u * 4 + 3] = c3;
                sim->is_leaf[u] = 0;

                int cur = sim->head[u];
                sim->head[u] = -1;
                sim->count[u] = 0;
                while (cur != -1) {
                    int nxt = sim->next_body[cur];
                    int qx = (sim->px[cur] >= ucx) ? 1 : 0;
                    int qy = (sim->py[cur] >= ucy) ? 2 : 0;
                    int c = sim->ch[u * 4 + qx + qy];
                    sim->next_body[cur] = sim->head[c];
                    sim->head[c] = cur;
                    sim->count[c] = sim->count[c] + 1;
                    cur = nxt;
                }
            }
            int qx = (bx >= sim->cx[u]) ? 1 : 0;
            int qy = (by >= sim->cy[u]) ? 2 : 0;
            u = sim->ch[u * 4 + qx + qy];
            depth = depth + 1;
        }
    }
    sim->nn = nn;
}

static void compute_multipoles(Sim *sim) {
    for (int u = sim->nn - 1; u >= 0; u--) {
        int mb = u * 9;
        double m0 = 0.0;
        double m1r = 0.0, m1i = 0.0;
        double m2r = 0.0, m2i = 0.0;
        double m3r = 0.0, m3i = 0.0;
        double m4r = 0.0, m4i = 0.0;
        double ucx = sim->cx[u];
        double ucy = sim->cy[u];

        if (sim->is_leaf[u] == 1) {
            /* P2M: M_k = sum_j m_j * (z_j - z_c)^k */
            int cur = sim->head[u];
            while (cur != -1) {
                double m = sim->mass[cur];
                double dr = sim->px[cur] - ucx;
                double di = sim->py[cur] - ucy;
                double p2r = dr * dr - di * di;
                double p2i = 2.0 * dr * di;
                double p3r = p2r * dr - p2i * di;
                double p3i = p2r * di + p2i * dr;
                double p4r = p3r * dr - p3i * di;
                double p4i = p3r * di + p3i * dr;

                m0 = m0 + m;
                m1r = m1r + m * dr;
                m1i = m1i + m * di;
                m2r = m2r + m * p2r;
                m2i = m2i + m * p2i;
                m3r = m3r + m * p3r;
                m3i = m3i + m * p3i;
                m4r = m4r + m * p4r;
                m4i = m4i + m * p4i;
                cur = sim->next_body[cur];
            }
        } else {
            /* M2M: shift child p=4 complex multipoles to parent center */
            for (int q = 0; q < 4; q++) {
                int c = sim->ch[u * 4 + q];
                int cb = c * 9;
                double c0 = sim->mp[cb + 0];
                if (c0 > 0.0) {
                    double c1r = sim->mp[cb + 1], c1i = sim->mp[cb + 2];
                    double c2r = sim->mp[cb + 3], c2i = sim->mp[cb + 4];
                    double c3r = sim->mp[cb + 5], c3i = sim->mp[cb + 6];
                    double c4r = sim->mp[cb + 7], c4i = sim->mp[cb + 8];

                    double dr = sim->cx[c] - ucx;
                    double di = sim->cy[c] - ucy;
                    double d2r = dr * dr - di * di;
                    double d2i = 2.0 * dr * di;
                    double d3r = d2r * dr - d2i * di;
                    double d3i = d2r * di + d2i * dr;
                    double d4r = d3r * dr - d3i * di;
                    double d4i = d3r * di + d3i * dr;

                    /* M0 */
                    m0 = m0 + c0;
                    /* M1 += c1 + c0 * d */
                    m1r = m1r + c1r + c0 * dr;
                    m1i = m1i + c1i + c0 * di;
                    /* M2 += c2 + 2*c1*d + c0*d^2 */
                    double c1d_r = c1r * dr - c1i * di;
                    double c1d_i = c1r * di + c1i * dr;
                    m2r = m2r + c2r + 2.0 * c1d_r + c0 * d2r;
                    m2i = m2i + c2i + 2.0 * c1d_i + c0 * d2i;
                    /* M3 += c3 + 3*c2*d + 3*c1*d^2 + c0*d^3 */
                    double c2d_r = c2r * dr - c2i * di;
                    double c2d_i = c2r * di + c2i * dr;
                    double c1d2_r = c1r * d2r - c1i * d2i;
                    double c1d2_i = c1r * d2i + c1i * d2r;
                    m3r = m3r + c3r + 3.0 * c2d_r + 3.0 * c1d2_r + c0 * d3r;
                    m3i = m3i + c3i + 3.0 * c2d_i + 3.0 * c1d2_i + c0 * d3i;
                    /* M4 += c4 + 4*c3*d + 6*c2*d^2 + 4*c1*d^3 + c0*d^4 */
                    double c3d_r = c3r * dr - c3i * di;
                    double c3d_i = c3r * di + c3i * dr;
                    double c2d2_r = c2r * d2r - c2i * d2i;
                    double c2d2_i = c2r * d2i + c2i * d2r;
                    double c1d3_r = c1r * d3r - c1i * d3i;
                    double c1d3_i = c1r * d3i + c1i * d3r;
                    m4r = m4r + c4r + 4.0 * c3d_r + 6.0 * c2d2_r + 4.0 * c1d3_r + c0 * d4r;
                    m4i = m4i + c4i + 4.0 * c3d_i + 6.0 * c2d2_i + 4.0 * c1d3_i + c0 * d4i;
                }
            }
        }
        sim->mp[mb + 0] = m0;
        sim->mp[mb + 1] = m1r;
        sim->mp[mb + 2] = m1i;
        sim->mp[mb + 3] = m2r;
        sim->mp[mb + 4] = m2i;
        sim->mp[mb + 5] = m3r;
        sim->mp[mb + 6] = m3i;
        sim->mp[mb + 7] = m4r;
        sim->mp[mb + 8] = m4i;
    }
}

static void eval_forces(Sim *sim, int64_t *m2p_total, int64_t *p2p_total) {
    int64_t m2p_cnt = 0;
    int64_t p2p_cnt = 0;

    for (int i = 0; i < N_BODIES; i++) {
        double ix = sim->px[i];
        double iy = sim->py[i];
        double fx = 0.0;
        double fy = 0.0;
        int sp = 0;
        sim->stk[sp++] = 0;

        while (sp > 0) {
            sp = sp - 1;
            int u = sim->stk[sp];
            int mb = u * 9;
            double m0 = sim->mp[mb + 0];
            if (m0 <= 0.0) {
                continue;
            }
            if (sim->is_leaf[u] == 1) {
                /* Direct P2P */
                int cur = sim->head[u];
                while (cur != -1) {
                    if (cur != i) {
                        double dx = ix - sim->px[cur];
                        double dy = iy - sim->py[cur];
                        double r2 = dx * dx + dy * dy + EPS2;
                        double inv = sim->mass[cur] / r2;
                        fx = fx - G_CONST * dx * inv;
                        fy = fy - G_CONST * dy * inv;
                        p2p_cnt = p2p_cnt + 1;
                    }
                    cur = sim->next_body[cur];
                }
            } else {
                double dx = ix - sim->cx[u];
                double dy = iy - sim->cy[u];
                double d2 = dx * dx + dy * dy;
                double s = 2.0 * sim->hs[u];
                if (s * s < THETA2 * d2) {
                    /* Far-field M2P via p=4 complex Horner:
                     * w = 1 / (dx + i*dy) = (dx - i*dy) / d2
                     * E = w * (M0 + w * (M1 + w * (M2 + w * (M3 + w * M4))))
                     */
                    double inv_d2 = 1.0 / d2;
                    double wr = dx * inv_d2;
                    double wi = -dy * inv_d2;

                    double ar = sim->mp[mb + 7];
                    double ai = sim->mp[mb + 8];
                    double tr = ar * wr - ai * wi + sim->mp[mb + 5];
                    double ti = ar * wi + ai * wr + sim->mp[mb + 6];
                    ar = tr; ai = ti;

                    tr = ar * wr - ai * wi + sim->mp[mb + 3];
                    ti = ar * wi + ai * wr + sim->mp[mb + 4];
                    ar = tr; ai = ti;

                    tr = ar * wr - ai * wi + sim->mp[mb + 1];
                    ti = ar * wi + ai * wr + sim->mp[mb + 2];
                    ar = tr; ai = ti;

                    tr = ar * wr - ai * wi + m0;
                    ti = ar * wi + ai * wr;
                    ar = tr; ai = ti;

                    double er = ar * wr - ai * wi;
                    double ei = ar * wi + ai * wr;
                    fx = fx - G_CONST * er;
                    fy = fy + G_CONST * ei;
                    m2p_cnt = m2p_cnt + 1;
                } else {
                    int cb = u * 4;
                    int c3 = sim->ch[cb + 3];
                    int c2 = sim->ch[cb + 2];
                    int c1 = sim->ch[cb + 1];
                    int c0 = sim->ch[cb + 0];
                    if (sim->mp[c3 * 9] > 0.0) sim->stk[sp++] = c3;
                    if (sim->mp[c2 * 9] > 0.0) sim->stk[sp++] = c2;
                    if (sim->mp[c1 * 9] > 0.0) sim->stk[sp++] = c1;
                    if (sim->mp[c0 * 9] > 0.0) sim->stk[sp++] = c0;
                }
            }
        }
        sim->ax[i] = fx;
        sim->ay[i] = fy;
    }

    *m2p_total = *m2p_total + m2p_cnt;
    *p2p_total = *p2p_total + p2p_cnt;
}

static void kick_drift(Sim *sim) {
    for (int i = 0; i < N_BODIES; i++) {
        double vx = sim->vx[i] + HALF_DT * sim->ax[i];
        double vy = sim->vy[i] + HALF_DT * sim->ay[i];
        sim->vx[i] = vx;
        sim->vy[i] = vy;
        sim->px[i] = sim->px[i] + DT * vx;
        sim->py[i] = sim->py[i] + DT * vy;
    }
}

static void kick_half(Sim *sim) {
    for (int i = 0; i < N_BODIES; i++) {
        sim->vx[i] = sim->vx[i] + HALF_DT * sim->ax[i];
        sim->vy[i] = sim->vy[i] + HALF_DT * sim->ay[i];
    }
}

static void compute_diag(const Sim *sim, double *ke_out, double *lz_out) {
    double ke = 0.0;
    double lz = 0.0;
    for (int i = 0; i < N_BODIES; i++) {
        double m = sim->mass[i];
        double vx = sim->vx[i];
        double vy = sim->vy[i];
        ke = ke + 0.5 * m * (vx * vx + vy * vy);
        lz = lz + m * (sim->px[i] * vy - sim->py[i] * vx);
    }
    *ke_out = ke;
    *lz_out = lz;
}

static Fnv64 hash_state(const Sim *sim) {
    Fnv64 h = fnv64_init();
    for (int i = 0; i < N_BODIES; i++) {
        h = fnv64_i64(h, round_i64(sim->px[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(sim->py[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(sim->vx[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(sim->vy[i] * 1.0e6));
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    Sim *sim = (Sim *)malloc(sizeof(Sim));
    if (!sim) return 1;

    init_bodies(sim);
    int64_t nodes_total = 0;
    int64_t m2p_total = 0;
    int64_t p2p_total = 0;

    build_quadtree(sim);
    nodes_total += sim->nn;
    compute_multipoles(sim);
    eval_forces(sim, &m2p_total, &p2p_total);

    double ke0 = 0.0, lz0 = 0.0;
    compute_diag(sim, &ke0, &lz0);

    for (int step = 0; step < steps; step++) {
        kick_drift(sim);
        build_quadtree(sim);
        nodes_total += sim->nn;
        compute_multipoles(sim);
        eval_forces(sim, &m2p_total, &p2p_total);
        kick_half(sim);
    }

    double ke1 = 0.0, lz1 = 0.0;
    compute_diag(sim, &ke1, &lz1);
    Fnv64 h = hash_state(sim);

    printf("sim_nbody_fmm_quadtree_2d scale=%d n=%d steps=%d p=4 leaf_cap=%d theta_e2=55\n",
           scale, N_BODIES, steps, LEAF_CAP);
    printf("tree nodes_total=%lld m2p_total=%lld p2p_total=%lld\n",
           (long long)nodes_total, (long long)m2p_total, (long long)p2p_total);
    printf("diag ke0_e6=%lld lz0_e6=%lld ke1_e6=%lld lz1_e6=%lld state_fnv64=%08x%08x\n",
           (long long)round_i64(ke0 * 1.0e6),
           (long long)round_i64(lz0 * 1.0e6),
           (long long)round_i64(ke1 * 1.0e6),
           (long long)round_i64(lz1 * 1.0e6),
           h.hi, h.lo);

    free(sim);
    return 0;
}
