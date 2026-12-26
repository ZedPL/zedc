/*
 * 3D Barnes-Hut Octree N-Body Gravity Simulation (Strict C99 Reference)
 *
 * Deterministic dual-cluster 512-body 3D gravitational simulation featuring:
 *   - Iterative flat-array 3D octree construction
 *   - Bottom-up monopole center-of-mass aggregation
 *   - Explicit-stack Barnes-Hut MAC traversal (theta = 0.5, softening eps^2 = 1e-4)
 *   - Symplectic Kick-Drift-Kick (KDK) leapfrog integration (512 bodies x 10*scale steps)
 *   - Bit-exact split-32 FNV-1a checksum over final state and energy diagnostics
 *
 * Compile: gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
 *              sim_barnes_hut_3d.c -o sim_barnes_hut_3d_c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_BODIES = 512,
    BASE_STEPS = 10,
    MAX_NODES = 4096,
    MAX_DEPTH = 24,
    STACK_CAP = 256
};

static const double THETA2 = 0.25;   /* theta = 0.5 -> theta^2 = 0.25 */
static const double EPS2 = 1.0e-4;   /* Plummer gravitational softening */
static const double DT = 0.01;
static const double HALF_DT = 0.005;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static Fnv64 fnv64_init(void) {
    Fnv64 h = {3421674724U, 2216829733U};
    return h;
}

static Fnv64 fnv64_byte(Fnv64 h, int64_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    Fnv64 out = {(uint32_t)nhi, (uint32_t)(plo & 4294967295ULL)};
    return out;
}

static Fnv64 fnv64_i64(Fnv64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static int64_t sample_unit_dir(int64_t seed0, double *ux_out, double *uy_out, double *uz_out) {
    int64_t s = seed0;
    double ux = 1.0, uy = 0.0, uz = 0.0, s2 = 0.0;
    while (s2 <= 0.01 || s2 > 1.0) {
        int64_t s1 = lcg_next(s);
        int64_t s2s = lcg_next(s1);
        int64_t s3 = lcg_next(s2s);
        double nx = (double)(s1 % 65536LL) / 32768.0 - 1.0;
        double ny = (double)(s2s % 65536LL) / 32768.0 - 1.0;
        double nz = (double)(s3 % 65536LL) / 32768.0 - 1.0;
        ux = nx;
        uy = ny;
        uz = nz;
        s2 = nx * nx + ny * ny + nz * nz;
        s = s3;
    }
    double inv = 1.0 / sqrt(s2);
    *ux_out = ux * inv;
    *uy_out = uy * inv;
    *uz_out = uz * inv;
    return s;
}

static void init_dual_cluster(double *pos, double *vel) {
    int64_t seed = 20261226LL;
    double inv_n = 1.0 / (double)N_BODIES;
    for (int i = 0; i < N_BODIES; i++) {
        int64_t s1 = lcg_next(seed);
        double u = 0.03 + 0.88 * ((double)(s1 % 65536LL) / 65536.0);
        double v = 0.5 + 0.5 * u;
        for (int k = 0; k < 5; k++) {
            v = (2.0 * v + u / (v * v)) / 3.0;
        }
        double r = 0.85 / sqrt(1.0 / (v * v) - 1.0);
        double dx, dy, dz;
        int64_t sd1 = sample_unit_dir(s1, &dx, &dy, &dz);
        double lx = r * dx;
        double ly = r * dy;
        double lz = r * dz;

        double vxu, vyu, vzu;
        int64_t sd2 = sample_unit_dir(sd1, &vxu, &vyu, &vzu);
        int64_t s2 = lcg_next(sd2);
        double v_rms = sqrt(0.45 / sqrt(r * r + 0.75));
        double vm = v_rms * (0.35 + 0.75 * ((double)(s2 % 65536LL) / 65536.0));
        double sw = 0.18 * v_rms / (r + 0.45);
        int64_t s3 = lcg_next(s2);
        double pm = (0.70 + 0.60 * ((double)(s3 % 65536LL) / 65536.0)) * inv_n;

        double sign = (i < N_BODIES / 2) ? -1.0 : 1.0;
        double px = lx + sign * 2.25;
        double py = ly + sign * 0.35;
        double pz = lz - sign * 0.15;
        double vx = vm * vxu - sw * ly - sign * 0.30;
        double vy = vm * vyu + sw * lx - sign * 0.06;
        double vz = vm * vzu + sign * 0.03;

        int pb = i * 4;
        int vb = i * 3;
        pos[pb] = px;
        pos[pb + 1] = py;
        pos[pb + 2] = pz;
        pos[pb + 3] = pm;
        vel[vb] = vx;
        vel[vb + 1] = vy;
        vel[vb + 2] = vz;
        seed = s3;
    }
}

static void init_node(double *nf, int *ch, int *bd, int nid, double cx, double cy, double cz, double half, int bv) {
    int b = nid * 8;
    nf[b] = cx;
    nf[b + 1] = cy;
    nf[b + 2] = cz;
    nf[b + 3] = half;
    nf[b + 4] = 0.0;
    nf[b + 5] = 0.0;
    nf[b + 6] = 0.0;
    nf[b + 7] = 0.0;
    for (int k = 0; k < 8; k++) {
        ch[b + k] = -1;
    }
    bd[nid] = bv;
}

static int oct_index(const double *nf, int cb, double px, double py, double pz) {
    return (px >= nf[cb] ? 1 : 0) + (py >= nf[cb + 1] ? 2 : 0) + (pz >= nf[cb + 2] ? 4 : 0);
}

static int alloc_child(double *nf, int *ch, int *bd, int parent, int oct, int bv, int num_nodes) {
    int pb = parent * 8;
    double nh = nf[pb + 3] * 0.5;
    double ox = (oct & 1) ? nh : -nh;
    double oy = (oct & 2) ? nh : -nh;
    double oz = (oct & 4) ? nh : -nh;
    init_node(nf, ch, bd, num_nodes, nf[pb] + ox, nf[pb + 1] + oy, nf[pb + 2] + oz, nh, bv);
    ch[pb + oct] = num_nodes;
    return num_nodes + 1;
}

static int build_octree(const double *pos, double *nf, int *ch, int *bd) {
    double min_x = pos[0], max_x = pos[0];
    double min_y = pos[1], max_y = pos[1];
    double min_z = pos[2], max_z = pos[2];
    for (int i = 1; i < N_BODIES; i++) {
        int pb = i * 4;
        double px = pos[pb], py = pos[pb + 1], pz = pos[pb + 2];
        if (px < min_x) min_x = px;
        if (px > max_x) max_x = px;
        if (py < min_y) min_y = py;
        if (py > max_y) max_y = py;
        if (pz < min_z) min_z = pz;
        if (pz > max_z) max_z = pz;
    }
    double sx = max_x - min_x;
    double sy = max_y - min_y;
    double sz = max_z - min_z;
    double span = sx > sy ? sx : sy;
    if (sz > span) span = sz;
    double half = 0.5 * span * 1.02 + 1.0e-6;
    init_node(nf, ch, bd, 0, 0.5 * (min_x + max_x), 0.5 * (min_y + max_y), 0.5 * (min_z + max_z), half, -1);

    int num_nodes = 1;
    for (int i = 0; i < N_BODIES; i++) {
        int pb = i * 4;
        double px = pos[pb], py = pos[pb + 1], pz = pos[pb + 2];
        int cur = 0;
        int depth = 0;
        int done = 0;
        while (!done && depth < MAX_DEPTH) {
            int bv = bd[cur];
            if (bv == -1) {
                bd[cur] = i;
                done = 1;
            } else if (bv >= 0) {
                if (num_nodes + 2 >= MAX_NODES) {
                    done = 1;
                } else {
                    int ob = bv * 4;
                    bd[cur] = -2;
                    int o_old = oct_index(nf, cur * 8, pos[ob], pos[ob + 1], pos[ob + 2]);
                    num_nodes = alloc_child(nf, ch, bd, cur, o_old, bv, num_nodes);
                    int o_new = oct_index(nf, cur * 8, px, py, pz);
                    int nxt = ch[cur * 8 + o_new];
                    if (nxt == -1) {
                        num_nodes = alloc_child(nf, ch, bd, cur, o_new, i, num_nodes);
                        done = 1;
                    } else {
                        cur = nxt;
                        depth++;
                    }
                }
            } else {
                int o_new = oct_index(nf, cur * 8, px, py, pz);
                int nxt = ch[cur * 8 + o_new];
                if (nxt == -1) {
                    if (num_nodes + 1 < MAX_NODES) {
                        num_nodes = alloc_child(nf, ch, bd, cur, o_new, i, num_nodes);
                    }
                    done = 1;
                } else {
                    cur = nxt;
                    depth++;
                }
            }
        }
    }
    return num_nodes;
}

static void aggregate_com(const double *pos, double *nf, const int *ch, const int *bd, int num_nodes) {
    for (int u = num_nodes - 1; u >= 0; u--) {
        int b = u * 8;
        int bv = bd[u];
        if (bv >= 0) {
            int pb = bv * 4;
            nf[b + 4] = pos[pb + 3];
            nf[b + 5] = pos[pb];
            nf[b + 6] = pos[pb + 1];
            nf[b + 7] = pos[pb + 2];
        } else if (bv == -2) {
            double tm = 0.0, wx = 0.0, wy = 0.0, wz = 0.0;
            for (int k = 0; k < 8; k++) {
                int c = ch[b + k];
                if (c >= 0) {
                    int cb = c * 8;
                    double cm = nf[cb + 4];
                    tm += cm;
                    wx += cm * nf[cb + 5];
                    wy += cm * nf[cb + 6];
                    wz += cm * nf[cb + 7];
                }
            }
            nf[b + 4] = tm;
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                nf[b + 5] = wx * inv_m;
                nf[b + 6] = wy * inv_m;
                nf[b + 7] = wz * inv_m;
            }
        }
    }
}

static void eval_forces(
    const double *pos,
    const double *nf,
    const int *ch,
    const int *bd,
    double *acc,
    int *stk,
    int64_t *visits_out,
    int64_t *mac_out
) {
    int64_t visits = 0;
    int64_t mac_accepts = 0;
    for (int i = 0; i < N_BODIES; i++) {
        int pb = i * 4;
        double px = pos[pb], py = pos[pb + 1], pz = pos[pb + 2];
        double ax = 0.0, ay = 0.0, az = 0.0, phi = 0.0;
        int sp = 1;
        stk[0] = 0;
        while (sp > 0) {
            sp--;
            int u = stk[sp];
            visits++;
            int bv = bd[u];
            int ub = u * 8;
            if (bv >= 0) {
                if (bv != i) {
                    double dx = nf[ub + 5] - px;
                    double dy = nf[ub + 6] - py;
                    double dz = nf[ub + 7] - pz;
                    double m = nf[ub + 4];
                    double r2 = dx * dx + dy * dy + dz * dz + EPS2;
                    double inv_r = 1.0 / sqrt(r2);
                    double inv_r3 = inv_r * inv_r * inv_r;
                    double f = m * inv_r3;
                    ax += f * dx;
                    ay += f * dy;
                    az += f * dz;
                    phi -= m * inv_r;
                }
            } else if (bv == -2) {
                double dx = nf[ub + 5] - px;
                double dy = nf[ub + 6] - py;
                double dz = nf[ub + 7] - pz;
                double d2 = dx * dx + dy * dy + dz * dz;
                double side = 2.0 * nf[ub + 3];
                if (d2 > 0.0 && side * side < THETA2 * d2) {
                    mac_accepts++;
                    double m = nf[ub + 4];
                    double inv_r = 1.0 / sqrt(d2 + EPS2);
                    double inv_r3 = inv_r * inv_r * inv_r;
                    double f = m * inv_r3;
                    ax += f * dx;
                    ay += f * dy;
                    az += f * dz;
                    phi -= m * inv_r;
                } else {
                    for (int k = 0; k < 8; k++) {
                        int c = ch[ub + k];
                        if (c >= 0 && sp < STACK_CAP) {
                            stk[sp++] = c;
                        }
                    }
                }
            }
        }
        acc[pb] = ax;
        acc[pb + 1] = ay;
        acc[pb + 2] = az;
        acc[pb + 3] = phi;
    }
    *visits_out = visits;
    *mac_out = mac_accepts;
}

static void kick_drift(double *pos, double *vel, const double *acc) {
    for (int i = 0; i < N_BODIES; i++) {
        int pb = i * 4;
        int vb = i * 3;
        double vx = vel[vb] + HALF_DT * acc[pb];
        double vy = vel[vb + 1] + HALF_DT * acc[pb + 1];
        double vz = vel[vb + 2] + HALF_DT * acc[pb + 2];
        vel[vb] = vx;
        vel[vb + 1] = vy;
        vel[vb + 2] = vz;
        pos[pb] += DT * vx;
        pos[pb + 1] += DT * vy;
        pos[pb + 2] += DT * vz;
    }
}

static void kick_half(double *vel, const double *acc) {
    for (int i = 0; i < N_BODIES; i++) {
        int pb = i * 4;
        int vb = i * 3;
        vel[vb] += HALF_DT * acc[pb];
        vel[vb + 1] += HALF_DT * acc[pb + 1];
        vel[vb + 2] += HALF_DT * acc[pb + 2];
    }
}

static void compute_energy(const double *pos, const double *vel, const double *acc, double *ke_out, double *pe_out) {
    double ke = 0.0;
    double pe = 0.0;
    for (int i = 0; i < N_BODIES; i++) {
        int pb = i * 4;
        int vb = i * 3;
        double m = pos[pb + 3];
        double vx = vel[vb], vy = vel[vb + 1], vz = vel[vb + 2];
        ke += 0.5 * m * (vx * vx + vy * vy + vz * vz);
        pe += 0.5 * m * acc[pb + 3];
    }
    *ke_out = ke;
    *pe_out = pe;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000LL) return 1;
        acc = acc * 10LL + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int steps = BASE_STEPS * scale;

    static double pos[N_BODIES * 4];
    static double vel[N_BODIES * 3];
    static double acc[N_BODIES * 4];
    static double nf[MAX_NODES * 8];
    static int ch[MAX_NODES * 8];
    static int bd[MAX_NODES];
    static int stk[STACK_CAP];

    init_dual_cluster(pos, vel);

    int64_t total_nodes = 0;
    int64_t total_visits = 0;
    int64_t total_mac = 0;

    int nn0 = build_octree(pos, nf, ch, bd);
    aggregate_com(pos, nf, ch, bd, nn0);
    int64_t vis0 = 0, mac0 = 0;
    eval_forces(pos, nf, ch, bd, acc, stk, &vis0, &mac0);
    total_nodes += nn0;
    total_visits += vis0;
    total_mac += mac0;

    double ke0 = 0.0, pe0 = 0.0;
    compute_energy(pos, vel, acc, &ke0, &pe0);

    for (int s = 0; s < steps; s++) {
        kick_drift(pos, vel, acc);
        int nn = build_octree(pos, nf, ch, bd);
        aggregate_com(pos, nf, ch, bd, nn);
        int64_t vis = 0, mac = 0;
        eval_forces(pos, nf, ch, bd, acc, stk, &vis, &mac);
        kick_half(vel, acc);
        total_nodes += nn;
        total_visits += vis;
        total_mac += mac;
    }

    double ke1 = 0.0, pe1 = 0.0;
    compute_energy(pos, vel, acc, &ke1, &pe1);
    double drift = fabs((ke1 + pe1) - (ke0 + pe0));

    Fnv64 h = fnv64_init();
    for (int i = 0; i < N_BODIES; i++) {
        int pb = i * 4;
        int vb = i * 3;
        h = fnv64_i64(h, round_i64(pos[pb] * 1.0e5));
        h = fnv64_i64(h, round_i64(pos[pb + 1] * 1.0e5));
        h = fnv64_i64(h, round_i64(pos[pb + 2] * 1.0e5));
        h = fnv64_i64(h, round_i64(vel[vb] * 1.0e5));
        h = fnv64_i64(h, round_i64(vel[vb + 1] * 1.0e5));
        h = fnv64_i64(h, round_i64(vel[vb + 2] * 1.0e5));
    }
    int64_t ke0_e6 = round_i64(ke0 * 1.0e6);
    int64_t pe0_e6 = round_i64(pe0 * 1.0e6);
    int64_t ke1_e6 = round_i64(ke1 * 1.0e6);
    int64_t pe1_e6 = round_i64(pe1 * 1.0e6);
    int64_t drift_e6 = round_i64(drift * 1.0e6);
    h = fnv64_i64(h, ke1_e6);
    h = fnv64_i64(h, pe1_e6);
    h = fnv64_i64(h, total_nodes);
    h = fnv64_i64(h, total_visits);
    h = fnv64_i64(h, total_mac);

    printf(
        "sim_barnes_hut_3d scale=%d bodies=%d steps=%d theta_e2=50 eps2_e4=1\n",
        scale, N_BODIES, steps
    );
    printf(
        "octree nodes_total=%lld visits_total=%lld mac_accepts=%lld\n",
        (long long)total_nodes,
        (long long)total_visits,
        (long long)total_mac
    );
    printf(
        "energy ke0_e6=%lld pe0_e6=%lld ke1_e6=%lld pe1_e6=%lld drift_e6=%lld\n",
        (long long)ke0_e6,
        (long long)pe0_e6,
        (long long)ke1_e6,
        (long long)pe1_e6,
        (long long)drift_e6
    );
    printf("checksum=%08x%08x\n", h.hi, h.lo);
    return 0;
}
