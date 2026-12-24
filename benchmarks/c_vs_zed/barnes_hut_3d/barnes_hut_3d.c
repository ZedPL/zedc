/*
 * 3D Barnes-Hut Octree N-Body Gravity Simulation Benchmark (C99 Reference).
 *
 * Simulates N=512 gravitating bodies initialized in a deterministic virialized
 * 3D Plummer-sphere distribution using:
 *   - Iterative flat-array 3D octree builder (bounding cube + iterative 8-octant
 *     subdivision with zero recursion and preallocated flat node buffers)
 *   - Bottom-up multipole center-of-mass & total-mass aggregation in reverse
 *     node-allocation topological post-order with contiguous child compaction
 *   - Explicit-stack Barnes-Hut opening-angle (theta=0.5, s^2 < theta^2 * r^2)
 *     gravitational force & potential evaluation with Plummer softening (eps2=1e-4)
 *     using only IEEE-754 arithmetic and hardware sqrt (no sin/cos/pow)
 *   - Symplectic Kick-Drift-Kick Velocity-Verlet leapfrog integration
 *   - Kinetic/potential energy conservation check & bit-exact 64-bit FNV-1a digest
 *     over all final IEEE-754 phase-space coordinates (x, y, z, vx, vy, vz).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BODIES = 512,
    BASE_STEPS = 4,
    MAX_NODES = 4096,
    MAX_DEPTH = 24,
    STACK_CAP = 256
};

static const double DT = 0.0078125;
static const double HALF_DT = 0.00390625;
static const double THETA2 = 0.25;
static const double EPS2 = 0.0001;

static const uint64_t FNV64_OFFSET = UINT64_C(14695981039346656037);
static const uint64_t FNV64_PRIME = UINT64_C(1099511628211);

typedef struct {
    double x;
    double y;
    double z;
    int64_t seed;
} Vec3Seed;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint32_t lo = (uint32_t)(bits & 0xFFFFFFFFu);
    uint32_t hi = (uint32_t)(bits >> 32);
    h = fnv64_byte(h, lo & 0xFFu);
    h = fnv64_byte(h, (lo >> 8) & 0xFFu);
    h = fnv64_byte(h, (lo >> 16) & 0xFFu);
    h = fnv64_byte(h, (lo >> 24) & 0xFFu);
    h = fnv64_byte(h, hi & 0xFFu);
    h = fnv64_byte(h, (hi >> 8) & 0xFFu);
    h = fnv64_byte(h, (hi >> 16) & 0xFFu);
    h = fnv64_byte(h, (hi >> 24) & 0xFFu);
    return h;
}

static double cbrt_newton(double u) {
    double c = 0.5 + 0.5 * u;
    for (int k = 0; k < 5; k++) {
        c = (2.0 * c + u / (c * c)) / 3.0;
    }
    return c;
}

static Vec3Seed sample_unit_dir(int64_t seed0) {
    int64_t s = seed0;
    double ux = 1.0;
    double uy = 0.0;
    double uz = 0.0;
    double s2 = 0.0;
    while (s2 <= 0.01 || s2 > 1.0) {
        int64_t s1 = lcg_next(s);
        int64_t s2s = lcg_next(s1);
        int64_t s3 = lcg_next(s2s);
        ux = (double)(s1 % 65536LL) / 32768.0 - 1.0;
        uy = (double)(s2s % 65536LL) / 32768.0 - 1.0;
        uz = (double)(s3 % 65536LL) / 32768.0 - 1.0;
        s2 = ux * ux + uy * uy + uz * uz;
        s = s3;
    }
    double inv_n = 1.0 / sqrt(s2);
    Vec3Seed res;
    res.x = ux * inv_n;
    res.y = uy * inv_n;
    res.z = uz * inv_n;
    res.seed = s;
    return res;
}

static void init_plummer(int n, double *pos, double *vel) {
    int64_t seed = 20261224LL;
    double inv_n = 1.0 / (double)n;

    for (int i = 0; i < n; i++) {
        int64_t s1 = lcg_next(seed);
        double u = 0.02 + 0.90 * ((double)(s1 % 65536LL) / 65536.0);
        double c = cbrt_newton(u);
        double r = 1.0 / sqrt(1.0 / (c * c) - 1.0);
        Vec3Seed dir = sample_unit_dir(s1);
        double px = r * dir.x;
        double py = r * dir.y;
        double pz = r * dir.z;

        Vec3Seed vdir = sample_unit_dir(dir.seed);
        int64_t s2 = lcg_next(vdir.seed);
        double v_rms = sqrt(0.5 / sqrt(r * r + 1.0));
        double v_mag = v_rms * (0.4 + 0.8 * ((double)(s2 % 65536LL) / 65536.0));
        double swirl = 0.15 * v_rms / (r + 0.5);
        double vx = v_mag * vdir.x - swirl * py;
        double vy = v_mag * vdir.y + swirl * px;
        double vz = v_mag * vdir.z;

        int64_t s3 = lcg_next(s2);
        double pm = (0.75 + 0.5 * ((double)(s3 % 65536LL) / 65536.0)) * inv_n;

        pos[i * 4 + 0] = px;
        pos[i * 4 + 1] = py;
        pos[i * 4 + 2] = pz;
        pos[i * 4 + 3] = pm;
        vel[i * 3 + 0] = vx;
        vel[i * 3 + 1] = vy;
        vel[i * 3 + 2] = vz;
        seed = s3;
    }
}

static inline int octant_of(double bx, double by, double bz, double px, double py, double pz) {
    return ((px >= bx) ? 1 : 0) + ((py >= by) ? 2 : 0) + ((pz >= bz) ? 4 : 0);
}

static inline void init_node(
    double *nf,
    int *child,
    int *body,
    int nid,
    double x,
    double y,
    double z,
    double h,
    int bval
) {
    int b = nid * 8;
    nf[b + 0] = x;
    nf[b + 1] = y;
    nf[b + 2] = z;
    nf[b + 3] = h;
    nf[b + 4] = 0.0;
    nf[b + 5] = 0.0;
    nf[b + 6] = 0.0;
    nf[b + 7] = 0.0;
    for (int oct = 0; oct < 8; oct++) {
        child[b + oct] = -1;
    }
    body[nid] = bval;
}

static int insert_body(
    const double *pos,
    int p,
    double *nf,
    int *child,
    int *body,
    int nn
) {
    double px = pos[p * 4 + 0];
    double py = pos[p * 4 + 1];
    double pz = pos[p * 4 + 2];
    double pm = pos[p * 4 + 3];
    int cur = 0;
    int depth = 0;

    for (;;) {
        int b = body[cur];
        int cb = cur * 8;
        if (b == -1) {
            body[cur] = p;
            return nn;
        }
        if (b == -2) {
            int oct = octant_of(nf[cb + 0], nf[cb + 1], nf[cb + 2], px, py, pz);
            int ch = child[cb + oct];
            if (ch < 0) {
                if (nn < MAX_NODES) {
                    double nh = nf[cb + 3] * 0.5;
                    double nx = nf[cb + 0] + ((oct & 1) ? nh : (0.0 - nh));
                    double ny = nf[cb + 1] + ((oct & 2) ? nh : (0.0 - nh));
                    double nz = nf[cb + 2] + ((oct & 4) ? nh : (0.0 - nh));
                    init_node(nf, child, body, nn, nx, ny, nz, nh, p);
                    child[cb + oct] = nn;
                    nn++;
                }
                return nn;
            }
            cur = ch;
            depth++;
        } else if (b >= 0 && depth < MAX_DEPTH && nn + 2 <= MAX_NODES) {
            body[cur] = -2;
            int oct_o = octant_of(
                nf[cb + 0], nf[cb + 1], nf[cb + 2],
                pos[b * 4 + 0], pos[b * 4 + 1], pos[b * 4 + 2]
            );
            double nh = nf[cb + 3] * 0.5;
            double nx = nf[cb + 0] + ((oct_o & 1) ? nh : (0.0 - nh));
            double ny = nf[cb + 1] + ((oct_o & 2) ? nh : (0.0 - nh));
            double nz = nf[cb + 2] + ((oct_o & 4) ? nh : (0.0 - nh));
            init_node(nf, child, body, nn, nx, ny, nz, nh, b);
            child[cb + oct_o] = nn;
            nn++;
        } else if (b >= 0) {
            double om = pos[b * 4 + 3];
            nf[cb + 7] = om + pm;
            nf[cb + 4] = pos[b * 4 + 0] * om + px * pm;
            nf[cb + 5] = pos[b * 4 + 1] * om + py * pm;
            nf[cb + 6] = pos[b * 4 + 2] * om + pz * pm;
            body[cur] = -3;
            return nn;
        } else {
            nf[cb + 7] += pm;
            nf[cb + 4] += px * pm;
            nf[cb + 5] += py * pm;
            nf[cb + 6] += pz * pm;
            return nn;
        }
    }
}

static int build_octree(const double *pos, int n, double *nf, int *child, int *body) {
    double min_x = pos[0];
    double max_x = pos[0];
    double min_y = pos[1];
    double max_y = pos[1];
    double min_z = pos[2];
    double max_z = pos[2];

    for (int i = 1; i < n; i++) {
        double x = pos[i * 4 + 0];
        double y = pos[i * 4 + 1];
        double z = pos[i * 4 + 2];
        if (x < min_x) min_x = x;
        if (x > max_x) max_x = x;
        if (y < min_y) min_y = y;
        if (y > max_y) max_y = y;
        if (z < min_z) min_z = z;
        if (z > max_z) max_z = z;
    }

    double sx = max_x - min_x;
    double sy = max_y - min_y;
    double sz = max_z - min_z;
    double ms = (sx > sy) ? sx : sy;
    if (sz > ms) ms = sz;

    init_node(
        nf, child, body, 0,
        0.5 * (min_x + max_x), 0.5 * (min_y + max_y), 0.5 * (min_z + max_z),
        0.5 * ms + 0.01, -1
    );
    int nn = 1;
    for (int p = 0; p < n; p++) {
        nn = insert_body(pos, p, nf, child, body, nn);
    }
    return nn;
}

static void compute_multipoles(const double *pos, double *nf, int *child, int *body, int nn) {
    for (int u = nn - 1; u >= 0; u--) {
        int b = body[u];
        int base = u * 8;
        if (b >= 0) {
            nf[base + 4] = pos[b * 4 + 0];
            nf[base + 5] = pos[b * 4 + 1];
            nf[base + 6] = pos[b * 4 + 2];
            nf[base + 7] = pos[b * 4 + 3];
        } else if (b == -2) {
            double tm = 0.0;
            double wx = 0.0;
            double wy = 0.0;
            double wz = 0.0;
            int cc = 0;
            for (int oct = 0; oct < 8; oct++) {
                int c = child[base + oct];
                if (c >= 0) {
                    int cb = c * 8;
                    double mc = nf[cb + 7];
                    tm += mc;
                    wx += mc * nf[cb + 4];
                    wy += mc * nf[cb + 5];
                    wz += mc * nf[cb + 6];
                    child[base + cc] = c;
                    cc++;
                }
            }
            body[u] = -10 - cc;
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                nf[base + 4] = wx * inv_m;
                nf[base + 5] = wy * inv_m;
                nf[base + 6] = wz * inv_m;
                nf[base + 7] = tm;
            }
        } else if (b == -3) {
            double tm = nf[base + 7];
            if (tm > 0.0) {
                double inv_m = 1.0 / tm;
                nf[base + 4] *= inv_m;
                nf[base + 5] *= inv_m;
                nf[base + 6] *= inv_m;
            }
        }
    }
}

static int64_t eval_forces(
    const double *pos,
    int n,
    const double *nf,
    const int *child,
    const int *body,
    double *acc,
    int *stk
) {
    int64_t total_visits = 0;
    for (int i = 0; i < n; i++) {
        double xi = pos[i * 4 + 0];
        double yi = pos[i * 4 + 1];
        double zi = pos[i * 4 + 2];
        double fx = 0.0;
        double fy = 0.0;
        double fz = 0.0;
        double phi = 0.0;
        int64_t visits = 0;

        stk[0] = 0;
        int sp = 1;
        while (sp > 0) {
            sp--;
            int u = stk[sp];
            int ub = body[u];
            int base = u * 8;
            double um = nf[base + 7];
            if (um > 0.0 && ub != i) {
                double dx = nf[base + 4] - xi;
                double dy = nf[base + 5] - yi;
                double dz = nf[base + 6] - zi;
                double r2 = dx * dx + dy * dy + dz * dz;
                int accept = (ub > -10);
                if (!accept) {
                    double s = 2.0 * nf[base + 3];
                    accept = (s * s < THETA2 * r2);
                }
                if (accept) {
                    double inv_d = 1.0 / sqrt(r2 + EPS2);
                    double fac = um * (inv_d * inv_d * inv_d);
                    fx += dx * fac;
                    fy += dy * fac;
                    fz += dz * fac;
                    phi -= um * inv_d;
                    visits++;
                } else {
                    int cc = -10 - ub;
                    for (int oct = 0; oct < cc && sp < STACK_CAP; oct++) {
                        stk[sp] = child[base + oct];
                        sp++;
                    }
                }
            }
        }

        acc[i * 4 + 0] = fx;
        acc[i * 4 + 1] = fy;
        acc[i * 4 + 2] = fz;
        acc[i * 4 + 3] = phi;
        total_visits += visits;
    }
    return total_visits;
}

static void kick_drift(double *pos, double *vel, const double *acc, int n) {
    for (int i = 0; i < n; i++) {
        double nvx = vel[i * 3 + 0] + HALF_DT * acc[i * 4 + 0];
        double nvy = vel[i * 3 + 1] + HALF_DT * acc[i * 4 + 1];
        double nvz = vel[i * 3 + 2] + HALF_DT * acc[i * 4 + 2];
        vel[i * 3 + 0] = nvx;
        vel[i * 3 + 1] = nvy;
        vel[i * 3 + 2] = nvz;
        pos[i * 4 + 0] += DT * nvx;
        pos[i * 4 + 1] += DT * nvy;
        pos[i * 4 + 2] += DT * nvz;
    }
}

static void kick_half(double *vel, const double *acc, int n) {
    for (int i = 0; i < n; i++) {
        vel[i * 3 + 0] += HALF_DT * acc[i * 4 + 0];
        vel[i * 3 + 1] += HALF_DT * acc[i * 4 + 1];
        vel[i * 3 + 2] += HALF_DT * acc[i * 4 + 2];
    }
}

static void compute_energy(const double *pos, const double *vel, const double *acc, int n, double *ke_out, double *pe_out) {
    double ke = 0.0;
    double pe = 0.0;
    for (int i = 0; i < n; i++) {
        double m = pos[i * 4 + 3];
        double vx = vel[i * 3 + 0];
        double vy = vel[i * 3 + 1];
        double vz = vel[i * 3 + 2];
        ke += 0.5 * m * (vx * vx + vy * vy + vz * vz);
        pe += 0.5 * m * acc[i * 4 + 3];
    }
    *ke_out = ke;
    *pe_out = pe;
}

static uint64_t hash_state(const double *pos, const double *vel, int n) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < n; i++) {
        h = fnv64_f64(h, pos[i * 4 + 0]);
        h = fnv64_f64(h, pos[i * 4 + 1]);
        h = fnv64_f64(h, pos[i * 4 + 2]);
        h = fnv64_f64(h, vel[i * 3 + 0]);
        h = fnv64_f64(h, vel[i * 3 + 1]);
        h = fnv64_f64(h, vel[i * 3 + 2]);
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n = N_BODIES;
    int steps = BASE_STEPS * scale;

    double *pos = (double *)calloc((size_t)(n * 4), sizeof(double));
    double *vel = (double *)calloc((size_t)(n * 3), sizeof(double));
    double *acc = (double *)calloc((size_t)(n * 4), sizeof(double));
    double *nf = (double *)calloc((size_t)(MAX_NODES * 8), sizeof(double));
    int *child = (int *)malloc((size_t)(MAX_NODES * 8) * sizeof(int));
    int *body = (int *)malloc((size_t)MAX_NODES * sizeof(int));
    int *stk = (int *)calloc((size_t)STACK_CAP, sizeof(int));

    if (!pos || !vel || !acc || !nf || !child || !body || !stk) {
        free(pos);
        free(vel);
        free(acc);
        free(nf);
        free(child);
        free(body);
        free(stk);
        return 1;
    }

    init_plummer(n, pos, vel);

    int nn0 = build_octree(pos, n, nf, child, body);
    compute_multipoles(pos, nf, child, body, nn0);
    int64_t visits_total = eval_forces(pos, n, nf, child, body, acc, stk);
    int64_t nodes_total = (int64_t)nn0;

    double ke0 = 0.0;
    double pe0 = 0.0;
    compute_energy(pos, vel, acc, n, &ke0, &pe0);

    for (int step = 0; step < steps; step++) {
        kick_drift(pos, vel, acc, n);
        int nn = build_octree(pos, n, nf, child, body);
        compute_multipoles(pos, nf, child, body, nn);
        visits_total += eval_forces(pos, n, nf, child, body, acc, stk);
        nodes_total += (int64_t)nn;
        kick_half(vel, acc, n);
    }

    double ke1 = 0.0;
    double pe1 = 0.0;
    compute_energy(pos, vel, acc, n, &ke1, &pe1);
    double drift = fabs((ke1 + pe1) - (ke0 + pe0));
    uint64_t digest = hash_state(pos, vel, n);

    printf("barnes_hut_3d scale=%d n=%d steps=%d theta_e2=50 eps2_e4=1\n", scale, n, steps);
    printf("tree nodes_total=%lld visits_total=%lld\n",
           (long long)nodes_total, (long long)visits_total);
    printf("energy ke0_e6=%lld pe0_e6=%lld ke1_e6=%lld pe1_e6=%lld drift_e6=%lld\n",
           (long long)round_i64(ke0 * 1.0e6),
           (long long)round_i64(pe0 * 1.0e6),
           (long long)round_i64(ke1 * 1.0e6),
           (long long)round_i64(pe1 * 1.0e6),
           (long long)round_i64(drift * 1.0e6));
    printf("state_fnv64=%016llx\n", (unsigned long long)digest);

    free(pos);
    free(vel);
    free(acc);
    free(nf);
    free(child);
    free(body);
    free(stk);
    return 0;
}
