/*
 * 3D Octree Barnes-Hut N-Body Gravitational Simulation Benchmark (C99).
 *
 * Implements:
 *   - 512 bodies initialized in deterministic Plummer-like rotating clusters
 *   - Iterative flat-array 3D octree construction + bottom-up multipole COM
 *     and active-child compaction
 *   - Explicit-stack Barnes-Hut opening-angle traversal (theta = 0.6,
 *     theta^2 = 0.36, Plummer softening eps^2 = 1e-4)
 *   - 16 Kick-Drift-Kick leapfrog integration steps per trial across 8 trials
 *   - Exact total energy (kinetic + O(N^2) pairwise softened potential),
 *     total linear momentum (px, py, pz), and 64-bit FNV-1a checksum over
 *     final body positions.
 */


#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_BODIES 512
#define N_STEPS 16
#define N_TRIALS 8
#define MAX_NODES 4096
#define MAX_DEPTH 24
#define STACK_CAP 256

static const double THETA2 = 0.36;
static const double EPS2 = 0.0001;
static const double DT = 0.0078125;
static const double HALF_DT = 0.00390625;
static const int64_t BASE_SEED = 13374209;
static const int64_t SEED_STRIDE = 104729;
static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline int64_t lcg_next(int64_t s) {
    return (s * INT64_C(1103515245) + INT64_C(12345)) % INT64_C(2147483648);
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static void sample_dir(int64_t *seed, double *ox, double *oy, double *oz) {
    int64_t s = *seed;
    double ux = 1.0;
    double uy = 0.0;
    double uz = 0.0;
    double s2 = 0.0;
    while (s2 <= 0.01 || s2 > 1.0) {
        int64_t s1 = lcg_next(s);
        int64_t s2s = lcg_next(s1);
        int64_t s3 = lcg_next(s2s);
        double nx = (double)(s1 % 65536) / 32768.0 - 1.0;
        double ny = (double)(s2s % 65536) / 32768.0 - 1.0;
        double nz = (double)(s3 % 65536) / 32768.0 - 1.0;
        ux = nx;
        uy = ny;
        uz = nz;
        s2 = nx * nx + ny * ny + nz * nz;
        s = s3;
    }
    double inv = 1.0 / sqrt(s2);
    *ox = ux * inv;
    *oy = uy * inv;
    *oz = uz * inv;
    *seed = s;
}

static void init_cluster(double *pos, double *vel, int n, int64_t seed0) {
    double inv_n = 1.0 / (double)n;
    int64_t seed = seed0;
    for (int i = 0; i < n; i++) {
        int64_t s1 = lcg_next(seed);
        double u = 0.02 + 0.90 * ((double)(s1 % 65536) / 65536.0);
        double c = 0.5 + 0.5 * u;
        for (int k = 0; k < 5; k++) {
            c = (2.0 * c + u / (c * c)) / 3.0;
        }
        double r = 1.0 / sqrt(1.0 / (c * c) - 1.0);
        double dx = 0.0;
        double dy = 0.0;
        double dz = 0.0;
        int64_t sd1 = s1;
        sample_dir(&sd1, &dx, &dy, &dz);
        double px = r * dx;
        double py = r * dy;
        double pz = r * dz;

        double vxu = 0.0;
        double vyu = 0.0;
        double vzu = 0.0;
        int64_t sd2 = sd1;
        sample_dir(&sd2, &vxu, &vyu, &vzu);
        int64_t s2 = lcg_next(sd2);
        double v_rms = sqrt(0.5 / sqrt(r * r + 1.0));
        double vm = v_rms * (0.4 + 0.8 * ((double)(s2 % 65536) / 65536.0));
        double sw = 0.15 * v_rms / (r + 0.5);
        int64_t s3 = lcg_next(s2);
        double pm = (0.75 + 0.5 * ((double)(s3 % 65536) / 65536.0)) * inv_n;

        int pb = i * 4;
        int vb = i * 3;
        pos[pb] = px;
        pos[pb + 1] = py;
        pos[pb + 2] = pz;
        pos[pb + 3] = pm;
        vel[vb] = vm * vxu - sw * py;
        vel[vb + 1] = vm * vyu + sw * px;
        vel[vb + 2] = vm * vzu;
        seed = s3;
    }
}

static inline int oct_of(const double *nf, int cb, double px, double py, double pz) {
    return (px >= nf[cb] ? 1 : 0) + (py >= nf[cb + 1] ? 2 : 0) + (pz >= nf[cb + 2] ? 4 : 0);
}

static inline void set_node(
    double *nf,
    int *ch,
    int *bd,
    int nid,
    double x,
    double y,
    double z,
    double h,
    int bv
) {
    int b = nid * 8;
    nf[b] = x;
    nf[b + 1] = y;
    nf[b + 2] = z;
    nf[b + 3] = h;
    nf[b + 4] = 0.0;
    nf[b + 5] = 0.0;
    nf[b + 6] = 0.0;
    nf[b + 7] = 0.0;
    for (int k = 0; k < 8; k++) {
        ch[b + k] = -1;
    }
    bd[nid] = bv;
}

static inline int spawn_node(double *nf, int *ch, int *bd, int cb, int o, int nn, int bv) {
    double nh = nf[cb + 3] * 0.5;
    double nx = nf[cb] + ((o & 1) ? nh : (0.0 - nh));
    double ny = nf[cb + 1] + ((o & 2) ? nh : (0.0 - nh));
    double nz = nf[cb + 2] + ((o & 4) ? nh : (0.0 - nh));
    set_node(nf, ch, bd, nn, nx, ny, nz, nh, bv);
    ch[cb + o] = nn;
    return nn + 1;
}

static int insert_body(const double *pos, int i, double *nf, int *ch, int *bd, int nn) {
    double px = pos[i * 4];
    double py = pos[i * 4 + 1];
    double pz = pos[i * 4 + 2];
    double pm = pos[i * 4 + 3];
    int cur = 0;
    int dp = 0;
    for (;;) {
        int b = bd[cur];
        int cb = cur * 8;
        if (b == -1) {
            bd[cur] = i;
            return nn;
        } else if (b == -2) {
            int oct = oct_of(nf, cb, px, py, pz);
            int c = ch[cb + oct];
            if (c < 0) {
                if (nn < MAX_NODES) {
                    nn = spawn_node(nf, ch, bd, cb, oct, nn, i);
                }
                return nn;
            }
            cur = c;
            dp += 1;
        } else if (b >= 0 && dp < MAX_DEPTH && nn + 2 <= MAX_NODES) {
            int ob = b * 4;
            int oct_o = oct_of(nf, cb, pos[ob], pos[ob + 1], pos[ob + 2]);
            bd[cur] = -2;
            nn = spawn_node(nf, ch, bd, cb, oct_o, nn, b);
        } else {
            int ob = b * 4;
            double om = (b >= 0) ? pos[ob + 3] : nf[cb + 7];
            double wx = ((b >= 0) ? (pos[ob] * om) : nf[cb + 4]) + px * pm;
            double wy = ((b >= 0) ? (pos[ob + 1] * om) : nf[cb + 5]) + py * pm;
            double wz = ((b >= 0) ? (pos[ob + 2] * om) : nf[cb + 6]) + pz * pm;
            nf[cb + 7] = om + pm;
            nf[cb + 4] = wx;
            nf[cb + 5] = wy;
            nf[cb + 6] = wz;
            if (b >= 0) {
                bd[cur] = -3;
            }
            return nn;
        }
    }
}

static int build_octree(const double *pos, int n, double *nf, int *ch, int *bd) {
    double x0 = pos[0];
    double x1 = pos[0];
    double y0 = pos[1];
    double y1 = pos[1];
    double z0 = pos[2];
    double z1 = pos[2];
    for (int i = 1; i < n; i++) {
        int k = i * 4;
        double x = pos[k];
        double y = pos[k + 1];
        double z = pos[k + 2];
        if (x < x0) x0 = x;
        if (x > x1) x1 = x;
        if (y < y0) y0 = y;
        if (y > y1) y1 = y;
        if (z < z0) z0 = z;
        if (z > z1) z1 = z;
    }
    double sx = x1 - x0;
    double sy = y1 - y0;
    double sz = z1 - z0;
    double ms = (sx > sy) ? sx : sy;
    if (sz > ms) ms = sz;
    set_node(nf, ch, bd, 0, 0.5 * (x0 + x1), 0.5 * (y0 + y1), 0.5 * (z0 + z1), 0.5 * ms + 0.01, -1);
    int nn = 1;
    for (int i = 0; i < n; i++) {
        nn = insert_body(pos, i, nf, ch, bd, nn);
    }
    return nn;
}

static void compute_multipoles(const double *pos, double *nf, int *ch, int *bd, int nn) {
    for (int u = nn - 1; u >= 0; u--) {
        int b = bd[u];
        int bs = u * 8;
        if (b >= 0) {
            int pb = b * 4;
            nf[bs + 4] = pos[pb];
            nf[bs + 5] = pos[pb + 1];
            nf[bs + 6] = pos[pb + 2];
            nf[bs + 7] = pos[pb + 3];
        } else if (b == -2) {
            double tm = 0.0;
            double wx = 0.0;
            double wy = 0.0;
            double wz = 0.0;
            int cc = 0;
            for (int oct = 0; oct < 8; oct++) {
                int c = ch[bs + oct];
                if (c >= 0) {
                    int cb = c * 8;
                    double mc = nf[cb + 7];
                    tm += mc;
                    wx += mc * nf[cb + 4];
                    wy += mc * nf[cb + 5];
                    wz += mc * nf[cb + 6];
                    ch[bs + cc] = c;
                    cc += 1;
                }
            }
            bd[u] = -10 - cc;
            if (tm > 0.0) {
                double im = 1.0 / tm;
                nf[bs + 4] = wx * im;
                nf[bs + 5] = wy * im;
                nf[bs + 6] = wz * im;
                nf[bs + 7] = tm;
            }
        } else if (b == -3 && nf[bs + 7] > 0.0) {
            double im = 1.0 / nf[bs + 7];
            nf[bs + 4] = nf[bs + 4] * im;
            nf[bs + 5] = nf[bs + 5] * im;
            nf[bs + 6] = nf[bs + 6] * im;
        }
    }
}

static int64_t eval_forces(
    const double *pos,
    int n,
    const double *nf,
    const int *ch,
    const int *bd,
    double *acc,
    int *stk
) {
    int64_t visits = 0;
    for (int i = 0; i < n; i++) {
        int pb = i * 4;
        double xi = pos[pb];
        double yi = pos[pb + 1];
        double zi = pos[pb + 2];
        double fx = 0.0;
        double fy = 0.0;
        double fz = 0.0;
        int sp = 1;
        stk[0] = 0;
        while (sp > 0) {
            sp -= 1;
            int u = stk[sp];
            int bs = u * 8;
            if (nf[bs + 7] > 0.0 && bd[u] != i) {
                int ub = bd[u];
                double um = nf[bs + 7];
                double dx = nf[bs + 4] - xi;
                double dy = nf[bs + 5] - yi;
                double dz = nf[bs + 6] - zi;
                double r2 = dx * dx + dy * dy + dz * dz;
                int open_ok = 1;
                if (ub <= -10) {
                    double s = 2.0 * nf[bs + 3];
                    open_ok = (s * s < THETA2 * r2);
                }
                if (open_ok) {
                    double inv_d = 1.0 / sqrt(r2 + EPS2);
                    double fac = um * (inv_d * inv_d * inv_d);
                    fx += dx * fac;
                    fy += dy * fac;
                    fz += dz * fac;
                    visits += 1;
                } else {
                    int cc = -10 - ub;
                    for (int oct = 0; oct < cc && oct < 8 && sp + oct < STACK_CAP; oct++) {
                        stk[sp + oct] = ch[bs + oct];
                    }
                    sp = (sp + cc < STACK_CAP) ? (sp + cc) : STACK_CAP;
                }
            }
        }
        int ab = i * 3;
        acc[ab] = fx;
        acc[ab + 1] = fy;
        acc[ab + 2] = fz;
    }
    return visits;
}

static void kick_drift(double *pos, double *vel, const double *acc, int n) {
    for (int i = 0; i < n; i++) {
        int pb = i * 4;
        int vb = i * 3;
        double vx = vel[vb] + HALF_DT * acc[vb];
        double vy = vel[vb + 1] + HALF_DT * acc[vb + 1];
        double vz = vel[vb + 2] + HALF_DT * acc[vb + 2];
        vel[vb] = vx;
        vel[vb + 1] = vy;
        vel[vb + 2] = vz;
        pos[pb] += DT * vx;
        pos[pb + 1] += DT * vy;
        pos[pb + 2] += DT * vz;
    }
}

static void kick_half(double *vel, const double *acc, int n) {
    for (int i = 0; i < n; i++) {
        int vb = i * 3;
        vel[vb] += HALF_DT * acc[vb];
        vel[vb + 1] += HALF_DT * acc[vb + 1];
        vel[vb + 2] += HALF_DT * acc[vb + 2];
    }
}

static double exact_total_energy(const double *pos, const double *vel, int n) {
    double ke = 0.0;
    for (int i = 0; i < n; i++) {
        int pb = i * 4;
        int vb = i * 3;
        double m = pos[pb + 3];
        double vx = vel[vb];
        double vy = vel[vb + 1];
        double vz = vel[vb + 2];
        ke += 0.5 * m * (vx * vx + vy * vy + vz * vz);
    }
    double pe = 0.0;
    for (int i = 0; i < n; i++) {
        int pi = i * 4;
        double xi = pos[pi];
        double yi = pos[pi + 1];
        double zi = pos[pi + 2];
        double mi = pos[pi + 3];
        for (int j = i + 1; j < n; j++) {
            int pj = j * 4;
            double dx = pos[pj] - xi;
            double dy = pos[pj + 1] - yi;
            double dz = pos[pj + 2] - zi;
            double r2 = dx * dx + dy * dy + dz * dz;
            pe -= (mi * pos[pj + 3]) / sqrt(r2 + EPS2);
        }
    }
    return ke + pe;
}

int main(void) {
    double *pos = (double *)calloc((size_t)(N_BODIES * 4), sizeof(double));
    double *vel = (double *)calloc((size_t)(N_BODIES * 3), sizeof(double));
    double *acc = (double *)calloc((size_t)(N_BODIES * 3), sizeof(double));
    double *nf = (double *)calloc((size_t)(MAX_NODES * 8), sizeof(double));
    int *ch = (int *)calloc((size_t)(MAX_NODES * 8), sizeof(int));
    int *bd = (int *)calloc((size_t)MAX_NODES, sizeof(int));
    int *stk = (int *)calloc((size_t)STACK_CAP, sizeof(int));
    if (!pos || !vel || !acc || !nf || !ch || !bd || !stk) {
        free(pos);
        free(vel);
        free(acc);
        free(nf);
        free(ch);
        free(bd);
        free(stk);
        return 1;
    }

    int64_t total_nodes = 0;
    int64_t total_visits = 0;
    double e_sum = 0.0;
    double de_sum = 0.0;
    double px_sum = 0.0;
    double py_sum = 0.0;
    double pz_sum = 0.0;
    uint64_t pos_hash = FNV64_OFFSET;

    for (int tr = 0; tr < N_TRIALS; tr++) {
        init_cluster(pos, vel, N_BODIES, BASE_SEED + (int64_t)tr * SEED_STRIDE);
        int nn0 = build_octree(pos, N_BODIES, nf, ch, bd);
        compute_multipoles(pos, nf, ch, bd, nn0);
        int64_t vis0 = eval_forces(pos, N_BODIES, nf, ch, bd, acc, stk);
        double e0 = exact_total_energy(pos, vel, N_BODIES);
        total_nodes += nn0;
        total_visits += vis0;

        for (int step = 0; step < N_STEPS; step++) {
            kick_drift(pos, vel, acc, N_BODIES);
            int nn = build_octree(pos, N_BODIES, nf, ch, bd);
            compute_multipoles(pos, nf, ch, bd, nn);
            int64_t vis = eval_forces(pos, N_BODIES, nf, ch, bd, acc, stk);
            kick_half(vel, acc, N_BODIES);
            total_nodes += nn;
            total_visits += vis;
        }

        double e1 = exact_total_energy(pos, vel, N_BODIES);
        e_sum += e1;
        de_sum += fabs(e1 - e0);
        for (int i = 0; i < N_BODIES; i++) {
            int pb = i * 4;
            int vb = i * 3;
            double m = pos[pb + 3];
            px_sum += m * vel[vb];
            py_sum += m * vel[vb + 1];
            pz_sum += m * vel[vb + 2];
            pos_hash = fnv64_step(pos_hash, round_i64(pos[pb] * 1.0e6));
            pos_hash = fnv64_step(pos_hash, round_i64(pos[pb + 1] * 1.0e6));
            pos_hash = fnv64_step(pos_hash, round_i64(pos[pb + 2] * 1.0e6));
        }
    }

    printf(
        "nbody_barnes_hut_3d trials=%d n=%d steps=%d theta_e2=60 nodes=%lld visits=%lld"
        " e_tot_e6=%lld de_e6=%lld px_e6=%lld py_e6=%lld pz_e6=%lld pos_fnv64=%016llx\n",
        N_TRIALS,
        N_BODIES,
        N_STEPS,
        (long long)total_nodes,
        (long long)total_visits,
        (long long)round_i64(e_sum * 1.0e6),
        (long long)round_i64(de_sum * 1.0e6),
        (long long)round_i64(px_sum * 1.0e6),
        (long long)round_i64(py_sum * 1.0e6),
        (long long)round_i64(pz_sum * 1.0e6),
        (unsigned long long)pos_hash
    );

    free(pos);
    free(vel);
    free(acc);
    free(nf);
    free(ch);
    free(bd);
    free(stk);
    return 0;
}
