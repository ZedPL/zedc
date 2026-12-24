/*
 * 2D MLS-MPM (Moving Least Squares Material Point Method) Snow & Continuum
 * Elasticity Simulation Benchmark (C99).
 *
 * Implements on a 32x32 Cartesian background grid with 512 snow particles
 * (two colliding circular snowballs under gravity):
 *   - Quadratic B-spline 3x3 Particle-to-Grid (P2G) APIC momentum & stress scatter
 *   - Fixed Corotated hyperelasticity via exact 2D polar decomposition
 *   - Snow plastic hardening (Padé-1,1 hardening law)
 *   - Grid gravity integration & separating wall boundary conditions
 *   - Quadratic B-spline 3x3 Grid-to-Particle (G2P) velocity & APIC C gather
 *   - Exact 2D SVD singular-value snow plasticity clamping & Jp tracking
 *   - Deterministic kinetic energy, elastic potential energy, linear momentum,
 *     and 64-bit FNV-1a particle-state checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 32
#define GRID_LEN (GRID_N * GRID_N)
#define BOUND 3
#define N_HALF 256
#define N_PART (N_HALF * 2)
#define BASE_STEPS 40

static const double DX = 1.0 / 32.0;
static const double INV_DX = 32.0;
static const double DT = 0.0004;
static const double GRAVITY = -9.8;
static const double P_VOL = 0.25 * (1.0 / 32.0) * (1.0 / 32.0);
static const double P_MASS = 0.25 * (1.0 / 32.0) * (1.0 / 32.0);
static const double MU_0 = 400.0 / 2.4;
static const double LAM_0 = 80.0 / (1.2 * 0.6);
static const double STRESS_COEFF = -4.0 * 0.0004 * 0.25;
static const double APIC_COEFF = 4.0 * 32.0 * 32.0;
static const double POS_MIN = 3.0 * (1.0 / 32.0);
static const double POS_MAX = 28.0 * (1.0 / 32.0);
static const double SIG_MIN = 0.975;
static const double SIG_MAX = 1.0075;
static const double SCALE_E6 = 1.0e6;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int floor_int(double x) {
    int k = (int)x;
    return ((double)k > x) ? (k - 1) : k;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static double sqrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double y = x;
    double sc = 1.0;
    while (y < 0.25) {
        y = y * 4.0;
        sc = sc * 0.5;
    }
    while (y > 4.0) {
        y = y * 0.25;
        sc = sc * 2.0;
    }
    double g = 1.0;
    for (int i = 0; i < 6; i++) {
        g = 0.5 * (g + y / g);
    }
    return g * sc;
}

static inline double snow_hardening(double jp_val) {
    double u = clamp_f64(5.0 * (1.0 - jp_val), -1.2, 1.2);
    return (1.0 + 0.5 * u) / (1.0 - 0.5 * u);
}

static void init_particles(double *pos, double *vel, double *c_mat, double *f_mat, double *jp) {
    for (int p = 0; p < N_PART; p++) {
        int ball = p / N_HALF;
        int lk = p % N_HALF;
        int iy = lk / 16;
        int ix = lk % 16;
        double u = ((double)ix + 0.5) / 8.0 - 1.0;
        double v = ((double)iy + 0.5) / 8.0 - 1.0;
        double du = u * sqrt_f64(1.0 - 0.5 * v * v);
        double dv = v * sqrt_f64(1.0 - 0.5 * u * u);
        double cx = (ball == 0) ? 0.38 : 0.62;
        double cy = (ball == 0) ? 0.58 : 0.52;
        double ivx = (ball == 0) ? 2.0 : -2.0;
        double ivy = (ball == 0) ? 0.3 : 0.1;
        pos[2 * p] = cx + 0.11 * du;
        pos[2 * p + 1] = cy + 0.11 * dv;
        vel[2 * p] = ivx;
        vel[2 * p + 1] = ivy;
        c_mat[4 * p] = 0.0;
        c_mat[4 * p + 1] = 0.0;
        c_mat[4 * p + 2] = 0.0;
        c_mat[4 * p + 3] = 0.0;
        f_mat[4 * p] = 1.0;
        f_mat[4 * p + 1] = 0.0;
        f_mat[4 * p + 2] = 0.0;
        f_mat[4 * p + 3] = 1.0;
        jp[p] = 1.0;
    }
}

static void clear_grid(double *gvx, double *gvy, double *gm) {
    for (int i = 0; i < GRID_LEN; i++) {
        gvx[i] = 0.0;
        gvy[i] = 0.0;
        gm[i] = 0.0;
    }
}

static void p2g_step(const double *pos, const double *vel, const double *c_mat,
                     const double *f_mat, const double *jp,
                     double *gvx, double *gvy, double *gm) {
    for (int p = 0; p < N_PART; p++) {
        double x = pos[2 * p];
        double y = pos[2 * p + 1];
        double vx = vel[2 * p];
        double vy = vel[2 * p + 1];
        double c00 = c_mat[4 * p];
        double c01 = c_mat[4 * p + 1];
        double c10 = c_mat[4 * p + 2];
        double c11 = c_mat[4 * p + 3];
        double f00 = f_mat[4 * p];
        double f01 = f_mat[4 * p + 1];
        double f10 = f_mat[4 * p + 2];
        double f11 = f_mat[4 * p + 3];
        double hard = snow_hardening(jp[p]);
        double mu = MU_0 * hard;
        double lam = LAM_0 * hard;

        double pe = f00 + f11;
        double pf = f10 - f01;
        double r_len = sqrt_f64(pe * pe + pf * pf);
        double rc = (r_len > 1.0e-12) ? (pe / r_len) : 1.0;
        double rs = (r_len > 1.0e-12) ? (pf / r_len) : 0.0;

        double j_det = f00 * f11 - f01 * f10;
        double lj = lam * (j_det - 1.0);
        double two_mu = 2.0 * mu;
        double p00 = two_mu * (f00 - rc) + lj * f11;
        double p01 = two_mu * (f01 + rs) - lj * f10;
        double p10 = two_mu * (f10 - rs) - lj * f01;
        double p11 = two_mu * (f11 - rc) + lj * f00;

        double pf00 = p00 * f00 + p01 * f01;
        double pf01 = p00 * f10 + p01 * f11;
        double pf10 = p10 * f00 + p11 * f01;
        double pf11 = p10 * f10 + p11 * f11;

        double a00 = STRESS_COEFF * pf00 + P_MASS * c00;
        double a01 = STRESS_COEFF * pf01 + P_MASS * c01;
        double a10 = STRESS_COEFF * pf10 + P_MASS * c10;
        double a11 = STRESS_COEFF * pf11 + P_MASS * c11;

        double gx = x * INV_DX;
        double gy = y * INV_DX;
        int bx = floor_int(gx - 0.5);
        int by = floor_int(gy - 0.5);
        double fx = gx - (double)bx;
        double fy = gy - (double)by;
        double wx[3] = {
            0.5 * (1.5 - fx) * (1.5 - fx),
            0.75 - (fx - 1.0) * (fx - 1.0),
            0.5 * (fx - 0.5) * (fx - 0.5)
        };
        double wy[3] = {
            0.5 * (1.5 - fy) * (1.5 - fy),
            0.75 - (fy - 1.0) * (fy - 1.0),
            0.5 * (fy - 0.5) * (fy - 0.5)
        };

        for (int k = 0; k < 9; k++) {
            int oj = k / 3;
            int oi = k % 3;
            double w = wx[oi] * wy[oj];
            double dpos_x = ((double)oi - fx) * DX;
            double dpos_y = ((double)oj - fy) * DX;
            int gidx = (by + oj) * GRID_N + (bx + oi);
            gvx[gidx] = gvx[gidx] + w * (P_MASS * vx + a00 * dpos_x + a01 * dpos_y);
            gvy[gidx] = gvy[gidx] + w * (P_MASS * vy + a10 * dpos_x + a11 * dpos_y);
            gm[gidx] = gm[gidx] + w * P_MASS;
        }
    }
}

static void update_grid(double *gvx, double *gvy, const double *gm) {
    for (int idx = 0; idx < GRID_LEN; idx++) {
        double m = gm[idx];
        if (m > 0.0) {
            double nvx = gvx[idx] / m;
            double nvy = gvy[idx] / m + DT * GRAVITY;
            int j = idx / GRID_N;
            int i = idx % GRID_N;
            if (i < BOUND && nvx < 0.0) nvx = 0.0;
            if (i > GRID_N - 1 - BOUND && nvx > 0.0) nvx = 0.0;
            if (j < BOUND && nvy < 0.0) nvy = 0.0;
            if (j > GRID_N - 1 - BOUND && nvy > 0.0) nvy = 0.0;
            gvx[idx] = nvx;
            gvy[idx] = nvy;
        }
    }
}

static void g2p_step(const double *gvx, const double *gvy,
                     double *pos, double *vel, double *c_mat, double *f_mat, double *jp) {
    for (int p = 0; p < N_PART; p++) {
        double x = pos[2 * p];
        double y = pos[2 * p + 1];
        double gx = x * INV_DX;
        double gy = y * INV_DX;
        int bx = floor_int(gx - 0.5);
        int by = floor_int(gy - 0.5);
        double fx = gx - (double)bx;
        double fy = gy - (double)by;
        double wx[3] = {
            0.5 * (1.5 - fx) * (1.5 - fx),
            0.75 - (fx - 1.0) * (fx - 1.0),
            0.5 * (fx - 0.5) * (fx - 0.5)
        };
        double wy[3] = {
            0.5 * (1.5 - fy) * (1.5 - fy),
            0.75 - (fy - 1.0) * (fy - 1.0),
            0.5 * (fy - 0.5) * (fy - 0.5)
        };

        double nvx = 0.0;
        double nvy = 0.0;
        double nc00 = 0.0;
        double nc01 = 0.0;
        double nc10 = 0.0;
        double nc11 = 0.0;
        for (int k = 0; k < 9; k++) {
            int oj = k / 3;
            int oi = k % 3;
            double w = wx[oi] * wy[oj];
            double dpos_x = ((double)oi - fx) * DX;
            double dpos_y = ((double)oj - fy) * DX;
            int gidx = (by + oj) * GRID_N + (bx + oi);
            double ux = gvx[gidx];
            double uy = gvy[gidx];
            nvx = nvx + w * ux;
            nvy = nvy + w * uy;
            double w4 = APIC_COEFF * w;
            nc00 = nc00 + w4 * ux * dpos_x;
            nc01 = nc01 + w4 * ux * dpos_y;
            nc10 = nc10 + w4 * uy * dpos_x;
            nc11 = nc11 + w4 * uy * dpos_y;
        }

        pos[2 * p] = clamp_f64(x + DT * nvx, POS_MIN, POS_MAX);
        pos[2 * p + 1] = clamp_f64(y + DT * nvy, POS_MIN, POS_MAX);
        vel[2 * p] = nvx;
        vel[2 * p + 1] = nvy;
        c_mat[4 * p] = nc00;
        c_mat[4 * p + 1] = nc01;
        c_mat[4 * p + 2] = nc10;
        c_mat[4 * p + 3] = nc11;

        double f00 = f_mat[4 * p];
        double f01 = f_mat[4 * p + 1];
        double f10 = f_mat[4 * p + 2];
        double f11 = f_mat[4 * p + 3];
        double m00 = 1.0 + DT * nc00;
        double m01 = DT * nc01;
        double m10 = DT * nc10;
        double m11 = 1.0 + DT * nc11;
        double nf00 = m00 * f00 + m01 * f10;
        double nf01 = m00 * f01 + m01 * f11;
        double nf10 = m10 * f00 + m11 * f10;
        double nf11 = m10 * f01 + m11 * f11;

        double pe = nf00 + nf11;
        double pf = nf10 - nf01;
        double r_len = sqrt_f64(pe * pe + pf * pf);
        double rc = (r_len > 1.0e-12) ? (pe / r_len) : 1.0;
        double rs = (r_len > 1.0e-12) ? (pf / r_len) : 0.0;

        double s00 = rc * nf00 + rs * nf10;
        double s01 = rc * nf01 + rs * nf11;
        double s11 = (0.0 - rs) * nf01 + rc * nf11;

        double tr = s00 + s11;
        double df = s00 - s11;
        double disc = sqrt_f64(df * df + 4.0 * s01 * s01);
        double sig1 = 0.5 * (tr + disc);
        double sig2 = 0.5 * (tr - disc);

        double vc = 1.0;
        double vs = 0.0;
        if (abs_f64(s01) > 1.0e-12) {
            double vx0 = sig1 - s11;
            double vlen = sqrt_f64(vx0 * vx0 + s01 * s01);
            vc = vx0 / vlen;
            vs = s01 / vlen;
        } else if (s00 < s11) {
            vc = 0.0;
            vs = 1.0;
        }

        double cs1 = clamp_f64(sig1, SIG_MIN, SIG_MAX);
        double cs2 = clamp_f64(sig2, SIG_MIN, SIG_MAX);
        double sc00 = vc * vc * cs1 + vs * vs * cs2;
        double sc01 = vc * vs * (cs1 - cs2);
        double sc11 = vs * vs * cs1 + vc * vc * cs2;

        f_mat[4 * p] = rc * sc00 - rs * sc01;
        f_mat[4 * p + 1] = rc * sc01 - rs * sc11;
        f_mat[4 * p + 2] = rs * sc00 + rc * sc01;
        f_mat[4 * p + 3] = rs * sc01 + rc * sc11;
        jp[p] = clamp_f64(jp[p] * (sig1 * sig2) / (cs1 * cs2), 0.1, 20.0);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int steps = BASE_STEPS * scale;
    double *pos = (double *)calloc((size_t)(2 * N_PART), sizeof(double));
    double *vel = (double *)calloc((size_t)(2 * N_PART), sizeof(double));
    double *c_mat = (double *)calloc((size_t)(4 * N_PART), sizeof(double));
    double *f_mat = (double *)calloc((size_t)(4 * N_PART), sizeof(double));
    double *jp = (double *)calloc((size_t)N_PART, sizeof(double));
    double *gvx = (double *)calloc((size_t)GRID_LEN, sizeof(double));
    double *gvy = (double *)calloc((size_t)GRID_LEN, sizeof(double));
    double *gm = (double *)calloc((size_t)GRID_LEN, sizeof(double));
    if (!pos || !vel || !c_mat || !f_mat || !jp || !gvx || !gvy || !gm) {
        free(pos);
        free(vel);
        free(c_mat);
        free(f_mat);
        free(jp);
        free(gvx);
        free(gvy);
        free(gm);
        return 1;
    }

    init_particles(pos, vel, c_mat, f_mat, jp);
    for (int step = 0; step < steps; step++) {
        clear_grid(gvx, gvy, gm);
        p2g_step(pos, vel, c_mat, f_mat, jp, gvx, gvy, gm);
        update_grid(gvx, gvy, gm);
        g2p_step(gvx, gvy, pos, vel, c_mat, f_mat, jp);
    }

    double ke = 0.0;
    double pe_sum = 0.0;
    double mom_x = 0.0;
    double mom_y = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int p = 0; p < N_PART; p++) {
        double x = pos[2 * p];
        double y = pos[2 * p + 1];
        double vx = vel[2 * p];
        double vy = vel[2 * p + 1];
        double f00 = f_mat[4 * p];
        double f01 = f_mat[4 * p + 1];
        double f10 = f_mat[4 * p + 2];
        double f11 = f_mat[4 * p + 3];
        double jp_val = jp[p];

        ke = ke + 0.5 * P_MASS * (vx * vx + vy * vy);
        mom_x = mom_x + P_MASS * vx;
        mom_y = mom_y + P_MASS * vy;

        double hard = snow_hardening(jp_val);
        double mu = MU_0 * hard;
        double lam = LAM_0 * hard;
        double pe_e = f00 + f11;
        double pe_f = f10 - f01;
        double r_len = sqrt_f64(pe_e * pe_e + pe_f * pe_f);
        double rc = (r_len > 1.0e-12) ? (pe_e / r_len) : 1.0;
        double rs = (r_len > 1.0e-12) ? (pe_f / r_len) : 0.0;
        double d00 = f00 - rc;
        double d01 = f01 + rs;
        double d10 = f10 - rs;
        double d11 = f11 - rc;
        double frob2 = d00 * d00 + d01 * d01 + d10 * d10 + d11 * d11;
        double j_det = f00 * f11 - f01 * f10;
        pe_sum = pe_sum + P_VOL * (mu * frob2 + 0.5 * lam * (j_det - 1.0) * (j_det - 1.0));

        h = fnv64_step(h, round_i64(x * SCALE_E6));
        h = fnv64_step(h, round_i64(y * SCALE_E6));
        h = fnv64_step(h, round_i64(vx * SCALE_E6));
        h = fnv64_step(h, round_i64(vy * SCALE_E6));
        h = fnv64_step(h, round_i64(jp_val * SCALE_E6));
    }

    printf("bench=mpm_snow_2d_sim scale=%d n=%d particles=%d steps=%d\n",
           scale, GRID_N, N_PART, steps);
    printf("result ke_e6=%lld pe_e6=%lld px_e6=%lld py_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(ke * SCALE_E6),
           (long long)round_i64(pe_sum * SCALE_E6),
           (long long)round_i64(mom_x * SCALE_E6),
           (long long)round_i64(mom_y * SCALE_E6),
           (unsigned long long)h);

    free(pos);
    free(vel);
    free(c_mat);
    free(f_mat);
    free(jp);
    free(gvx);
    free(gvy);
    free(gm);
    return 0;
}
