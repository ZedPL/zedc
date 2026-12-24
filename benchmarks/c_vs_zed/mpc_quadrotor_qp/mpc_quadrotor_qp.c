/*
 * Receding-Horizon Model Predictive Control (MPC) Quadrotor ADMM Quadratic
 * Programming Trajectory Solver Benchmark (C99 Reference).
 *
 * Controls a linearized discrete 6-state quadrotor x = [px, py, pz, vx, vy, vz]^T
 * with 3 thrust-acceleration inputs u = [ax, ay, az]^T over a cyclic 8-waypoint
 * 3D reference path. At every control step (dt = 0.05 s), forms the adaptive
 * condensed QP Hessian H_t + rho*I (18x18 for horizon Np=6), computes its dense
 * Cholesky factorization L*L^T, runs 24 warm-started box-constrained ADMM
 * iterations, advances the disturbed plant, and folds quantized state + control
 * energy into a 64-bit FNV-1a digest over N * 160 control steps (1x: N=1, 8x: N=8).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int STEPS_PER_SCALE = 160;
static const int NP = 6;
static const int NX = 6;
static const int NU = 3;
static const int DIM_X = 36;
static const int DIM_U = 18;
static const int ADMM_ITERS = 24;
static const int SEG_STEPS = 40;
static const int NUM_WP = 8;
static const int BUF_LEN = 1920;

static const int OFF_A = 0;
static const int OFF_B = 36;
static const int OFF_SX = 54;
static const int OFF_SU = 270;
static const int OFF_HB = 918;
static const int OFF_L = 1242;
static const int OFF_X = 1566;
static const int OFF_XREF = 1572;
static const int OFF_ERR = 1608;
static const int OFF_G = 1644;
static const int OFF_U = 1662;
static const int OFF_Z = 1680;
static const int OFF_D = 1698;
static const int OFF_W = 1716;
static const int OFF_UMIN = 1734;
static const int OFF_UMAX = 1752;
static const int OFF_QD = 1770;
static const int OFF_RD = 1806;
static const int OFF_WP = 1824;

static const double DT = 0.05;
static const double HALF_DT2 = 0.00125;
static const double RHO = 2.0;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const uint64_t U32_MASK = 0xFFFFFFFFULL;

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = (h ^ ((u >> (k * 8)) & 0xFFULL)) * FNV64_PRIME;
    }
    return h;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t rng_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static inline double rng_tri_val(uint64_t s1, uint64_t s2, uint64_t s3) {
    int64_t u = (int64_t)(s1 >> 16) + (int64_t)(s2 >> 16) + (int64_t)(s3 >> 16);
    return ((double)u - 98302.5) / 98302.5;
}

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static void init_model_and_weights(double *b) {
    for (int i = 0; i < BUF_LEN; i++) {
        b[i] = 0.0;
    }
    /* A (6x6): discrete double integrator with drag and rotor-wash coupling */
    b[OFF_A + 0] = 1.0;
    b[OFF_A + 3] = DT;
    b[OFF_A + 7] = 1.0;
    b[OFF_A + 10] = DT;
    b[OFF_A + 14] = 1.0;
    b[OFF_A + 17] = DT;
    b[OFF_A + 21] = 1.0 - 0.25 * DT;
    b[OFF_A + 22] = 0.04 * DT;
    b[OFF_A + 27] = -0.04 * DT;
    b[OFF_A + 28] = 1.0 - 0.25 * DT;
    b[OFF_A + 35] = 1.0 - 0.35 * DT;

    /* B (6x3) */
    b[OFF_B + 0] = HALF_DT2;
    b[OFF_B + 4] = HALF_DT2;
    b[OFF_B + 8] = HALF_DT2;
    b[OFF_B + 9] = DT;
    b[OFF_B + 13] = DT;
    b[OFF_B + 17] = DT;

    /* Initial state x0 = [0, 0, 1.5, 0, 0, 0] */
    b[OFF_X + 2] = 1.5;

    /* Stage & terminal state weights Q_diag (36) */
    for (int k = 0; k < NP; k++) {
        double mult = (k == NP - 1) ? 2.5 : 1.0;
        int o = OFF_QD + k * NX;
        b[o + 0] = 12.0 * mult;
        b[o + 1] = 12.0 * mult;
        b[o + 2] = 16.0 * mult;
        b[o + 3] = 1.5 * mult;
        b[o + 4] = 1.5 * mult;
        b[o + 5] = 2.0 * mult;
    }

    /* Control weights R_diag (18) and asymmetric box bounds */
    for (int k = 0; k < NP; k++) {
        int o = k * NU;
        b[OFF_RD + o + 0] = 0.25;
        b[OFF_RD + o + 1] = 0.25;
        b[OFF_RD + o + 2] = 0.15;
        b[OFF_UMIN + o + 0] = -4.5;
        b[OFF_UMIN + o + 1] = -4.5;
        b[OFF_UMIN + o + 2] = -3.5;
        b[OFF_UMAX + o + 0] = 4.5;
        b[OFF_UMAX + o + 1] = 4.5;
        b[OFF_UMAX + o + 2] = 5.5;
    }

    /* 8 3D waypoints */
    static const double wps[24] = {
        0.0,   0.0,  2.0,  8.0,  0.0,  4.0, 14.0,  8.0, 6.5,  8.0, 16.0, 5.0,
        0.0,  12.0,  8.0, -8.0, 16.0,  4.5, -12.0, 6.0, 7.0, -4.0, -4.0, 3.0,
    };
    for (int i = 0; i < 24; i++) {
        b[OFF_WP + i] = wps[i];
    }
}

static void build_condensed_matrices(double *b) {
    /* Sx block 0 = A */
    for (int i = 0; i < NX; i++) {
        for (int j = 0; j < NX; j++) {
            b[OFF_SX + i * NX + j] = b[OFF_A + i * NX + j];
        }
    }
    /* Sx block k = A * Sx block (k-1) */
    for (int k = 1; k < NP; k++) {
        int prev = OFF_SX + (k - 1) * 36;
        int cur = OFF_SX + k * 36;
        for (int i = 0; i < NX; i++) {
            for (int j = 0; j < NX; j++) {
                double s = 0.0;
                for (int m = 0; m < NX; m++) {
                    s = s + b[OFF_A + i * NX + m] * b[prev + m * NX + j];
                }
                b[cur + i * NX + j] = s;
            }
        }
    }

    /* Su (36 x 18): block (k, k) = B; block (k, j) = A * block (k-1, j) for j < k */
    for (int k = 0; k < NP; k++) {
        for (int i = 0; i < NX; i++) {
            for (int c = 0; c < NU; c++) {
                b[OFF_SU + (k * NX + i) * DIM_U + (k * NU + c)] = b[OFF_B + i * NU + c];
            }
        }
        for (int j = 0; j < k; j++) {
            for (int i = 0; i < NX; i++) {
                for (int c = 0; c < NU; c++) {
                    double s = 0.0;
                    for (int m = 0; m < NX; m++) {
                        s = s + b[OFF_A + i * NX + m]
                                    * b[OFF_SU + ((k - 1) * NX + m) * DIM_U + (j * NU + c)];
                    }
                    b[OFF_SU + (k * NX + i) * DIM_U + (j * NU + c)] = s;
                }
            }
        }
    }

    /* Hbase = Su^T * Q_diag * Su (18 x 18) */
    for (int i = 0; i < DIM_U; i++) {
        for (int j = 0; j < DIM_U; j++) {
            double s = 0.0;
            for (int r = 0; r < DIM_X; r++) {
                s = s + b[OFF_SU + r * DIM_U + i] * b[OFF_QD + r] * b[OFF_SU + r * DIM_U + j];
            }
            b[OFF_HB + i * DIM_U + j] = s;
        }
    }
}

static void build_horizon_ref(double *b, int step) {
    for (int k = 0; k < NP; k++) {
        int ts = step + k + 1;
        int seg = (ts / SEG_STEPS) % NUM_WP;
        int next_seg = (seg + 1) % NUM_WP;
        int rem = ts % SEG_STEPS;
        double alpha = (double)rem / (double)SEG_STEPS;
        int w0 = OFF_WP + seg * 3;
        int w1 = OFF_WP + next_seg * 3;
        double dx = b[w1 + 0] - b[w0 + 0];
        double dy = b[w1 + 1] - b[w0 + 1];
        double dz = b[w1 + 2] - b[w0 + 2];
        double leg_t = (double)SEG_STEPS * DT;
        int ro = OFF_XREF + k * NX;
        b[ro + 0] = b[w0 + 0] + alpha * dx;
        b[ro + 1] = b[w0 + 1] + alpha * dy;
        b[ro + 2] = b[w0 + 2] + alpha * dz;
        b[ro + 3] = dx / leg_t;
        b[ro + 4] = dy / leg_t;
        b[ro + 5] = dz / leg_t;
    }
}

static void factorize_kkt(double *b, double gamma) {
    /* Cholesky factorization L * L^T = gamma * Hbase + R_diag + rho * I */
    for (int i = 0; i < DIM_U; i++) {
        for (int j = 0; j <= i; j++) {
            double v = gamma * b[OFF_HB + i * DIM_U + j];
            if (i == j) {
                v = v + b[OFF_RD + i] + RHO;
            }
            double s = 0.0;
            for (int k = 0; k < j; k++) {
                s = s + b[OFF_L + i * DIM_U + k] * b[OFF_L + j * DIM_U + k];
            }
            if (i == j) {
                b[OFF_L + i * DIM_U + j] = sqrt(v - s);
            } else {
                b[OFF_L + i * DIM_U + j] = (v - s) / b[OFF_L + j * DIM_U + j];
            }
        }
    }
}

static void compute_gradient(double *b, double gamma) {
    for (int r = 0; r < DIM_X; r++) {
        double s = 0.0;
        for (int c = 0; c < NX; c++) {
            s = s + b[OFF_SX + r * NX + c] * b[OFF_X + c];
        }
        b[OFF_ERR + r] = s - b[OFF_XREF + r];
    }
    for (int i = 0; i < DIM_U; i++) {
        double s = 0.0;
        for (int r = 0; r < DIM_X; r++) {
            s = s + b[OFF_SU + r * DIM_U + i] * b[OFF_QD + r] * b[OFF_ERR + r];
        }
        b[OFF_G + i] = gamma * s;
    }
}

static void warm_start_shift(double *b) {
    for (int i = 0; i < DIM_U - NU; i++) {
        b[OFF_Z + i] = b[OFF_Z + i + NU];
        b[OFF_D + i] = b[OFF_D + i + NU];
    }
    for (int i = DIM_U - NU; i < DIM_U; i++) {
        b[OFF_Z + i] = b[OFF_Z + DIM_U - NU + (i - (DIM_U - NU))];
        b[OFF_D + i] = 0.0;
    }
}

static void run_admm(double *b) {
    for (int it = 0; it < ADMM_ITERS; it++) {
        /* Forward solve L * w = rho * (z - d) - g */
        for (int i = 0; i < DIM_U; i++) {
            double rhs = RHO * (b[OFF_Z + i] - b[OFF_D + i]) - b[OFF_G + i];
            double s = 0.0;
            for (int k = 0; k < i; k++) {
                s = s + b[OFF_L + i * DIM_U + k] * b[OFF_W + k];
            }
            b[OFF_W + i] = (rhs - s) / b[OFF_L + i * DIM_U + i];
        }
        /* Backward solve L^T * u = w */
        for (int i = DIM_U - 1; i >= 0; i--) {
            double s = 0.0;
            for (int k = i + 1; k < DIM_U; k++) {
                s = s + b[OFF_L + k * DIM_U + i] * b[OFF_U + k];
            }
            b[OFF_U + i] = (b[OFF_W + i] - s) / b[OFF_L + i * DIM_U + i];
        }
        /* Box projection & scaled dual update */
        for (int i = 0; i < DIM_U; i++) {
            double v = b[OFF_U + i] + b[OFF_D + i];
            double znew = clamp_f64(v, b[OFF_UMIN + i], b[OFF_UMAX + i]);
            b[OFF_Z + i] = znew;
            b[OFF_D + i] = b[OFF_D + i] + (b[OFF_U + i] - znew);
        }
    }
}

static void step_plant(double *b, double nvx, double nvy, double nvz) {
    double xn[6];
    double u0 = b[OFF_Z + 0];
    double u1 = b[OFF_Z + 1];
    double u2 = b[OFF_Z + 2];
    for (int i = 0; i < NX; i++) {
        double s = 0.0;
        for (int j = 0; j < NX; j++) {
            s = s + b[OFF_A + i * NX + j] * b[OFF_X + j];
        }
        s = s + b[OFF_B + i * NU + 0] * u0
            + b[OFF_B + i * NU + 1] * u1
            + b[OFF_B + i * NU + 2] * u2;
        xn[i] = s;
    }
    xn[3] = xn[3] + nvx;
    xn[4] = xn[4] + nvy;
    xn[5] = xn[5] + nvz;
    for (int i = 0; i < NX; i++) {
        b[OFF_X + i] = xn[i];
    }
}

static void fmt_fixed6(double v, char *out) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(out, 32, "0.000000");
        return;
    }
    int neg = (q < 0);
    uint64_t aq = neg ? (uint64_t)(0 - q) : (uint64_t)q;
    uint64_t whole = aq / 1000000ULL;
    uint64_t frac = aq % 1000000ULL;
    if (neg) {
        snprintf(out, 32, "-%llu.%06llu", (unsigned long long)whole, (unsigned long long)frac);
    } else {
        snprintf(out, 32, "%llu.%06llu", (unsigned long long)whole, (unsigned long long)frac);
    }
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
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * STEPS_PER_SCALE;
    double *b = (double *)malloc((size_t)BUF_LEN * sizeof(double));
    if (!b) {
        return 1;
    }
    init_model_and_weights(b);
    build_condensed_matrices(b);

    uint64_t seed = 3141592653ULL;
    uint64_t h = FNV64_OFFSET;
    double energy_sum = 0.0;
    double pos_err_sq_sum = 0.0;
    int64_t sat_count = 0;

    for (int t = 0; t < steps; t++) {
        build_horizon_ref(b, t);
        double gamma = 1.0 + 0.25 * ((double)(t % SEG_STEPS) / (double)SEG_STEPS);
        factorize_kkt(b, gamma);
        compute_gradient(b, gamma);
        if (t > 0) {
            warm_start_shift(b);
        }
        run_admm(b);

        double u0 = b[OFF_Z + 0];
        double u1 = b[OFF_Z + 1];
        double u2 = b[OFF_Z + 2];
        double step_e = (u0 * u0 + u1 * u1 + u2 * u2) * DT;
        energy_sum = energy_sum + step_e;
        if (u0 <= -4.499999 || u0 >= 4.499999) {
            sat_count++;
        }
        if (u1 <= -4.499999 || u1 >= 4.499999) {
            sat_count++;
        }
        if (u2 <= -3.499999 || u2 >= 5.499999) {
            sat_count++;
        }

        uint64_t s1 = rng_next(seed);
        uint64_t s2 = rng_next(s1);
        uint64_t s3 = rng_next(s2);
        uint64_t s4 = rng_next(s3);
        uint64_t s5 = rng_next(s4);
        uint64_t s6 = rng_next(s5);
        uint64_t s7 = rng_next(s6);
        uint64_t s8 = rng_next(s7);
        uint64_t s9 = rng_next(s8);
        seed = s9;
        step_plant(
            b,
            rng_tri_val(s1, s2, s3) * 0.04,
            rng_tri_val(s4, s5, s6) * 0.04,
            rng_tri_val(s7, s8, s9) * 0.04
        );

        double ex = b[OFF_X + 0] - b[OFF_XREF + 0];
        double ey = b[OFF_X + 1] - b[OFF_XREF + 1];
        double ez = b[OFF_X + 2] - b[OFF_XREF + 2];
        pos_err_sq_sum = pos_err_sq_sum + (ex * ex + ey * ey + ez * ez);

        for (int i = 0; i < NX; i++) {
            h = fnv64_i64(h, round_i64(b[OFF_X + i] * 10000.0));
        }
        h = fnv64_i64(h, round_i64(step_e * 1000000.0));
    }

    double track_rmse = sqrt(pos_err_sq_sum / (double)steps);
    char spx[32], spy[32], spz[32], svx[32], svy[32], svz[32], se[32], sr[32];
    fmt_fixed6(b[OFF_X + 0], spx);
    fmt_fixed6(b[OFF_X + 1], spy);
    fmt_fixed6(b[OFF_X + 2], spz);
    fmt_fixed6(b[OFF_X + 3], svx);
    fmt_fixed6(b[OFF_X + 4], svy);
    fmt_fixed6(b[OFF_X + 5], svz);
    fmt_fixed6(energy_sum, se);
    fmt_fixed6(track_rmse, sr);
    printf(
        "mpc_quadrotor_qp scale=%d steps=%d horizon=%d admm_iters=%d px=%s py=%s pz=%s vx=%s vy=%s vz=%s\n"
        "result energy=%s track_rmse=%s sat_count=%lld fnv64=%016llx\n",
        scale,
        steps,
        NP,
        ADMM_ITERS,
        spx,
        spy,
        spz,
        svx,
        svy,
        svz,
        se,
        sr,
        (long long)sat_count,
        (unsigned long long)h
    );
    free(b);
    return 0;
}
