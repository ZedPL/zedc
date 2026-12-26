/*
 * 6-State Constant-Acceleration 3D Linear Kalman Filter Batch Benchmark (C99).
 *
 * Deterministic workload (fixed split-32 Xorshift64 seed, zero external inputs):
 *   - 6-state 3D kinematic state x = [px, py, pz, vx, vy, vz]^T with 3D constant-
 *     acceleration control input u = [ax, ay, az]^T and 3D position observations
 *     z = [zx, zy, zz]^T over TICKS = 8192 measurement ticks (dt = 0.02 s).
 *   - Full dense 6x6 predict (F*P*F^T + Q), 3x3 innovation covariance inversion
 *     S = H*P*H^T + R, 6x3 Kalman gain K = P*H^T*S^-1, state update x + K*y,
 *     and numerically stable Joseph-form covariance update:
 *     P = (I - K*H)*P*(I - K*H)^T + K*R*K^T.
 *   - Accumulates IEEE-754 binary64 bit-exact FNV-1a 64-bit checksums of final
 *     state, final covariance, full trajectory, covariance trace, innovation
 *     energy, and estimation error under -ffp-contract=off.
 *
 * Bit-exact parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    N = 6,
    NN = 36,
    M = 3,
    MM = 9,
    NM = 18,
    TICKS = 8192
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static inline U64 xorshift64_step(U64 s) {
    uint32_t sh_hi1 = ((s.hi & 524287u) << 13) | (s.lo >> 19);
    uint32_t sh_lo1 = (s.lo & 524287u) << 13;
    uint32_t hi1 = s.hi ^ sh_hi1;
    uint32_t lo1 = s.lo ^ sh_lo1;

    uint32_t sh_hi2 = hi1 >> 7;
    uint32_t sh_lo2 = (lo1 >> 7) | ((hi1 & 127u) << 25);
    uint32_t hi2 = hi1 ^ sh_hi2;
    uint32_t lo2 = lo1 ^ sh_lo2;

    uint32_t sh_hi3 = ((hi2 & 32767u) << 17) | (lo2 >> 15);
    uint32_t sh_lo3 = (lo2 & 32767u) << 17;
    U64 out;
    out.hi = hi2 ^ sh_hi3;
    out.lo = lo2 ^ sh_lo3;
    return out;
}

static inline double rng_to_f64(U64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline U64 f64_to_u64_bits(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0u;
        out.lo = 0u;
        return out;
    }
    uint64_t u = 0;
    memcpy(&u, &x, sizeof(u));
    out.hi = (uint32_t)(u >> 32);
    out.lo = (uint32_t)(u & 0xffffffffu);
    return out;
}

static inline U64 fnv64_mix(U64 h, U64 v) {
    uint64_t xlo = (uint64_t)(h.lo ^ v.lo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ v.hi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xffffffffULL;
    U64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xffffffffULL);
    return out;
}

static void mat_mul(double *dst, const double *a, const double *b, int rows, int inner, int cols) {
    for (int i = 0; i < rows; i++) {
        int ri = i * inner;
        int rd = i * cols;
        for (int j = 0; j < cols; j++) {
            double acc = 0.0;
            for (int k = 0; k < inner; k++) {
                acc = acc + a[ri + k] * b[k * cols + j];
            }
            dst[rd + j] = acc;
        }
    }
}

static void mat_mul_trans_b(double *dst, const double *a, const double *b, int rows, int inner, int cols) {
    for (int i = 0; i < rows; i++) {
        int ri = i * inner;
        int rd = i * cols;
        for (int j = 0; j < cols; j++) {
            int rj = j * inner;
            double acc = 0.0;
            for (int k = 0; k < inner; k++) {
                acc = acc + a[ri + k] * b[rj + k];
            }
            dst[rd + j] = acc;
        }
    }
}

static void mat_add_inplace(double *dst, const double *addend, int len) {
    for (int i = 0; i < len; i++) {
        dst[i] = dst[i] + addend[i];
    }
}

static void inv3x3(double *dst, const double *s) {
    double s00 = s[0], s01 = s[1], s02 = s[2];
    double s10 = s[3], s11 = s[4], s12 = s[5];
    double s20 = s[6], s21 = s[7], s22 = s[8];

    double c00 = s11 * s22 - s12 * s21;
    double c01 = s12 * s20 - s10 * s22;
    double c02 = s10 * s21 - s11 * s20;

    double c10 = s02 * s21 - s01 * s22;
    double c11 = s00 * s22 - s02 * s20;
    double c12 = s01 * s20 - s00 * s21;

    double c20 = s01 * s12 - s02 * s11;
    double c21 = s02 * s10 - s00 * s12;
    double c22 = s00 * s11 - s01 * s10;

    double det = s00 * c00 + s01 * c01 + s02 * c02;
    double inv_det = 1.0 / det;

    dst[0] = c00 * inv_det;
    dst[1] = c10 * inv_det;
    dst[2] = c20 * inv_det;
    dst[3] = c01 * inv_det;
    dst[4] = c11 * inv_det;
    dst[5] = c21 * inv_det;
    dst[6] = c02 * inv_det;
    dst[7] = c12 * inv_det;
    dst[8] = c22 * inv_det;
}

static double accel_x(int seg) {
    if (seg == 0) return 0.80;
    if (seg == 1) return -0.45;
    if (seg == 2) return 0.25;
    if (seg == 3) return -0.70;
    if (seg == 4) return 0.60;
    if (seg == 5) return -0.30;
    if (seg == 6) return 0.40;
    return -0.50;
}

static double accel_y(int seg) {
    if (seg == 0) return -0.35;
    if (seg == 1) return 0.90;
    if (seg == 2) return 0.40;
    if (seg == 3) return -0.55;
    if (seg == 4) return 0.15;
    if (seg == 5) return -0.80;
    if (seg == 6) return -0.25;
    return 0.65;
}

static double accel_z(int seg) {
    if (seg == 0) return 0.20;
    if (seg == 1) return -0.30;
    if (seg == 2) return 0.75;
    if (seg == 3) return 0.15;
    if (seg == 4) return -0.65;
    if (seg == 5) return 0.50;
    if (seg == 6) return -0.40;
    return 0.35;
}

int main(void) {
    const double dt = 0.02;
    const double half_dt2 = 0.5 * dt * dt;

    double F[NN];
    double B[NM];
    double Qa[MM];
    double BQa[NM];
    double Q[NN];
    double H[NM];
    double R[MM];

    for (int i = 0; i < NN; i++) {
        F[i] = 0.0;
        Q[i] = 0.0;
    }
    for (int i = 0; i < N; i++) {
        F[i * N + i] = 1.0;
    }
    F[0 * N + 3] = dt;
    F[1 * N + 4] = dt;
    F[2 * N + 5] = dt;

    for (int i = 0; i < NM; i++) {
        B[i] = 0.0;
        H[i] = 0.0;
    }
    B[0 * M + 0] = half_dt2;
    B[1 * M + 1] = half_dt2;
    B[2 * M + 2] = half_dt2;
    B[3 * M + 0] = dt;
    B[4 * M + 1] = dt;
    B[5 * M + 2] = dt;

    Qa[0] = 0.25;  Qa[1] = 0.02;  Qa[2] = -0.01;
    Qa[3] = 0.02;  Qa[4] = 0.25;  Qa[5] = 0.015;
    Qa[6] = -0.01; Qa[7] = 0.015; Qa[8] = 0.25;

    mat_mul(BQa, B, Qa, N, M, M);
    mat_mul_trans_b(Q, BQa, B, N, M, N);
    for (int i = 0; i < N; i++) {
        Q[i * N + i] = Q[i * N + i] + 1.0e-6;
    }

    H[0 * N + 0] = 1.0;
    H[1 * N + 1] = 1.0;
    H[2 * N + 2] = 1.0;

    R[0] = 0.36;  R[1] = 0.04;  R[2] = -0.02;
    R[3] = 0.04;  R[4] = 0.30;  R[5] = 0.03;
    R[6] = -0.02; R[7] = 0.03;  R[8] = 0.42;

    double x_true[N] = {0.0, 0.0, 0.0, 1.2, -0.8, 0.5};
    double x[N] = {0.5, -0.5, 0.25, 0.0, 0.0, 0.0};
    double P[NN];
    for (int i = 0; i < NN; i++) {
        P[i] = 0.0;
    }
    P[0 * N + 0] = 4.0;
    P[1 * N + 1] = 4.0;
    P[2 * N + 2] = 4.0;
    P[3 * N + 3] = 2.0;
    P[4 * N + 4] = 2.0;
    P[5 * N + 5] = 2.0;

    double x_pred[N];
    double FP[NN];
    double P_pred[NN];
    double HP[NM];
    double S[MM];
    double S_inv[MM];
    double PHt[NM];
    double K[NM];
    double y[M];
    double KH[NN];
    double I_KH[NN];
    double AP[NN];
    double P_upd[NN];
    double KR[NM];
    double KRKt[NN];
    double z[M];

    U64 rng = {2654435769u, 2246822507u};
    U64 traj_fnv = {3421674724u, 2216829733u};
    double innov_sq_sum = 0.0;
    double err_sq_sum = 0.0;

    for (int tick = 0; tick < TICKS; tick++) {
        int seg = (tick >> 8) & 7;
        double ux = accel_x(seg);
        double uy = accel_y(seg);
        double uz = accel_z(seg);

        rng = xorshift64_step(rng);
        double wx = (rng_to_f64(rng) * 2.0 - 1.0) * 0.15;
        rng = xorshift64_step(rng);
        double wy = (rng_to_f64(rng) * 2.0 - 1.0) * 0.15;
        rng = xorshift64_step(rng);
        double wz = (rng_to_f64(rng) * 2.0 - 1.0) * 0.15;

        double ax_t = ux + wx;
        double ay_t = uy + wy;
        double az_t = uz + wz;

        x_true[0] = x_true[0] + dt * x_true[3] + half_dt2 * ax_t;
        x_true[1] = x_true[1] + dt * x_true[4] + half_dt2 * ay_t;
        x_true[2] = x_true[2] + dt * x_true[5] + half_dt2 * az_t;
        x_true[3] = x_true[3] + dt * ax_t;
        x_true[4] = x_true[4] + dt * ay_t;
        x_true[5] = x_true[5] + dt * az_t;

        rng = xorshift64_step(rng);
        double n0 = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double n1 = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double n2 = rng_to_f64(rng) * 2.0 - 1.0;

        z[0] = x_true[0] + 0.60 * n0;
        z[1] = x_true[1] + 0.07 * n0 + 0.54 * n1;
        z[2] = x_true[2] - 0.03 * n0 + 0.06 * n1 + 0.64 * n2;

        /* Predict state: x_pred = F * x + B * u */
        for (int i = 0; i < N; i++) {
            int ri = i * N;
            double acc = 0.0;
            for (int j = 0; j < N; j++) {
                acc = acc + F[ri + j] * x[j];
            }
            int rb = i * M;
            acc = acc + B[rb + 0] * ux + B[rb + 1] * uy + B[rb + 2] * uz;
            x_pred[i] = acc;
        }

        /* Predict covariance: P_pred = F * P * F^T + Q */
        mat_mul(FP, F, P, N, N, N);
        mat_mul_trans_b(P_pred, FP, F, N, N, N);
        mat_add_inplace(P_pred, Q, NN);

        /* Innovation: y = z - H * x_pred */
        for (int i = 0; i < M; i++) {
            int ri = i * N;
            double hx = 0.0;
            for (int j = 0; j < N; j++) {
                hx = hx + H[ri + j] * x_pred[j];
            }
            y[i] = z[i] - hx;
        }
        innov_sq_sum = innov_sq_sum + (y[0] * y[0] + y[1] * y[1] + y[2] * y[2]);

        /* Innovation covariance: S = H * P_pred * H^T + R */
        mat_mul(HP, H, P_pred, M, N, N);
        mat_mul_trans_b(S, HP, H, M, N, M);
        mat_add_inplace(S, R, MM);
        inv3x3(S_inv, S);

        /* Kalman gain: K = P_pred * H^T * S^-1 */
        mat_mul_trans_b(PHt, P_pred, H, N, N, M);
        mat_mul(K, PHt, S_inv, N, M, M);

        /* State update: x = x_pred + K * y */
        for (int i = 0; i < N; i++) {
            int ri = i * M;
            x[i] = x_pred[i] + K[ri + 0] * y[0] + K[ri + 1] * y[1] + K[ri + 2] * y[2];
        }

        /* Joseph-form covariance update: P = (I - K*H)*P_pred*(I - K*H)^T + K*R*K^T */
        mat_mul(KH, K, H, N, M, N);
        for (int i = 0; i < NN; i++) {
            I_KH[i] = 0.0 - KH[i];
        }
        for (int i = 0; i < N; i++) {
            I_KH[i * N + i] = I_KH[i * N + i] + 1.0;
        }
        mat_mul(AP, I_KH, P_pred, N, N, N);
        mat_mul_trans_b(P_upd, AP, I_KH, N, N, N);
        mat_mul(KR, K, R, N, M, M);
        mat_mul_trans_b(KRKt, KR, K, N, M, N);
        for (int i = 0; i < NN; i++) {
            P[i] = P_upd[i] + KRKt[i];
        }

        double ex = x[0] - x_true[0];
        double ey = x[1] - x_true[1];
        double ez = x[2] - x_true[2];
        err_sq_sum = err_sq_sum + (ex * ex + ey * ey + ez * ez);

        for (int i = 0; i < N; i++) {
            traj_fnv = fnv64_mix(traj_fnv, f64_to_u64_bits(x[i]));
        }
    }

    U64 state_fnv = {3421674724u, 2216829733u};
    for (int i = 0; i < N; i++) {
        state_fnv = fnv64_mix(state_fnv, f64_to_u64_bits(x[i]));
    }
    U64 cov_fnv = {3421674724u, 2216829733u};
    for (int i = 0; i < NN; i++) {
        cov_fnv = fnv64_mix(cov_fnv, f64_to_u64_bits(P[i]));
    }

    double trace_p = 0.0;
    for (int i = 0; i < N; i++) {
        trace_p = trace_p + P[i * N + i];
    }

    U64 trace_b = f64_to_u64_bits(trace_p);
    U64 innov_b = f64_to_u64_bits(innov_sq_sum);
    U64 err_b = f64_to_u64_bits(err_sq_sum);

    printf("w97_kalman_batch n=%d m=%d ticks=%d trace_bits=%08" PRIx32 "%08" PRIx32
           " innov_sq_bits=%08" PRIx32 "%08" PRIx32 " err_sq_bits=%08" PRIx32 "%08" PRIx32
           " state_fnv64=%08" PRIx32 "%08" PRIx32 " cov_fnv64=%08" PRIx32 "%08" PRIx32
           " traj_fnv64=%08" PRIx32 "%08" PRIx32 "\n",
           N, M, TICKS,
           trace_b.hi, trace_b.lo,
           innov_b.hi, innov_b.lo,
           err_b.hi, err_b.lo,
           state_fnv.hi, state_fnv.lo,
           cov_fnv.hi, cov_fnv.lo,
           traj_fnv.hi, traj_fnv.lo);
    return 0;
}
