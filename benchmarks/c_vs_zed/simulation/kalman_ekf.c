/* 6-DOF Extended Kalman Filter (EKF) Sensor Fusion Benchmark.
 *
 * 6-state nonlinear EKF: x = [px, py, vx, vy, bx, by]^T
 *   - Nonlinear IMU + quadratic aerodynamic drag process model with 6x6 Jacobian F
 *   - 3-DOF nonlinear radar measurement model: [range, bearing, Doppler range-rate]^T
 *   - 3x3 Cholesky factorization & inversion of innovation covariance S = H P H^T + R
 *   - Joseph-form stabilized covariance update: P = (I - K H) P (I - K H)^T + K R K^T
 *   - Exact IEEE-754 64-bit bit-pattern FNV-1a checksums for state, covariance, and trace
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_STATE = 6,
    N_MEAS = 3,
    N_P = 36,
    N_H = 18,
    N_S = 9,
    DEFAULT_STEPS = 2000
};

static const double DT = 0.02;
static const double DRAG_CD = 0.015;
static const double BIAS_DECAY = 0.005;
static const double VEL_EPS = 1.0e-6;
static const double RNG_EPS = 1.0e-6;
static const double BEACON_X = -12.0;
static const double BEACON_Y = -8.0;
static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double QTR_PI = 0.78539816339744830962;
static const double TAN_PI8 = 0.41421356237309504880;
static const double SQRT3 = 1.73205080756887729353;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint32_t hi = (uint32_t)(bits >> 32);
    uint32_t lo = (uint32_t)(bits & 0xFFFFFFFFu);
    h = fnv64_u32(h, hi);
    h = fnv64_u32(h, lo);
    return h;
}

static uint64_t fnv64_vec(const double *a, int n) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < n; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static double newton_sqrt(double s) {
    if (s <= 0.0) return 0.0;
    double g = (s >= 1.0) ? s : 1.0;
    for (int i = 0; i < 60; i++) {
        g = 0.5 * (g + s / g);
    }
    return g;
}

static double wrap_pi(double a) {
    double r = a;
    while (r > PI) {
        r = r - TWO_PI;
    }
    while (r < 0.0 - PI) {
        r = r + TWO_PI;
    }
    return r;
}

static double poly_sin(double x) {
    double a = wrap_pi(x);
    if (a > HALF_PI) {
        a = PI - a;
    } else if (a < 0.0 - HALF_PI) {
        a = (0.0 - PI) - a;
    }
    double a2 = a * a;
    double p = -1.0 / 39916800.0;
    p = p * a2 + 1.0 / 362880.0;
    p = p * a2 - 1.0 / 5040.0;
    p = p * a2 + 1.0 / 120.0;
    p = p * a2 - 1.0 / 6.0;
    p = p * a2 + 1.0;
    return a * p;
}

static double poly_cos(double x) {
    return poly_sin(x + HALF_PI);
}

static double poly_atan_unit(double z) {
    double t = z;
    double base = 0.0;
    if (z > TAN_PI8) {
        t = (z - 1.0) / (z + 1.0);
        base = QTR_PI;
    }
    double t2 = t * t;
    double p = -1.0 / 23.0;
    p = p * t2 + 1.0 / 21.0;
    p = p * t2 - 1.0 / 19.0;
    p = p * t2 + 1.0 / 17.0;
    p = p * t2 - 1.0 / 15.0;
    p = p * t2 + 1.0 / 13.0;
    p = p * t2 - 1.0 / 11.0;
    p = p * t2 + 1.0 / 9.0;
    p = p * t2 - 1.0 / 7.0;
    p = p * t2 + 1.0 / 5.0;
    p = p * t2 - 1.0 / 3.0;
    p = p * t2 + 1.0;
    return base + t * p;
}

static double poly_atan2(double y, double x) {
    double ax = (x < 0.0) ? (0.0 - x) : x;
    double ay = (y < 0.0) ? (0.0 - y) : y;
    if (ax == 0.0 && ay == 0.0) return 0.0;
    double ang = 0.0;
    if (ax >= ay) {
        ang = poly_atan_unit(ay / ax);
    } else {
        ang = HALF_PI - poly_atan_unit(ax / ay);
    }
    if (x < 0.0) {
        ang = PI - ang;
    }
    if (y < 0.0) {
        ang = 0.0 - ang;
    }
    return ang;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static double rand_gauss(int64_t *rng) {
    double sum = 0.0;
    int64_t s = *rng;
    for (int i = 0; i < 4; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) / 32768.0 - 1.0;
        sum = sum + u;
    }
    *rng = s;
    return sum * (0.5 * SQRT3);
}

static void mat_mul(const double *a, const double *b, double *c, int m, int k_dim, int n) {
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            double acc = 0.0;
            for (int k = 0; k < k_dim; k++) {
                acc = acc + a[i * k_dim + k] * b[k * n + j];
            }
            c[i * n + j] = acc;
        }
    }
}

static void mat_mul_bt(const double *a, const double *b, double *c, int m, int k_dim, int n) {
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            double acc = 0.0;
            for (int k = 0; k < k_dim; k++) {
                acc = acc + a[i * k_dim + k] * b[j * k_dim + k];
            }
            c[i * n + j] = acc;
        }
    }
}

static void cholesky_inv3(const double *s, double *sinv) {
    double l00 = newton_sqrt(s[0]);
    double l10 = s[3] / l00;
    double l20 = s[6] / l00;
    double l11 = newton_sqrt(s[4] - l10 * l10);
    double l21 = (s[7] - l20 * l10) / l11;
    double l22 = newton_sqrt(s[8] - l20 * l20 - l21 * l21);

    double i00 = 1.0 / l00;
    double i11 = 1.0 / l11;
    double i22 = 1.0 / l22;
    double i10 = (0.0 - l10 * i00) * i11;
    double i20 = (0.0 - (l20 * i00 + l21 * i10)) * i22;
    double i21 = (0.0 - l21 * i11) * i22;

    sinv[0] = i00 * i00 + i10 * i10 + i20 * i20;
    sinv[1] = i10 * i11 + i20 * i21;
    sinv[2] = i20 * i22;
    sinv[3] = sinv[1];
    sinv[4] = i11 * i11 + i21 * i21;
    sinv[5] = i21 * i22;
    sinv[6] = sinv[2];
    sinv[7] = sinv[5];
    sinv[8] = i22 * i22;
}

static void ekf_predict(
    double *x,
    double *p,
    double ux,
    double uy,
    const double *q_diag,
    double *f_mat,
    double *tmp66,
    double *p_out
) {
    double px = x[0], py = x[1], vx = x[2], vy = x[3], bx = x[4], by = x[5];
    double sv = newton_sqrt(vx * vx + vy * vy + VEL_EPS);
    double ax = (ux - bx) - DRAG_CD * vx * sv;
    double ay = (uy - by) - DRAG_CD * vy * sv;
    double h2 = 0.5 * DT * DT;

    x[0] = px + vx * DT + h2 * ax;
    x[1] = py + vy * DT + h2 * ay;
    x[2] = vx + ax * DT;
    x[3] = vy + ay * DT;
    x[4] = (1.0 - BIAS_DECAY * DT) * bx;
    x[5] = (1.0 - BIAS_DECAY * DT) * by;

    double dxx = (0.0 - DRAG_CD) * (sv + (vx * vx) / sv);
    double dxy = (0.0 - DRAG_CD) * ((vx * vy) / sv);
    double dyy = (0.0 - DRAG_CD) * (sv + (vy * vy) / sv);

    for (int i = 0; i < N_P; i++) f_mat[i] = 0.0;
    f_mat[0] = 1.0;
    f_mat[2] = DT + h2 * dxx;
    f_mat[3] = h2 * dxy;
    f_mat[4] = 0.0 - h2;
    f_mat[7] = 1.0;
    f_mat[8] = h2 * dxy;
    f_mat[9] = DT + h2 * dyy;
    f_mat[11] = 0.0 - h2;
    f_mat[14] = 1.0 + DT * dxx;
    f_mat[15] = DT * dxy;
    f_mat[16] = 0.0 - DT;
    f_mat[20] = DT * dxy;
    f_mat[21] = 1.0 + DT * dyy;
    f_mat[23] = 0.0 - DT;
    f_mat[28] = 1.0 - BIAS_DECAY * DT;
    f_mat[35] = 1.0 - BIAS_DECAY * DT;

    mat_mul(f_mat, p, tmp66, N_STATE, N_STATE, N_STATE);
    mat_mul_bt(tmp66, f_mat, p_out, N_STATE, N_STATE, N_STATE);
    for (int i = 0; i < N_STATE; i++) {
        p_out[i * N_STATE + i] = p_out[i * N_STATE + i] + q_diag[i];
    }
    for (int i = 0; i < N_STATE; i++) {
        for (int j = i; j < N_STATE; j++) {
            double avg = 0.5 * (p_out[i * N_STATE + j] + p_out[j * N_STATE + i]);
            p[i * N_STATE + j] = avg;
            p[j * N_STATE + i] = avg;
        }
    }
}

static void ekf_update(
    double *x,
    double *p,
    const double *z,
    const double *r_diag,
    double *h_mat,
    double *tmp36,
    double *s_mat,
    double *sinv,
    double *tmp63,
    double *k_mat,
    double *ikh,
    double *tmp66,
    double *p_out
) {
    double dx = x[0] - BEACON_X;
    double dy = x[1] - BEACON_Y;
    double vx = x[2];
    double vy = x[3];
    double r2 = dx * dx + dy * dy + RNG_EPS;
    double r = newton_sqrt(r2);
    double r3 = r2 * r;
    double dot_rv = dx * vx + dy * vy;

    double y0 = z[0] - r;
    double y1 = wrap_pi(z[1] - poly_atan2(dy, dx));
    double y2 = z[2] - dot_rv / r;

    for (int i = 0; i < N_H; i++) h_mat[i] = 0.0;
    h_mat[0] = dx / r;
    h_mat[1] = dy / r;
    h_mat[6] = (0.0 - dy) / r2;
    h_mat[7] = dx / r2;
    h_mat[12] = (vx * r2 - dx * dot_rv) / r3;
    h_mat[13] = (vy * r2 - dy * dot_rv) / r3;
    h_mat[14] = dx / r;
    h_mat[15] = dy / r;

    mat_mul(h_mat, p, tmp36, N_MEAS, N_STATE, N_STATE);
    mat_mul_bt(tmp36, h_mat, s_mat, N_MEAS, N_STATE, N_MEAS);
    s_mat[0] = s_mat[0] + r_diag[0];
    s_mat[4] = s_mat[4] + r_diag[1];
    s_mat[8] = s_mat[8] + r_diag[2];

    cholesky_inv3(s_mat, sinv);

    mat_mul_bt(p, h_mat, tmp63, N_STATE, N_STATE, N_MEAS);
    mat_mul(tmp63, sinv, k_mat, N_STATE, N_MEAS, N_MEAS);

    for (int i = 0; i < N_STATE; i++) {
        int row = i * N_MEAS;
        x[i] = x[i] + k_mat[row] * y0 + k_mat[row + 1] * y1 + k_mat[row + 2] * y2;
    }

    mat_mul(k_mat, h_mat, ikh, N_STATE, N_MEAS, N_STATE);
    for (int i = 0; i < N_STATE; i++) {
        for (int j = 0; j < N_STATE; j++) {
            double ident = (i == j) ? 1.0 : 0.0;
            ikh[i * N_STATE + j] = ident - ikh[i * N_STATE + j];
        }
    }
    mat_mul(ikh, p, tmp66, N_STATE, N_STATE, N_STATE);
    mat_mul_bt(tmp66, ikh, p_out, N_STATE, N_STATE, N_STATE);

    for (int i = 0; i < N_STATE; i++) {
        for (int j = 0; j < N_MEAS; j++) {
            tmp63[i * N_MEAS + j] = k_mat[i * N_MEAS + j] * r_diag[j];
        }
    }
    mat_mul_bt(tmp63, k_mat, tmp66, N_STATE, N_MEAS, N_STATE);

    for (int i = 0; i < N_P; i++) {
        p_out[i] = p_out[i] + tmp66[i];
    }
    for (int i = 0; i < N_STATE; i++) {
        for (int j = i; j < N_STATE; j++) {
            double avg = 0.5 * (p_out[i * N_STATE + j] + p_out[j * N_STATE + i]);
            p[i * N_STATE + j] = avg;
            p[j * N_STATE + i] = avg;
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int steps = (argc > 1) ? parse_pos_int(argv[1], DEFAULT_STEPS) : DEFAULT_STEPS;

    double q_diag[N_STATE] = {1.0e-4, 1.0e-4, 4.0e-3, 4.0e-3, 2.0e-5, 2.0e-5};
    double r_diag[N_MEAS] = {0.0625, 0.000225, 0.0144};

    double tx[N_STATE] = {10.0, 4.0, 2.5, -1.5, 0.18, -0.12};
    double x[N_STATE] = {11.2, 2.9, 1.8, -0.9, 0.0, 0.0};
    double p[N_P];
    for (int i = 0; i < N_P; i++) p[i] = 0.0;
    p[0] = 4.0;
    p[7] = 4.0;
    p[14] = 2.0;
    p[21] = 2.0;
    p[28] = 0.5;
    p[35] = 0.5;

    double f_mat[N_P], tmp66[N_P], p_out[N_P], ikh[N_P];
    double h_mat[N_H], tmp36[N_H], tmp63[N_H], k_mat[N_H];
    double s_mat[N_S], sinv[N_S], z[N_MEAS];

    int64_t rng = 135792468LL;
    uint64_t trace_h = FNV64_OFFSET;
    double pos_err2 = 0.0;
    double vel_err2 = 0.0;
    double bias_err2 = 0.0;

    for (int st = 0; st < steps; st++) {
        double t = (double)st * DT;
        double acx = -0.35 * (tx[0] - 10.0) + 1.4 * poly_cos(0.37 * t) - 0.5 * poly_sin(0.91 * t);
        double acy = -0.35 * (tx[1] - 4.0) + 1.2 * poly_sin(0.43 * t) + 0.4 * poly_cos(0.83 * t);
        double sv = newton_sqrt(tx[2] * tx[2] + tx[3] * tx[3] + VEL_EPS);
        double atx = acx - DRAG_CD * tx[2] * sv;
        double aty = acy - DRAG_CD * tx[3] * sv;
        double h2 = 0.5 * DT * DT;

        double ux = acx + tx[4] + 0.08 * rand_gauss(&rng);
        double uy = acy + tx[5] + 0.08 * rand_gauss(&rng);

        tx[0] = tx[0] + tx[2] * DT + h2 * atx;
        tx[1] = tx[1] + tx[3] * DT + h2 * aty;
        tx[2] = tx[2] + atx * DT;
        tx[3] = tx[3] + aty * DT;
        tx[4] = (1.0 - BIAS_DECAY * DT) * tx[4] + 0.0012 * poly_cos(0.11 * t) * DT;
        tx[5] = (1.0 - BIAS_DECAY * DT) * tx[5] + 0.0010 * poly_sin(0.13 * t) * DT;

        double tdx = tx[0] - BEACON_X;
        double tdy = tx[1] - BEACON_Y;
        double tr = newton_sqrt(tdx * tdx + tdy * tdy + RNG_EPS);
        double tb = poly_atan2(tdy, tdx);
        double trd = (tdx * tx[2] + tdy * tx[3]) / tr;

        z[0] = tr + 0.25 * rand_gauss(&rng);
        z[1] = wrap_pi(tb + 0.015 * rand_gauss(&rng));
        z[2] = trd + 0.12 * rand_gauss(&rng);

        ekf_predict(x, p, ux, uy, q_diag, f_mat, tmp66, p_out);
        ekf_update(x, p, z, r_diag, h_mat, tmp36, s_mat, sinv, tmp63, k_mat, ikh, tmp66, p_out);

        double epx = x[0] - tx[0];
        double epy = x[1] - tx[1];
        double evx = x[2] - tx[2];
        double evy = x[3] - tx[3];
        double ebx = x[4] - tx[4];
        double eby = x[5] - tx[5];
        pos_err2 = pos_err2 + epx * epx + epy * epy;
        vel_err2 = vel_err2 + evx * evx + evy * evy;
        bias_err2 = bias_err2 + ebx * ebx + eby * eby;

        trace_h = fnv64_f64(trace_h, x[0]);
        trace_h = fnv64_f64(trace_h, x[1]);
        trace_h = fnv64_f64(trace_h, p[0]);
        trace_h = fnv64_f64(trace_h, p[14]);
        trace_h = fnv64_f64(trace_h, p[28]);
    }

    uint64_t state_h = fnv64_vec(x, N_STATE);
    uint64_t cov_h = fnv64_vec(p, N_P);
    double inv_n = 1.0 / (double)steps;
    int64_t pos_rmse_e6 = round_i64(newton_sqrt(pos_err2 * inv_n) * 1.0e6);
    int64_t vel_rmse_e6 = round_i64(newton_sqrt(vel_err2 * inv_n) * 1.0e6);
    int64_t bias_rmse_e6 = round_i64(newton_sqrt(bias_err2 * inv_n) * 1.0e6);

    printf("bench=kalman_ekf dof=%d meas=%d steps=%d\n", N_STATE, N_MEAS, steps);
    printf("result state_fnv64=%016llx cov_fnv64=%016llx trace_fnv64=%016llx "
           "pos_rmse_e6=%lld vel_rmse_e6=%lld bias_rmse_e6=%lld\n",
           (unsigned long long)state_h,
           (unsigned long long)cov_h,
           (unsigned long long)trace_h,
           (long long)pos_rmse_e6,
           (long long)vel_rmse_e6,
           (long long)bias_rmse_e6);
    return 0;
}
