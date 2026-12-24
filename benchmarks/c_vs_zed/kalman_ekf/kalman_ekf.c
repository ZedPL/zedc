/*
 * Deterministic 6-DOF Extended Kalman Filter (EKF) Sensor Fusion + Cholesky
 * Innovation Update Benchmark (C99 Reference).
 *
 * Tracks a 6-state 3D position/velocity target x = [px, py, pz, vx, vy, vz]^T
 * under nonlinear orbital + Rayleigh-damped dynamics using nonlinear radar
 * range + bearing + Doppler measurements z = [r, theta, rdot]^T.
 * Performs full 6x6 Jacobian propagation, 3x3 Cholesky innovation factorization
 * & solve (hardware sqrt), Joseph-form covariance update P = A P A^T + K R K^T,
 * and 64-bit FNV-1a digest over N * 2000 sensor ticks (1x: N=1, 8x: N=8).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int TICKS_PER_SCALE = 2000;
static const int BUF_LEN = 256;

static const int OFF_X = 0;
static const int OFF_XT = 6;
static const int OFF_P = 12;
static const int OFF_F = 48;
static const int OFF_T1 = 84;
static const int OFF_T2 = 120;
static const int OFF_H = 156;
static const int OFF_PHT = 174;
static const int OFF_K = 192;
static const int OFF_S = 210;
static const int OFF_L = 219;
static const int OFF_Z = 228;
static const int OFF_Y = 231;

static const double DT = 0.05;
static const double HALF_DT2 = 0.00125;
static const double OMEGA2 = 0.0064;
static const double OMEGAZ2 = 0.0025;
static const double GAMMA = 0.0004;
static const double V0_SQ = 100.0;

static const double Q_POS = 0.0004;
static const double Q_VEL = 0.0025;
static const double R_RANGE = 0.25;
static const double R_BEAR = 0.0001;
static const double R_DOPP = 0.04;

static const double SIG_RANGE = 0.5;
static const double SIG_BEAR = 0.01;
static const double SIG_DOPP = 0.2;
static const double SIG_PROC_V = 0.02;

static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double QUARTER_PI = 0.78539816339744830962;
static const double TWO_PI = 6.28318530717958647692;
static const double TAN_PI8 = 0.41421356237309504880;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const uint64_t U32_MASK = 0xFFFFFFFFULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint32_t)((u >> (k * 8)) & 0xFFu));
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

static inline double rng_tri(uint64_t *seed_io) {
    uint64_t s1 = rng_next(*seed_io);
    uint64_t s2 = rng_next(s1);
    uint64_t s3 = rng_next(s2);
    *seed_io = s3;
    int64_t u = (int64_t)(s1 >> 16) + (int64_t)(s2 >> 16) + (int64_t)(s3 >> 16);
    return ((double)u - 98302.5) / 98302.5;
}

static double atan_small(double t) {
    double t2 = t * t;
    double p = 1.0 / 17.0;
    p = (1.0 / 15.0) - t2 * p;
    p = (1.0 / 13.0) - t2 * p;
    p = (1.0 / 11.0) - t2 * p;
    p = (1.0 / 9.0) - t2 * p;
    p = (1.0 / 7.0) - t2 * p;
    p = (1.0 / 5.0) - t2 * p;
    p = (1.0 / 3.0) - t2 * p;
    p = 1.0 - t2 * p;
    return t * p;
}

static double atan_pos(double u) {
    if (u > TAN_PI8) {
        return QUARTER_PI + atan_small((u - 1.0) / (u + 1.0));
    }
    return atan_small(u);
}

static double atan2_det(double y, double x) {
    double ax = (x < 0.0) ? (0.0 - x) : x;
    double ay = (y < 0.0) ? (0.0 - y) : y;
    if (ax == 0.0 && ay == 0.0) {
        return 0.0;
    }
    double a = (ax >= ay) ? atan_pos(ay / ax) : (HALF_PI - atan_pos(ax / ay));
    if (x < 0.0) {
        a = PI_VAL - a;
    }
    if (y < 0.0) {
        a = 0.0 - a;
    }
    return a;
}

static double wrap_angle(double a) {
    if (a > PI_VAL) {
        return a - TWO_PI;
    }
    if (a <= 0.0 - PI_VAL) {
        return a + TWO_PI;
    }
    return a;
}

static void init_buf(double *b) {
    for (int i = 0; i < BUF_LEN; i++) {
        b[i] = 0.0;
    }
    b[OFF_XT + 0] = 120.0;
    b[OFF_XT + 1] = 0.0;
    b[OFF_XT + 2] = 40.0;
    b[OFF_XT + 3] = 0.0;
    b[OFF_XT + 4] = 9.6;
    b[OFF_XT + 5] = 1.5;

    b[OFF_X + 0] = 121.5;
    b[OFF_X + 1] = -1.2;
    b[OFF_X + 2] = 39.2;
    b[OFF_X + 3] = 0.3;
    b[OFF_X + 4] = 9.2;
    b[OFF_X + 5] = 1.2;

    b[OFF_P + 0] = 4.0;
    b[OFF_P + 7] = 4.0;
    b[OFF_P + 14] = 4.0;
    b[OFF_P + 21] = 1.0;
    b[OFF_P + 28] = 1.0;
    b[OFF_P + 35] = 1.0;
}

static void step_state(double *b, int off, double nvx, double nvy, double nvz) {
    double px = b[off + 0];
    double py = b[off + 1];
    double pz = b[off + 2];
    double vx = b[off + 3];
    double vy = b[off + 4];
    double vz = b[off + 5];
    double v2 = vx * vx + vy * vy + vz * vz;
    double drag = GAMMA * (V0_SQ - v2);
    double ax = (0.0 - OMEGA2 * px) + drag * vx;
    double ay = (0.0 - OMEGA2 * py) + drag * vy;
    double az = (0.0 - OMEGAZ2 * pz) + drag * vz;
    b[off + 0] = px + vx * DT + ax * HALF_DT2;
    b[off + 1] = py + vy * DT + ay * HALF_DT2;
    b[off + 2] = pz + vz * DT + az * HALF_DT2;
    b[off + 3] = vx + ax * DT + nvx;
    b[off + 4] = vy + ay * DT + nvy;
    b[off + 5] = vz + az * DT + nvz;
}

static void build_jacobian_f(double *b) {
    double vx = b[OFF_X + 3];
    double vy = b[OFF_X + 4];
    double vz = b[OFF_X + 5];
    double v2 = vx * vx + vy * vy + vz * vz;
    double d0 = GAMMA * (V0_SQ - v2);
    double g2 = 2.0 * GAMMA;
    double dv00 = d0 - g2 * vx * vx;
    double dv01 = 0.0 - g2 * vx * vy;
    double dv02 = 0.0 - g2 * vx * vz;
    double dv11 = d0 - g2 * vy * vy;
    double dv12 = 0.0 - g2 * vy * vz;
    double dv22 = d0 - g2 * vz * vz;

    for (int i = 0; i < 36; i++) {
        b[OFF_F + i] = 0.0;
    }
    b[OFF_F + 0] = 1.0 - OMEGA2 * HALF_DT2;
    b[OFF_F + 7] = 1.0 - OMEGA2 * HALF_DT2;
    b[OFF_F + 14] = 1.0 - OMEGAZ2 * HALF_DT2;

    b[OFF_F + 3] = DT + dv00 * HALF_DT2;
    b[OFF_F + 4] = dv01 * HALF_DT2;
    b[OFF_F + 5] = dv02 * HALF_DT2;
    b[OFF_F + 9] = dv01 * HALF_DT2;
    b[OFF_F + 10] = DT + dv11 * HALF_DT2;
    b[OFF_F + 11] = dv12 * HALF_DT2;
    b[OFF_F + 15] = dv02 * HALF_DT2;
    b[OFF_F + 16] = dv12 * HALF_DT2;
    b[OFF_F + 17] = DT + dv22 * HALF_DT2;

    b[OFF_F + 18] = 0.0 - OMEGA2 * DT;
    b[OFF_F + 25] = 0.0 - OMEGA2 * DT;
    b[OFF_F + 32] = 0.0 - OMEGAZ2 * DT;

    b[OFF_F + 21] = 1.0 + dv00 * DT;
    b[OFF_F + 22] = dv01 * DT;
    b[OFF_F + 23] = dv02 * DT;
    b[OFF_F + 27] = dv01 * DT;
    b[OFF_F + 28] = 1.0 + dv11 * DT;
    b[OFF_F + 29] = dv12 * DT;
    b[OFF_F + 33] = dv02 * DT;
    b[OFF_F + 34] = dv12 * DT;
    b[OFF_F + 35] = 1.0 + dv22 * DT;
}

static void mat6_mul(double *b, int oa, int ob, int oc) {
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            double s = 0.0;
            for (int k = 0; k < 6; k++) {
                s += b[oa + i * 6 + k] * b[ob + k * 6 + j];
            }
            b[oc + i * 6 + j] = s;
        }
    }
}

static void mat6_mul_bt(double *b, int oa, int ob, int oc) {
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            double s = 0.0;
            for (int k = 0; k < 6; k++) {
                s += b[oa + i * 6 + k] * b[ob + j * 6 + k];
            }
            b[oc + i * 6 + j] = s;
        }
    }
}

static void predict_step(double *b) {
    build_jacobian_f(b);
    step_state(b, OFF_X, 0.0, 0.0, 0.0);
    mat6_mul(b, OFF_F, OFF_P, OFF_T1);
    mat6_mul_bt(b, OFF_T1, OFF_F, OFF_P);
    b[OFF_P + 0] += Q_POS;
    b[OFF_P + 7] += Q_POS;
    b[OFF_P + 14] += Q_POS;
    b[OFF_P + 21] += Q_VEL;
    b[OFF_P + 28] += Q_VEL;
    b[OFF_P + 35] += Q_VEL;
}

static void build_meas_and_h(double *b, double nr, double nb, double nd) {
    double tpx = b[OFF_XT + 0];
    double tpy = b[OFF_XT + 1];
    double tpz = b[OFF_XT + 2];
    double tvx = b[OFF_XT + 3];
    double tvy = b[OFF_XT + 4];
    double tvz = b[OFF_XT + 5];
    double tr = sqrt(tpx * tpx + tpy * tpy + tpz * tpz);
    b[OFF_Z + 0] = tr + nr;
    b[OFF_Z + 1] = wrap_angle(atan2_det(tpy, tpx) + nb);
    b[OFF_Z + 2] = (tpx * tvx + tpy * tvy + tpz * tvz) / tr + nd;

    double px = b[OFF_X + 0];
    double py = b[OFF_X + 1];
    double pz = b[OFF_X + 2];
    double vx = b[OFF_X + 3];
    double vy = b[OFF_X + 4];
    double vz = b[OFF_X + 5];
    double rxy2 = px * px + py * py;
    double r2 = rxy2 + pz * pz;
    double r = sqrt(r2);
    double r3 = r2 * r;
    double dot = px * vx + py * vy + pz * vz;

    b[OFF_Y + 0] = b[OFF_Z + 0] - r;
    b[OFF_Y + 1] = wrap_angle(b[OFF_Z + 1] - atan2_det(py, px));
    b[OFF_Y + 2] = b[OFF_Z + 2] - dot / r;

    b[OFF_H + 0] = px / r;
    b[OFF_H + 1] = py / r;
    b[OFF_H + 2] = pz / r;
    b[OFF_H + 3] = 0.0;
    b[OFF_H + 4] = 0.0;
    b[OFF_H + 5] = 0.0;

    b[OFF_H + 6] = (0.0 - py) / rxy2;
    b[OFF_H + 7] = px / rxy2;
    b[OFF_H + 8] = 0.0;
    b[OFF_H + 9] = 0.0;
    b[OFF_H + 10] = 0.0;
    b[OFF_H + 11] = 0.0;

    b[OFF_H + 12] = (vx * r2 - px * dot) / r3;
    b[OFF_H + 13] = (vy * r2 - py * dot) / r3;
    b[OFF_H + 14] = (vz * r2 - pz * dot) / r3;
    b[OFF_H + 15] = px / r;
    b[OFF_H + 16] = py / r;
    b[OFF_H + 17] = pz / r;
}

static double cholesky_and_gain(double *b) {
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 3; j++) {
            double s = 0.0;
            for (int k = 0; k < 6; k++) {
                s += b[OFF_P + i * 6 + k] * b[OFF_H + j * 6 + k];
            }
            b[OFF_PHT + i * 3 + j] = s;
        }
    }
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            double s = 0.0;
            for (int k = 0; k < 6; k++) {
                s += b[OFF_H + i * 6 + k] * b[OFF_PHT + k * 3 + j];
            }
            b[OFF_S + i * 3 + j] = s;
        }
    }
    b[OFF_S + 0] += R_RANGE;
    b[OFF_S + 4] += R_BEAR;
    b[OFF_S + 8] += R_DOPP;

    double l00 = sqrt(b[OFF_S + 0]);
    double l10 = b[OFF_S + 3] / l00;
    double l11 = sqrt(b[OFF_S + 4] - l10 * l10);
    double l20 = b[OFF_S + 6] / l00;
    double l21 = (b[OFF_S + 7] - l20 * l10) / l11;
    double l22 = sqrt(b[OFF_S + 8] - l20 * l20 - l21 * l21);

    b[OFF_L + 0] = l00;
    b[OFF_L + 3] = l10;
    b[OFF_L + 4] = l11;
    b[OFF_L + 6] = l20;
    b[OFF_L + 7] = l21;
    b[OFF_L + 8] = l22;

    double w0 = b[OFF_Y + 0] / l00;
    double w1 = (b[OFF_Y + 1] - l10 * w0) / l11;
    double w2 = (b[OFF_Y + 2] - l20 * w0 - l21 * w1) / l22;
    double chi2 = w0 * w0 + w1 * w1 + w2 * w2;

    for (int i = 0; i < 6; i++) {
        double r0 = b[OFF_PHT + i * 3 + 0];
        double r1 = b[OFF_PHT + i * 3 + 1];
        double r2 = b[OFF_PHT + i * 3 + 2];
        double u0 = r0 / l00;
        double u1 = (r1 - l10 * u0) / l11;
        double u2 = (r2 - l20 * u0 - l21 * u1) / l22;
        double k2 = u2 / l22;
        double k1 = (u1 - l21 * k2) / l11;
        double k0 = (u0 - l10 * k1 - l20 * k2) / l00;
        b[OFF_K + i * 3 + 0] = k0;
        b[OFF_K + i * 3 + 1] = k1;
        b[OFF_K + i * 3 + 2] = k2;
    }
    return chi2;
}

static void joseph_update(double *b) {
    double y0 = b[OFF_Y + 0];
    double y1 = b[OFF_Y + 1];
    double y2 = b[OFF_Y + 2];
    for (int i = 0; i < 6; i++) {
        b[OFF_X + i] += b[OFF_K + i * 3 + 0] * y0 + b[OFF_K + i * 3 + 1] * y1
            + b[OFF_K + i * 3 + 2] * y2;
    }

    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            double kh = b[OFF_K + i * 3 + 0] * b[OFF_H + j]
                + b[OFF_K + i * 3 + 1] * b[OFF_H + 6 + j]
                + b[OFF_K + i * 3 + 2] * b[OFF_H + 12 + j];
            double id = (i == j) ? 1.0 : 0.0;
            b[OFF_T2 + i * 6 + j] = id - kh;
        }
    }

    mat6_mul(b, OFF_T2, OFF_P, OFF_T1);
    mat6_mul_bt(b, OFF_T1, OFF_T2, OFF_P);

    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            double krk = b[OFF_K + i * 3 + 0] * R_RANGE * b[OFF_K + j * 3 + 0]
                + b[OFF_K + i * 3 + 1] * R_BEAR * b[OFF_K + j * 3 + 1]
                + b[OFF_K + i * 3 + 2] * R_DOPP * b[OFF_K + j * 3 + 2];
            b[OFF_T1 + i * 6 + j] = b[OFF_P + i * 6 + j] + krk;
        }
    }
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            b[OFF_P + i * 6 + j] = 0.5 * (b[OFF_T1 + i * 6 + j] + b[OFF_T1 + j * 6 + i]);
        }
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
    int ticks = scale * TICKS_PER_SCALE;
    double *b = (double *)malloc((size_t)BUF_LEN * sizeof(double));
    if (!b) {
        return 1;
    }
    init_buf(b);

    uint64_t seed = 2463534242ULL;
    uint64_t h = FNV64_OFFSET;
    double chi2_sum = 0.0;

    for (int t = 0; t < ticks; t++) {
        double nvx = rng_tri(&seed) * SIG_PROC_V;
        double nvy = rng_tri(&seed) * SIG_PROC_V;
        double nvz = rng_tri(&seed) * SIG_PROC_V;
        step_state(b, OFF_XT, nvx, nvy, nvz);
        predict_step(b);
        double nr = rng_tri(&seed) * SIG_RANGE;
        double nb = rng_tri(&seed) * SIG_BEAR;
        double nd = rng_tri(&seed) * SIG_DOPP;
        build_meas_and_h(b, nr, nb, nd);
        double chi2 = cholesky_and_gain(b);
        joseph_update(b);
        chi2_sum += chi2;

        double tr_p = b[OFF_P + 0] + b[OFF_P + 7] + b[OFF_P + 14]
            + b[OFF_P + 21] + b[OFF_P + 28] + b[OFF_P + 35];
        h = fnv64_i64(h, round_i64(b[OFF_X + 0] * 10000.0));
        h = fnv64_i64(h, round_i64(b[OFF_X + 1] * 10000.0));
        h = fnv64_i64(h, round_i64(b[OFF_X + 2] * 10000.0));
        h = fnv64_i64(h, round_i64(tr_p * 1000000.0));
        h = fnv64_i64(h, round_i64(chi2 * 1000000.0));
    }

    double trace_p = b[OFF_P + 0] + b[OFF_P + 7] + b[OFF_P + 14]
        + b[OFF_P + 21] + b[OFF_P + 28] + b[OFF_P + 35];
    double chi2_mean = chi2_sum / (double)ticks;

    char spx[32], spy[32], spz[32], svx[32], svy[32], svz[32];
    char strp[32], scm[32], scs[32];
    fmt_fixed6(b[OFF_X + 0], spx);
    fmt_fixed6(b[OFF_X + 1], spy);
    fmt_fixed6(b[OFF_X + 2], spz);
    fmt_fixed6(b[OFF_X + 3], svx);
    fmt_fixed6(b[OFF_X + 4], svy);
    fmt_fixed6(b[OFF_X + 5], svz);
    fmt_fixed6(trace_p, strp);
    fmt_fixed6(chi2_mean, scm);
    fmt_fixed6(chi2_sum, scs);

    printf("kalman_ekf scale=%d ticks=%d px=%s py=%s pz=%s vx=%s vy=%s vz=%s\n",
           scale, ticks, spx, spy, spz, svx, svy, svz);
    printf("result trace_p=%s chi2_mean=%s chi2_sum=%s fnv64=%016llx\n",
           strp, scm, scs, (unsigned long long)h);

    free(b);
    return 0;
}
