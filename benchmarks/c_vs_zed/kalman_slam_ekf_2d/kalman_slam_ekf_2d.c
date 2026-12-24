/*
 * Deterministic 2-D Extended Kalman Filter SLAM (EKF-SLAM) Benchmark (C99).
 *
 * Estimates a 51-dimensional joint state x = [rx, ry, rtheta, m0x, m0y, ...,
 * m23x, m23y]^T (3-DOF robot pose + 24 2-D landmarks) and full 51x51 covariance
 * matrix P over N * 160 robot trajectory steps (scale 1: 160 steps, scale 8:
 * 1280 steps). Performs nonlinear unicycle state prediction, Jacobian covariance
 * propagation P = F * P * F^T + Q, dynamic landmark initialization via inverse
 * observation Jacobians, range-bearing innovation & Kalman gain updates, and
 * 64-bit FNV-1a checksum over all trajectory states and mapped landmarks.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int N_LM = 24;
static const int DIM = 51;
static const int STEPS_PER_SCALE = 160;

static const double DT = 0.25;
static const double MAX_RANGE = 18.0;
static const double Q_XY = 0.0025;
static const double Q_TH = 0.0004;
static const double R_RANGE = 0.0144;
static const double R_BEAR = 0.000324;
static const double SIG_V = 0.03;
static const double SIG_W = 0.006;
static const double SIG_R = 0.12;
static const double SIG_B = 0.018;

static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double QUARTER_PI = 0.78539816339744830962;
static const double TWO_PI = 6.28318530717958647692;
static const double TAN_PI8 = 0.41421356237309504880;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const uint64_t U32_MASK = 0xFFFFFFFFULL;

typedef struct {
    double x[51];
    double tx[51];
    double p[2601];
    double pht[102];
    double kbuf[102];
    int seen[24];
} SlamState;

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

static double wrap_angle(double a) {
    while (a > PI_VAL) {
        a -= TWO_PI;
    }
    while (a <= 0.0 - PI_VAL) {
        a += TWO_PI;
    }
    return a;
}

static double sin_det(double a) {
    double w = wrap_angle(a);
    double z = (w > HALF_PI) ? (PI_VAL - w) : ((w < 0.0 - HALF_PI) ? ((0.0 - PI_VAL) - w) : w);
    double z2 = z * z;
    double p = 1.0 / 355687428096000.0;
    p = (1.0 / 1307674368000.0) - z2 * p;
    p = (1.0 / 6227020800.0) - z2 * p;
    p = (1.0 / 39916800.0) - z2 * p;
    p = (1.0 / 362880.0) - z2 * p;
    p = (1.0 / 5040.0) - z2 * p;
    p = (1.0 / 120.0) - z2 * p;
    p = (1.0 / 6.0) - z2 * p;
    return z * (1.0 - z2 * p);
}

static double cos_det(double a) {
    return sin_det(wrap_angle(a + HALF_PI));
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
    return t * (1.0 - t2 * p);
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
    double a0 = (ax >= ay) ? atan_pos(ay / ax) : (HALF_PI - atan_pos(ax / ay));
    double a1 = (x < 0.0) ? (PI_VAL - a0) : a0;
    return (y < 0.0) ? (0.0 - a1) : a1;
}

static void init_slam(SlamState *st) {
    for (int i = 0; i < DIM; i++) {
        st->x[i] = 0.0;
        st->tx[i] = 0.0;
    }
    for (int i = 0; i < DIM * DIM; i++) {
        st->p[i] = 0.0;
    }
    for (int i = 0; i < DIM * 2; i++) {
        st->pht[i] = 0.0;
        st->kbuf[i] = 0.0;
    }
    for (int k = 0; k < N_LM; k++) {
        st->seen[k] = 0;
        double ang = (double)k * TWO_PI / (double)N_LM;
        double rad = ((k & 1) == 0)
            ? (24.0 + (double)(((k * 7) % 5) - 2) * 0.6)
            : (12.0 + (double)(((k * 5) % 5) - 2) * 0.5);
        st->tx[3 + 2 * k] = rad * cos_det(ang);
        st->tx[4 + 2 * k] = rad * sin_det(ang);
    }
    st->tx[0] = 18.0;
    st->tx[1] = 0.0;
    st->tx[2] = HALF_PI;
    st->x[0] = 18.0;
    st->x[1] = 0.0;
    st->x[2] = HALF_PI;
    st->p[0] = 0.01;
    st->p[DIM + 1] = 0.01;
    st->p[2 * DIM + 2] = 0.001;
}

static void step_truth(SlamState *st, double v_cmd, double w_cmd, double nv, double nw) {
    double v = v_cmd + nv;
    double w = w_cmd + nw;
    double th = st->tx[2];
    st->tx[0] += v * DT * cos_det(th);
    st->tx[1] += v * DT * sin_det(th);
    st->tx[2] = wrap_angle(th + w * DT);
}

static void predict_ekf(SlamState *st, double v, double w) {
    double th = st->x[2];
    double ct = cos_det(th);
    double st_sin = sin_det(th);
    double ds = v * DT;
    double f02 = 0.0 - ds * st_sin;
    double f12 = ds * ct;

    st->x[0] += ds * ct;
    st->x[1] += ds * st_sin;
    st->x[2] = wrap_angle(th + w * DT);

    double *p = st->p;
    double p00 = p[0], p01 = p[1], p02 = p[2];
    double p10 = p[DIM], p11 = p[DIM + 1], p12 = p[DIM + 2];
    double p20 = p[2 * DIM], p21 = p[2 * DIM + 1], p22 = p[2 * DIM + 2];

    double t00 = p00 + f02 * p20;
    double t01 = p01 + f02 * p21;
    double t02 = p02 + f02 * p22;
    double t10 = p10 + f12 * p20;
    double t11 = p11 + f12 * p21;
    double t12 = p12 + f12 * p22;

    p[0] = t00 + t02 * f02 + Q_XY;
    p[1] = t01 + t02 * f12;
    p[2] = t02;
    p[DIM] = t10 + t12 * f02;
    p[DIM + 1] = t11 + t12 * f12 + Q_XY;
    p[DIM + 2] = t12;
    p[2 * DIM] = p20 + p22 * f02;
    p[2 * DIM + 1] = p21 + p22 * f12;
    p[2 * DIM + 2] = p22 + Q_TH;

    for (int j = 3; j < DIM; j++) {
        double a0 = p[j] + f02 * p[2 * DIM + j];
        double a1 = p[DIM + j] + f12 * p[2 * DIM + j];
        p[j] = a0;
        p[DIM + j] = a1;
        p[j * DIM] = a0;
        p[j * DIM + 1] = a1;
    }
}

static void init_landmark(SlamState *st, int k, double zr, double zb) {
    int lm = 3 + 2 * k;
    double ang = wrap_angle(st->x[2] + zb);
    double ca = cos_det(ang);
    double sa = sin_det(ang);
    double gx02 = 0.0 - zr * sa;
    double gx12 = zr * ca;

    st->x[lm] = st->x[0] + zr * ca;
    st->x[lm + 1] = st->x[1] + zr * sa;

    double *p = st->p;
    double p00 = p[0], p01 = p[1], p02 = p[2];
    double p10 = p[DIM], p11 = p[DIM + 1], p12 = p[DIM + 2];
    double p20 = p[2 * DIM], p21 = p[2 * DIM + 1], p22 = p[2 * DIM + 2];

    for (int j = 0; j < DIM; j++) {
        double c0 = p[j] + gx02 * p[2 * DIM + j];
        double c1 = p[DIM + j] + gx12 * p[2 * DIM + j];
        p[lm * DIM + j] = c0;
        p[j * DIM + lm] = c0;
        p[(lm + 1) * DIM + j] = c1;
        p[j * DIM + lm + 1] = c1;
    }

    double t00 = p00 + gx02 * p20;
    double t01 = p01 + gx02 * p21;
    double t02 = p02 + gx02 * p22;
    double t10 = p10 + gx12 * p20;
    double t11 = p11 + gx12 * p21;
    double t12 = p12 + gx12 * p22;

    double m00 = t00 + t02 * gx02 + ca * ca * R_RANGE + gx02 * gx02 * R_BEAR;
    double m01 = t01 + t02 * gx12 + ca * sa * R_RANGE + gx02 * gx12 * R_BEAR;
    double m10 = t10 + t12 * gx02 + sa * ca * R_RANGE + gx12 * gx02 * R_BEAR;
    double m11 = t11 + t12 * gx12 + sa * sa * R_RANGE + gx12 * gx12 * R_BEAR;
    double sym01 = 0.5 * (m01 + m10);

    p[lm * DIM + lm] = m00;
    p[lm * DIM + lm + 1] = sym01;
    p[(lm + 1) * DIM + lm] = sym01;
    p[(lm + 1) * DIM + lm + 1] = m11;
    st->seen[k] = 1;
}

static double update_landmark(SlamState *st, int k, double zr, double zb) {
    int lm = 3 + 2 * k;
    double dx = st->x[lm] - st->x[0];
    double dy = st->x[lm + 1] - st->x[1];
    double q = dx * dx + dy * dy;
    double sq = sqrt(q);

    double y0 = zr - sq;
    double y1 = wrap_angle(zb - wrap_angle(atan2_det(dy, dx) - st->x[2]));

    double h00 = (0.0 - dx) / sq;
    double h01 = (0.0 - dy) / sq;
    double h0_lx = dx / sq;
    double h0_ly = dy / sq;
    double h10 = dy / q;
    double h11 = (0.0 - dx) / q;
    double h1_lx = (0.0 - dy) / q;
    double h1_ly = dx / q;

    double *p = st->p;
    for (int i = 0; i < DIM; i++) {
        int r = i * DIM;
        st->pht[2 * i] = p[r] * h00 + p[r + 1] * h01 + p[r + lm] * h0_lx + p[r + lm + 1] * h0_ly;
        st->pht[2 * i + 1] = p[r] * h10 + p[r + 1] * h11 - p[r + 2]
            + p[r + lm] * h1_lx + p[r + lm + 1] * h1_ly;
    }

    double s00 = h00 * st->pht[0] + h01 * st->pht[2]
        + h0_lx * st->pht[2 * lm] + h0_ly * st->pht[2 * lm + 2] + R_RANGE;
    double s01 = h00 * st->pht[1] + h01 * st->pht[3]
        + h0_lx * st->pht[2 * lm + 1] + h0_ly * st->pht[2 * lm + 3];
    double s10 = h10 * st->pht[0] + h11 * st->pht[2] - st->pht[4]
        + h1_lx * st->pht[2 * lm] + h1_ly * st->pht[2 * lm + 2];
    double s11 = h10 * st->pht[1] + h11 * st->pht[3] - st->pht[5]
        + h1_lx * st->pht[2 * lm + 1] + h1_ly * st->pht[2 * lm + 3] + R_BEAR;

    double det = s00 * s11 - s01 * s10;
    double inv00 = s11 / det;
    double inv01 = (0.0 - s01) / det;
    double inv10 = (0.0 - s10) / det;
    double inv11 = s00 / det;
    double chi2 = y0 * (inv00 * y0 + inv01 * y1) + y1 * (inv10 * y0 + inv11 * y1);

    for (int i = 0; i < DIM; i++) {
        double a0 = st->pht[2 * i];
        double a1 = st->pht[2 * i + 1];
        double k0 = a0 * inv00 + a1 * inv10;
        double k1 = a0 * inv01 + a1 * inv11;
        st->kbuf[2 * i] = k0;
        st->kbuf[2 * i + 1] = k1;
        st->x[i] += k0 * y0 + k1 * y1;
    }
    st->x[2] = wrap_angle(st->x[2]);

    for (int i = 0; i < DIM; i++) {
        double ki0 = st->kbuf[2 * i];
        double ki1 = st->kbuf[2 * i + 1];
        double pi0 = st->pht[2 * i];
        double pi1 = st->pht[2 * i + 1];
        for (int j = i; j < DIM; j++) {
            double vij = p[i * DIM + j] - (ki0 * st->pht[2 * j] + ki1 * st->pht[2 * j + 1]);
            double vji = p[j * DIM + i] - (st->kbuf[2 * j] * pi0 + st->kbuf[2 * j + 1] * pi1);
            double sym = 0.5 * (vij + vji);
            p[i * DIM + j] = sym;
            p[j * DIM + i] = sym;
        }
    }
    return chi2;
}

static double trace_p(const SlamState *st) {
    double s = 0.0;
    for (int i = 0; i < DIM; i++) {
        s += st->p[i * DIM + i];
    }
    return s;
}

static void fmt_fixed6(double v, char *out) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        sprintf(out, "0.000000");
        return;
    }
    int neg = (q < 0);
    uint64_t aq = neg ? (uint64_t)(-q) : (uint64_t)q;
    sprintf(out, "%s%llu.%06llu",
        neg ? "-" : "",
        (unsigned long long)(aq / 1000000ULL),
        (unsigned long long)(aq % 1000000ULL));
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    long long acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * STEPS_PER_SCALE;

    SlamState st;
    init_slam(&st);

    uint64_t seed = 2463534242ULL;
    uint64_t fnv = FNV64_OFFSET;
    double chi2_sum = 0.0;
    int updates = 0;
    int init_lm = 0;
    double max_r2 = MAX_RANGE * MAX_RANGE;

    for (int t = 0; t < steps; t++) {
        double v_cmd = 2.4 + 0.35 * sin_det((double)t * 0.07);
        double w_cmd = 0.135 + 0.045 * cos_det((double)t * 0.05);

        uint64_t s1 = rng_next(seed);
        uint64_t s2 = rng_next(s1);
        uint64_t s3 = rng_next(s2);
        uint64_t s4 = rng_next(s3);
        uint64_t s5 = rng_next(s4);
        uint64_t s6 = rng_next(s5);
        seed = s6;

        step_truth(&st, v_cmd, w_cmd, rng_tri_val(s1, s2, s3) * SIG_V, rng_tri_val(s4, s5, s6) * SIG_W);
        predict_ekf(&st, v_cmd, w_cmd);

        double step_chi2 = 0.0;
        int step_obs = 0;
        for (int k = 0; k < N_LM; k++) {
            double tdx = st.tx[3 + 2 * k] - st.tx[0];
            double tdy = st.tx[4 + 2 * k] - st.tx[1];
            double tr2 = tdx * tdx + tdy * tdy;
            if (tr2 <= max_r2) {
                uint64_t r1 = rng_next(seed);
                uint64_t r2 = rng_next(r1);
                uint64_t r3 = rng_next(r2);
                uint64_t r4 = rng_next(r3);
                uint64_t r5 = rng_next(r4);
                uint64_t r6 = rng_next(r5);
                seed = r6;

                double zr = sqrt(tr2) + rng_tri_val(r1, r2, r3) * SIG_R;
                if (zr < 0.2) {
                    zr = 0.2;
                }
                double zb = wrap_angle(atan2_det(tdy, tdx) - st.tx[2] + rng_tri_val(r4, r5, r6) * SIG_B);

                if (st.seen[k] == 0) {
                    init_landmark(&st, k, zr, zb);
                    init_lm++;
                } else {
                    double c2 = update_landmark(&st, k, zr, zb);
                    step_chi2 += c2;
                    chi2_sum += c2;
                    updates++;
                }
                step_obs++;
            }
        }

        double tr_p = trace_p(&st);
        fnv = fnv64_i64(fnv, round_i64(st.x[0] * 10000.0));
        fnv = fnv64_i64(fnv, round_i64(st.x[1] * 10000.0));
        fnv = fnv64_i64(fnv, round_i64(st.x[2] * 100000.0));
        fnv = fnv64_i64(fnv, round_i64(tr_p * 1000000.0));
        fnv = fnv64_i64(fnv, round_i64(step_chi2 * 1000000.0));
        fnv = fnv64_i64(fnv, (int64_t)step_obs);
    }

    double lm_sq = 0.0;
    for (int k = 0; k < N_LM; k++) {
        int lm = 3 + 2 * k;
        double ex = st.x[lm] - st.tx[lm];
        double ey = st.x[lm + 1] - st.tx[lm + 1];
        lm_sq += ex * ex + ey * ey;
        fnv = fnv64_i64(fnv, round_i64(st.x[lm] * 10000.0));
        fnv = fnv64_i64(fnv, round_i64(st.x[lm + 1] * 10000.0));
    }

    double tr_p = trace_p(&st);
    double pe = sqrt((st.x[0] - st.tx[0]) * (st.x[0] - st.tx[0])
        + (st.x[1] - st.tx[1]) * (st.x[1] - st.tx[1]));
    double lm_rmse = sqrt(lm_sq / (double)N_LM);
    double chi2_mean = (updates > 0) ? (chi2_sum / (double)updates) : 0.0;

    char sx[32], sy[32], sth[32], stp[32], spe[32], slm[32], scm[32];
    fmt_fixed6(st.x[0], sx);
    fmt_fixed6(st.x[1], sy);
    fmt_fixed6(st.x[2], sth);
    fmt_fixed6(tr_p, stp);
    fmt_fixed6(pe, spe);
    fmt_fixed6(lm_rmse, slm);
    fmt_fixed6(chi2_mean, scm);

    printf("kalman_slam_ekf_2d scale=%d steps=%d landmarks=%d x=%s y=%s theta=%s\n",
        scale, steps, N_LM, sx, sy, sth);
    printf("result updates=%d init_lm=%d trace_p=%s pose_err=%s lm_rmse=%s chi2_mean=%s fnv64=%016llx\n",
        updates, init_lm, stp, spe, slm, scm, (unsigned long long)fnv);
    return 0;
}
