/*
 * Deterministic 2D EKF-SLAM Benchmark with Dense Landmark Covariance and
 * Joseph-Form Symmetric Stabilization (C99 reference).
 *
 * Estimates a 67-dimensional joint state (3-DOF robot pose + 32 2D landmarks)
 * and full 67x67 dense covariance matrix P over `scale * 280` trajectory steps.
 * Each measurement update computes exact Joseph-form stabilization:
 *   T = P - K * (H * P)
 *   J = T - (T * H^T) * K^T + K * R * K^T
 *   P = 0.5 * (J + J^T), diag(P) >= 1e-12
 * and folds state, covariance trace, and landmark estimates into a 64-bit
 * FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_LM 32
#define DIM 67
#define DIM2 (DIM * DIM)
#define STEPS_PER_SCALE 280

static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double TWO_PI = 6.28318530717958647692;
static const double DT = 0.1;
static const double MAX_RANGE = 14.0;
static const double MAX_BEARING = 2.2;
static const double SIGMA_V = 0.04;
static const double SIGMA_W = 0.02;
static const double SIGMA_R = 0.08;
static const double SIGMA_B = 0.025;
static const double GATE_CHI2 = 25.0;
static const double MIN_DIAG = 1.0e-12;

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t fnv_fold_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint32_t rng_next(uint32_t s) {
    return (uint32_t)(s * 1664525U + 1013904223U);
}

static inline double rng_tri(uint32_t *st) {
    uint32_t s1 = rng_next(*st);
    uint32_t s2 = rng_next(s1);
    uint32_t s3 = rng_next(s2);
    *st = s3;
    uint32_t sum = (s1 >> 16) + (s2 >> 16) + (s3 >> 16);
    return ((double)sum - 98302.5) / 98302.5;
}

static double wrap_angle(double a) {
    while (a > PI_VAL) {
        a -= TWO_PI;
    }
    while (a <= -PI_VAL) {
        a += TWO_PI;
    }
    return a;
}

static double sin_det(double a) {
    double w = wrap_angle(a);
    double z = (w > HALF_PI) ? (PI_VAL - w) : ((w < -HALF_PI) ? (-PI_VAL - w) : w);
    double z2 = z * z;
    double p0 = 1.0 / 355687428096000.0;
    double p1 = 1.0 / 1307674368000.0 - z2 * p0;
    double p2 = 1.0 / 6227020800.0 - z2 * p1;
    double p3 = 1.0 / 39916800.0 - z2 * p2;
    double p4 = 1.0 / 362880.0 - z2 * p3;
    double p5 = 1.0 / 5040.0 - z2 * p4;
    double p6 = 1.0 / 120.0 - z2 * p5;
    double p7 = 1.0 / 6.0 - z2 * p6;
    return z * (1.0 - z2 * p7);
}

static double cos_det(double a) {
    return sin_det(wrap_angle(a + HALF_PI));
}

static double atan_small(double t) {
    double t2 = t * t;
    double p0 = 1.0 / 17.0;
    double p1 = 1.0 / 15.0 - t2 * p0;
    double p2 = 1.0 / 13.0 - t2 * p1;
    double p3 = 1.0 / 11.0 - t2 * p2;
    double p4 = 1.0 / 9.0 - t2 * p3;
    double p5 = 1.0 / 7.0 - t2 * p4;
    double p6 = 1.0 / 5.0 - t2 * p5;
    double p7 = 1.0 / 3.0 - t2 * p6;
    return t * (1.0 - t2 * p7);
}

static double atan_unit(double t) {
    if (t > 0.41421356237309505) {
        return 0.78539816339744830962 + atan_small((t - 1.0) / (t + 1.0));
    }
    return atan_small(t);
}

static double atan_pos(double y, double x) {
    if (y <= x) {
        return atan_unit(y / x);
    }
    return HALF_PI - atan_unit(x / y);
}

static double atan2_det(double y, double x) {
    if (x == 0.0) {
        if (y > 0.0) return HALF_PI;
        if (y < 0.0) return -HALF_PI;
        return 0.0;
    }
    double ax = (x < 0.0) ? -x : x;
    double ay = (y < 0.0) ? -y : y;
    double base = atan_pos(ay, ax);
    if (x > 0.0) {
        return (y >= 0.0) ? base : -base;
    }
    return (y >= 0.0) ? (PI_VAL - base) : (base - PI_VAL);
}

static void fmt_fixed6(double x, char *buf, size_t cap) {
    int64_t q = round_i64(x * 1000000.0);
    if (q == 0) {
        snprintf(buf, cap, "0.000000");
        return;
    }
    int neg = (q < 0);
    uint64_t aq = neg ? (uint64_t)(-q) : (uint64_t)q;
    snprintf(buf, cap, "%s%llu.%06llu",
             neg ? "-" : "",
             (unsigned long long)(aq / 1000000ULL),
             (unsigned long long)(aq % 1000000ULL));
}

typedef struct {
    double x[DIM];
    double p[DIM2];
    double t_mat[DIM2];
    double pht0[DIM];
    double pht1[DIM];
    double hp0[DIM];
    double hp1[DIM];
    double k0[DIM];
    double k1[DIM];
    double tht0[DIM];
    double tht1[DIM];
    int seen[N_LM];
    double true_x;
    double true_y;
    double true_th;
    double lm_x[N_LM];
    double lm_y[N_LM];
    uint32_t rng;
    int64_t updates;
    int64_t gated;
    int64_t init_lm;
    double chi2_sum;
    double max_asym;
    uint64_t fnv;
} SlamState;

static void init_world(SlamState *st) {
    st->rng = 1592600613U;
    st->true_x = 0.0;
    st->true_y = 0.0;
    st->true_th = 0.0;
    st->updates = 0;
    st->gated = 0;
    st->init_lm = 0;
    st->chi2_sum = 0.0;
    st->max_asym = 0.0;
    st->fnv = 14695981039346656037ULL;

    for (int i = 0; i < DIM; i++) {
        st->x[i] = 0.0;
    }
    for (int i = 0; i < DIM2; i++) {
        st->p[i] = 0.0;
        st->t_mat[i] = 0.0;
    }
    st->p[0 * DIM + 0] = 0.0025;
    st->p[1 * DIM + 1] = 0.0025;
    st->p[2 * DIM + 2] = 0.0004;

    for (int k = 0; k < N_LM; k++) {
        st->seen[k] = 0;
        double ang = (TWO_PI * (double)k) / (double)N_LM;
        double ring = ((k & 1) == 0) ? 10.5 : 17.5;
        double jx = rng_tri(&st->rng) * 1.8;
        double jy = rng_tri(&st->rng) * 1.8;
        st->lm_x[k] = ring * cos_det(ang) + jx;
        st->lm_y[k] = ring * sin_det(ang) + jy;
    }
}

static void ekf_predict(SlamState *st, double v, double w) {
    double th = st->x[2];
    double c = cos_det(th);
    double s = sin_det(th);
    double ds = v * DT;

    st->x[0] = st->x[0] + ds * c;
    st->x[1] = st->x[1] + ds * s;
    st->x[2] = wrap_angle(th + w * DT);

    double g02 = -ds * s;
    double g12 = ds * c;

    double p00 = st->p[0 * DIM + 0];
    double p01 = st->p[0 * DIM + 1];
    double p02 = st->p[0 * DIM + 2];
    double p10 = st->p[1 * DIM + 0];
    double p11 = st->p[1 * DIM + 1];
    double p12 = st->p[1 * DIM + 2];
    double p20 = st->p[2 * DIM + 0];
    double p21 = st->p[2 * DIM + 1];
    double p22 = st->p[2 * DIM + 2];

    double gp00 = p00 + g02 * p20;
    double gp01 = p01 + g02 * p21;
    double gp02 = p02 + g02 * p22;
    double gp10 = p10 + g12 * p20;
    double gp11 = p11 + g12 * p21;
    double gp12 = p12 + g12 * p22;

    double sv2 = SIGMA_V * SIGMA_V * DT * DT;
    double sw2 = SIGMA_W * SIGMA_W * DT * DT;
    double q00 = sv2 * c * c + 1.0e-6;
    double q01 = sv2 * c * s;
    double q11 = sv2 * s * s + 1.0e-6;
    double q22 = sw2 + 1.0e-7;

    double n00 = gp00 + gp02 * g02 + q00;
    double n01 = gp01 + gp02 * g12 + q01;
    double n02 = gp02;
    double n10 = gp10 + gp12 * g02 + q01;
    double n11 = gp11 + gp12 * g12 + q11;
    double n12 = gp12;
    double n20 = p20 + p22 * g02;
    double n21 = p21 + p22 * g12;
    double n22 = p22 + q22;

    double s01 = 0.5 * (n01 + n10);
    double s02 = 0.5 * (n02 + n20);
    double s12 = 0.5 * (n12 + n21);

    st->p[0 * DIM + 0] = n00;
    st->p[0 * DIM + 1] = s01;
    st->p[0 * DIM + 2] = s02;
    st->p[1 * DIM + 0] = s01;
    st->p[1 * DIM + 1] = n11;
    st->p[1 * DIM + 2] = s12;
    st->p[2 * DIM + 0] = s02;
    st->p[2 * DIM + 1] = s12;
    st->p[2 * DIM + 2] = n22;

    for (int j = 3; j < DIM; j++) {
        double r0 = st->p[0 * DIM + j];
        double r1 = st->p[1 * DIM + j];
        double r2 = st->p[2 * DIM + j];
        double nr0 = r0 + g02 * r2;
        double nr1 = r1 + g12 * r2;
        st->p[0 * DIM + j] = nr0;
        st->p[1 * DIM + j] = nr1;
        st->p[j * DIM + 0] = nr0;
        st->p[j * DIM + 1] = nr1;
    }
}

static void init_landmark(SlamState *st, int k, double zr, double zb) {
    int lm = 3 + 2 * k;
    double ang = st->x[2] + zb;
    double ca = cos_det(ang);
    double sa = sin_det(ang);

    st->x[lm] = st->x[0] + zr * ca;
    st->x[lm + 1] = st->x[1] + zr * sa;
    st->seen[k] = 1;
    st->init_lm += 1;

    double gr02 = -zr * sa;
    double gr12 = zr * ca;
    double gz00 = ca;
    double gz01 = -zr * sa;
    double gz10 = sa;
    double gz11 = zr * ca;

    double rr = SIGMA_R * SIGMA_R;
    double rb = SIGMA_B * SIGMA_B;

    for (int j = 0; j < DIM; j++) {
        if (j == lm || j == lm + 1) continue;
        double c0 = st->p[0 * DIM + j] + gr02 * st->p[2 * DIM + j];
        double c1 = st->p[1 * DIM + j] + gr12 * st->p[2 * DIM + j];
        st->p[lm * DIM + j] = c0;
        st->p[(lm + 1) * DIM + j] = c1;
        st->p[j * DIM + lm] = c0;
        st->p[j * DIM + (lm + 1)] = c1;
    }

    double p00 = st->p[0 * DIM + 0];
    double p01 = st->p[0 * DIM + 1];
    double p02 = st->p[0 * DIM + 2];
    double p11 = st->p[1 * DIM + 1];
    double p12 = st->p[1 * DIM + 2];
    double p22 = st->p[2 * DIM + 2];

    double a00 = p00 + 2.0 * gr02 * p02 + gr02 * gr02 * p22;
    double a01 = p01 + gr02 * p12 + gr12 * p02 + gr02 * gr12 * p22;
    double a11 = p11 + 2.0 * gr12 * p12 + gr12 * gr12 * p22;

    double r00 = gz00 * gz00 * rr + gz01 * gz01 * rb;
    double r01 = gz00 * gz10 * rr + gz01 * gz11 * rb;
    double r11 = gz10 * gz10 * rr + gz11 * gz11 * rb;

    st->p[lm * DIM + lm] = a00 + r00;
    st->p[lm * DIM + (lm + 1)] = a01 + r01;
    st->p[(lm + 1) * DIM + lm] = a01 + r01;
    st->p[(lm + 1) * DIM + (lm + 1)] = a11 + r11;
}

static void ekf_update_joseph(SlamState *st, int k, double zr, double zb) {
    int lm = 3 + 2 * k;
    double dx = st->x[lm] - st->x[0];
    double dy = st->x[lm + 1] - st->x[1];
    double q = dx * dx + dy * dy;
    if (q < 1.0e-8) return;

    double r_hat = sqrt(q);
    double b_hat = wrap_angle(atan2_det(dy, dx) - st->x[2]);
    double v0 = zr - r_hat;
    double v1 = wrap_angle(zb - b_hat);

    double h00 = -dx / r_hat;
    double h01 = -dy / r_hat;
    double h0l0 = dx / r_hat;
    double h0l1 = dy / r_hat;

    double h10 = dy / q;
    double h11 = -dx / q;
    double h12 = -1.0;
    double h1l0 = -dy / q;
    double h1l1 = dx / q;

    for (int i = 0; i < DIM; i++) {
        int row = i * DIM;
        st->pht0[i] = st->p[row + 0] * h00 + st->p[row + 1] * h01 +
                      st->p[row + lm] * h0l0 + st->p[row + lm + 1] * h0l1;
        st->pht1[i] = st->p[row + 0] * h10 + st->p[row + 1] * h11 +
                      st->p[row + 2] * h12 +
                      st->p[row + lm] * h1l0 + st->p[row + lm + 1] * h1l1;
    }

    double rr = SIGMA_R * SIGMA_R;
    double rb = SIGMA_B * SIGMA_B;

    double s00 = h00 * st->pht0[0] + h01 * st->pht0[1] +
                 h0l0 * st->pht0[lm] + h0l1 * st->pht0[lm + 1] + rr;
    double s01 = h00 * st->pht1[0] + h01 * st->pht1[1] +
                 h0l0 * st->pht1[lm] + h0l1 * st->pht1[lm + 1];
    double s10 = h10 * st->pht0[0] + h11 * st->pht0[1] + h12 * st->pht0[2] +
                 h1l0 * st->pht0[lm] + h1l1 * st->pht0[lm + 1];
    double s11 = h10 * st->pht1[0] + h11 * st->pht1[1] + h12 * st->pht1[2] +
                 h1l0 * st->pht1[lm] + h1l1 * st->pht1[lm + 1] + rb;

    double s_off = 0.5 * (s01 + s10);
    double det = s00 * s11 - s_off * s_off;
    if (det <= 1.0e-12) return;

    double inv_det = 1.0 / det;
    double si00 = s11 * inv_det;
    double si01 = -s_off * inv_det;
    double si11 = s00 * inv_det;

    double chi2 = v0 * (si00 * v0 + si01 * v1) + v1 * (si01 * v0 + si11 * v1);
    if (chi2 > GATE_CHI2) {
        st->gated += 1;
        return;
    }
    st->updates += 1;
    st->chi2_sum += chi2;

    for (int i = 0; i < DIM; i++) {
        st->k0[i] = st->pht0[i] * si00 + st->pht1[i] * si01;
        st->k1[i] = st->pht0[i] * si01 + st->pht1[i] * si11;
    }

    for (int i = 0; i < DIM; i++) {
        st->x[i] = st->x[i] + st->k0[i] * v0 + st->k1[i] * v1;
    }
    st->x[2] = wrap_angle(st->x[2]);

    /* Explicit HP = H * P (2 x DIM) */
    for (int j = 0; j < DIM; j++) {
        st->hp0[j] = h00 * st->p[0 * DIM + j] + h01 * st->p[1 * DIM + j] +
                     h0l0 * st->p[lm * DIM + j] + h0l1 * st->p[(lm + 1) * DIM + j];
        st->hp1[j] = h10 * st->p[0 * DIM + j] + h11 * st->p[1 * DIM + j] +
                     h12 * st->p[2 * DIM + j] +
                     h1l0 * st->p[lm * DIM + j] + h1l1 * st->p[(lm + 1) * DIM + j];
    }

    /* T = (I - K H) P = P - K * (H * P) */
    for (int i = 0; i < DIM; i++) {
        int row = i * DIM;
        double ki0 = st->k0[i];
        double ki1 = st->k1[i];
        for (int j = 0; j < DIM; j++) {
            st->t_mat[row + j] = st->p[row + j] - ki0 * st->hp0[j] - ki1 * st->hp1[j];
        }
    }

    /* TH^T = T * H^T (DIM x 2) */
    for (int i = 0; i < DIM; i++) {
        int row = i * DIM;
        st->tht0[i] = st->t_mat[row + 0] * h00 + st->t_mat[row + 1] * h01 +
                      st->t_mat[row + lm] * h0l0 + st->t_mat[row + lm + 1] * h0l1;
        st->tht1[i] = st->t_mat[row + 0] * h10 + st->t_mat[row + 1] * h11 +
                      st->t_mat[row + 2] * h12 +
                      st->t_mat[row + lm] * h1l0 + st->t_mat[row + lm + 1] * h1l1;
    }

    /* J = T - (T H^T) K^T + K R K^T stored into t_mat */
    for (int i = 0; i < DIM; i++) {
        int row = i * DIM;
        double ti0 = st->tht0[i];
        double ti1 = st->tht1[i];
        double kr0 = st->k0[i] * rr;
        double kr1 = st->k1[i] * rb;
        for (int j = 0; j < DIM; j++) {
            double kj0 = st->k0[j];
            double kj1 = st->k1[j];
            st->t_mat[row + j] = st->t_mat[row + j] - ti0 * kj0 - ti1 * kj1 +
                                 kr0 * kj0 + kr1 * kj1;
        }
    }

    /* Exact symmetric stabilization P = 0.5 * (J + J^T) + diagonal floor */
    for (int i = 0; i < DIM; i++) {
        int row_i = i * DIM;
        double d = st->t_mat[row_i + i];
        st->p[row_i + i] = (d < MIN_DIAG) ? MIN_DIAG : d;
        for (int j = i + 1; j < DIM; j++) {
            double a = st->t_mat[row_i + j];
            double b = st->t_mat[j * DIM + i];
            double diff = a - b;
            double adiff = (diff < 0.0) ? -diff : diff;
            if (adiff > st->max_asym) {
                st->max_asym = adiff;
            }
            double avg = 0.5 * (a + b);
            st->p[row_i + j] = avg;
            st->p[j * DIM + i] = avg;
        }
    }
}

static void run_slam(SlamState *st, int steps) {
    init_world(st);
    for (int step = 0; step < steps; step++) {
        double t = (double)step * DT;
        double v_true = 1.65 + 0.35 * sin_det(0.25 * t);
        double w_true = 0.22 + 0.14 * cos_det(0.18 * t);

        st->true_x = st->true_x + v_true * DT * cos_det(st->true_th);
        st->true_y = st->true_y + v_true * DT * sin_det(st->true_th);
        st->true_th = wrap_angle(st->true_th + w_true * DT);

        double v_meas = v_true + rng_tri(&st->rng) * SIGMA_V;
        double w_meas = w_true + rng_tri(&st->rng) * SIGMA_W;

        ekf_predict(st, v_meas, w_meas);

        for (int k = 0; k < N_LM; k++) {
            double dx = st->lm_x[k] - st->true_x;
            double dy = st->lm_y[k] - st->true_y;
            double r_true = sqrt(dx * dx + dy * dy);
            if (r_true > MAX_RANGE || r_true < 0.5) continue;
            double b_true = wrap_angle(atan2_det(dy, dx) - st->true_th);
            double ab = (b_true < 0.0) ? -b_true : b_true;
            if (ab > MAX_BEARING) continue;

            double zr = r_true + rng_tri(&st->rng) * SIGMA_R;
            double zb = wrap_angle(b_true + rng_tri(&st->rng) * SIGMA_B);
            if (st->seen[k] == 0) {
                init_landmark(st, k, zr, zb);
            } else {
                ekf_update_joseph(st, k, zr, zb);
            }
        }

        st->fnv = fnv_fold_i64(st->fnv, round_i64(st->x[0] * 10000.0));
        st->fnv = fnv_fold_i64(st->fnv, round_i64(st->x[1] * 10000.0));
        st->fnv = fnv_fold_i64(st->fnv, round_i64(st->x[2] * 10000.0));
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int steps = scale * STEPS_PER_SCALE;
    SlamState *st = (SlamState *)calloc(1, sizeof(SlamState));
    if (!st) return 1;

    run_slam(st, steps);

    double lm_sq = 0.0;
    int mapped = 0;
    for (int k = 0; k < N_LM; k++) {
        int lm = 3 + 2 * k;
        if (st->seen[k] != 0) {
            double ex = st->x[lm] - st->lm_x[k];
            double ey = st->x[lm + 1] - st->lm_y[k];
            lm_sq += ex * ex + ey * ey;
            mapped += 1;
        }
        st->fnv = fnv_fold_i64(st->fnv, round_i64(st->x[lm] * 10000.0));
        st->fnv = fnv_fold_i64(st->fnv, round_i64(st->x[lm + 1] * 10000.0));
    }

    double tr_p = 0.0;
    for (int i = 0; i < DIM; i++) {
        double d = st->p[i * DIM + i];
        tr_p += d;
        st->fnv = fnv_fold_i64(st->fnv, round_i64(d * 100000.0));
    }

    double dx = st->x[0] - st->true_x;
    double dy = st->x[1] - st->true_y;
    double pose_err = sqrt(dx * dx + dy * dy);
    double lm_rmse = (mapped > 0) ? sqrt(lm_sq / (double)mapped) : 0.0;
    double chi2_mean = (st->updates > 0) ? (st->chi2_sum / (double)st->updates) : 0.0;

    char sx[32], sy[32], sth[32], strp[32], spe[32], srmse[32], schi[32], sasym[32];
    fmt_fixed6(st->x[0], sx, sizeof(sx));
    fmt_fixed6(st->x[1], sy, sizeof(sy));
    fmt_fixed6(st->x[2], sth, sizeof(sth));
    fmt_fixed6(tr_p, strp, sizeof(strp));
    fmt_fixed6(pose_err, spe, sizeof(spe));
    fmt_fixed6(lm_rmse, srmse, sizeof(srmse));
    fmt_fixed6(chi2_mean, schi, sizeof(schi));
    fmt_fixed6(st->max_asym * 1.0e12, sasym, sizeof(sasym));

    printf("robotics_ekf_slam_2d scale=%d steps=%d dim=%d landmarks=%d x=%s y=%s theta=%s\n",
           scale, steps, DIM, N_LM, sx, sy, sth);
    printf("result updates=%lld gated=%lld init_lm=%lld trace_p=%s pose_err=%s lm_rmse=%s chi2_mean=%s max_asym_e12=%s fnv64=%016llx\n",
           (long long)st->updates, (long long)st->gated, (long long)st->init_lm,
           strp, spe, srmse, schi, sasym, (unsigned long long)st->fnv);

    free(st);
    return 0;
}
