/*
 * Deterministic 2-D Unscented Kalman Filter SLAM (UKF-SLAM) Benchmark.
 *
 * Joint 35-dimensional state x = [rx, ry, rtheta, m0x, m0y, ..., m15x, m15y]^T
 * (3-DOF robot pose + 16 2-D landmarks) with 71 sigma points (2N + 1) and full
 * 35x35 covariance matrix P over scale * 150 trajectory steps.
 *
 * Performs Cholesky square-root factorization, sigma-point generation,
 * nonlinear RK2 unicycle motion propagation with circular heading mean,
 * dynamic landmark initialization, sequential nonlinear range-bearing UKF
 * measurement updates with chi-squared Mahalanobis gating, and 64-bit FNV-1a
 * checksum verification.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_LM 16
#define DIM 35
#define N_SIGMA 71
#define STEPS_PER_SCALE 150

static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double TWO_PI = 6.28318530717958647692;

/* Julier-Uhlmann / Merwe scaling with alpha=1.0, kappa=2.0, beta=2.0 -> all weights > 0. */
static const double UKF_SCALE_N = 37.0;
static const double UKF_WM0 = 2.0 / 37.0;
static const double UKF_WC0 = 2.0 / 37.0 + 2.0;
static const double UKF_WI = 1.0 / 74.0;

static const double DT = 0.1;
static const double Q_POS = 0.0025;
static const double Q_TH = 0.0004;
static const double Q_LM = 1.0e-7;
static const double R_RANGE = 0.04;
static const double R_BEAR = 0.0009;
static const double SENSOR_MAX_RANGE = 18.0;
static const double NIS_GATE = 13.8155;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Rng64;

typedef struct {
    double x[DIM];
    double p[DIM * DIM];
    double tx[DIM];
    int seen[N_LM];
    Rng64 rng;
    int64_t chol_calls;
    int64_t chol_ok;
    int64_t lm_inits;
    int64_t updates_ok;
    int64_t gated_rej;
    double pose_err_sq_sum;
    double nis_sum;
    uint32_t h_hi;
    uint32_t h_lo;
} UkfSlam;

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static void fnv_fold_i64(uint32_t *hi_p, uint32_t *lo_p, int64_t v) {
    uint32_t hi = *hi_p;
    uint32_t lo = *lo_p;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint32_t byte = (uint32_t)((uv >> (k * 8)) & 255u);
        uint32_t xlo = lo ^ byte;
        uint64_t prod = (uint64_t)xlo * 435u;
        uint64_t nhi = (uint64_t)hi * 435u + (prod >> 32) + ((uint64_t)(xlo & 16777215u) * 256u);
        hi = (uint32_t)(nhi & 0xffffffffu);
        lo = (uint32_t)(prod & 0xffffffffu);
    }
    *hi_p = hi;
    *lo_p = lo;
}

static Rng64 xorshift64_step(Rng64 r) {
    uint64_t s = ((uint64_t)r.hi << 32) | (uint64_t)r.lo;
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    Rng64 out;
    out.hi = (uint32_t)(s >> 32);
    out.lo = (uint32_t)(s & 0xffffffffu);
    return out;
}

static double rng_noise(Rng64 *r) {
    *r = xorshift64_step(*r);
    double u1 = (double)r->hi * (1.0 / 4294967296.0);
    *r = xorshift64_step(*r);
    double u2 = (double)r->hi * (1.0 / 4294967296.0);
    *r = xorshift64_step(*r);
    double u3 = (double)r->hi * (1.0 / 4294967296.0);
    return (u1 + u2 + u3 - 1.5) * 2.0;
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
    double z = w;
    if (w > HALF_PI) {
        z = PI_VAL - w;
    } else if (w < -HALF_PI) {
        z = -PI_VAL - w;
    }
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

static double atan_pos(double u) {
    if (u > 0.41421356237309504880) {
        return 0.78539816339744830962 + atan_small((u - 1.0) / (u + 1.0));
    }
    return atan_small(u);
}

static double atan2_det(double y, double x) {
    double ax = (x < 0.0) ? -x : x;
    double ay = (y < 0.0) ? -y : y;
    if (ax == 0.0 && ay == 0.0) {
        return 0.0;
    }
    double a0 = (ax >= ay) ? atan_pos(ay / ax) : (HALF_PI - atan_pos(ax / ay));
    double a1 = (x < 0.0) ? (PI_VAL - a0) : a0;
    return (y < 0.0) ? -a1 : a1;
}

static int cholesky_dim(const double *p, double *l) {
    for (int i = 0; i < DIM * DIM; i++) {
        l[i] = 0.0;
    }
    int ok = 1;
    for (int i = 0; i < DIM; i++) {
        for (int j = 0; j <= i; j++) {
            double s = p[i * DIM + j];
            for (int k = 0; k < j; k++) {
                s -= l[i * DIM + k] * l[j * DIM + k];
            }
            if (i == j) {
                if (s <= 1.0e-12) {
                    l[i * DIM + j] = sqrt(1.0e-12);
                    ok = 0;
                } else {
                    l[i * DIM + j] = sqrt(s);
                }
            } else {
                l[i * DIM + j] = s / l[j * DIM + j];
            }
        }
    }
    return ok;
}

static void gen_sigma_points(const double *x, const double *l, double gamma, double *sig) {
    for (int i = 0; i < DIM; i++) {
        sig[i] = x[i];
    }
    for (int j = 0; j < DIM; j++) {
        int off_p = (1 + j) * DIM;
        int off_m = (1 + DIM + j) * DIM;
        for (int i = 0; i < DIM; i++) {
            double delta = gamma * l[i * DIM + j];
            sig[off_p + i] = x[i] + delta;
            sig[off_m + i] = x[i] - delta;
        }
        sig[off_p + 2] = wrap_angle(sig[off_p + 2]);
        sig[off_m + 2] = wrap_angle(sig[off_m + 2]);
    }
}

static void ukf_predict(UkfSlam *st, double v_meas, double w_meas, double gamma,
                        double *l_buf, double *sig, double *dx) {
    int ok = cholesky_dim(st->p, l_buf);
    st->chol_calls += 1;
    st->chol_ok += ok;
    gen_sigma_points(st->x, l_buf, gamma, sig);

    /* Propagate sigma points through nonlinear RK2 unicycle motion model. */
    for (int s = 0; s < N_SIGMA; s++) {
        int off = s * DIM;
        double px = sig[off];
        double py = sig[off + 1];
        double th = sig[off + 2];
        double th_mid = wrap_angle(th + 0.5 * w_meas * DT);
        sig[off] = px + v_meas * DT * cos_det(th_mid);
        sig[off + 1] = py + v_meas * DT * sin_det(th_mid);
        sig[off + 2] = wrap_angle(th + w_meas * DT);
    }

    /* Compute predicted mean (circular mean for heading). */
    double xm[DIM];
    for (int i = 0; i < DIM; i++) {
        xm[i] = 0.0;
    }
    double sum_s = 0.0;
    double sum_c = 0.0;
    for (int s = 0; s < N_SIGMA; s++) {
        double wm = (s == 0) ? UKF_WM0 : UKF_WI;
        int off = s * DIM;
        for (int i = 0; i < DIM; i++) {
            if (i != 2) {
                xm[i] += wm * sig[off + i];
            }
        }
        sum_s += wm * sin_det(sig[off + 2]);
        sum_c += wm * cos_det(sig[off + 2]);
    }
    xm[2] = atan2_det(sum_s, sum_c);

    for (int i = 0; i < DIM; i++) {
        st->x[i] = xm[i];
    }

    /* Precompute sigma deviations. */
    for (int s = 0; s < N_SIGMA; s++) {
        int off = s * DIM;
        for (int i = 0; i < DIM; i++) {
            double d = sig[off + i] - xm[i];
            if (i == 2) {
                d = wrap_angle(d);
            }
            dx[off + i] = d;
        }
    }

    /* Reconstruct symmetric predicted covariance P = sum Wc * dx * dx^T + Q. */
    for (int i = 0; i < DIM; i++) {
        for (int j = 0; j <= i; j++) {
            double acc = 0.0;
            for (int s = 0; s < N_SIGMA; s++) {
                double wc = (s == 0) ? UKF_WC0 : UKF_WI;
                int off = s * DIM;
                acc += wc * dx[off + i] * dx[off + j];
            }
            if (i == j) {
                if (i == 0 || i == 1) {
                    acc += Q_POS;
                } else if (i == 2) {
                    acc += Q_TH;
                } else {
                    acc += Q_LM;
                }
            }
            st->p[i * DIM + j] = acc;
            st->p[j * DIM + i] = acc;
        }
    }
}

static void ukf_update_landmark(UkfSlam *st, int lm_idx, double z_r, double z_b, double gamma,
                                double *l_buf, double *sig, double *zr_sig, double *zb_sig) {
    int lx_i = 3 + 2 * lm_idx;
    int ly_i = 4 + 2 * lm_idx;
    if (st->seen[lm_idx] == 0) {
        double ang = wrap_angle(st->x[2] + z_b);
        st->x[lx_i] = st->x[0] + z_r * cos_det(ang);
        st->x[ly_i] = st->x[1] + z_r * sin_det(ang);
        for (int i = 0; i < DIM; i++) {
            st->p[lx_i * DIM + i] = 0.0;
            st->p[i * DIM + lx_i] = 0.0;
            st->p[ly_i * DIM + i] = 0.0;
            st->p[i * DIM + ly_i] = 0.0;
        }
        st->p[lx_i * DIM + lx_i] = 1.25;
        st->p[ly_i * DIM + ly_i] = 1.25;
        st->seen[lm_idx] = 1;
        st->lm_inits += 1;
        return;
    }

    int ok = cholesky_dim(st->p, l_buf);
    st->chol_calls += 1;
    st->chol_ok += ok;
    gen_sigma_points(st->x, l_buf, gamma, sig);

    double r_hat = 0.0;
    double b_sin = 0.0;
    double b_cos = 0.0;
    for (int s = 0; s < N_SIGMA; s++) {
        int off = s * DIM;
        double ddx = sig[off + lx_i] - sig[off];
        double ddy = sig[off + ly_i] - sig[off + 1];
        double rng = sqrt(ddx * ddx + ddy * ddy + 1.0e-12);
        double brg = wrap_angle(atan2_det(ddy, ddx) - sig[off + 2]);
        zr_sig[s] = rng;
        zb_sig[s] = brg;
        double wm = (s == 0) ? UKF_WM0 : UKF_WI;
        r_hat += wm * rng;
        b_sin += wm * sin_det(brg);
        b_cos += wm * cos_det(brg);
    }
    double b_hat = atan2_det(b_sin, b_cos);

    double s00 = R_RANGE;
    double s01 = 0.0;
    double s11 = R_BEAR;
    double pxz0[DIM];
    double pxz1[DIM];
    for (int i = 0; i < DIM; i++) {
        pxz0[i] = 0.0;
        pxz1[i] = 0.0;
    }
    for (int s = 0; s < N_SIGMA; s++) {
        double wc = (s == 0) ? UKF_WC0 : UKF_WI;
        double dz0 = zr_sig[s] - r_hat;
        double dz1 = wrap_angle(zb_sig[s] - b_hat);
        s00 += wc * dz0 * dz0;
        s01 += wc * dz0 * dz1;
        s11 += wc * dz1 * dz1;
        int off = s * DIM;
        for (int i = 0; i < DIM; i++) {
            double dxi = sig[off + i] - st->x[i];
            if (i == 2) {
                dxi = wrap_angle(dxi);
            }
            pxz0[i] += wc * dxi * dz0;
            pxz1[i] += wc * dxi * dz1;
        }
    }

    double det = s00 * s11 - s01 * s01;
    if (det <= 1.0e-15) {
        st->gated_rej += 1;
        return;
    }
    double inv_det = 1.0 / det;
    double inv00 = s11 * inv_det;
    double inv01 = -s01 * inv_det;
    double inv11 = s00 * inv_det;

    double vr = z_r - r_hat;
    double vb = wrap_angle(z_b - b_hat);
    double nis = vr * (inv00 * vr + inv01 * vb) + vb * (inv01 * vr + inv11 * vb);
    if (nis >= NIS_GATE) {
        st->gated_rej += 1;
        return;
    }

    double k0[DIM];
    double k1[DIM];
    for (int i = 0; i < DIM; i++) {
        k0[i] = pxz0[i] * inv00 + pxz1[i] * inv01;
        k1[i] = pxz0[i] * inv01 + pxz1[i] * inv11;
        st->x[i] += k0[i] * vr + k1[i] * vb;
    }
    st->x[2] = wrap_angle(st->x[2]);

    /* Symmetric covariance downdate P <- P - K * S * K^T with diagonal floor. */
    for (int i = 0; i < DIM; i++) {
        double ks0 = k0[i] * s00 + k1[i] * s01;
        double ks1 = k0[i] * s01 + k1[i] * s11;
        for (int j = 0; j <= i; j++) {
            double upd = st->p[i * DIM + j] - (ks0 * k0[j] + ks1 * k1[j]);
            if (i == j && upd < 1.0e-9) {
                upd = 1.0e-9;
            }
            st->p[i * DIM + j] = upd;
            st->p[j * DIM + i] = upd;
        }
    }

    st->updates_ok += 1;
    st->nis_sum += nis;
}

static void init_slam(UkfSlam *st) {
    for (int i = 0; i < DIM; i++) {
        st->x[i] = 0.0;
        st->tx[i] = 0.0;
    }
    st->x[0] = 0.0;
    st->x[1] = -8.0;
    st->x[2] = 0.0;
    st->tx[0] = 0.0;
    st->tx[1] = -8.0;
    st->tx[2] = 0.0;

    for (int k = 0; k < N_LM; k++) {
        double ang = (double)k * (TWO_PI / (double)N_LM) + 0.18;
        double rad = (k % 2 == 0) ? 11.5 : 19.5;
        st->tx[3 + 2 * k] = rad * cos_det(ang);
        st->tx[4 + 2 * k] = rad * sin_det(ang);
        st->seen[k] = 0;
    }

    for (int i = 0; i < DIM * DIM; i++) {
        st->p[i] = 0.0;
    }
    st->p[0] = 0.05;
    st->p[DIM + 1] = 0.05;
    st->p[2 * DIM + 2] = 0.01;
    for (int i = 3; i < DIM; i++) {
        st->p[i * DIM + i] = 4.0;
    }

    st->rng.hi = 0x243f6a88u;
    st->rng.lo = 0x85a308d3u;
    st->chol_calls = 0;
    st->chol_ok = 0;
    st->lm_inits = 0;
    st->updates_ok = 0;
    st->gated_rej = 0;
    st->pose_err_sq_sum = 0.0;
    st->nis_sum = 0.0;
    st->h_hi = 3421674724u;
    st->h_lo = 2216829733u;
}

static int parse_pos_int(const char *s, int def_val) {
    int64_t acc = 0;
    int i = 0;
    while (s[i] != '\0') {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return def_val;
        }
        acc = acc * 10 + d;
        i++;
    }
    return (i > 0 && acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int total_steps = scale * STEPS_PER_SCALE;
    double gamma = sqrt(UKF_SCALE_N);

    UkfSlam st;
    init_slam(&st);

    double l_buf[DIM * DIM];
    double sig[N_SIGMA * DIM];
    double dx[N_SIGMA * DIM];
    double zr_sig[N_SIGMA];
    double zb_sig[N_SIGMA];

    for (int step = 0; step < total_steps; step++) {
        double v_cmd = 2.2 + 0.45 * sin_det((double)step * 0.06);
        double w_cmd = 0.18 + 0.09 * cos_det((double)step * 0.045);

        /* Advance ground-truth robot pose. */
        double th_mid = wrap_angle(st.tx[2] + 0.5 * w_cmd * DT);
        st.tx[0] += v_cmd * DT * cos_det(th_mid);
        st.tx[1] += v_cmd * DT * sin_det(th_mid);
        st.tx[2] = wrap_angle(st.tx[2] + w_cmd * DT);

        /* Generate noisy odometry controls and run UKF motion prediction. */
        double nv = rng_noise(&st.rng);
        double nw = rng_noise(&st.rng);
        double v_meas = v_cmd + nv * 0.08;
        double w_meas = w_cmd + nw * 0.015;
        ukf_predict(&st, v_meas, w_meas, gamma, l_buf, sig, dx);

        /* Observe landmarks within sensor range and run sequential UKF updates. */
        for (int k = 0; k < N_LM; k++) {
            double tdx = st.tx[3 + 2 * k] - st.tx[0];
            double tdy = st.tx[4 + 2 * k] - st.tx[1];
            double tr = sqrt(tdx * tdx + tdy * tdy);
            if (tr <= SENSOR_MAX_RANGE) {
                double nr = rng_noise(&st.rng);
                double nb = rng_noise(&st.rng);
                double z_r = tr + nr * 0.12;
                if (z_r < 0.25) {
                    z_r = 0.25;
                }
                double z_b = wrap_angle(atan2_det(tdy, tdx) - st.tx[2] + nb * 0.02);
                ukf_update_landmark(&st, k, z_r, z_b, gamma, l_buf, sig, zr_sig, zb_sig);
            }
        }

        double ex = st.x[0] - st.tx[0];
        double ey = st.x[1] - st.tx[1];
        st.pose_err_sq_sum += ex * ex + ey * ey;

        fnv_fold_i64(&st.h_hi, &st.h_lo, round_i64(st.x[0] * 1.0e5));
        fnv_fold_i64(&st.h_hi, &st.h_lo, round_i64(st.x[1] * 1.0e5));
        fnv_fold_i64(&st.h_hi, &st.h_lo, round_i64(st.x[2] * 1.0e5));
        fnv_fold_i64(&st.h_hi, &st.h_lo, st.updates_ok);
    }

    double lm_sq = 0.0;
    int mapped = 0;
    for (int k = 0; k < N_LM; k++) {
        if (st.seen[k] != 0) {
            double ldx = st.x[3 + 2 * k] - st.tx[3 + 2 * k];
            double ldy = st.x[4 + 2 * k] - st.tx[4 + 2 * k];
            lm_sq += ldx * ldx + ldy * ldy;
            mapped += 1;
        }
        fnv_fold_i64(&st.h_hi, &st.h_lo, round_i64(st.x[3 + 2 * k] * 1.0e5));
        fnv_fold_i64(&st.h_hi, &st.h_lo, round_i64(st.x[4 + 2 * k] * 1.0e5));
    }

    double tr_p = 0.0;
    for (int i = 0; i < DIM; i++) {
        tr_p += st.p[i * DIM + i];
    }

    int64_t pose_rmse_mm = round_i64(sqrt(st.pose_err_sq_sum / (double)total_steps) * 1000.0);
    int64_t lm_rmse_mm = (mapped > 0) ? round_i64(sqrt(lm_sq / (double)mapped) * 1000.0) : 0;
    int64_t mean_nis_e3 = (st.updates_ok > 0)
                              ? round_i64((st.nis_sum / (double)st.updates_ok) * 1000.0)
                              : 0;
    int64_t trace_p_e4 = round_i64(tr_p * 10000.0);

    printf("robotics_ukf_slam scale=%d steps=%d dim=%d lm=%d sigma_pts=%d\n",
           scale, total_steps, DIM, N_LM, N_SIGMA);
    printf("result chol_ok=%lld/%lld lm_inits=%lld mapped=%d updates=%lld gated=%lld "
           "pose_rmse_mm=%lld lm_rmse_mm=%lld mean_nis_e3=%lld trace_p_e4=%lld fnv64=%08x%08x\n",
           (long long)st.chol_ok, (long long)st.chol_calls, (long long)st.lm_inits, mapped,
           (long long)st.updates_ok, (long long)st.gated_rej, (long long)pose_rmse_mm,
           (long long)lm_rmse_mm, (long long)mean_nis_e3, (long long)trace_p_e4,
           st.h_hi, st.h_lo);
    return 0;
}
