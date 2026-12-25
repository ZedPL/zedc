/*
 * Unscented Kalman Filter (UKF) with Cholesky Sigma-Point Propagation and
 * Quaternion Attitude Update for 6-DOF IMU Sensor Fusion (C99 Reference).
 *
 * State: nominal unit quaternion q in S^3 + 3-axis gyro bias b_g in R^3,
 * 6x6 error covariance P over (dtheta in so(3), db_g in R^3), 13 sigma points.
 * Deterministic polynomial sin/cos/atan2 (zero libm transcendental drift).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define STEPS_PER_SCALE 1500
#define N_STATE 6
#define N_SIGMA 13

static const double PI_VAL = 3.1415926535897932384626433832795;
static const double TWO_PI = 6.283185307179586476925286766559;
static const double HALF_PI = 1.5707963267948966192313216916398;
static const double INV_TWO_PI = 0.15915494309189533576888376337251;
static const double DT = 0.005;
static const double GRAV = 9.80665;
static const double RAD_TO_MDEG = 57295.77951308232;

/* UKF weights: alpha = 0.25, beta = 2.0, kappa = 0.0, N = 6 */
/* lambda = 0.0625 * 6 - 6 = -5.625, N + lambda = 0.375 */
static const double UKF_N_PLUS_LAM = 0.375;
static const double UKF_WM0 = -15.0;          /* -5.625 / 0.375 */
static const double UKF_WC0 = -12.0625;       /* -15.0 + (1 - 0.0625 + 2) */
static const double UKF_WI = 1.33333333333333333333; /* 1 / (2 * 0.375) */

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double w;
    double x;
    double y;
    double z;
} Quat;

typedef struct {
    double l00, l10, l11, l20, l21, l22;
} Chol3;

typedef struct {
    uint32_t hi;
    uint32_t lo;
    uint32_t inc;
} Rng;

typedef struct {
    Quat q;
    Vec3 bg;
    double p[36];
    Quat q_true;
    Vec3 bg_true;
    Rng rng;
    int64_t chol_ok;
    int64_t gated_acc;
    double att_err_sq_sum;
    double nis_sum;
    uint32_t h_hi;
    uint32_t h_lo;
} UkfState;

static double fmax2(double a, double b) { return a > b ? a : b; }
static double fabs_d(double x) { return x < 0.0 ? -x : x; }

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static void sin_cos_poly(double x, double *out_s, double *out_c) {
    double q = x * INV_TWO_PI;
    int64_t k = (int64_t)(q >= 0.0 ? q + 0.5 : q - 0.5);
    double r0 = x - (double)k * TWO_PI;
    double r = r0;
    double cs = 1.0;
    if (r0 > HALF_PI) {
        r = PI_VAL - r0;
        cs = -1.0;
    } else if (r0 < -HALF_PI) {
        r = -PI_VAL - r0;
        cs = -1.0;
    }
    double r2 = r * r;
    double s_acc = 1.0 - r2 / 272.0;
    s_acc = 1.0 - r2 * s_acc / 210.0;
    s_acc = 1.0 - r2 * s_acc / 156.0;
    s_acc = 1.0 - r2 * s_acc / 110.0;
    s_acc = 1.0 - r2 * s_acc / 72.0;
    s_acc = 1.0 - r2 * s_acc / 42.0;
    s_acc = 1.0 - r2 * s_acc / 20.0;
    s_acc = 1.0 - r2 * s_acc / 6.0;
    double c_acc = 1.0 - r2 / 240.0;
    c_acc = 1.0 - r2 * c_acc / 182.0;
    c_acc = 1.0 - r2 * c_acc / 132.0;
    c_acc = 1.0 - r2 * c_acc / 90.0;
    c_acc = 1.0 - r2 * c_acc / 56.0;
    c_acc = 1.0 - r2 * c_acc / 30.0;
    c_acc = 1.0 - r2 * c_acc / 12.0;
    c_acc = 1.0 - r2 * c_acc / 2.0;
    *out_s = r * s_acc;
    *out_c = cs * c_acc;
}

static double atan_unit(double u) {
    double t1 = u / (1.0 + sqrt(1.0 + u * u));
    double t = t1 / (1.0 + sqrt(1.0 + t1 * t1));
    double t2 = t * t;
    double acc = 1.0 / 15.0 - t2 / 17.0;
    acc = 1.0 / 13.0 - t2 * acc;
    acc = 1.0 / 11.0 - t2 * acc;
    acc = 1.0 / 9.0 - t2 * acc;
    acc = 1.0 / 7.0 - t2 * acc;
    acc = 1.0 / 5.0 - t2 * acc;
    acc = 1.0 / 3.0 - t2 * acc;
    acc = 1.0 - t2 * acc;
    return 4.0 * t * acc;
}

static double atan2_pos(double y, double x) {
    if (y <= 0.0 && x <= 0.0) {
        return 0.0;
    }
    if (y <= x) {
        return atan_unit(y / x);
    }
    return HALF_PI - atan_unit(x / y);
}

static Quat q_norm(Quat a) {
    double n = sqrt(a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z);
    if (n <= 1.0e-15) {
        Quat id = {1.0, 0.0, 0.0, 0.0};
        return id;
    }
    double inv = 1.0 / n;
    double w = a.w * inv;
    double x = a.x * inv;
    double y = a.y * inv;
    double z = a.z * inv;
    if (w < 0.0) {
        Quat r = {-w, -x, -y, -z};
        return r;
    }
    Quat r = {w, x, y, z};
    return r;
}

static Quat q_mul(Quat a, Quat b) {
    Quat r = {
        a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
        a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
        a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
        a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w
    };
    return r;
}

static Quat q_conj(Quat a) {
    Quat r = {a.w, -a.x, -a.y, -a.z};
    return r;
}

static Quat q_exp(Vec3 v) {
    double th = sqrt(vdot(v, v));
    double half = 0.5 * th;
    if (th < 1.0e-8) {
        double s = 0.5 - th * th / 48.0;
        double c = 1.0 - half * half * 0.5;
        Quat r = {c, v.x * s, v.y * s, v.z * s};
        return q_norm(r);
    }
    double sn = 0.0;
    double cs = 1.0;
    sin_cos_poly(half, &sn, &cs);
    double s = sn / th;
    Quat r = {cs, v.x * s, v.y * s, v.z * s};
    return q_norm(r);
}

static Vec3 q_log(Quat q0) {
    Quat q = q0.w < 0.0 ? (Quat){-q0.w, -q0.x, -q0.y, -q0.z} : q0;
    double vn = sqrt(q.x * q.x + q.y * q.y + q.z * q.z);
    if (vn < 1.0e-10) {
        double denom = q.w > 1.0e-12 ? q.w : 1.0;
        double s = 2.0 / denom;
        return v3(q.x * s, q.y * s, q.z * s);
    }
    double ang = 2.0 * atan2_pos(vn, q.w);
    double s = ang / vn;
    return v3(q.x * s, q.y * s, q.z * s);
}

static Vec3 q_rot_inv(Quat q, Vec3 v) {
    Vec3 u = v3(-q.x, -q.y, -q.z);
    Vec3 t = vmul(vcross(u, v), 2.0);
    return vadd(vadd(v, vmul(t, q.w)), vcross(u, t));
}

static double pcg_draw(Rng *r) {
    uint64_t lo = (uint64_t)r->lo;
    uint64_t hi = (uint64_t)r->hi;
    uint64_t inc = (uint64_t)r->inc;
    uint64_t a = (lo ^ ((lo >> 18) | ((hi & 262143ULL) << 14))) >> 27;
    uint64_t xs = a | (((hi ^ (hi >> 18)) & 134217727ULL) << 5);
    uint64_t rot = hi >> 27;
    uint64_t lrot = (32ULL - rot) & 31ULL;
    uint64_t u32 = (xs >> rot) | ((xs & (4294967295ULL >> lrot)) << lrot);
    uint64_t p0 = lo * 32557ULL + inc;
    uint64_t mid = (p0 >> 16) + lo * 19605ULL;
    uint64_t q0 = lo * 62509ULL + hi * 32557ULL + (mid >> 16);
    uint64_t q1 = (lo & 65535ULL) * 22609ULL + (hi & 65535ULL) * 19605ULL;
    r->hi = (uint32_t)((q0 + ((q1 & 65535ULL) << 16)) & 4294967295ULL);
    r->lo = (uint32_t)((p0 & 65535ULL) + ((mid & 65535ULL) << 16));
    return (double)u32 * (1.0 / 4294967296.0);
}

static double gauss_draw(Rng *r) {
    double s = 0.0;
    for (int i = 0; i < 6; i++) {
        s += pcg_draw(r);
    }
    return (s - 3.0) * 1.4142135623730951;
}

static Vec3 gauss_vec3(Rng *r, double sigma) {
    double gx = gauss_draw(r);
    double gy = gauss_draw(r);
    double gz = gauss_draw(r);
    return v3(gx * sigma, gy * sigma, gz * sigma);
}

static int chol6(const double p[36], double l[36]) {
    for (int i = 0; i < 36; i++) {
        l[i] = 0.0;
    }
    int ok = 1;
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j <= i; j++) {
            double sum = 0.0;
            for (int k = 0; k < j; k++) {
                sum += l[i * 6 + k] * l[j * 6 + k];
            }
            if (i == j) {
                double d = p[i * 6 + i] - sum;
                if (d <= 1.0e-15) {
                    l[i * 6 + i] = sqrt(1.0e-15);
                    ok = 0;
                } else {
                    l[i * 6 + i] = sqrt(d);
                }
            } else {
                l[i * 6 + j] = (p[i * 6 + j] - sum) / l[j * 6 + j];
            }
        }
    }
    return ok;
}

static Chol3 chol3(double s00, double s10, double s11, double s20, double s21, double s22) {
    double l00 = sqrt(fmax2(s00, 1.0e-12));
    double l10 = s10 / l00;
    double l11 = sqrt(fmax2(s11 - l10 * l10, 1.0e-12));
    double l20 = s20 / l00;
    double l21 = (s21 - l20 * l10) / l11;
    double l22 = sqrt(fmax2(s22 - l20 * l20 - l21 * l21, 1.0e-12));
    Chol3 c = {l00, l10, l11, l20, l21, l22};
    return c;
}

static Vec3 solve_chol3(Chol3 c, Vec3 b) {
    double y0 = b.x / c.l00;
    double y1 = (b.y - c.l10 * y0) / c.l11;
    double y2 = (b.z - c.l20 * y0 - c.l21 * y1) / c.l22;
    double x2 = y2 / c.l22;
    double x1 = (y1 - c.l21 * x2) / c.l11;
    double x0 = (y0 - c.l10 * x1 - c.l20 * x2) / c.l00;
    return v3(x0, x1, x2);
}

static void fnv_step(uint32_t *hi, uint32_t *lo, uint32_t b) {
    uint64_t x = (uint64_t)(*lo) ^ (uint64_t)(b & 255u);
    uint64_t nlo = x * 435ULL;
    uint64_t nhi = (uint64_t)(*hi) * 435ULL + (x & 16777215ULL) * 256ULL + (nlo >> 32);
    *hi = (uint32_t)(nhi & 4294967295ULL);
    *lo = (uint32_t)(nlo & 4294967295ULL);
}

static void fnv_u32_be(uint32_t *hi, uint32_t *lo, uint32_t w) {
    for (int k = 0; k < 4; k++) {
        fnv_step(hi, lo, (w >> ((3 - k) * 8)) & 255u);
    }
}

static uint32_t quant_u32(double v, double scale) {
    double s = v * scale;
    int64_t q = (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
    return (uint32_t)((uint64_t)q & 4294967295ULL);
}

static void ukf_step(UkfState *st, int step) {
    double t = (double)step * DT;
    double s1 = 0.0, c1 = 0.0, s2 = 0.0, c2 = 0.0, s3 = 0.0, c3 = 0.0;
    sin_cos_poly(0.70 * t, &s1, &c1);
    sin_cos_poly(1.15 * t + 0.4, &s2, &c2);
    sin_cos_poly(0.45 * t - 0.2, &s3, &c3);
    Vec3 omega_true = v3(0.85 * s1 + 0.25 * c2, 0.65 * c1 - 0.30 * s3, 0.55 * s2 + 0.20 * c3);

    /* Ground truth propagation */
    st->q_true = q_norm(q_mul(st->q_true, q_exp(vmul(omega_true, DT))));
    st->bg_true = v3(
        st->bg_true.x + 1.2e-5 * s3,
        st->bg_true.y - 1.0e-5 * c1,
        st->bg_true.z + 0.8e-5 * s2
    );

    /* Synthetic 6-DOF IMU measurements (gyro + accel with periodic linear bursts) */
    Vec3 g_noise = gauss_vec3(&st->rng, 0.008);
    Vec3 gyro_meas = vadd(vadd(omega_true, st->bg_true), g_noise);
    Vec3 g_body = q_rot_inv(st->q_true, v3(0.0, 0.0, GRAV));
    int burst = (step % 97) < 7 ? 1 : 0;
    Vec3 lin_acc = burst ? v3(1.6 * c2, -1.2 * s1, 0.9 * c3) : v3(0.0, 0.0, 0.0);
    Vec3 a_noise = gauss_vec3(&st->rng, 0.045);
    Vec3 acc_meas = vadd(vadd(g_body, lin_acc), a_noise);

    /* 1. Cholesky decomposition of 6x6 covariance P */
    double l_mat[36];
    int ok = chol6(st->p, l_mat);
    st->chol_ok += ok;

    /* 2. Generate and propagate 13 sigma points on S^3 x R^3 */
    double gamma = sqrt(UKF_N_PLUS_LAM);
    Quat sp_q[N_SIGMA];
    Vec3 sp_b[N_SIGMA];
    double decay = 1.0 - 1.0e-4 * DT;
    for (int k = 0; k < N_SIGMA; k++) {
        Quat qk = st->q;
        Vec3 bk = st->bg;
        if (k > 0) {
            int j = (k <= 6) ? (k - 1) : (k - 7);
            double sgn = (k <= 6) ? gamma : -gamma;
            Vec3 dth = v3(l_mat[0 * 6 + j] * sgn, l_mat[1 * 6 + j] * sgn, l_mat[2 * 6 + j] * sgn);
            Vec3 db = v3(l_mat[3 * 6 + j] * sgn, l_mat[4 * 6 + j] * sgn, l_mat[5 * 6 + j] * sgn);
            qk = q_norm(q_mul(st->q, q_exp(dth)));
            bk = vadd(st->bg, db);
        }
        Vec3 om = vsub(gyro_meas, bk);
        sp_q[k] = q_norm(q_mul(qk, q_exp(vmul(om, DT))));
        sp_b[k] = vmul(bk, decay);
    }

    /* 3. Geodesic intrinsic quaternion mean (4 Gauss-Newton iterations) */
    Quat q_bar = sp_q[0];
    for (int it = 0; it < 4; it++) {
        Vec3 e_bar = v3(0.0, 0.0, 0.0);
        for (int k = 0; k < N_SIGMA; k++) {
            double wm = (k == 0) ? UKF_WM0 : UKF_WI;
            Vec3 ek = q_log(q_mul(q_conj(q_bar), sp_q[k]));
            e_bar = vadd(e_bar, vmul(ek, wm));
        }
        q_bar = q_norm(q_mul(q_bar, q_exp(e_bar)));
    }

    /* 4. Predicted mean bias and tangent deviations dy[13][6] */
    Vec3 b_bar = v3(0.0, 0.0, 0.0);
    for (int k = 0; k < N_SIGMA; k++) {
        double wm = (k == 0) ? UKF_WM0 : UKF_WI;
        b_bar = vadd(b_bar, vmul(sp_b[k], wm));
    }
    double dy[N_SIGMA * 6];
    for (int k = 0; k < N_SIGMA; k++) {
        Vec3 ek = q_log(q_mul(q_conj(q_bar), sp_q[k]));
        Vec3 db = vsub(sp_b[k], b_bar);
        dy[k * 6 + 0] = ek.x;
        dy[k * 6 + 1] = ek.y;
        dy[k * 6 + 2] = ek.z;
        dy[k * 6 + 3] = db.x;
        dy[k * 6 + 4] = db.y;
        dy[k * 6 + 5] = db.z;
    }

    /* 5. Predicted 6x6 covariance P^- = Q + sum Wc * dy * dy^T */
    double p_pred[36];
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            double acc = 0.0;
            for (int k = 0; k < N_SIGMA; k++) {
                double wc = (k == 0) ? UKF_WC0 : UKF_WI;
                acc += wc * dy[k * 6 + i] * dy[k * 6 + j];
            }
            if (i == j) {
                acc += (i < 3) ? 1.8e-6 : 2.5e-8;
            }
            p_pred[i * 6 + j] = acc;
        }
    }

    /* 6. Nonlinear accelerometer measurement prediction z_k = R(q_k)^T g */
    Vec3 z_sp[N_SIGMA];
    Vec3 z_hat = v3(0.0, 0.0, 0.0);
    for (int k = 0; k < N_SIGMA; k++) {
        double wm = (k == 0) ? UKF_WM0 : UKF_WI;
        z_sp[k] = q_rot_inv(sp_q[k], v3(0.0, 0.0, GRAV));
        z_hat = vadd(z_hat, vmul(z_sp[k], wm));
    }

    /* Adaptive R inflation when linear acceleration perturbs |a| from g */
    double a_norm = sqrt(vdot(acc_meas, acc_meas));
    double a_dev = fabs_d(a_norm - GRAV);
    double r_acc = 0.0025;
    if (a_dev > 0.35) {
        r_acc = 0.0025 + 4.5 * a_dev * a_dev;
        st->gated_acc += 1;
    }

    /* 7. Innovation covariance S (3x3) and cross-covariance Pxz (6x3) */
    double s00 = r_acc, s10 = 0.0, s11 = r_acc, s20 = 0.0, s21 = 0.0, s22 = r_acc;
    double pxz[18];
    for (int i = 0; i < 18; i++) {
        pxz[i] = 0.0;
    }
    for (int k = 0; k < N_SIGMA; k++) {
        double wc = (k == 0) ? UKF_WC0 : UKF_WI;
        Vec3 dz = vsub(z_sp[k], z_hat);
        s00 += wc * dz.x * dz.x;
        s10 += wc * dz.y * dz.x;
        s11 += wc * dz.y * dz.y;
        s20 += wc * dz.z * dz.x;
        s21 += wc * dz.z * dz.y;
        s22 += wc * dz.z * dz.z;
        for (int r = 0; r < 6; r++) {
            double wr = wc * dy[k * 6 + r];
            pxz[r * 3 + 0] += wr * dz.x;
            pxz[r * 3 + 1] += wr * dz.y;
            pxz[r * 3 + 2] += wr * dz.z;
        }
    }

    /* 8. 3x3 Cholesky solve for Kalman gain K = Pxz * S^-1 and NIS */
    Chol3 c3_f = chol3(s00, s10, s11, s20, s21, s22);
    Vec3 nu = vsub(acc_meas, z_hat);
    Vec3 s_inv_nu = solve_chol3(c3_f, nu);
    st->nis_sum += vdot(nu, s_inv_nu);

    double k_gain[18];
    double dx[6];
    for (int r = 0; r < 6; r++) {
        Vec3 row = solve_chol3(c3_f, v3(pxz[r * 3 + 0], pxz[r * 3 + 1], pxz[r * 3 + 2]));
        k_gain[r * 3 + 0] = row.x;
        k_gain[r * 3 + 1] = row.y;
        k_gain[r * 3 + 2] = row.z;
        dx[r] = vdot(row, nu);
    }

    /* 9. Manifold state update and symmetric covariance update P^+ = P^- - K S K^T */
    st->q = q_norm(q_mul(q_bar, q_exp(v3(dx[0], dx[1], dx[2]))));
    st->bg = vadd(b_bar, v3(dx[3], dx[4], dx[5]));

    double ks[18];
    for (int r = 0; r < 6; r++) {
        double k0 = k_gain[r * 3 + 0];
        double k1 = k_gain[r * 3 + 1];
        double k2 = k_gain[r * 3 + 2];
        ks[r * 3 + 0] = k0 * s00 + k1 * s10 + k2 * s20;
        ks[r * 3 + 1] = k0 * s10 + k1 * s11 + k2 * s21;
        ks[r * 3 + 2] = k0 * s20 + k1 * s21 + k2 * s22;
    }
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            double c_ij = ks[i * 3 + 0] * k_gain[j * 3 + 0]
                        + ks[i * 3 + 1] * k_gain[j * 3 + 1]
                        + ks[i * 3 + 2] * k_gain[j * 3 + 2];
            double c_ji = ks[j * 3 + 0] * k_gain[i * 3 + 0]
                        + ks[j * 3 + 1] * k_gain[i * 3 + 1]
                        + ks[j * 3 + 2] * k_gain[i * 3 + 2];
            double val = 0.5 * (p_pred[i * 6 + j] + p_pred[j * 6 + i] - c_ij - c_ji);
            st->p[i * 6 + j] = (i == j) ? fmax2(val, 1.0e-12) : val;
        }
    }

    /* 10. Attitude error metric and FNV-1a 64-bit state digest */
    Vec3 att_err = q_log(q_mul(q_conj(st->q_true), st->q));
    st->att_err_sq_sum += vdot(att_err, att_err);
    double tr_p = st->p[0] + st->p[7] + st->p[14] + st->p[21] + st->p[28] + st->p[35];
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->q.w, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->q.x, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->q.y, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->q.z, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->bg.x, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->bg.y, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(st->bg.z, 1.0e7));
    fnv_u32_be(&st->h_hi, &st->h_lo, quant_u32(tr_p, 1.0e8));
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

    UkfState st;
    st.q = q_norm((Quat){0.98, 0.12, -0.09, 0.06});
    st.bg = v3(0.0, 0.0, 0.0);
    for (int i = 0; i < 36; i++) {
        st.p[i] = 0.0;
    }
    for (int i = 0; i < 6; i++) {
        st.p[i * 6 + i] = (i < 3) ? 0.08 : 0.002;
    }
    st.q_true = (Quat){1.0, 0.0, 0.0, 0.0};
    st.bg_true = v3(0.018, -0.014, 0.011);
    st.rng = (Rng){2463534242u, 123456789u, 1442695041u};
    st.chol_ok = 0;
    st.gated_acc = 0;
    st.att_err_sq_sum = 0.0;
    st.nis_sum = 0.0;
    st.h_hi = 3421674724u;
    st.h_lo = 2216829733u;

    for (int step = 0; step < total_steps; step++) {
        ukf_step(&st, step);
    }

    int64_t sigma_props = (int64_t)total_steps * N_SIGMA;
    double rms_rad = sqrt(st.att_err_sq_sum / (double)total_steps);
    int64_t rms_att_mdeg = (int64_t)(rms_rad * RAD_TO_MDEG + 0.5);
    Vec3 b_diff = vsub(st.bg, st.bg_true);
    int64_t bias_err_urad = (int64_t)(sqrt(vdot(b_diff, b_diff)) * 1.0e6 + 0.5);
    int64_t mean_nis_e3 = (int64_t)((st.nis_sum / (double)total_steps) * 1000.0 + 0.5);
    double tr_p = st.p[0] + st.p[7] + st.p[14] + st.p[21] + st.p[28] + st.p[35];
    int64_t trace_p_e6 = (int64_t)(tr_p * 1.0e6 + 0.5);

    printf("signal_kalman_ukf_imu scale=%d steps=%d state_dim=%d sigma_pts=%d dt_ms=5\n",
           scale, total_steps, N_STATE, N_SIGMA);
    printf("result sigma_props=%lld chol_ok=%lld gated_acc=%lld rms_att_mdeg=%lld "
           "bias_err_urad=%lld mean_nis_e3=%lld trace_p_e6=%lld fnv64=%08x%08x\n",
           (long long)sigma_props, (long long)st.chol_ok, (long long)st.gated_acc,
           (long long)rms_att_mdeg, (long long)bias_err_urad, (long long)mean_nis_e3,
           (long long)trace_p_e6, st.h_hi, st.h_lo);
    return 0;
}
