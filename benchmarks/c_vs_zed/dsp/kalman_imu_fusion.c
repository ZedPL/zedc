/*
 * Deterministic 6-DOF Multiplicative Extended Kalman Filter (MEKF)
 * Quaternion IMU Attitude + Gyro-Bias Fusion Benchmark.
 *
 * Processes 65,536 deterministic 200 Hz 6-DOF IMU samples (3-axis gyroscope +
 * 3-axis accelerometer) with:
 *   - 2-substep 400 Hz Rodrigues exponential-map quaternion strapdown propagation
 *   - 6x6 error-state transition Jacobian F and covariance prediction P = F P F^T + Q_d
 *   - Adaptive accelerometer gravity-vector measurement update with Mahalanobis NIS gating
 *   - Numerically stable 6x6 Joseph-form covariance update P = (I-KH) P (I-KH)^T + K R K^T
 *   - Running 64-bit FNV-1a checksum over quantized quaternion + covariance trace
 *
 * Strict IEEE-754 double + hardware sqrt only for 100% bit-exact parity with
 * benchmarks/c_vs_zed/dsp/kalman_imu_fusion.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define N_SAMPLES 65536
#define N_SUB 2
#define DT 0.005
#define SUB_DT 0.0025
#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    double w, x, y, z;
} Quat;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Quat q;
    Vec3 b;
    double p[36];
} EkfState;

typedef struct {
    Quat q_true;
    int64_t seed;
} SimState;

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static double abs_d(double v) {
    return (v < 0.0) ? (0.0 - v) : v;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_D) / TWO_PI_D);
    return x - (double)q * TWO_PI_D;
}

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI_D) ? (PI_D - r) : ((r < 0.0 - HALF_PI_D) ? (0.0 - PI_D - r) : r);
    double u2 = u * u;
    double p1 = 1.0 / 6227020800.0;
    double p2 = (0.0 - 1.0) / 39916800.0 + u2 * p1;
    double p3 = 1.0 / 362880.0 + u2 * p2;
    double p4 = (0.0 - 1.0) / 5040.0 + u2 * p3;
    double p5 = 1.0 / 120.0 + u2 * p4;
    double p6 = (0.0 - 1.0) / 6.0 + u2 * p5;
    return u * (1.0 + u2 * p6);
}

static double cos_a(double x) {
    return sin_a(x + HALF_PI_D);
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t xlo = h.lo ^ (b & 255LL);
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & 4294967295LL;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & 4294967295LL;
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255LL);
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static double lcg_tri(int64_t s1, int64_t s2) {
    double u1 = (double)s1 / 1073741824.0 - 1.0;
    double u2 = (double)s2 / 1073741824.0 - 1.0;
    return 0.5 * (u1 + u2);
}

static Quat quat_norm(Quat q) {
    double n2 = q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z;
    double inv = (n2 > 1.0e-24) ? (1.0 / sqrt(n2)) : 1.0;
    Quat out;
    out.w = q.w * inv;
    out.x = q.x * inv;
    out.y = q.y * inv;
    out.z = q.z * inv;
    if (out.w < 0.0) {
        out.w = 0.0 - out.w;
        out.x = 0.0 - out.x;
        out.y = 0.0 - out.y;
        out.z = 0.0 - out.z;
    }
    return out;
}

static Quat quat_mul(Quat a, Quat b) {
    Quat out;
    out.w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z;
    out.x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y;
    out.y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x;
    out.z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w;
    return out;
}

static Quat quat_exp(Vec3 d) {
    double n2 = d.x * d.x + d.y * d.y + d.z * d.z;
    if (n2 < 1.0e-12) {
        Quat q = {1.0 - 0.125 * n2, 0.5 * d.x, 0.5 * d.y, 0.5 * d.z};
        return quat_norm(q);
    }
    double ang = sqrt(n2);
    double half = 0.5 * ang;
    double sc = sin_a(half) / ang;
    Quat q = {cos_a(half), d.x * sc, d.y * sc, d.z * sc};
    return quat_norm(q);
}

static Vec3 rot_t_z(Quat q) {
    Vec3 g;
    g.x = 2.0 * (q.x * q.z - q.w * q.y);
    g.y = 2.0 * (q.y * q.z + q.w * q.x);
    g.z = q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z;
    return g;
}

static void mat6_mul(const double *a, const double *b, double *c) {
    for (int i = 0; i < 6; i++) {
        int r = i * 6;
        for (int j = 0; j < 6; j++) {
            double s = a[r + 0] * b[0 * 6 + j]
                     + a[r + 1] * b[1 * 6 + j]
                     + a[r + 2] * b[2 * 6 + j]
                     + a[r + 3] * b[3 * 6 + j]
                     + a[r + 4] * b[4 * 6 + j]
                     + a[r + 5] * b[5 * 6 + j];
            c[r + j] = s;
        }
    }
}

static void mat6_mul_bt(const double *a, const double *b, double *c) {
    for (int i = 0; i < 6; i++) {
        int ra = i * 6;
        for (int j = 0; j < 6; j++) {
            int rb = j * 6;
            double s = a[ra + 0] * b[rb + 0]
                     + a[ra + 1] * b[rb + 1]
                     + a[ra + 2] * b[rb + 2]
                     + a[ra + 3] * b[rb + 3]
                     + a[ra + 4] * b[rb + 4]
                     + a[ra + 5] * b[rb + 5];
            c[ra + j] = s;
        }
    }
}

static void mat6_symmetrize(double *m) {
    double tmp[36];
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            tmp[i * 6 + j] = 0.5 * (m[i * 6 + j] + m[j * 6 + i]);
        }
    }
    for (int i = 0; i < 36; i++) {
        m[i] = tmp[i];
    }
}

static void build_f_mat(Vec3 w, double dt, double *f) {
    for (int i = 0; i < 36; i++) {
        f[i] = 0.0;
    }
    for (int i = 0; i < 6; i++) {
        f[i * 6 + i] = 1.0;
    }
    double wx = w.x;
    double wy = w.y;
    double wz = w.z;
    double hdt2 = 0.5 * dt * dt;

    /* Top-left 3x3: I - [w]_x dt + 0.5 [w]_x^2 dt^2 */
    f[0 * 6 + 0] = 1.0 + hdt2 * (0.0 - wy * wy - wz * wz);
    f[0 * 6 + 1] = wz * dt + hdt2 * (wx * wy);
    f[0 * 6 + 2] = 0.0 - wy * dt + hdt2 * (wx * wz);

    f[1 * 6 + 0] = 0.0 - wz * dt + hdt2 * (wx * wy);
    f[1 * 6 + 1] = 1.0 + hdt2 * (0.0 - wx * wx - wz * wz);
    f[1 * 6 + 2] = wx * dt + hdt2 * (wy * wz);

    f[2 * 6 + 0] = wy * dt + hdt2 * (wx * wz);
    f[2 * 6 + 1] = 0.0 - wx * dt + hdt2 * (wy * wz);
    f[2 * 6 + 2] = 1.0 + hdt2 * (0.0 - wx * wx - wy * wy);

    /* Top-right 3x3: -I dt + 0.5 [w]_x dt^2 */
    f[0 * 6 + 3] = 0.0 - dt;
    f[0 * 6 + 4] = 0.0 - hdt2 * wz;
    f[0 * 6 + 5] = hdt2 * wy;

    f[1 * 6 + 3] = hdt2 * wz;
    f[1 * 6 + 4] = 0.0 - dt;
    f[1 * 6 + 5] = 0.0 - hdt2 * wx;

    f[2 * 6 + 3] = 0.0 - hdt2 * wy;
    f[2 * 6 + 4] = hdt2 * wx;
    f[2 * 6 + 5] = 0.0 - dt;
}

static void ekf_predict_sub(EkfState *st, Vec3 w, double dt) {
    Vec3 dth = {w.x * dt, w.y * dt, w.z * dt};
    st->q = quat_norm(quat_mul(st->q, quat_exp(dth)));

    double f[36];
    double fp[36];
    double p_next[36];
    build_f_mat(w, dt, f);
    mat6_mul(f, st->p, fp);
    mat6_mul_bt(fp, f, p_next);

    double q_th = 0.015 * 0.015 * dt;
    double q_bi = 0.0015 * 0.0015 * dt;
    p_next[0] = p_next[0] + q_th;
    p_next[7] = p_next[7] + q_th;
    p_next[14] = p_next[14] + q_th;
    p_next[21] = p_next[21] + q_bi;
    p_next[28] = p_next[28] + q_bi;
    p_next[35] = p_next[35] + q_bi;

    mat6_symmetrize(p_next);
    for (int i = 0; i < 36; i++) {
        st->p[i] = p_next[i];
    }
}

static void ekf_predict(EkfState *st, Vec3 gyro) {
    Vec3 w;
    w.x = gyro.x - st->b.x;
    w.y = gyro.y - st->b.y;
    w.z = gyro.z - st->b.z;
    for (int sub = 0; sub < N_SUB; sub++) {
        ekf_predict_sub(st, w, SUB_DT);
    }
}

static int inv3x3(const double *m, double *inv) {
    double a00 = m[0], a01 = m[1], a02 = m[2];
    double a10 = m[3], a11 = m[4], a12 = m[5];
    double a20 = m[6], a21 = m[7], a22 = m[8];

    double c00 = a11 * a22 - a12 * a21;
    double c01 = a12 * a20 - a10 * a22;
    double c02 = a10 * a21 - a11 * a20;

    double c10 = a02 * a21 - a01 * a22;
    double c11 = a00 * a22 - a02 * a20;
    double c12 = a01 * a20 - a00 * a21;

    double c20 = a01 * a12 - a02 * a11;
    double c21 = a02 * a10 - a00 * a12;
    double c22 = a00 * a11 - a01 * a10;

    double det = a00 * c00 + a01 * c01 + a02 * c02;
    if (abs_d(det) < 1.0e-18) {
        return 0;
    }
    double id = 1.0 / det;
    inv[0] = c00 * id;
    inv[1] = c10 * id;
    inv[2] = c20 * id;
    inv[3] = c01 * id;
    inv[4] = c11 * id;
    inv[5] = c21 * id;
    inv[6] = c02 * id;
    inv[7] = c12 * id;
    inv[8] = c22 * id;
    return 1;
}

static int ekf_update_accel(EkfState *st, Vec3 acc) {
    double an = sqrt(acc.x * acc.x + acc.y * acc.y + acc.z * acc.z);
    if (an < 0.25 || an > 3.5) {
        return 1;
    }
    double inv_an = 1.0 / an;
    Vec3 z = {acc.x * inv_an, acc.y * inv_an, acc.z * inv_an};
    double diff_g = an - 1.0;
    double r_var = 0.0016 * (1.0 + 18.0 * diff_g * diff_g);

    Vec3 h = rot_t_z(st->q);
    double y[3] = {z.x - h.x, z.y - h.y, z.z - h.z};

    /* H (3x6) = [ [h]_x , 0 ] */
    double hm[18];
    for (int i = 0; i < 18; i++) {
        hm[i] = 0.0;
    }
    hm[0 * 6 + 1] = 0.0 - h.z;
    hm[0 * 6 + 2] = h.y;
    hm[1 * 6 + 0] = h.z;
    hm[1 * 6 + 2] = 0.0 - h.x;
    hm[2 * 6 + 0] = 0.0 - h.y;
    hm[2 * 6 + 1] = h.x;

    /* PHt (6x3) = P * H^T */
    double pht[18];
    for (int i = 0; i < 6; i++) {
        int r = i * 6;
        for (int j = 0; j < 3; j++) {
            int hj = j * 6;
            pht[i * 3 + j] = st->p[r + 0] * hm[hj + 0]
                           + st->p[r + 1] * hm[hj + 1]
                           + st->p[r + 2] * hm[hj + 2];
        }
    }

    /* S (3x3) = H * PHt + r_var * I */
    double sm[9];
    for (int i = 0; i < 3; i++) {
        int hi = i * 6;
        for (int j = 0; j < 3; j++) {
            double s = hm[hi + 0] * pht[0 * 3 + j]
                     + hm[hi + 1] * pht[1 * 3 + j]
                     + hm[hi + 2] * pht[2 * 3 + j];
            if (i == j) {
                s = s + r_var;
            }
            sm[i * 3 + j] = s;
        }
    }

    double sinv[9];
    if (!inv3x3(sm, sinv)) {
        return 1;
    }

    /* Mahalanobis NIS gate: y^T S^-1 y */
    double nis0 = y[0] * (sinv[0] * y[0] + sinv[1] * y[1] + sinv[2] * y[2]);
    double nis1 = y[1] * (sinv[3] * y[0] + sinv[4] * y[1] + sinv[5] * y[2]);
    double nis2 = y[2] * (sinv[6] * y[0] + sinv[7] * y[1] + sinv[8] * y[2]);
    double nis = nis0 + nis1 + nis2;
    if (nis > 12.0) {
        return 1;
    }

    /* K (6x3) = PHt * S^-1 */
    double km[18];
    for (int i = 0; i < 6; i++) {
        int r = i * 3;
        for (int j = 0; j < 3; j++) {
            km[r + j] = pht[r + 0] * sinv[0 * 3 + j]
                      + pht[r + 1] * sinv[1 * 3 + j]
                      + pht[r + 2] * sinv[2 * 3 + j];
        }
    }

    /* Error state dx = K * y */
    double dx[6];
    for (int i = 0; i < 6; i++) {
        int r = i * 3;
        dx[i] = km[r + 0] * y[0] + km[r + 1] * y[1] + km[r + 2] * y[2];
    }

    Vec3 dth = {dx[0], dx[1], dx[2]};
    st->q = quat_norm(quat_mul(st->q, quat_exp(dth)));
    st->b.x = st->b.x + dx[3];
    st->b.y = st->b.y + dx[4];
    st->b.z = st->b.z + dx[5];

    /* Joseph form: IKH = I - K * H */
    double ikh[36];
    for (int i = 0; i < 6; i++) {
        int rk = i * 3;
        for (int j = 0; j < 6; j++) {
            double s = km[rk + 0] * hm[0 * 6 + j]
                     + km[rk + 1] * hm[1 * 6 + j]
                     + km[rk + 2] * hm[2 * 6 + j];
            ikh[i * 6 + j] = (i == j ? 1.0 : 0.0) - s;
        }
    }

    double tmp[36];
    double p_new[36];
    mat6_mul(ikh, st->p, tmp);
    mat6_mul_bt(tmp, ikh, p_new);

    for (int i = 0; i < 6; i++) {
        int ri = i * 3;
        for (int j = 0; j < 6; j++) {
            int rj = j * 3;
            double krk = km[ri + 0] * km[rj + 0]
                       + km[ri + 1] * km[rj + 1]
                       + km[ri + 2] * km[rj + 2];
            p_new[i * 6 + j] = p_new[i * 6 + j] + r_var * krk;
        }
    }

    mat6_symmetrize(p_new);
    for (int i = 0; i < 36; i++) {
        st->p[i] = p_new[i];
    }
    return 0;
}

static void print_fixed6(double v) {
    int64_t q = round_i64(v * 1000000.0);
    if (q < 0) {
        printf("-");
        q = 0 - q;
    }
    int64_t whole = q / 1000000LL;
    int64_t frac = q - whole * 1000000LL;
    printf("%lld.%06lld", (long long)whole, (long long)frac);
}

int main(void) {
    EkfState ekf;
    ekf.q.w = 1.0;
    ekf.q.x = 0.0;
    ekf.q.y = 0.0;
    ekf.q.z = 0.0;
    ekf.b.x = 0.0;
    ekf.b.y = 0.0;
    ekf.b.z = 0.0;
    for (int i = 0; i < 36; i++) {
        ekf.p[i] = 0.0;
    }
    ekf.p[0] = 0.15;
    ekf.p[7] = 0.15;
    ekf.p[14] = 0.15;
    ekf.p[21] = 0.01;
    ekf.p[28] = 0.01;
    ekf.p[35] = 0.01;

    SimState sim;
    Quat q0 = {0.96, 0.20, 0.0 - 0.18, 0.08};
    sim.q_true = quat_norm(q0);
    sim.seed = 246813579LL;

    Hash64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;

    int64_t gated = 0;
    double err_ssq = 0.0;

    for (int step = 0; step < N_SAMPLES; step++) {
        double t = (double)step * DT;
        Vec3 w_true;
        w_true.x = 0.45 * sin_a(0.65 * t) + 0.18 * cos_a(1.90 * t);
        w_true.y = 0.38 * cos_a(0.52 * t) - 0.15 * sin_a(1.45 * t);
        w_true.z = 0.25 * sin_a(0.31 * t) + 0.10 * cos_a(0.95 * t);

        Vec3 dth_t = {w_true.x * DT, w_true.y * DT, w_true.z * DT};
        sim.q_true = quat_norm(quat_mul(sim.q_true, quat_exp(dth_t)));

        Vec3 b_true;
        b_true.x = 0.018 + 0.003 * sin_a(0.025 * t);
        b_true.y = 0.0 - 0.014 + 0.0025 * cos_a(0.019 * t);
        b_true.z = 0.009 + 0.002 * sin_a(0.017 * t);

        int64_t s1 = lcg_next(sim.seed);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        int64_t s5 = lcg_next(s4);
        int64_t s6 = lcg_next(s5);
        int64_t s7 = lcg_next(s6);
        int64_t s8 = lcg_next(s7);
        int64_t s9 = lcg_next(s8);
        int64_t s10 = lcg_next(s9);
        int64_t s11 = lcg_next(s10);
        int64_t s12 = lcg_next(s11);
        sim.seed = s12;

        Vec3 gyro;
        gyro.x = w_true.x + b_true.x + 0.008 * lcg_tri(s1, s2);
        gyro.y = w_true.y + b_true.y + 0.008 * lcg_tri(s3, s4);
        gyro.z = w_true.z + b_true.z + 0.008 * lcg_tri(s5, s6);

        Vec3 g_body = rot_t_z(sim.q_true);
        double shock = ((step & 511) < 24) ? 1.0 : 0.0;
        Vec3 acc;
        acc.x = g_body.x + shock * 0.42 * sin_a(5.3 * t) + 0.025 * lcg_tri(s7, s8);
        acc.y = g_body.y - shock * 0.36 * cos_a(4.7 * t) + 0.025 * lcg_tri(s9, s10);
        acc.z = g_body.z + shock * 0.28 * sin_a(6.1 * t) + 0.025 * lcg_tri(s11, s12);

        ekf_predict(&ekf, gyro);
        int was_gated = ekf_update_accel(&ekf, acc);
        if (was_gated) {
            gated = gated + 1;
        }

        Vec3 g_est = rot_t_z(ekf.q);
        double dx = g_est.x - g_body.x;
        double dy = g_est.y - g_body.y;
        double dz = g_est.z - g_body.z;
        err_ssq = err_ssq + dx * dx + dy * dy + dz * dz;

        double tr = ekf.p[0] + ekf.p[7] + ekf.p[14] + ekf.p[21] + ekf.p[28] + ekf.p[35];
        h = fnv64_i64(h, round_i64(ekf.q.w * 1000000.0));
        h = fnv64_i64(h, round_i64(ekf.q.x * 1000000.0));
        h = fnv64_i64(h, round_i64(ekf.q.y * 1000000.0));
        h = fnv64_i64(h, round_i64(ekf.q.z * 1000000.0));
        h = fnv64_i64(h, round_i64(tr * 100000000.0));
    }

    double tr_final = ekf.p[0] + ekf.p[7] + ekf.p[14] + ekf.p[21] + ekf.p[28] + ekf.p[35];
    double err_rms = sqrt(err_ssq / (double)N_SAMPLES);

    printf("kalman_imu_fusion samples=%d gated=%lld q=(", N_SAMPLES, (long long)gated);
    print_fixed6(ekf.q.w);
    printf(",");
    print_fixed6(ekf.q.x);
    printf(",");
    print_fixed6(ekf.q.y);
    printf(",");
    print_fixed6(ekf.q.z);
    printf(") b=(");
    print_fixed6(ekf.b.x);
    printf(",");
    print_fixed6(ekf.b.y);
    printf(",");
    print_fixed6(ekf.b.z);
    printf(") trace=");
    print_fixed6(tr_final);
    printf(" err_rms=");
    print_fixed6(err_rms);
    printf(" fnv64=%08x%08x\n", (unsigned)h.hi, (unsigned)h.lo);
    return 0;
}
