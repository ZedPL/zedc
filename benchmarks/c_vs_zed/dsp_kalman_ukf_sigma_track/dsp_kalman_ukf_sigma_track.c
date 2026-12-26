/*
 * 6-DOF Unscented Kalman Filter (UKF) with Cholesky Square-Root Sigma-Point Generation,
 * Nonlinear 4D Doppler Radar Measurement Update, and Mahalanobis Innovation Checksum (C99 Reference).
 *
 * State vector x in R^6: [px, py, pz, vx, vy, vz] (ENU meters, m/s), 6x6 covariance P.
 * Sigma points: 2*n + 1 = 13 Merwe-scaled points via 6x6 lower-triangular Cholesky L*L^T = (n+lambda)*P.
 * Process model: 3D coordinated-turn kinematics + quadratic aerodynamic drag + vertical oscillation.
 * Measurement model z in R^4: [slant_range, azimuth, elevation, range_rate] with angle wrapping.
 * Innovation update: 4x4 Cholesky S = L_S*L_S^T, exact Mahalanobis NIS d_M^2 = ||L_S^-1 * nu||^2,
 * chi-square outlier gating, and symmetric covariance update P = P_pred - K*S*K^T.
 *
 * Uses identical pure IEEE-754 double polynomial trig/atan2 helpers (zero libm transcendental drift)
 * for bit-exact parity with dsp_kalman_ukf_sigma_track.zed.
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NX 6
#define NZ 4
#define NSIG 13
#define BASE_TRACKS 8
#define STEPS_PER_TRACK 1200

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double QTR_PI = 0.78539816339744830962;
static const double TAN_PI_8 = 0.41421356237309504880;
static const double DT = 0.05;
static const double DRAG_K = 1.2e-5;
static const double UKF_ALPHA = 0.1;
static const double UKF_BETA = 2.0;
static const double GATE_CHI2_4 = 14.860259;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t total_steps;
    int64_t accepted;
    int64_t gated;
    int64_t chol_jitter;
    double pos_err_sq;
    double vel_err_sq;
    double nis_sum;
    double nis_max;
    double trace_sum;
    Hash64 hash;
} TrackStats;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return (double)k > x ? k - 1 : k;
}

static double abs_f64(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (u & 4294967295ULL);
    uint64_t xhi = (uint64_t)h.hi ^ ((u >> 32) & 4294967295ULL);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static double wrap_angle(double a) {
    int64_t q = floor_i64((a + PI_VAL) / TWO_PI);
    return a - (double)q * TWO_PI;
}

static void sin_cos_poly(double x, double *out_s, double *out_c) {
    double r0 = wrap_angle(x);
    double r;
    double cs;
    if (r0 > HALF_PI) {
        r = PI_VAL - r0;
        cs = -1.0;
    } else if (r0 < 0.0 - HALF_PI) {
        r = 0.0 - PI_VAL - r0;
        cs = -1.0;
    } else {
        r = r0;
        cs = 1.0;
    }
    double r2 = r * r;
    double s1 = 1.0 - r2 * (1.0 - r2 / 272.0) / 210.0;
    double s2 = 1.0 - r2 * (1.0 - r2 * s1 / 156.0) / 110.0;
    double s3 = 1.0 - r2 * (1.0 - r2 * s2 / 72.0) / 42.0;
    double s_acc = 1.0 - r2 * (1.0 - r2 * s3 / 20.0) / 6.0;
    double c1 = 1.0 - r2 * (1.0 - r2 / 240.0) / 182.0;
    double c2 = 1.0 - r2 * (1.0 - r2 * c1 / 132.0) / 90.0;
    double c3 = 1.0 - r2 * (1.0 - r2 * c2 / 56.0) / 30.0;
    double c_acc = 1.0 - r2 * (1.0 - r2 * c3 / 12.0) / 2.0;
    *out_s = r * s_acc;
    *out_c = cs * c_acc;
}

static double atan_unit(double u) {
    double u2 = u * u;
    double p = 1.0 / 21.0;
    p = (0.0 - 1.0 / 19.0) + u2 * p;
    p = (1.0 / 17.0) + u2 * p;
    p = (0.0 - 1.0 / 15.0) + u2 * p;
    p = (1.0 / 13.0) + u2 * p;
    p = (0.0 - 1.0 / 11.0) + u2 * p;
    p = (1.0 / 9.0) + u2 * p;
    p = (0.0 - 1.0 / 7.0) + u2 * p;
    p = (1.0 / 5.0) + u2 * p;
    p = (0.0 - 1.0 / 3.0) + u2 * p;
    return u * (1.0 + u2 * p);
}

static double atan_pos(double z) {
    if (z <= TAN_PI_8) {
        return atan_unit(z);
    }
    if (z <= 1.0) {
        return QTR_PI + atan_unit((z - 1.0) / (z + 1.0));
    }
    double inv = 1.0 / z;
    if (inv <= TAN_PI_8) {
        return HALF_PI - atan_unit(inv);
    }
    return QTR_PI - atan_unit((inv - 1.0) / (inv + 1.0));
}

static double atan2_a(double y, double x) {
    double ax = abs_f64(x);
    double ay = abs_f64(y);
    if (ax < 1.0e-15 && ay < 1.0e-15) {
        return 0.0;
    }
    if (ax < 1.0e-15) {
        return y >= 0.0 ? HALF_PI : 0.0 - HALF_PI;
    }
    double base = atan_pos(ay / ax);
    if (x > 0.0) {
        return y >= 0.0 ? base : 0.0 - base;
    }
    return y >= 0.0 ? PI_VAL - base : base - PI_VAL;
}

static double next_gauss(int64_t *rng) {
    double acc = 0.0;
    for (int k = 0; k < 6; ++k) {
        *rng = lcg_next(*rng);
        acc = acc + (double)(*rng) / 2147483648.0;
    }
    return (acc - 3.0) * 1.4142135623730951;
}

static int cholesky_decomp(const double *a, double *l, int n) {
    int jittered = 0;
    for (int i = 0; i < n * n; ++i) {
        l[i] = 0.0;
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            double sum = 0.0;
            for (int k = 0; k < j; ++k) {
                sum = sum + l[i * n + k] * l[j * n + k];
            }
            if (i == j) {
                double d = a[i * n + i] - sum;
                if (d < 1.0e-9) {
                    d = 1.0e-9;
                    jittered = 1;
                }
                l[i * n + j] = sqrt(d);
            } else {
                l[i * n + j] = (a[i * n + j] - sum) / l[j * n + j];
            }
        }
    }
    return jittered;
}

static void process_model(const double *x_in, double *x_out, double omega, double az_cmd) {
    double px = x_in[0];
    double py = x_in[1];
    double pz = x_in[2];
    double vx = x_in[3];
    double vy = x_in[4];
    double vz = x_in[5];

    double wdt = omega * DT;
    double sw = 0.0;
    double cw = 1.0;
    sin_cos_poly(wdt, &sw, &cw);

    double spd = sqrt(vx * vx + vy * vy + vz * vz + 1.0e-6);
    double drag = DRAG_K * spd;

    double nvx = vx * cw - vy * sw - drag * vx * DT;
    double nvy = vx * sw + vy * cw - drag * vy * DT;
    double nvz = vz + (az_cmd - drag * vz) * DT;

    double npx = px + 0.5 * (vx + nvx) * DT;
    double npy = py + 0.5 * (vy + nvy) * DT;
    double npz = pz + 0.5 * (vz + nvz) * DT;

    x_out[0] = npx;
    x_out[1] = npy;
    x_out[2] = npz;
    x_out[3] = nvx;
    x_out[4] = nvy;
    x_out[5] = nvz;
}

static void radar_meas_model(const double *x, double *z) {
    double px = x[0];
    double py = x[1];
    double pz = x[2];
    double vx = x[3];
    double vy = x[4];
    double vz = x[5];

    double rxy2 = px * px + py * py;
    double rxy = sqrt(rxy2 + 1.0e-6);
    double rho = sqrt(rxy2 + pz * pz + 1.0e-6);
    double az = atan2_a(py, px);
    double el = atan2_a(pz, rxy);
    double rdot = (px * vx + py * vy + pz * vz) / rho;

    z[0] = rho;
    z[1] = az;
    z[2] = el;
    z[3] = rdot;
}

static void solve_lower_4(const double *l, const double *b, double *y) {
    for (int i = 0; i < NZ; ++i) {
        double sum = 0.0;
        for (int k = 0; k < i; ++k) {
            sum = sum + l[i * NZ + k] * y[k];
        }
        y[i] = (b[i] - sum) / l[i * NZ + i];
    }
}

static void solve_spd_4(const double *l, const double *b, double *x) {
    double y[NZ];
    solve_lower_4(l, b, y);
    for (int i = NZ - 1; i >= 0; --i) {
        double sum = 0.0;
        for (int k = i + 1; k < NZ; ++k) {
            sum = sum + l[k * NZ + i] * x[k];
        }
        x[i] = (y[i] - sum) / l[i * NZ + i];
    }
}

static void run_single_track(int track_id, TrackStats *st) {
    double lam = UKF_ALPHA * UKF_ALPHA * (double)NX - (double)NX;
    double gamma = sqrt((double)NX + lam);
    double wm0 = lam / ((double)NX + lam);
    double wc0 = wm0 + (1.0 - UKF_ALPHA * UKF_ALPHA + UKF_BETA);
    double wi = 0.5 / ((double)NX + lam);

    int64_t rng = ((int64_t)track_id * 104729LL + 987654321LL) & 2147483647LL;
    double base_ang = (double)track_id * 0.6180339887498949 * TWO_PI;
    double sa = 0.0;
    double ca = 1.0;
    sin_cos_poly(base_ang, &sa, &ca);

    double x_true[NX];
    x_true[0] = (1200.0 + 180.0 * (double)(track_id % 7)) * ca;
    x_true[1] = (1200.0 + 180.0 * (double)(track_id % 7)) * sa;
    x_true[2] = 450.0 + 65.0 * (double)(track_id % 5);
    x_true[3] = (0.0 - 110.0) * sa + 25.0 * ca;
    x_true[4] = 110.0 * ca + 25.0 * sa;
    x_true[5] = 8.0 * (double)((track_id % 3) - 1);

    double x_est[NX];
    for (int i = 0; i < NX; ++i) {
        double err_scale = i < 3 ? 12.0 : 2.5;
        x_est[i] = x_true[i] + next_gauss(&rng) * err_scale;
    }

    double p_mat[NX * NX];
    for (int i = 0; i < NX * NX; ++i) {
        p_mat[i] = 0.0;
    }
    for (int i = 0; i < 3; ++i) {
        p_mat[i * NX + i] = 225.0;
    }
    for (int i = 3; i < NX; ++i) {
        p_mat[i * NX + i] = 16.0;
    }

    double q_diag[NX] = {0.04, 0.04, 0.04, 0.36, 0.36, 0.25};
    double r_diag[NZ] = {9.0, 2.5e-5, 2.5e-5, 0.64};
    double r_std[NZ] = {3.0, 0.005, 0.005, 0.8};

    double l_p[NX * NX];
    double sig_x[NSIG * NX];
    double sig_y[NSIG * NX];
    double sig_z[NSIG * NZ];
    double x_pred[NX];
    double p_pred[NX * NX];
    double z_pred[NZ];
    double s_mat[NZ * NZ];
    double l_s[NZ * NZ];
    double pxz[NX * NZ];
    double k_gain[NX * NZ];

    for (int step = 0; step < STEPS_PER_TRACK; ++step) {
        double t = (double)step * DT;
        double st1 = 0.0;
        double ct1 = 1.0;
        sin_cos_poly(0.18 * t + (double)track_id * 0.3, &st1, &ct1);
        double omega = 0.075 * ct1 + 0.025;
        double az_cmd = 1.8 * st1;

        double x_next_true[NX];
        process_model(x_true, x_next_true, omega, az_cmd);
        for (int i = 0; i < NX; ++i) {
            double p_noise = next_gauss(&rng) * (i < 3 ? 0.08 : 0.22);
            x_true[i] = x_next_true[i] + p_noise;
        }

        double z_meas[NZ];
        radar_meas_model(x_true, z_meas);
        int is_glint = ((step + track_id * 7) % 37) == 36;
        for (int j = 0; j < NZ; ++j) {
            double nval = next_gauss(&rng) * r_std[j];
            if (is_glint) {
                nval = nval + (j == 0 ? 38.0 : (j == 3 ? 11.0 : 0.045));
            }
            z_meas[j] = z_meas[j] + nval;
        }
        z_meas[1] = wrap_angle(z_meas[1]);
        z_meas[2] = wrap_angle(z_meas[2]);

        st->chol_jitter += cholesky_decomp(p_mat, l_p, NX);

        for (int i = 0; i < NX; ++i) {
            sig_x[i] = x_est[i];
        }
        for (int c = 0; c < NX; ++c) {
            for (int r = 0; r < NX; ++r) {
                double delta = gamma * l_p[r * NX + c];
                sig_x[(1 + c) * NX + r] = x_est[r] + delta;
                sig_x[(1 + NX + c) * NX + r] = x_est[r] - delta;
            }
        }

        for (int s = 0; s < NSIG; ++s) {
            process_model(&sig_x[s * NX], &sig_y[s * NX], omega, az_cmd);
        }

        for (int r = 0; r < NX; ++r) {
            double acc = wm0 * sig_y[r];
            for (int s = 1; s < NSIG; ++s) {
                acc = acc + wi * sig_y[s * NX + r];
            }
            x_pred[r] = acc;
        }

        for (int i = 0; i < NX * NX; ++i) {
            p_pred[i] = 0.0;
        }
        for (int i = 0; i < NX; ++i) {
            p_pred[i * NX + i] = q_diag[i];
        }
        for (int s = 0; s < NSIG; ++s) {
            double wc = s == 0 ? wc0 : wi;
            double dx[NX];
            for (int r = 0; r < NX; ++r) {
                dx[r] = sig_y[s * NX + r] - x_pred[r];
            }
            for (int r = 0; r < NX; ++r) {
                for (int c = 0; c < NX; ++c) {
                    p_pred[r * NX + c] = p_pred[r * NX + c] + wc * dx[r] * dx[c];
                }
            }
        }

        for (int s = 0; s < NSIG; ++s) {
            radar_meas_model(&sig_y[s * NX], &sig_z[s * NZ]);
        }

        double az0 = sig_z[1];
        double el0 = sig_z[2];
        double acc_z[NZ];
        acc_z[0] = wm0 * sig_z[0];
        acc_z[1] = 0.0;
        acc_z[2] = 0.0;
        acc_z[3] = wm0 * sig_z[3];
        for (int s = 1; s < NSIG; ++s) {
            acc_z[0] = acc_z[0] + wi * sig_z[s * NZ + 0];
            acc_z[1] = acc_z[1] + wi * wrap_angle(sig_z[s * NZ + 1] - az0);
            acc_z[2] = acc_z[2] + wi * wrap_angle(sig_z[s * NZ + 2] - el0);
            acc_z[3] = acc_z[3] + wi * sig_z[s * NZ + 3];
        }
        z_pred[0] = acc_z[0];
        z_pred[1] = wrap_angle(az0 + acc_z[1]);
        z_pred[2] = wrap_angle(el0 + acc_z[2]);
        z_pred[3] = acc_z[3];

        for (int i = 0; i < NZ * NZ; ++i) {
            s_mat[i] = 0.0;
        }
        for (int i = 0; i < NZ; ++i) {
            s_mat[i * NZ + i] = r_diag[i];
        }
        for (int i = 0; i < NX * NZ; ++i) {
            pxz[i] = 0.0;
        }

        for (int s = 0; s < NSIG; ++s) {
            double wc = s == 0 ? wc0 : wi;
            double dz[NZ];
            dz[0] = sig_z[s * NZ + 0] - z_pred[0];
            dz[1] = wrap_angle(sig_z[s * NZ + 1] - z_pred[1]);
            dz[2] = wrap_angle(sig_z[s * NZ + 2] - z_pred[2]);
            dz[3] = sig_z[s * NZ + 3] - z_pred[3];
            double dx[NX];
            for (int r = 0; r < NX; ++r) {
                dx[r] = sig_y[s * NX + r] - x_pred[r];
            }
            for (int r = 0; r < NZ; ++r) {
                for (int c = 0; c < NZ; ++c) {
                    s_mat[r * NZ + c] = s_mat[r * NZ + c] + wc * dz[r] * dz[c];
                }
            }
            for (int r = 0; r < NX; ++r) {
                for (int c = 0; c < NZ; ++c) {
                    pxz[r * NZ + c] = pxz[r * NZ + c] + wc * dx[r] * dz[c];
                }
            }
        }

        st->chol_jitter += cholesky_decomp(s_mat, l_s, NZ);

        double nu[NZ];
        nu[0] = z_meas[0] - z_pred[0];
        nu[1] = wrap_angle(z_meas[1] - z_pred[1]);
        nu[2] = wrap_angle(z_meas[2] - z_pred[2]);
        nu[3] = z_meas[3] - z_pred[3];

        double whitened[NZ];
        solve_lower_4(l_s, nu, whitened);
        double nis = whitened[0] * whitened[0] + whitened[1] * whitened[1]
            + whitened[2] * whitened[2] + whitened[3] * whitened[3];

        st->total_steps += 1;
        st->nis_sum = st->nis_sum + nis;
        if (nis > st->nis_max) {
            st->nis_max = nis;
        }
        st->hash = fnv_step(st->hash, round_i64(nis * 1.0e6));
        st->hash = fnv_step(st->hash, round_i64(nu[0] * 1.0e4));
        st->hash = fnv_step(st->hash, round_i64(nu[3] * 1.0e4));

        if (nis <= GATE_CHI2_4) {
            st->accepted += 1;
            for (int r = 0; r < NX; ++r) {
                double rhs[NZ];
                double sol[NZ];
                for (int c = 0; c < NZ; ++c) {
                    rhs[c] = pxz[r * NZ + c];
                }
                solve_spd_4(l_s, rhs, sol);
                for (int c = 0; c < NZ; ++c) {
                    k_gain[r * NZ + c] = sol[c];
                }
            }
            for (int r = 0; r < NX; ++r) {
                double corr = 0.0;
                for (int c = 0; c < NZ; ++c) {
                    corr = corr + k_gain[r * NZ + c] * nu[c];
                }
                x_est[r] = x_pred[r] + corr;
            }
            double ks[NX * NZ];
            for (int r = 0; r < NX; ++r) {
                for (int c = 0; c < NZ; ++c) {
                    double acc = 0.0;
                    for (int m = 0; m < NZ; ++m) {
                        acc = acc + k_gain[r * NZ + m] * s_mat[m * NZ + c];
                    }
                    ks[r * NZ + c] = acc;
                }
            }
            double p_raw[NX * NX];
            for (int r = 0; r < NX; ++r) {
                for (int c = 0; c < NX; ++c) {
                    double acc = 0.0;
                    for (int m = 0; m < NZ; ++m) {
                        acc = acc + ks[r * NZ + m] * k_gain[c * NZ + m];
                    }
                    p_raw[r * NX + c] = p_pred[r * NX + c] - acc;
                }
            }
            for (int r = 0; r < NX; ++r) {
                for (int c = 0; c < NX; ++c) {
                    double sym = 0.5 * (p_raw[r * NX + c] + p_raw[c * NX + r]);
                    if (r == c && sym < 1.0e-7) {
                        sym = 1.0e-7;
                    }
                    p_mat[r * NX + c] = sym;
                }
            }
        } else {
            st->gated += 1;
            for (int r = 0; r < NX; ++r) {
                x_est[r] = x_pred[r];
            }
            for (int r = 0; r < NX; ++r) {
                for (int c = 0; c < NX; ++c) {
                    p_mat[r * NX + c] = 0.5 * (p_pred[r * NX + c] + p_pred[c * NX + r]);
                }
            }
        }

        double ep0 = x_est[0] - x_true[0];
        double ep1 = x_est[1] - x_true[1];
        double ep2 = x_est[2] - x_true[2];
        double ev0 = x_est[3] - x_true[3];
        double ev1 = x_est[4] - x_true[4];
        double ev2 = x_est[5] - x_true[5];
        st->pos_err_sq = st->pos_err_sq + ep0 * ep0 + ep1 * ep1 + ep2 * ep2;
        st->vel_err_sq = st->vel_err_sq + ev0 * ev0 + ev1 * ev1 + ev2 * ev2;
    }

    double tr = 0.0;
    for (int i = 0; i < NX; ++i) {
        tr = tr + p_mat[i * NX + i];
        st->hash = fnv_step(st->hash, round_i64(x_est[i] * 1.0e4));
    }
    st->trace_sum = st->trace_sum + tr;
    st->hash = fnv_step(st->hash, round_i64(tr * 1.0e6));
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > 8) {
        scale = 8;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_tracks = BASE_TRACKS * scale;

    TrackStats st;
    st.total_steps = 0;
    st.accepted = 0;
    st.gated = 0;
    st.chol_jitter = 0;
    st.pos_err_sq = 0.0;
    st.vel_err_sq = 0.0;
    st.nis_sum = 0.0;
    st.nis_max = 0.0;
    st.trace_sum = 0.0;
    st.hash = fnv_init();

    for (int t = 0; t < (int)n_tracks; ++t) {
        run_single_track(t, &st);
    }

    double pos_rmse = sqrt(st.pos_err_sq / (double)st.total_steps);
    double vel_rmse = sqrt(st.vel_err_sq / (double)st.total_steps);
    double nis_mean = st.nis_sum / (double)st.total_steps;
    double trace_mean = st.trace_sum / (double)n_tracks;

    int64_t pos_e6 = round_i64(pos_rmse * 1.0e6);
    int64_t vel_e6 = round_i64(vel_rmse * 1.0e6);
    int64_t nis_mean_e6 = round_i64(nis_mean * 1.0e6);
    int64_t nis_max_e6 = round_i64(st.nis_max * 1.0e6);
    int64_t trace_e6 = round_i64(trace_mean * 1.0e6);

    Hash64 hf = fnv_step(st.hash, n_tracks);
    hf = fnv_step(hf, st.total_steps);
    hf = fnv_step(hf, st.accepted);
    hf = fnv_step(hf, st.gated);
    hf = fnv_step(hf, pos_e6);
    hf = fnv_step(hf, vel_e6);
    hf = fnv_step(hf, nis_mean_e6);
    hf = fnv_step(hf, nis_max_e6);
    hf = fnv_step(hf, trace_e6);

    printf(
        "dsp_kalman_ukf_sigma_track scale=%" PRId64 " tracks=%" PRId64 " steps=%" PRId64
        " accepted=%" PRId64 " gated=%" PRId64 " jitter=%" PRId64 " pos_rmse_e6=%" PRId64
        " vel_rmse_e6=%" PRId64 " nis_mean_e6=%" PRId64 " nis_max_e6=%" PRId64
        " trace_e6=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        n_tracks,
        st.total_steps,
        st.accepted,
        st.gated,
        st.chol_jitter,
        pos_e6,
        vel_e6,
        nis_mean_e6,
        nis_max_e6,
        trace_e6,
        hf.hi,
        hf.lo
    );
    return 0;
}
