/*
 * 2D Heston Stochastic-Volatility European Option Pricing PDE Solver (C99).
 *
 * Solves the 2D Heston (1993) PDE on a non-uniform graded (S, v) grid (65 x 33)
 * using the 6-stage Craig-Sneyd (1988) ADI finite-difference scheme with
 * Thomas tridiagonal sweeps along S and v:
 *   dU/dtau = 0.5*v*S^2*U_SS + rho*sigma*v*S*U_Sv + 0.5*sigma^2*v*U_vv
 *           + (r - q)*S*U_S + kappa*(theta - v)*U_v - r*U
 *
 * Prices both European Call and Put contracts, verifies Put-Call Parity on the
 * PDE grid, extracts spot Greeks (Delta, Gamma, Vega_v), and emits a 64-bit
 * FNV-1a checksum over both terminal value surfaces.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NS 64
#define NV 32
#define NX (NS + 1)
#define NY (NV + 1)
#define NGRID (NX * NY)
#define BASE_STEPS 40
#define I_SPOT 32

static const double S0 = 100.0;
static const double STRIKE = 100.0;
static const double S_MAX = 400.0;
static const double V0 = 0.04;
static const double V_MAX = 1.0;
static const double T_MAT = 1.0;
static const double RATE = 0.05;
static const double DIV_Q = 0.01;
static const double KAPPA = 2.0;
static const double THETA_V = 0.04;
static const double SIGMA = 0.30;
static const double RHO = -0.70;
static const double ADI_THETA = 0.5;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

typedef struct {
    double s[NX];
    double v[NY];
    double ds_m[NX];
    double ds_c[NX];
    double ds_p[NX];
    double dv_m[NY];
    double dv_c[NY];
    double dv_p[NY];
    double a1_l[NGRID];
    double a1_d[NGRID];
    double a1_u[NGRID];
    double a2_l[NY];
    double a2_d[NY];
    double a2_u[NY];
} HestonGrid;

typedef struct {
    double price;
    double delta;
    double gamma;
    double vega_v;
    double mean_val;
    uint64_t hash;
} OptionRes;

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline double fmax2(double a, double b) {
    return a > b ? a : b;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

/* Deterministic 12-term Horner exp(x) for |x| <= 0.5 (full f64 precision, zero libm). */
static double exp_small(double x) {
    double p = 1.0 / 479001600.0;
    p = 1.0 / 39916800.0 + x * p;
    p = 1.0 / 3628800.0 + x * p;
    p = 1.0 / 362880.0 + x * p;
    p = 1.0 / 40320.0 + x * p;
    p = 1.0 / 5040.0 + x * p;
    p = 1.0 / 720.0 + x * p;
    p = 1.0 / 120.0 + x * p;
    p = 1.0 / 24.0 + x * p;
    p = 1.0 / 6.0 + x * p;
    p = 0.5 + x * p;
    p = 1.0 + x * p;
    return 1.0 + x * p;
}

static void build_grid(HestonGrid *g) {
    for (int i = 0; i < NX; i++) {
        if (i <= I_SPOT) {
            double u = (double)i / (double)I_SPOT;
            double om = 1.0 - u;
            g->s[i] = STRIKE * (1.0 - om * (0.45 + 0.55 * om));
        } else {
            double u = (double)(i - I_SPOT) / (double)(NS - I_SPOT);
            g->s[i] = STRIKE + (S_MAX - STRIKE) * (0.35 * u + 0.65 * u * u);
        }
        g->ds_m[i] = 0.0;
        g->ds_c[i] = 0.0;
        g->ds_p[i] = 0.0;
    }
    for (int j = 0; j < NY; j++) {
        double u = (double)j / (double)NV;
        g->v[j] = V_MAX * (0.20 * u + 0.80 * u * u);
        g->dv_m[j] = 0.0;
        g->dv_c[j] = 0.0;
        g->dv_p[j] = 0.0;
    }
    for (int i = 1; i < NS; i++) {
        double hm = g->s[i] - g->s[i - 1];
        double hp = g->s[i + 1] - g->s[i];
        double hs = hm + hp;
        g->ds_m[i] = (0.0 - hp) / (hm * hs);
        g->ds_c[i] = (hp - hm) / (hm * hp);
        g->ds_p[i] = hm / (hp * hs);
    }
    for (int j = 1; j < NV; j++) {
        double hm = g->v[j] - g->v[j - 1];
        double hp = g->v[j + 1] - g->v[j];
        double hs = hm + hp;
        g->dv_m[j] = (0.0 - hp) / (hm * hs);
        g->dv_c[j] = (hp - hm) / (hm * hp);
        g->dv_p[j] = hm / (hp * hs);
    }
    for (int idx = 0; idx < NGRID; idx++) {
        g->a1_l[idx] = 0.0;
        g->a1_d[idx] = 0.0;
        g->a1_u[idx] = 0.0;
    }
    for (int j = 0; j < NY; j++) {
        double vj = g->v[j];
        for (int i = 1; i < NS; i++) {
            double si = g->s[i];
            double hm = si - g->s[i - 1];
            double hp = g->s[i + 1] - si;
            double hs = hm + hp;
            double d2m = 2.0 / (hm * hs);
            double d2c = -2.0 / (hm * hp);
            double d2p = 2.0 / (hp * hs);
            double diff = 0.5 * vj * si * si;
            double drift = (RATE - DIV_Q) * si;
            double cl = diff * d2m + drift * g->ds_m[i];
            double cd = diff * d2c + drift * g->ds_c[i] - 0.5 * RATE;
            double cu = diff * d2p + drift * g->ds_p[i];
            if (cl < 0.0 || cu < 0.0) {
                if (drift >= 0.0) {
                    cl = diff * d2m;
                    cd = diff * d2c - drift / hp - 0.5 * RATE;
                    cu = diff * d2p + drift / hp;
                } else {
                    cl = diff * d2m - drift / hm;
                    cd = diff * d2c + drift / hm - 0.5 * RATE;
                    cu = diff * d2p;
                }
            }
            int idx = j * NX + i;
            g->a1_l[idx] = cl;
            g->a1_d[idx] = cd;
            g->a1_u[idx] = cu;
        }
    }
    double dv0 = g->v[1] - g->v[0];
    double c0 = (KAPPA * THETA_V) / dv0;
    g->a2_l[0] = 0.0;
    g->a2_d[0] = (0.0 - c0) - 0.5 * RATE;
    g->a2_u[0] = c0;
    for (int j = 1; j < NV; j++) {
        double vj = g->v[j];
        double hm = vj - g->v[j - 1];
        double hp = g->v[j + 1] - vj;
        double hs = hm + hp;
        double d2m = 2.0 / (hm * hs);
        double d2c = -2.0 / (hm * hp);
        double d2p = 2.0 / (hp * hs);
        double diff = 0.5 * SIGMA * SIGMA * vj;
        double drift = KAPPA * (THETA_V - vj);
        double cl = diff * d2m + drift * g->dv_m[j];
        double cd = diff * d2c + drift * g->dv_c[j] - 0.5 * RATE;
        double cu = diff * d2p + drift * g->dv_p[j];
        if (cl < 0.0 || cu < 0.0) {
            if (drift >= 0.0) {
                cl = diff * d2m;
                cd = diff * d2c - drift / hp - 0.5 * RATE;
                cu = diff * d2p + drift / hp;
            } else {
                cl = diff * d2m - drift / hm;
                cd = diff * d2c + drift / hm - 0.5 * RATE;
                cu = diff * d2p;
            }
        }
        g->a2_l[j] = cl;
        g->a2_d[j] = cd;
        g->a2_u[j] = cu;
    }
    g->a2_l[NV] = 0.0;
    g->a2_d[NV] = -0.5 * RATE;
    g->a2_u[NV] = 0.0;
}

static inline double bc_low(int is_call, double disc_r) {
    return is_call ? 0.0 : (STRIKE * disc_r);
}

static inline double bc_high(int is_call, double disc_r, double disc_q) {
    return is_call ? (S_MAX * disc_q - STRIKE * disc_r) : 0.0;
}

static void apply_a0(const HestonGrid *g, const double *u, double *out) {
    for (int idx = 0; idx < NGRID; idx++) {
        out[idx] = 0.0;
    }
    for (int j = 1; j < NV; j++) {
        double dvm = g->dv_m[j];
        double dvc = g->dv_c[j];
        double dvp = g->dv_p[j];
        double coeff_j = RHO * SIGMA * g->v[j];
        int row_m = (j - 1) * NX;
        int row_c = j * NX;
        int row_p = (j + 1) * NX;
        for (int i = 1; i < NS; i++) {
            double uv_m = dvm * u[row_m + i - 1] + dvc * u[row_c + i - 1] + dvp * u[row_p + i - 1];
            double uv_c = dvm * u[row_m + i] + dvc * u[row_c + i] + dvp * u[row_p + i];
            double uv_p = dvm * u[row_m + i + 1] + dvc * u[row_c + i + 1] + dvp * u[row_p + i + 1];
            double mixed = g->ds_m[i] * uv_m + g->ds_c[i] * uv_c + g->ds_p[i] * uv_p;
            out[row_c + i] = coeff_j * g->s[i] * mixed;
        }
    }
}

static void apply_a1(const HestonGrid *g, const double *u, double *out) {
    for (int j = 0; j < NY; j++) {
        int row = j * NX;
        out[row] = 0.0;
        out[row + NS] = 0.0;
        for (int i = 1; i < NS; i++) {
            int idx = row + i;
            out[idx] = g->a1_l[idx] * u[idx - 1]
                     + g->a1_d[idx] * u[idx]
                     + g->a1_u[idx] * u[idx + 1];
        }
    }
}

static void apply_a2(const HestonGrid *g, const double *u, double *out) {
    for (int idx = 0; idx < NGRID; idx++) {
        out[idx] = 0.0;
    }
    for (int i = 1; i < NS; i++) {
        out[i] = g->a2_d[0] * u[i] + g->a2_u[0] * u[NX + i];
        for (int j = 1; j < NV; j++) {
            int idx = j * NX + i;
            out[idx] = g->a2_l[j] * u[idx - NX]
                     + g->a2_d[j] * u[idx]
                     + g->a2_u[j] * u[idx + NX];
        }
        int top = NV * NX + i;
        out[top] = g->a2_d[NV] * u[top];
    }
}

static void solve_s_sweep(
    const HestonGrid *g, const double *rhs, double theta_dt,
    double blo, double bhi, double *out, double *cp, double *dp
) {
    for (int j = 0; j < NY; j++) {
        int row = j * NX;
        out[row] = blo;
        out[row + NS] = bhi;
        for (int i = 1; i < NS; i++) {
            int idx = row + i;
            double sub = (0.0 - theta_dt) * g->a1_l[idx];
            double diag = 1.0 - theta_dt * g->a1_d[idx];
            double sup = (0.0 - theta_dt) * g->a1_u[idx];
            double r = rhs[idx];
            if (i == 1) {
                r = r - sub * blo;
                cp[1] = sup / diag;
                dp[1] = r / diag;
            } else {
                if (i == NS - 1) {
                    r = r - sup * bhi;
                }
                double denom = diag - sub * cp[i - 1];
                cp[i] = sup / denom;
                dp[i] = (r - sub * dp[i - 1]) / denom;
            }
        }
        out[row + NS - 1] = dp[NS - 1];
        for (int i = NS - 2; i >= 1; i--) {
            out[row + i] = dp[i] - cp[i] * out[row + i + 1];
        }
    }
}

static void solve_v_sweep(
    const HestonGrid *g, const double *rhs, double theta_dt,
    double blo, double bhi, double *out, double *cp, double *dp
) {
    for (int j = 0; j < NY; j++) {
        out[j * NX] = blo;
        out[j * NX + NS] = bhi;
    }
    for (int i = 1; i < NS; i++) {
        double d0 = 1.0 - theta_dt * g->a2_d[0];
        double u0 = (0.0 - theta_dt) * g->a2_u[0];
        cp[0] = u0 / d0;
        dp[0] = rhs[i] / d0;
        for (int j = 1; j < NV; j++) {
            double sub = (0.0 - theta_dt) * g->a2_l[j];
            double diag = 1.0 - theta_dt * g->a2_d[j];
            double sup = (0.0 - theta_dt) * g->a2_u[j];
            double denom = diag - sub * cp[j - 1];
            cp[j] = sup / denom;
            dp[j] = (rhs[j * NX + i] - sub * dp[j - 1]) / denom;
        }
        double denom_top = 1.0 + cp[NV - 1];
        dp[NV] = dp[NV - 1] / denom_top;
        out[NV * NX + i] = dp[NV];
        for (int j = NV - 1; j >= 0; j--) {
            out[j * NX + i] = dp[j] - cp[j] * out[(j + 1) * NX + i];
        }
    }
}

static OptionRes price_option(const HestonGrid *g, int steps, int is_call, uint64_t h_in) {
    double *u = (double *)malloc((size_t)NGRID * sizeof(double));
    double *a0u = (double *)malloc((size_t)NGRID * sizeof(double));
    double *a1u = (double *)malloc((size_t)NGRID * sizeof(double));
    double *a2u = (double *)malloc((size_t)NGRID * sizeof(double));
    double *y0 = (double *)malloc((size_t)NGRID * sizeof(double));
    double *y1 = (double *)malloc((size_t)NGRID * sizeof(double));
    double *y2 = (double *)malloc((size_t)NGRID * sizeof(double));
    double *rhs = (double *)malloc((size_t)NGRID * sizeof(double));
    double *a0y2 = (double *)malloc((size_t)NGRID * sizeof(double));
    double cp[NX];
    double dp[NX];

    for (int j = 0; j < NY; j++) {
        for (int i = 0; i < NX; i++) {
            double si = g->s[i];
            double pay = is_call ? fmax2(si - STRIKE, 0.0) : fmax2(STRIKE - si, 0.0);
            u[j * NX + i] = pay;
        }
    }

    double dt = T_MAT / (double)steps;
    double th_dt = ADI_THETA * dt;
    for (int step = 1; step <= steps; step++) {
        double tau = dt * (double)step;
        double disc_r = exp_small((0.0 - RATE) * tau);
        double disc_q = exp_small((0.0 - DIV_Q) * tau);
        double blo = bc_low(is_call, disc_r);
        double bhi = bc_high(is_call, disc_r, disc_q);

        apply_a0(g, u, a0u);
        apply_a1(g, u, a1u);
        apply_a2(g, u, a2u);

        for (int idx = 0; idx < NGRID; idx++) {
            y0[idx] = u[idx] + dt * (a0u[idx] + a1u[idx] + a2u[idx]);
            rhs[idx] = y0[idx] - th_dt * a1u[idx];
        }
        solve_s_sweep(g, rhs, th_dt, blo, bhi, y1, cp, dp);

        for (int idx = 0; idx < NGRID; idx++) {
            rhs[idx] = y1[idx] - th_dt * a2u[idx];
        }
        solve_v_sweep(g, rhs, th_dt, blo, bhi, y2, cp, dp);

        apply_a0(g, y2, a0y2);
        for (int idx = 0; idx < NGRID; idx++) {
            double y0_corr = y0[idx] + 0.5 * dt * (a0y2[idx] - a0u[idx]);
            rhs[idx] = y0_corr - th_dt * a1u[idx];
        }
        solve_s_sweep(g, rhs, th_dt, blo, bhi, y1, cp, dp);

        for (int idx = 0; idx < NGRID; idx++) {
            rhs[idx] = y1[idx] - th_dt * a2u[idx];
        }
        solve_v_sweep(g, rhs, th_dt, blo, bhi, u, cp, dp);
    }

    int j0 = 0;
    for (int j = 0; j < NV; j++) {
        if (g->v[j] <= V0 && V0 <= g->v[j + 1]) {
            j0 = j;
        }
    }
    double dv = g->v[j0 + 1] - g->v[j0];
    double w = (V0 - g->v[j0]) / dv;
    double u_lo = u[j0 * NX + I_SPOT];
    double u_hi = u[(j0 + 1) * NX + I_SPOT];
    double price = u_lo + w * (u_hi - u_lo);

    double um_lo = u[j0 * NX + I_SPOT - 1];
    double um_hi = u[(j0 + 1) * NX + I_SPOT - 1];
    double up_lo = u[j0 * NX + I_SPOT + 1];
    double up_hi = u[(j0 + 1) * NX + I_SPOT + 1];
    double u_m = um_lo + w * (um_hi - um_lo);
    double u_p = up_lo + w * (up_hi - up_lo);

    double hm = g->s[I_SPOT] - g->s[I_SPOT - 1];
    double hp = g->s[I_SPOT + 1] - g->s[I_SPOT];
    double hs = hm + hp;
    double delta = g->ds_m[I_SPOT] * u_m + g->ds_c[I_SPOT] * price + g->ds_p[I_SPOT] * u_p;
    double gamma = (2.0 / (hm * hs)) * u_m + (-2.0 / (hm * hp)) * price + (2.0 / (hp * hs)) * u_p;
    double vega_v = (u_hi - u_lo) / dv;

    double sum_v = 0.0;
    uint64_t h = h_in;
    for (int idx = 0; idx < NGRID; idx++) {
        sum_v += u[idx];
        h = fnv64_step(h, round_i64(u[idx] * SCALE_E6));
    }

    OptionRes res;
    res.price = price;
    res.delta = delta;
    res.gamma = gamma;
    res.vega_v = vega_v;
    res.mean_val = sum_v / (double)NGRID;
    res.hash = h;

    free(u);
    free(a0u);
    free(a1u);
    free(a2u);
    free(y0);
    free(y1);
    free(y2);
    free(rhs);
    free(a0y2);
    return res;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (c - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    HestonGrid *g = (HestonGrid *)malloc(sizeof(HestonGrid));
    if (g == NULL) return 1;
    build_grid(g);

    OptionRes call_r = price_option(g, steps, 1, FNV64_OFFSET);
    OptionRes put_r = price_option(g, steps, 0, call_r.hash);

    double disc_r = exp_small((0.0 - RATE) * T_MAT);
    double disc_q = exp_small((0.0 - DIV_Q) * T_MAT);
    double parity_rhs = S0 * disc_q - STRIKE * disc_r;
    double parity_err = abs_f64((call_r.price - put_r.price) - parity_rhs);

    printf("bench=finance_heston_pde_adi scale=%d grid=%dx%d steps=%d\n",
           scale, NX, NY, steps);
    printf("result call_e6=%lld put_e6=%lld parity_err_e9=%lld "
           "delta_e6=%lld gamma_e6=%lld vega_v_e6=%lld "
           "call_mean_e6=%lld put_mean_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(call_r.price * SCALE_E6),
           (long long)round_i64(put_r.price * SCALE_E6),
           (long long)round_i64(parity_err * SCALE_E9),
           (long long)round_i64(call_r.delta * SCALE_E6),
           (long long)round_i64(call_r.gamma * SCALE_E6),
           (long long)round_i64(call_r.vega_v * SCALE_E6),
           (long long)round_i64(call_r.mean_val * SCALE_E6),
           (long long)round_i64(put_r.mean_val * SCALE_E6),
           (unsigned long long)put_r.hash);

    free(g);
    return 0;
}
