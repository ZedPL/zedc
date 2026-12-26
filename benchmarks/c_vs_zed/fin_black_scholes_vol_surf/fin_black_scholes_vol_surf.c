/*
 * Implied Volatility Surface Newton/Brent Solver + Crank-Nicolson American Option
 * PDE Finite-Difference Pricer (C99).
 *
 * Performs a deterministic two-stage quantitative finance workload:
 *   1. Calibrates a multi-maturity, multi-strike Black-Scholes-Merton implied
 *      volatility surface across PRNG-perturbed SVI market snapshots using a
 *      safeguarded Hybrid Newton-Raphson + Brent's method root finder, then
 *      evaluates analytical Greeks (Delta, Gamma, Vega, Theta).
 *   2. Interpolates implied volatilities from the calibrated surface and prices
 *      a portfolio of American and European Calls/Puts on a log-spot finite-
 *      difference grid using Rannacher implicit startup + Crank-Nicolson time
 *      stepping, an O(M) tridiagonal Thomas solver, and Projected SOR (PSOR)
 *      early-exercise complementarity sweeps.
 *
 * Uses deterministic split-32 xorshift64 PRNG, range-reduced ln, Cody-Waite exp,
 * Hart/West full-precision normal CDF (zero libm drift), and split-32 64-bit
 * FNV-1a checksums for bit-exact parity with Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_SNAPS 48
#define N_MAT 10
#define N_STRIKE 21
#define SURF_SIZE (N_MAT * N_STRIKE)

#define PDE_M 160
#define PDE_NODES (PDE_M + 1)
#define PDE_N 120
#define PDE_STRIKES 8
#define PDE_MATS 10

static const double S0 = 100.0;
static const double RATE = 0.045;
static const double DIV_Q = 0.015;
static const double INV_SQRT_2PI = 0.3989422804014327;
static const double INV_2P32 = 1.0 / 4294967296.0;

static const double MATS[N_MAT] = {
    0.08, 0.16, 0.25, 0.40, 0.55, 0.75, 1.00, 1.35, 1.75, 2.25
};

static const double PDE_K[PDE_STRIKES] = {
    75.0, 85.0, 92.0, 96.0, 100.0, 105.0, 112.0, 125.0
};

static const uint32_t U32_MASK = 0xffffffffu;
static const uint32_t FNV64_OFF_HI = 3421674724u;
static const uint32_t FNV64_OFF_LO = 2216829733u;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Split;

typedef struct {
    double price;
    double delta;
    double gamma;
    double vega;
    double theta;
} BsOut;

typedef struct {
    double vol;
    double err;
    int64_t newton_steps;
    int64_t brent_steps;
    int64_t bisect_steps;
    int64_t converged;
} IvOut;

typedef struct {
    double price;
    double delta;
    double gamma;
    double theta;
    double ex_bound;
} PdeOut;

typedef struct {
    double v[PDE_NODES];
    double v_prev[PDE_NODES];
    double payoff[PDE_NODES];
    double rhs[PDE_NODES];
    double c_prime[PDE_NODES];
    double d_prime[PDE_NODES];
} PdeBufs;

typedef struct {
    int64_t atm_vol_e6;
    int64_t skew_e6;
    int64_t max_iv_err_e9;
    int64_t am_put_e6;
    int64_t eu_put_e6;
    int64_t am_call_e6;
    int64_t eu_call_e6;
    int64_t ee_prem_e6;
    int64_t pde_delta_e6;
    int64_t pde_gamma_e6;
    int64_t pde_theta_e6;
    int64_t ex_bound_e6;
    int64_t newton_steps;
    int64_t brent_steps;
    int64_t bisect_steps;
    int64_t iv_solves;
    int64_t pde_solves;
    U64Split surf_h;
    U64Split pde_h;
} BenchSummary;

static inline uint32_t fnv_next_lo(uint32_t lo, uint32_t b) {
    uint64_t xlo = (uint64_t)(lo ^ (b & 255u));
    return (uint32_t)((xlo * 435u) & U32_MASK);
}

static inline uint32_t fnv_next_hi(uint32_t hi, uint32_t lo, uint32_t b) {
    uint64_t xlo = (uint64_t)(lo ^ (b & 255u));
    uint64_t carry = (xlo * 435u) >> 32;
    uint64_t sh_hi = (xlo & 0xffffffu) * 256u;
    return (uint32_t)(((uint64_t)hi * 435u + carry + sh_hi) & U32_MASK);
}

static inline U64Split fnv_u32(U64Split h, uint32_t v) {
    uint32_t b0 = v & 255u;
    uint32_t h1 = fnv_next_hi(h.hi, h.lo, b0);
    uint32_t l1 = fnv_next_lo(h.lo, b0);
    uint32_t b1 = (v >> 8) & 255u;
    uint32_t h2 = fnv_next_hi(h1, l1, b1);
    uint32_t l2 = fnv_next_lo(l1, b1);
    uint32_t b2 = (v >> 16) & 255u;
    uint32_t h3 = fnv_next_hi(h2, l2, b2);
    uint32_t l3 = fnv_next_lo(l2, b2);
    uint32_t b3 = (v >> 24) & 255u;
    U64Split out;
    out.hi = fnv_next_hi(h3, l3, b3);
    out.lo = fnv_next_lo(l3, b3);
    return out;
}

static inline U64Split xorshift64_next(U64Split s) {
    uint64_t x = ((uint64_t)s.hi << 32) | (uint64_t)s.lo;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    U64Split out;
    out.hi = (uint32_t)(x >> 32);
    out.lo = (uint32_t)(x & U32_MASK);
    return out;
}

static double det_abs(double x) {
    return (x < 0.0) ? -x : x;
}

static double det_max(double a, double b) {
    return (a > b) ? a : b;
}

static double det_min(double a, double b) {
    return (a < b) ? a : b;
}

static double det_ln(double x) {
    double m = x;
    int64_t k = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        k += 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        k -= 1;
    }
    double s = (m - 1.0) / (m + 1.0);
    double s2 = s * s;
    double p0 = 1.0 / 15.0;
    double p1 = 1.0 / 13.0 + s2 * p0;
    double p2 = 1.0 / 11.0 + s2 * p1;
    double p3 = 1.0 / 9.0 + s2 * p2;
    double p4 = 1.0 / 7.0 + s2 * p3;
    double p5 = 1.0 / 5.0 + s2 * p4;
    double p6 = 1.0 / 3.0 + s2 * p5;
    double p7 = 1.0 + s2 * p6;
    return 2.0 * s * p7 + (double)k * 0.6931471805599453;
}

static double det_exp(double x) {
    if (x < -700.0) {
        return 0.0;
    }
    if (x > 700.0) {
        return 1.0e304;
    }
    double inv_ln2 = 1.4426950408889634;
    double ln2_hi = 0.6931471805599453;
    double ln2_lo = 2.3190468138462996e-17;
    double shift = (x >= 0.0) ? 0.5 : -0.5;
    int64_t k = (int64_t)(x * inv_ln2 + shift);
    double dk = (double)k;
    double r = x - dk * ln2_hi - dk * ln2_lo;
    double p0 = 1.0 / 39916800.0;
    double p1 = 1.0 / 3628800.0 + r * p0;
    double p2 = 1.0 / 362880.0 + r * p1;
    double p3 = 1.0 / 40320.0 + r * p2;
    double p4 = 1.0 / 5040.0 + r * p3;
    double p5 = 1.0 / 720.0 + r * p4;
    double p6 = 1.0 / 120.0 + r * p5;
    double p7 = 1.0 / 24.0 + r * p6;
    double p8 = 1.0 / 6.0 + r * p7;
    double p9 = 0.5 + r * p8;
    double p10 = 1.0 + r * p9;
    double p11 = 1.0 + r * p10;
    double p = p11;
    int64_t rem = k;
    while (rem > 0) {
        p = p * 2.0;
        rem -= 1;
    }
    while (rem < 0) {
        p = p * 0.5;
        rem += 1;
    }
    return p;
}

static double det_norm_pdf(double x) {
    return INV_SQRT_2PI * det_exp(-0.5 * x * x);
}

static double det_norm_cdf(double x) {
    double z = det_abs(x);
    double c = 0.0;
    if (z <= 37.0) {
        double ev = det_exp(-0.5 * z * z);
        if (z < 7.071067811865475) {
            double b1 = 3.526249659989109e-02 * z + 0.7003830644436881;
            double b2 = b1 * z + 6.37396220353165;
            double b3 = b2 * z + 33.912866078383;
            double b4 = b3 * z + 112.0792914978709;
            double b5 = b4 * z + 221.2135961699311;
            double b6 = b5 * z + 220.2068679123761;
            double num = ev * b6;
            double d1 = 8.838834764831844e-02 * z + 1.755667163182642;
            double d2 = d1 * z + 16.06417757920695;
            double d3 = d2 * z + 86.78073220294608;
            double d4 = d3 * z + 296.5642487796737;
            double d5 = d4 * z + 637.3336333788311;
            double d6 = d5 * z + 793.8265125199484;
            double d7 = d6 * z + 440.4137358247522;
            c = num / d7;
        } else {
            double r1 = z + 0.65;
            double r2 = z + 4.0 / r1;
            double r3 = z + 3.0 / r2;
            double r4 = z + 2.0 / r3;
            double r5 = z + 1.0 / r4;
            c = ev / (r5 * 2.506628274631001);
        }
    }
    return (x > 0.0) ? (1.0 - c) : c;
}

static BsOut bs_eval(
    double spot,
    double strike,
    double rate,
    double div_q,
    double ttm,
    double vol,
    int64_t is_call
) {
    double sqrt_t = sqrt(ttm);
    double vs = vol * sqrt_t;
    double d1 = (det_ln(spot / strike) + (rate - div_q + 0.5 * vol * vol) * ttm) / vs;
    double d2 = d1 - vs;
    double df_r = det_exp(-rate * ttm);
    double df_q = det_exp(-div_q * ttm);
    double nd1 = det_norm_cdf(d1);
    double nd2 = det_norm_cdf(d2);
    double pdf1 = det_norm_pdf(d1);
    double vega = spot * df_q * pdf1 * sqrt_t;
    double gamma = (df_q * pdf1) / (spot * vs);
    double common_th = -(spot * df_q * pdf1 * vol) / (2.0 * sqrt_t);
    BsOut out;
    if (is_call != 0) {
        out.price = spot * df_q * nd1 - strike * df_r * nd2;
        out.delta = df_q * nd1;
        out.theta = common_th + div_q * spot * df_q * nd1 - rate * strike * df_r * nd2;
    } else {
        double nmd1 = det_norm_cdf(-d1);
        double nmd2 = det_norm_cdf(-d2);
        out.price = strike * df_r * nmd2 - spot * df_q * nmd1;
        out.delta = df_q * (nd1 - 1.0);
        out.theta = common_th - div_q * spot * df_q * nmd1 + rate * strike * df_r * nmd2;
    }
    out.gamma = gamma;
    out.vega = vega;
    return out;
}

static double svi_true_vol(double log_m, double ttm, double shift_a, double shift_rho) {
    double a = 0.018 + 0.014 * ttm + shift_a;
    double b = 0.14 / (1.0 + 0.35 * ttm);
    double rho = -0.58 + shift_rho;
    double m = -0.02 + 0.015 * ttm;
    double sig = 0.18 + 0.04 * sqrt(ttm);
    double dm = log_m - m;
    double total_var = a + b * (rho * dm + sqrt(dm * dm + sig * sig));
    double tv = det_max(total_var, 0.0025);
    return sqrt(tv);
}

static IvOut solve_iv_newton_brent(
    double spot,
    double strike,
    double rate,
    double div_q,
    double ttm,
    double mkt_price,
    int64_t is_call
) {
    double lo = 0.005;
    double hi = 4.0;
    BsOut blo = bs_eval(spot, strike, rate, div_q, ttm, lo, is_call);
    BsOut bhi = bs_eval(spot, strike, rate, div_q, ttm, hi, is_call);
    double flo = blo.price - mkt_price;
    double fhi = bhi.price - mkt_price;

    double fwd = spot * det_exp((rate - div_q) * ttm);
    double lk = det_abs(det_ln(fwd / strike));
    double guess = sqrt(2.0 * lk / ttm);
    if (guess < 0.12) {
        guess = 0.24;
    }
    if (guess > 1.8) {
        guess = 1.8;
    }
    BsOut bg = bs_eval(spot, strike, rate, div_q, ttm, guess, is_call);
    double fg = bg.price - mkt_price;

    double a = lo;
    double fa = flo;
    double b = hi;
    double fb = fhi;
    if (fg * flo <= 0.0) {
        a = lo;
        fa = flo;
        b = guess;
        fb = fg;
    } else {
        a = hi;
        fa = fhi;
        b = guess;
        fb = fg;
    }
    if (det_abs(fa) < det_abs(fb)) {
        double ta = a;
        double tfa = fa;
        a = b;
        fa = fb;
        b = ta;
        fb = tfa;
    }

    double c = a;
    double fc = fa;
    double d = b - a;
    double e = d;
    int64_t newton_steps = 0;
    int64_t brent_steps = 0;
    int64_t bisect_steps = 0;
    int64_t converged = 0;

    for (int64_t it = 0; it < 64; it += 1) {
        double xm = 0.5 * (a - b);
        double tol = 1.0e-11;
        if (det_abs(fb) <= 1.0e-12 || det_abs(xm) <= tol) {
            converged = 1;
            break;
        }
        BsOut cur = bs_eval(spot, strike, rate, div_q, ttm, b, is_call);
        double vega = cur.vega;
        double br_lo = det_min(a, b);
        double br_hi = det_max(a, b);
        double step_s = b + xm;
        int64_t kind = 2;

        if (vega > 1.0e-5) {
            double s_nr = b - fb / vega;
            if (s_nr > br_lo && s_nr < br_hi) {
                step_s = s_nr;
                kind = 0;
            }
        }

        if (kind == 2) {
            if (det_abs(e) >= tol && det_abs(fc) > det_abs(fb)) {
                double s_b = b + xm;
                if (a == c) {
                    double r_sec = fb / fc;
                    double q_sec = 1.0 - r_sec;
                    if (det_abs(q_sec) > 1.0e-15) {
                        s_b = b - fb * (b - c) / (fb - fc);
                    }
                } else {
                    double q_i = fc / fa;
                    double r_i = fb / fa;
                    double s_i = fb / fc;
                    double p_i = s_i * (2.0 * xm * q_i * (q_i - r_i) - (b - c) * (r_i - 1.0));
                    double denom_i = (q_i - 1.0) * (r_i - 1.0) * (s_i - 1.0);
                    if (det_abs(denom_i) > 1.0e-15) {
                        s_b = b + p_i / denom_i;
                    }
                }
                double bound1 = (3.0 * a + b) * 0.25;
                double lo_b = det_min(bound1, b);
                double hi_b = det_max(bound1, b);
                double step_b = det_abs(s_b - b);
                if (s_b > lo_b && s_b < hi_b && step_b < 0.5 * det_abs(e)) {
                    step_s = s_b;
                    kind = 1;
                }
            }
        }

        if (kind == 0) {
            newton_steps += 1;
        } else if (kind == 1) {
            brent_steps += 1;
        } else {
            bisect_steps += 1;
            step_s = b + xm;
        }

        e = d;
        d = step_s - b;
        c = b;
        fc = fb;
        BsOut nxt = bs_eval(spot, strike, rate, div_q, ttm, step_s, is_call);
        double fs = nxt.price - mkt_price;
        if (fa * fs <= 0.0) {
            b = step_s;
            fb = fs;
        } else {
            a = step_s;
            fa = fs;
        }
        if (det_abs(fa) < det_abs(fb)) {
            double ta = a;
            double tfa = fa;
            a = b;
            fa = fb;
            b = ta;
            fb = tfa;
        }
    }

    IvOut out;
    out.vol = b;
    out.err = det_abs(fb);
    out.newton_steps = newton_steps;
    out.brent_steps = brent_steps;
    out.bisect_steps = bisect_steps;
    out.converged = converged;
    return out;
}

static double interp_vol_surface(const double *surf, double ttm, double strike) {
    int64_t ti = 0;
    while (ti < N_MAT - 2 && MATS[ti + 1] < ttm) {
        ti += 1;
    }
    double t0 = MATS[ti];
    double t1 = MATS[ti + 1];
    double wt = (ttm - t0) / (t1 - t0);
    if (wt < 0.0) {
        wt = 0.0;
    }
    if (wt > 1.0) {
        wt = 1.0;
    }
    double kf = (strike - 60.0) * 0.25;
    int64_t ki = (int64_t)kf;
    if (ki < 0) {
        ki = 0;
    }
    if (ki > N_STRIKE - 2) {
        ki = N_STRIKE - 2;
    }
    double wk = kf - (double)ki;
    if (wk < 0.0) {
        wk = 0.0;
    }
    if (wk > 1.0) {
        wk = 1.0;
    }
    double v00 = surf[ti * N_STRIKE + ki];
    double v01 = surf[ti * N_STRIKE + ki + 1];
    double v10 = surf[(ti + 1) * N_STRIKE + ki];
    double v11 = surf[(ti + 1) * N_STRIKE + ki + 1];
    double v0 = v00 + wk * (v01 - v00);
    double v1 = v10 + wk * (v11 - v10);
    return v0 + wt * (v1 - v0);
}

static void thomas_solve(
    PdeBufs *bufs,
    double a_sub,
    double a_diag,
    double a_sup,
    double bc_lo,
    double bc_hi
) {
    bufs->v[0] = bc_lo;
    bufs->v[PDE_M] = bc_hi;

    double inv_b1 = 1.0 / a_diag;
    bufs->c_prime[1] = a_sup * inv_b1;
    bufs->d_prime[1] = bufs->rhs[1] * inv_b1;

    for (int64_t j = 2; j < PDE_M; j += 1) {
        double denom = a_diag - a_sub * bufs->c_prime[j - 1];
        double inv_d = 1.0 / denom;
        bufs->c_prime[j] = a_sup * inv_d;
        bufs->d_prime[j] = (bufs->rhs[j] - a_sub * bufs->d_prime[j - 1]) * inv_d;
    }

    bufs->v[PDE_M - 1] = bufs->d_prime[PDE_M - 1];
    for (int64_t j = PDE_M - 2; j >= 1; j -= 1) {
        bufs->v[j] = bufs->d_prime[j] - bufs->c_prime[j] * bufs->v[j + 1];
    }
}

static void pde_step(
    PdeBufs *bufs,
    double alpha,
    double beta,
    double gamma_c,
    double dt_step,
    double theta_s,
    double bc_lo,
    double bc_hi,
    int64_t is_american
) {
    double a_sub = -theta_s * dt_step * alpha;
    double a_diag = 1.0 - theta_s * dt_step * beta;
    double a_sup = -theta_s * dt_step * gamma_c;

    double r_sub = (1.0 - theta_s) * dt_step * alpha;
    double r_diag = 1.0 + (1.0 - theta_s) * dt_step * beta;
    double r_sup = (1.0 - theta_s) * dt_step * gamma_c;

    for (int64_t j = 0; j < PDE_NODES; j += 1) {
        bufs->v_prev[j] = bufs->v[j];
    }

    for (int64_t j = 1; j < PDE_M; j += 1) {
        double val = r_sub * bufs->v_prev[j - 1]
            + r_diag * bufs->v_prev[j]
            + r_sup * bufs->v_prev[j + 1];
        if (j == 1) {
            val = val - a_sub * bc_lo;
        }
        if (j == PDE_M - 1) {
            val = val - a_sup * bc_hi;
        }
        bufs->rhs[j] = val;
    }

    thomas_solve(bufs, a_sub, a_diag, a_sup, bc_lo, bc_hi);

    if (is_american != 0) {
        for (int64_t j = 1; j < PDE_M; j += 1) {
            if (bufs->v[j] < bufs->payoff[j]) {
                bufs->v[j] = bufs->payoff[j];
            }
        }
        double omega = 1.15;
        double inv_diag = 1.0 / a_diag;
        for (int64_t sw = 0; sw < 3; sw += 1) {
            for (int64_t j = 1; j < PDE_M; j += 1) {
                double gs = (bufs->rhs[j]
                    - a_sub * bufs->v[j - 1]
                    - a_sup * bufs->v[j + 1]) * inv_diag;
                double cand = bufs->v[j] + omega * (gs - bufs->v[j]);
                bufs->v[j] = det_max(bufs->payoff[j], cand);
            }
        }
    }
}

static PdeOut price_pde_cn(
    PdeBufs *bufs,
    double spot,
    double strike,
    double rate,
    double div_q,
    double ttm,
    double vol,
    int64_t is_call,
    int64_t is_american
) {
    double sqrt_t = sqrt(ttm);
    double x0 = det_ln(spot / strike);
    double span_x = det_max(4.5 * vol * sqrt_t, det_abs(x0) + 1.5 * vol * sqrt_t + 0.35);
    double x_min = -span_x;
    double dx = (2.0 * span_x) / (double)PDE_M;

    for (int64_t j = 0; j < PDE_NODES; j += 1) {
        double xj = x_min + (double)j * dx;
        double sj = strike * det_exp(xj);
        double pay = (is_call != 0) ? det_max(sj - strike, 0.0) : det_max(strike - sj, 0.0);
        bufs->payoff[j] = pay;
        bufs->v[j] = pay;
        bufs->v_prev[j] = pay;
    }

    double sig2 = vol * vol;
    double mu = rate - div_q - 0.5 * sig2;
    double inv_dx = 1.0 / dx;
    double inv_dx2 = inv_dx * inv_dx;
    double alpha = 0.5 * sig2 * inv_dx2 - 0.5 * mu * inv_dx;
    double beta = -sig2 * inv_dx2 - rate;
    double gamma_c = 0.5 * sig2 * inv_dx2 + 0.5 * mu * inv_dx;

    double dt = ttm / (double)PDE_N;
    double s_min = strike * det_exp(x_min);
    double s_max = strike * det_exp(span_x);

    double tau = 0.0;
    for (int64_t rstep = 0; rstep < 4; rstep += 1) {
        double hdt = 0.5 * dt;
        tau = tau + hdt;
        double df_r = det_exp(-rate * tau);
        double df_q = det_exp(-div_q * tau);
        double bc_lo = 0.0;
        double bc_hi = 0.0;
        if (is_call != 0) {
            bc_hi = (is_american != 0)
                ? det_max(s_max - strike, 0.0)
                : det_max(s_max * df_q - strike * df_r, 0.0);
        } else {
            bc_lo = (is_american != 0)
                ? det_max(strike - s_min, 0.0)
                : det_max(strike * df_r - s_min * df_q, 0.0);
        }
        pde_step(bufs, alpha, beta, gamma_c, hdt, 1.0, bc_lo, bc_hi, is_american);
    }

    for (int64_t step = 2; step < PDE_N; step += 1) {
        tau = tau + dt;
        double df_r = det_exp(-rate * tau);
        double df_q = det_exp(-div_q * tau);
        double bc_lo = 0.0;
        double bc_hi = 0.0;
        if (is_call != 0) {
            bc_hi = (is_american != 0)
                ? det_max(s_max - strike, 0.0)
                : det_max(s_max * df_q - strike * df_r, 0.0);
        } else {
            bc_lo = (is_american != 0)
                ? det_max(strike - s_min, 0.0)
                : det_max(strike * df_r - s_min * df_q, 0.0);
        }
        pde_step(bufs, alpha, beta, gamma_c, dt, 0.5, bc_lo, bc_hi, is_american);
    }

    double idx_f = (x0 - x_min) * inv_dx;
    int64_t ic = (int64_t)(idx_f + 0.5);
    if (ic < 2) {
        ic = 2;
    }
    if (ic > PDE_M - 2) {
        ic = PDE_M - 2;
    }
    double u = idx_f - (double)ic;
    double vm = bufs->v[ic - 1];
    double v0 = bufs->v[ic];
    double vp = bufs->v[ic + 1];
    double price = 0.5 * u * (u - 1.0) * vm + (1.0 - u * u) * v0 + 0.5 * u * (u + 1.0) * vp;

    double dv_dx = ((u - 0.5) * vm - 2.0 * u * v0 + (u + 0.5) * vp) * inv_dx;
    double d2v_dx2 = (vm - 2.0 * v0 + vp) * inv_dx2;
    double delta = dv_dx / spot;
    double gamma_v = (d2v_dx2 - dv_dx) / (spot * spot);

    double pm = bufs->v_prev[ic - 1];
    double p0 = bufs->v_prev[ic];
    double pp = bufs->v_prev[ic + 1];
    double price_prev = 0.5 * u * (u - 1.0) * pm + (1.0 - u * u) * p0 + 0.5 * u * (u + 1.0) * pp;
    double theta_v = -(price - price_prev) / dt;

    double ex_bound = 0.0;
    if (is_american != 0) {
        if (is_call == 0) {
            int64_t ej = 0;
            for (int64_t j = 1; j < PDE_M; j += 1) {
                if (bufs->payoff[j] > 0.0 && bufs->v[j] <= bufs->payoff[j] + 1.0e-7) {
                    ej = j;
                }
            }
            if (ej > 0) {
                ex_bound = strike * det_exp(x_min + (double)ej * dx);
            }
        } else {
            int64_t ej = PDE_M;
            for (int64_t j = PDE_M - 1; j >= 1; j -= 1) {
                if (bufs->payoff[j] > 0.0 && bufs->v[j] <= bufs->payoff[j] + 1.0e-7) {
                    ej = j;
                }
            }
            if (ej < PDE_M) {
                ex_bound = strike * det_exp(x_min + (double)ej * dx);
            }
        }
    }

    PdeOut out;
    out.price = price;
    out.delta = delta;
    out.gamma = gamma_v;
    out.theta = theta_v;
    out.ex_bound = ex_bound;
    return out;
}

static int64_t round_signed_e6(double x) {
    double s = x * 1000000.0;
    return (s >= 0.0) ? (int64_t)(s + 0.5) : (int64_t)(s - 0.5);
}

static int64_t round_signed_e9(double x) {
    double s = x * 1000000000.0;
    return (s >= 0.0) ? (int64_t)(s + 0.5) : (int64_t)(s - 0.5);
}

static uint32_t quant_hash_e4(double x) {
    double s = x * 10000.0;
    int64_t q = (s >= 0.0) ? (int64_t)(s + 0.5) : (int64_t)(s - 0.5);
    return (uint32_t)((q + 2147483648LL) & 0xffffffffLL);
}

static BenchSummary run_bench(int64_t scale) {
    int64_t n_snaps = scale * BASE_SNAPS;
    U64Split rng = { 0x9e3779b9u, 0x85ebca6bu };
    U64Split surf_h = { FNV64_OFF_HI, FNV64_OFF_LO };
    U64Split pde_h = { FNV64_OFF_HI, FNV64_OFF_LO };

    double last_surf[SURF_SIZE];
    for (int64_t i = 0; i < SURF_SIZE; i += 1) {
        last_surf[i] = 0.25;
    }

    double sum_atm_vol = 0.0;
    double sum_skew = 0.0;
    double max_iv_err = 0.0;
    int64_t total_newton = 0;
    int64_t total_brent = 0;
    int64_t total_bisect = 0;
    int64_t iv_solves = 0;

    for (int64_t snap = 0; snap < n_snaps; snap += 1) {
        rng = xorshift64_next(rng);
        double u1 = (double)rng.lo * INV_2P32 - 0.5;
        double u2 = (double)rng.hi * INV_2P32 - 0.5;
        double shift_a = u1 * 0.012;
        double shift_rho = u2 * 0.14;

        for (int64_t ti = 0; ti < N_MAT; ti += 1) {
            double ttm = MATS[ti];
            double fwd = S0 * det_exp((RATE - DIV_Q) * ttm);
            for (int64_t ki = 0; ki < N_STRIKE; ki += 1) {
                double strike = 60.0 + 4.0 * (double)ki;
                double log_m = det_ln(strike / fwd);
                rng = xorshift64_next(rng);
                double micro = ((double)rng.lo * INV_2P32 - 0.5) * 0.004;
                double true_v = svi_true_vol(log_m, ttm, shift_a, shift_rho) + micro;
                if (true_v < 0.05) {
                    true_v = 0.05;
                }
                int64_t is_call = (strike >= fwd) ? 1 : 0;
                BsOut mkt = bs_eval(S0, strike, RATE, DIV_Q, ttm, true_v, is_call);
                IvOut iv = solve_iv_newton_brent(S0, strike, RATE, DIV_Q, ttm, mkt.price, is_call);
                BsOut rec = bs_eval(S0, strike, RATE, DIV_Q, ttm, iv.vol, is_call);

                last_surf[ti * N_STRIKE + ki] = iv.vol;
                total_newton += iv.newton_steps;
                total_brent += iv.brent_steps;
                total_bisect += iv.bisect_steps;
                iv_solves += 1;
                if (iv.err > max_iv_err) {
                    max_iv_err = iv.err;
                }
                surf_h = fnv_u32(surf_h, quant_hash_e4(iv.vol));
                surf_h = fnv_u32(surf_h, quant_hash_e4(rec.delta));
                surf_h = fnv_u32(surf_h, quant_hash_e4(rec.vega));
            }
            double v_atm = last_surf[ti * N_STRIKE + 10];
            double v_dn = last_surf[ti * N_STRIKE + 5];
            double v_up = last_surf[ti * N_STRIKE + 15];
            sum_atm_vol += v_atm;
            sum_skew += (v_dn - v_up);
        }
    }

    PdeBufs bufs;
    double sum_am_put = 0.0;
    double sum_eu_put = 0.0;
    double sum_am_call = 0.0;
    double sum_eu_call = 0.0;
    double sum_ee_prem = 0.0;
    double sum_delta = 0.0;
    double sum_gamma = 0.0;
    double sum_theta = 0.0;
    double sum_ex_bound = 0.0;
    int64_t pde_solves = 0;

    for (int64_t rep = 0; rep < scale; rep += 1) {
        double rep_bump = (double)rep * 0.002;
        for (int64_t mi = 0; mi < PDE_MATS; mi += 1) {
            double ttm = MATS[mi];
            for (int64_t ki = 0; ki < PDE_STRIKES; ki += 1) {
                double strike = PDE_K[ki];
                double vol = interp_vol_surface(last_surf, ttm, strike) + rep_bump;
                PdeOut ap = price_pde_cn(&bufs, S0, strike, RATE, DIV_Q, ttm, vol, 0, 1);
                PdeOut ep = price_pde_cn(&bufs, S0, strike, RATE, DIV_Q, ttm, vol, 0, 0);
                PdeOut ac = price_pde_cn(&bufs, S0, strike, RATE, DIV_Q + 0.025, ttm, vol, 1, 1);
                PdeOut ec = price_pde_cn(&bufs, S0, strike, RATE, DIV_Q + 0.025, ttm, vol, 1, 0);

                sum_am_put += ap.price;
                sum_eu_put += ep.price;
                sum_am_call += ac.price;
                sum_eu_call += ec.price;
                sum_ee_prem += (ap.price - ep.price) + (ac.price - ec.price);
                sum_delta += ap.delta + ac.delta;
                sum_gamma += ap.gamma + ac.gamma;
                sum_theta += ap.theta + ac.theta;
                sum_ex_bound += ap.ex_bound;
                pde_solves += 4;

                pde_h = fnv_u32(pde_h, quant_hash_e4(ap.price));
                pde_h = fnv_u32(pde_h, quant_hash_e4(ep.price));
                pde_h = fnv_u32(pde_h, quant_hash_e4(ac.price));
                pde_h = fnv_u32(pde_h, quant_hash_e4(ec.price));
                pde_h = fnv_u32(pde_h, quant_hash_e4(ap.ex_bound));
            }
        }
    }

    double n_mat_tot = (double)(n_snaps * N_MAT);
    double n_pairs = (double)(scale * PDE_MATS * PDE_STRIKES);
    BenchSummary out;
    out.atm_vol_e6 = round_signed_e6(sum_atm_vol / n_mat_tot);
    out.skew_e6 = round_signed_e6(sum_skew / n_mat_tot);
    out.max_iv_err_e9 = round_signed_e9(max_iv_err);
    out.am_put_e6 = round_signed_e6(sum_am_put / n_pairs);
    out.eu_put_e6 = round_signed_e6(sum_eu_put / n_pairs);
    out.am_call_e6 = round_signed_e6(sum_am_call / n_pairs);
    out.eu_call_e6 = round_signed_e6(sum_eu_call / n_pairs);
    out.ee_prem_e6 = round_signed_e6(sum_ee_prem / n_pairs);
    out.pde_delta_e6 = round_signed_e6(sum_delta / (2.0 * n_pairs));
    out.pde_gamma_e6 = round_signed_e6(sum_gamma / (2.0 * n_pairs));
    out.pde_theta_e6 = round_signed_e6(sum_theta / (2.0 * n_pairs));
    out.ex_bound_e6 = round_signed_e6(sum_ex_bound / n_pairs);
    out.newton_steps = total_newton;
    out.brent_steps = total_brent;
    out.bisect_steps = total_bisect;
    out.iv_solves = iv_solves;
    out.pde_solves = pde_solves;
    out.surf_h = surf_h;
    out.pde_h = pde_h;
    return out;
}

static void print_signed_fixed6(int64_t val_e6) {
    int64_t neg = (val_e6 < 0) ? 1 : 0;
    int64_t av = (neg != 0) ? -val_e6 : val_e6;
    int64_t whole = av / 1000000;
    int64_t frac = av % 1000000;
    if (neg != 0) {
        printf("-%lld.%06lld", (long long)whole, (long long)frac);
    } else {
        printf("%lld.%06lld", (long long)whole, (long long)frac);
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int64_t i = 0; s[i] != '\0'; i += 1) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    BenchSummary st = run_bench(scale);
    printf(
        "bench=fin_black_scholes_vol_surf scale=%lld snaps=%lld grid=%dx%d pde=%dx%d\n",
        (long long)scale,
        (long long)(scale * BASE_SNAPS),
        N_MAT,
        N_STRIKE,
        PDE_M,
        PDE_N
    );
    printf("vol_surf solves=%lld atm_vol=", (long long)st.iv_solves);
    print_signed_fixed6(st.atm_vol_e6);
    printf(" skew=");
    print_signed_fixed6(st.skew_e6);
    printf(
        " max_err_e9=%lld newton=%lld brent=%lld bisect=%lld\n",
        (long long)st.max_iv_err_e9,
        (long long)st.newton_steps,
        (long long)st.brent_steps,
        (long long)st.bisect_steps
    );
    printf("pde_cn solves=%lld am_put=", (long long)st.pde_solves);
    print_signed_fixed6(st.am_put_e6);
    printf(" eu_put=");
    print_signed_fixed6(st.eu_put_e6);
    printf(" am_call=");
    print_signed_fixed6(st.am_call_e6);
    printf(" eu_call=");
    print_signed_fixed6(st.eu_call_e6);
    printf(" ee_prem=");
    print_signed_fixed6(st.ee_prem_e6);
    printf("\n");
    printf("pde_greeks delta=");
    print_signed_fixed6(st.pde_delta_e6);
    printf(" gamma=");
    print_signed_fixed6(st.pde_gamma_e6);
    printf(" theta=");
    print_signed_fixed6(st.pde_theta_e6);
    printf(" ex_bound=");
    print_signed_fixed6(st.ex_bound_e6);
    printf("\n");
    printf(
        "checksum surf_fnv64=%08x%08x pde_fnv64=%08x%08x\n",
        st.surf_h.hi,
        st.surf_h.lo,
        st.pde_h.hi,
        st.pde_h.lo
    );
    return 0;
}
