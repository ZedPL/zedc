/*
 * Heston Stochastic-Volatility Monte Carlo + Adjoint Pathwise Greeks (C99).
 *
 * Computes European Call and Arithmetic Asian Call prices and exact reverse-mode
 * adjoint (AAD) pathwise Greeks (Delta, Vega, Rho, and dP/dTheta) under the
 * Heston (1993) stochastic-volatility model using:
 *   1. Andersen (2008) Quadratic-Exponential (QE) variance discretization with
 *      full forward-pass Jacobian tape recording and reverse-mode adjoint sweep.
 *   2. Coupled Full-Truncation Milstein (Lord-Koekkoek-Van Dijk 2010) variance
 *      discretization with pathwise AAD on identical antithetic Brownian drivers.
 *   3. Deterministic split-32 xorshift64 PRNG, Beasley-Springer-Moro inverse
 *      normal CDF, Cody-Waite exp and range-reduced ln (zero libm drift),
 *      16-bin terminal-spot histogram, and split-32 64-bit FNV-1a digests.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_PAIRS 8192
#define STEPS 64
#define HIST_BINS 16

static const double S0 = 100.0;
static const double STRIKE = 100.0;
static const double RATE = 0.05;
static const double MATURITY = 1.0;
static const double V0 = 0.04;
static const double KAPPA = 2.0;
static const double THETA = 0.04;
static const double XI = 0.5;
static const double RHO = -0.7;
static const double PSI_C = 1.5;
static const double GAMMA1 = 0.5;
static const double GAMMA2 = 0.5;
static const double INV_2P32 = 1.0 / 4294967296.0;

static const uint32_t U32_MASK = 0xffffffffu;
static const uint32_t FNV64_OFF_HI = 3421674724u;
static const uint32_t FNV64_OFF_LO = 2216829733u;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Split;

typedef struct {
    double dt;
    double sqrt_dt;
    double exp_kdt;
    double one_m_ek;
    double c1;
    double c2;
    double c2_dth;
    double k0;
    double dk0_dth;
    double k1;
    double k2;
    double k3;
    double k4;
    double drift_dt;
    double log_s0;
    double inv_steps;
    double disc;
    double two_sqrt_v0;
    double rho_comp;
    double mil_xi_sq_qdt;
} HestonParams;

typedef struct {
    double dv_dv[STEPS];
    double dv_dth[STEPS];
    double dx_dv0[STEPS];
    double dx_dv1[STEPS];
    double spot_t[STEPS];
    double m_dv_dv[STEPS];
    double m_dx_dv0[STEPS];
} AdjointTape;

typedef struct {
    double euro_p;
    double asian_p;
    double euro_delta;
    double asian_delta;
    double euro_vega;
    double asian_vega;
    double euro_rho;
    double asian_rho;
    double euro_dth;
    double asian_dth;
    double mil_p;
    double mil_delta;
    double mil_vega;
    double mil_rho;
    double s_end;
    int64_t qe_quad;
    int64_t qe_exp;
} PathGreeks;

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

static double inv_norm(double u) {
    double y = u - 0.5;
    double ay = (y < 0.0) ? -y : y;
    if (ay <= 0.42) {
        double r = y * y;
        double num = (((-25.44106049637 * r + 41.39119773534) * r - 18.61500062529) * r +
                      2.50662823884) *
                     y;
        double den = (((3.13082909833 * r - 21.06224101826) * r + 23.08336743743) * r -
                      8.47351093090) *
                         r +
                     1.0;
        return num / den;
    }
    double t = (y < 0.0) ? u : (1.0 - u);
    double r = det_ln(-det_ln(t));
    double x = (((((((0.0000003960315187 * r + 0.0000002888167364) * r + 0.0000321767881768) * r +
                    0.0003951896511919) *
                       r +
                   0.0038405729373609) *
                      r +
                  0.0276438810333863) *
                     r +
                 0.1607979714918209) *
                    r +
                0.9761690190917186) *
                   r +
               0.3374754822726147;
    return (y < 0.0) ? -x : x;
}

static HestonParams build_params(void) {
    double dt = MATURITY / (double)STEPS;
    double exp_kdt = det_exp(-KAPPA * dt);
    double one_m_ek = 1.0 - exp_kdt;
    double xi2 = XI * XI;
    double c1 = xi2 * exp_kdt / KAPPA * one_m_ek;
    double c2_dth = xi2 / (2.0 * KAPPA) * one_m_ek * one_m_ek;
    double c2 = THETA * c2_dth;
    double kr_xi = KAPPA * RHO / XI;
    double rho_xi = RHO / XI;
    double one_m_rho2 = 1.0 - RHO * RHO;
    HestonParams hp;
    hp.dt = dt;
    hp.sqrt_dt = sqrt(dt);
    hp.exp_kdt = exp_kdt;
    hp.one_m_ek = one_m_ek;
    hp.c1 = c1;
    hp.c2 = c2;
    hp.c2_dth = c2_dth;
    hp.k0 = -kr_xi * THETA * dt;
    hp.dk0_dth = -kr_xi * dt;
    hp.k1 = GAMMA1 * dt * (kr_xi - 0.5) - rho_xi;
    hp.k2 = GAMMA2 * dt * (kr_xi - 0.5) + rho_xi;
    hp.k3 = GAMMA1 * dt * one_m_rho2;
    hp.k4 = GAMMA2 * dt * one_m_rho2;
    hp.drift_dt = RATE * dt;
    hp.log_s0 = det_ln(S0);
    hp.inv_steps = 1.0 / (double)STEPS;
    hp.disc = det_exp(-RATE * MATURITY);
    hp.two_sqrt_v0 = 2.0 * sqrt(V0);
    hp.rho_comp = sqrt(one_m_rho2);
    hp.mil_xi_sq_qdt = 0.25 * xi2 * dt;
    return hp;
}

static PathGreeks sim_single_path_aad(const HestonParams *hp, const double *u_v_arr,
                                      const double *z_s_arr, AdjointTape *tape) {
    double x_q = hp->log_s0;
    double v_q = V0;
    double sum_s = 0.0;
    double x_m = hp->log_s0;
    double v_m = V0;
    int64_t qe_quad = 0;
    int64_t qe_exp = 0;

    for (int step = 0; step < STEPS; step++) {
        double u_v = u_v_arr[step];
        double z_s = z_s_arr[step];
        double z_v = inv_norm(u_v);

        /* --- Stage 1: Andersen QE forward step + local Jacobian --- */
        double m = THETA + (v_q - THETA) * hp->exp_kdt;
        double s2 = v_q * hp->c1 + hp->c2;
        double inv_m = 1.0 / m;
        double inv_m2 = inv_m * inv_m;
        double psi = s2 * inv_m2;
        double dpsi_dv = hp->c1 * inv_m2 - 2.0 * psi * inv_m * hp->exp_kdt;
        double dpsi_dth = hp->c2_dth * inv_m2 - 2.0 * psi * inv_m * hp->one_m_ek;

        double v_next = 0.0;
        double dv_dv = 0.0;
        double dv_dth = 0.0;
        if (psi <= PSI_C) {
            double inv_psi = 2.0 / psi;
            double rq = sqrt(inv_psi * (inv_psi - 1.0));
            double b2 = inv_psi - 1.0 + rq;
            double b = sqrt(b2);
            double a = m / (1.0 + b2);
            double bz = b + z_v;
            v_next = a * bz * bz;
            double dv_dm = v_next * inv_m;
            double db2_dq = 1.0 + (2.0 * inv_psi - 1.0) / (2.0 * rq);
            double dq_dpsi = -2.0 / (psi * psi);
            double dv_db2 = -v_next / (1.0 + b2) + a * bz / b;
            double dv_dpsi = dv_db2 * db2_dq * dq_dpsi;
            dv_dv = dv_dm * hp->exp_kdt + dv_dpsi * dpsi_dv;
            dv_dth = dv_dm * hp->one_m_ek + dv_dpsi * dpsi_dth;
            qe_quad += 1;
        } else {
            double p = (psi - 1.0) / (psi + 1.0);
            double one_m_p = 1.0 - p;
            double beta = one_m_p / m;
            if (u_v <= p) {
                v_next = 0.0;
                dv_dv = 0.0;
                dv_dth = 0.0;
            } else {
                double l_val = det_ln(one_m_p / (1.0 - u_v));
                v_next = l_val / beta;
                double dv_dm = v_next * inv_m;
                double dv_dpsi = 0.5 * m * (l_val - 1.0);
                dv_dv = dv_dm * hp->exp_kdt + dv_dpsi * dpsi_dv;
                dv_dth = dv_dm * hp->one_m_ek + dv_dpsi * dpsi_dth;
            }
            qe_exp += 1;
        }

        double var_term = hp->k3 * v_q + hp->k4 * v_next;
        double vol = (var_term > 1.0e-16) ? sqrt(var_term) : 0.0;
        double x_next = x_q + hp->drift_dt + hp->k0 + hp->k1 * v_q + hp->k2 * v_next + vol * z_s;
        double spot = det_exp(x_next);

        double dx_dv0 = hp->k1;
        double dx_dv1 = hp->k2;
        if (vol > 1.0e-12) {
            double fac = z_s / (2.0 * vol);
            dx_dv0 = hp->k1 + hp->k3 * fac;
            dx_dv1 = hp->k2 + hp->k4 * fac;
        }

        tape->dv_dv[step] = dv_dv;
        tape->dv_dth[step] = dv_dth;
        tape->dx_dv0[step] = dx_dv0;
        tape->dx_dv1[step] = dx_dv1;
        tape->spot_t[step] = spot;
        x_q = x_next;
        v_q = v_next;
        sum_s += spot;

        /* --- Stage 2: Coupled Full-Truncation Milstein forward step --- */
        double dw_s = RHO * z_v + hp->rho_comp * z_s;
        double vp = (v_m > 0.0) ? v_m : 0.0;
        double svp = (vp > 1.0e-16) ? sqrt(vp) : 0.0;
        double xm_next = x_m + (RATE - 0.5 * vp) * hp->dt + svp * hp->sqrt_dt * dw_s;
        double vm_next = v_m + KAPPA * (THETA - vp) * hp->dt + XI * svp * hp->sqrt_dt * z_v +
                         hp->mil_xi_sq_qdt * (z_v * z_v - 1.0);
        double m_dv_dv = 1.0;
        double m_dx_dv0 = 0.0;
        if (vp > 1.0e-12) {
            double inv_2svp = 0.5 / svp;
            m_dv_dv = 1.0 - KAPPA * hp->dt + XI * hp->sqrt_dt * z_v * inv_2svp;
            m_dx_dv0 = -0.5 * hp->dt + hp->sqrt_dt * dw_s * inv_2svp;
        }
        tape->m_dv_dv[step] = m_dv_dv;
        tape->m_dx_dv0[step] = m_dx_dv0;
        x_m = xm_next;
        v_m = vm_next;
    }

    /* --- Stage 3: Payoffs & Reverse-Mode Adjoint Sweep (AAD) --- */
    double s_end = tape->spot_t[STEPS - 1];
    double avg_s = sum_s * hp->inv_steps;
    double euro_p = (s_end > STRIKE) ? hp->disc * (s_end - STRIKE) : 0.0;
    double asian_p = (avg_s > STRIKE) ? hp->disc * (avg_s - STRIKE) : 0.0;

    double s_mil = det_exp(x_m);
    double mil_p = (s_mil > STRIKE) ? hp->disc * (s_mil - STRIKE) : 0.0;

    double xb_e = (s_end > STRIKE) ? hp->disc * s_end : 0.0;
    double vb_e = 0.0;
    double rho_e = -MATURITY * euro_p;
    double dth_e = 0.0;

    double w_a = (avg_s > STRIKE) ? hp->disc * hp->inv_steps : 0.0;
    double xb_a = 0.0;
    double vb_a = 0.0;
    double rho_a = -MATURITY * asian_p;
    double dth_a = 0.0;

    double xb_m = (s_mil > STRIKE) ? hp->disc * s_mil : 0.0;
    double vb_m = 0.0;
    double rho_m = -MATURITY * mil_p;

    for (int step = STEPS - 1; step >= 0; step--) {
        double sp = tape->spot_t[step];
        double dv_dv = tape->dv_dv[step];
        double dv_dth = tape->dv_dth[step];
        double dx_dv0 = tape->dx_dv0[step];
        double dx_dv1 = tape->dx_dv1[step];

        xb_a += w_a * sp;
        rho_e += xb_e * hp->dt;
        rho_a += xb_a * hp->dt;
        dth_e += xb_e * hp->dk0_dth;
        dth_a += xb_a * hp->dk0_dth;

        double vb_e1 = vb_e + xb_e * dx_dv1;
        double vb_a1 = vb_a + xb_a * dx_dv1;
        dth_e += vb_e1 * dv_dth;
        dth_a += vb_a1 * dv_dth;

        vb_e = vb_e1 * dv_dv + xb_e * dx_dv0;
        vb_a = vb_a1 * dv_dv + xb_a * dx_dv0;

        rho_m += xb_m * hp->dt;
        vb_m = vb_m * tape->m_dv_dv[step] + xb_m * tape->m_dx_dv0[step];
    }

    PathGreeks out;
    out.euro_p = euro_p;
    out.asian_p = asian_p;
    out.euro_delta = xb_e / S0;
    out.asian_delta = xb_a / S0;
    out.euro_vega = hp->two_sqrt_v0 * vb_e;
    out.asian_vega = hp->two_sqrt_v0 * vb_a;
    out.euro_rho = rho_e;
    out.asian_rho = rho_a;
    out.euro_dth = dth_e;
    out.asian_dth = dth_a;
    out.mil_p = mil_p;
    out.mil_delta = xb_m / S0;
    out.mil_vega = hp->two_sqrt_v0 * vb_m;
    out.mil_rho = rho_m;
    out.s_end = s_end;
    out.qe_quad = qe_quad;
    out.qe_exp = qe_exp;
    return out;
}

static inline int64_t spot_bin(double s) {
    int64_t b = (int64_t)(s * 0.08);
    if (b < 0) {
        return 0;
    }
    if (b >= HIST_BINS) {
        return HIST_BINS - 1;
    }
    return b;
}

static inline int64_t round_signed_e6(double x) {
    return (x >= 0.0) ? (int64_t)(x * 1000000.0 + 0.5) : -(int64_t)(-x * 1000000.0 + 0.5);
}

static inline uint32_t quant_hash_e3(double x) {
    int64_t q = (x >= 0.0) ? (int64_t)(x * 1000.0 + 0.5) : -(int64_t)(-x * 1000.0 + 0.5);
    return (uint32_t)((q + 2147483648LL) & 0xffffffffLL);
}

static void format_signed_fixed6(int64_t val_e6, char *buf, size_t n) {
    if (val_e6 < 0) {
        int64_t av = -val_e6;
        snprintf(buf, n, "-%lld.%06lld", (long long)(av / 1000000), (long long)(av % 1000000));
    } else {
        snprintf(buf, n, "%lld.%06lld", (long long)(val_e6 / 1000000), (long long)(val_e6 % 1000000));
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int i = 0; ok && s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= 48 && b <= 57) {
            acc = acc * 10 + (int64_t)(b - 48);
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_pairs = scale * BASE_PAIRS;
    int64_t n_paths = n_pairs * 2;
    HestonParams hp = build_params();

    U64Split rng;
    rng.hi = 2654435769u;
    rng.lo = 2135587861u;
    for (int w = 0; w < 8; w++) {
        rng = xorshift64_next(rng);
    }

    AdjointTape tape;
    double u_v1[STEPS];
    double u_v2[STEPS];
    double z_s1[STEPS];
    double z_s2[STEPS];

    int64_t hist[HIST_BINS];
    for (int i = 0; i < HIST_BINS; i++) {
        hist[i] = 0;
    }

    double sum_ep = 0.0, sum_ap = 0.0;
    double sum_ed = 0.0, sum_ad = 0.0;
    double sum_ev = 0.0, sum_av = 0.0;
    double sum_er = 0.0, sum_ar = 0.0;
    double sum_eth = 0.0, sum_ath = 0.0;
    double sum_mp = 0.0, sum_md = 0.0, sum_mv = 0.0, sum_mr = 0.0;
    int64_t qe_quad = 0, qe_exp = 0;
    U64Split greek_h;
    greek_h.hi = FNV64_OFF_HI;
    greek_h.lo = FNV64_OFF_LO;

    for (int64_t p = 0; p < n_pairs; p++) {
        for (int s = 0; s < STEPS; s++) {
            U64Split r1 = xorshift64_next(rng);
            u_v1[s] = ((double)r1.hi + 0.5) * INV_2P32;
            u_v2[s] = ((double)(U32_MASK - r1.hi) + 0.5) * INV_2P32;
            U64Split r2 = xorshift64_next(r1);
            double u_s = ((double)r2.hi + 0.5) * INV_2P32;
            double z_s = inv_norm(u_s);
            z_s1[s] = z_s;
            z_s2[s] = -z_s;
            rng = r2;
        }
        PathGreeks g1 = sim_single_path_aad(&hp, u_v1, z_s1, &tape);
        PathGreeks g2 = sim_single_path_aad(&hp, u_v2, z_s2, &tape);

        double ep = 0.5 * (g1.euro_p + g2.euro_p);
        double ap = 0.5 * (g1.asian_p + g2.asian_p);
        double ed = 0.5 * (g1.euro_delta + g2.euro_delta);
        double ad = 0.5 * (g1.asian_delta + g2.asian_delta);
        double ev = 0.5 * (g1.euro_vega + g2.euro_vega);
        double av = 0.5 * (g1.asian_vega + g2.asian_vega);
        double er = 0.5 * (g1.euro_rho + g2.euro_rho);
        double ar = 0.5 * (g1.asian_rho + g2.asian_rho);
        double eth = 0.5 * (g1.euro_dth + g2.euro_dth);
        double ath = 0.5 * (g1.asian_dth + g2.asian_dth);
        double mp = 0.5 * (g1.mil_p + g2.mil_p);
        double md = 0.5 * (g1.mil_delta + g2.mil_delta);
        double mv = 0.5 * (g1.mil_vega + g2.mil_vega);
        double mr = 0.5 * (g1.mil_rho + g2.mil_rho);

        sum_ep += ep;
        sum_ap += ap;
        sum_ed += ed;
        sum_ad += ad;
        sum_ev += ev;
        sum_av += av;
        sum_er += er;
        sum_ar += ar;
        sum_eth += eth;
        sum_ath += ath;
        sum_mp += mp;
        sum_md += md;
        sum_mv += mv;
        sum_mr += mr;
        qe_quad += g1.qe_quad + g2.qe_quad;
        qe_exp += g1.qe_exp + g2.qe_exp;

        hist[spot_bin(g1.s_end)] += 1;
        hist[spot_bin(g2.s_end)] += 1;

        greek_h = fnv_u32(greek_h, quant_hash_e3(ed));
        greek_h = fnv_u32(greek_h, quant_hash_e3(ev));
        greek_h = fnv_u32(greek_h, quant_hash_e3(er));
        greek_h = fnv_u32(greek_h, quant_hash_e3(mv));
    }

    U64Split hist_h;
    hist_h.hi = FNV64_OFF_HI;
    hist_h.lo = FNV64_OFF_LO;
    for (int i = 0; i < HIST_BINS; i++) {
        hist_h = fnv_u32(hist_h, (uint32_t)(hist[i] & U32_MASK));
    }

    double dn = (double)n_pairs;
    char s_ep[32], s_ap[32], s_ed[32], s_ev[32], s_er[32], s_eth[32];
    char s_ad[32], s_av[32], s_ar[32], s_ath[32];
    char s_mp[32], s_md[32], s_mv[32], s_mr[32];
    format_signed_fixed6(round_signed_e6(sum_ep / dn), s_ep, sizeof(s_ep));
    format_signed_fixed6(round_signed_e6(sum_ap / dn), s_ap, sizeof(s_ap));
    format_signed_fixed6(round_signed_e6(sum_ed / dn), s_ed, sizeof(s_ed));
    format_signed_fixed6(round_signed_e6(sum_ev / dn), s_ev, sizeof(s_ev));
    format_signed_fixed6(round_signed_e6(sum_er / dn), s_er, sizeof(s_er));
    format_signed_fixed6(round_signed_e6(sum_eth / dn), s_eth, sizeof(s_eth));
    format_signed_fixed6(round_signed_e6(sum_ad / dn), s_ad, sizeof(s_ad));
    format_signed_fixed6(round_signed_e6(sum_av / dn), s_av, sizeof(s_av));
    format_signed_fixed6(round_signed_e6(sum_ar / dn), s_ar, sizeof(s_ar));
    format_signed_fixed6(round_signed_e6(sum_ath / dn), s_ath, sizeof(s_ath));
    format_signed_fixed6(round_signed_e6(sum_mp / dn), s_mp, sizeof(s_mp));
    format_signed_fixed6(round_signed_e6(sum_md / dn), s_md, sizeof(s_md));
    format_signed_fixed6(round_signed_e6(sum_mv / dn), s_mv, sizeof(s_mv));
    format_signed_fixed6(round_signed_e6(sum_mr / dn), s_mr, sizeof(s_mr));

    printf("bench=fin_heston_mc_greeks_ad scale=%lld pairs=%lld paths=%lld steps=%d\n",
           (long long)scale, (long long)n_pairs, (long long)n_paths, STEPS);
    printf("qe_euro price=%s delta=%s vega=%s rho=%s dtheta=%s\n", s_ep, s_ed, s_ev, s_er, s_eth);
    printf("qe_asian price=%s delta=%s vega=%s rho=%s dtheta=%s\n", s_ap, s_ad, s_av, s_ar, s_ath);
    printf("milstein_euro price=%s delta=%s vega=%s rho=%s\n", s_mp, s_md, s_mv, s_mr);
    printf("stats qe_quad=%lld qe_exp=%lld\n", (long long)qe_quad, (long long)qe_exp);
    printf("checksum hist_fnv64=%08x%08x greek_fnv64=%08x%08x\n", hist_h.hi, hist_h.lo, greek_h.hi,
           greek_h.lo);
    return 0;
}
