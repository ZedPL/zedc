/*
 * Heston Stochastic-Volatility Monte Carlo Option Pricing Benchmark (C99).
 *
 * Prices European Call and Arithmetic Asian Call options under the Heston (1993)
 * stochastic-volatility model using Andersen's (2008) Quadratic-Exponential (QE)
 * variance discretization with antithetic variates, deterministic xorshift64 PRNG,
 * Beasley-Springer-Moro rational inverse-normal CDF, deterministic Cody-Waite exp
 * and range-reduced ln (zero libm transcendental drift), 16-bin terminal-spot
 * histogram, and split-32 64-bit FNV-1a checksums.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_PAIRS 4096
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
    double exp_kdt;
    double c1;
    double c2;
    double k0;
    double k1;
    double k2;
    double k3;
    double k4;
    double drift_dt;
    double log_s0;
    double inv_steps;
} HestonParams;

typedef struct {
    double s_t;
    double v_t;
    double sum_s;
    int64_t qe_quad;
    int64_t qe_exp;
} PathState;

typedef struct {
    double euro_pay;
    double asian_pay;
    double s_p;
    double s_a;
    double v_p;
    double v_a;
    int64_t qe_quad;
    int64_t qe_exp;
    U64Split rng;
} PairResult;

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
    HestonParams hp;
    hp.dt = MATURITY / (double)STEPS;
    hp.exp_kdt = det_exp(-KAPPA * hp.dt);
    double one_m = 1.0 - hp.exp_kdt;
    double xi2 = XI * XI;
    hp.c1 = (xi2 * hp.exp_kdt / KAPPA) * one_m;
    hp.c2 = (THETA * xi2 / (2.0 * KAPPA)) * one_m * one_m;
    double kr_xi = KAPPA * RHO / XI;
    double rho_xi = RHO / XI;
    double one_m_rho2 = 1.0 - RHO * RHO;
    hp.k0 = -kr_xi * THETA * hp.dt;
    hp.k1 = GAMMA1 * hp.dt * (kr_xi - 0.5) - rho_xi;
    hp.k2 = GAMMA2 * hp.dt * (kr_xi - 0.5) + rho_xi;
    hp.k3 = GAMMA1 * hp.dt * one_m_rho2;
    hp.k4 = GAMMA2 * hp.dt * one_m_rho2;
    hp.drift_dt = RATE * hp.dt;
    hp.log_s0 = det_ln(S0);
    hp.inv_steps = 1.0 / (double)STEPS;
    return hp;
}

static PathState qe_step_one(const HestonParams *hp, PathState st, double u_v, double z_s) {
    double m = THETA + (st.v_t - THETA) * hp->exp_kdt;
    double s2 = st.v_t * hp->c1 + hp->c2;
    double psi = s2 / (m * m);
    double v_next = 0.0;
    int64_t q_inc = 0;
    int64_t e_inc = 0;
    if (psi <= PSI_C) {
        double inv_psi = 2.0 / psi;
        double b2 = inv_psi - 1.0 + sqrt(inv_psi * (inv_psi - 1.0));
        double b = sqrt(b2);
        double a = m / (1.0 + b2);
        double z_v = inv_norm(u_v);
        double bz = b + z_v;
        v_next = a * bz * bz;
        q_inc = 1;
    } else {
        double p = (psi - 1.0) / (psi + 1.0);
        double beta = (1.0 - p) / m;
        if (u_v <= p) {
            v_next = 0.0;
        } else {
            v_next = det_ln((1.0 - p) / (1.0 - u_v)) / beta;
        }
        e_inc = 1;
    }
    double var_term = hp->k3 * st.v_t + hp->k4 * v_next;
    double vol = (var_term > 0.0) ? sqrt(var_term) : 0.0;
    double x_next = st.s_t + hp->drift_dt + hp->k0 + hp->k1 * st.v_t + hp->k2 * v_next + vol * z_s;
    double spot = det_exp(x_next);
    PathState out;
    out.s_t = x_next;
    out.v_t = v_next;
    out.sum_s = st.sum_s + spot;
    out.qe_quad = st.qe_quad + q_inc;
    out.qe_exp = st.qe_exp + e_inc;
    return out;
}

static PairResult sim_antithetic_pair(const HestonParams *hp, U64Split rng_in) {
    PathState p1 = {hp->log_s0, V0, 0.0, 0, 0};
    PathState p2 = {hp->log_s0, V0, 0.0, 0, 0};
    U64Split rng = rng_in;
    for (int step = 0; step < STEPS; ++step) {
        rng = xorshift64_next(rng);
        double u_v1 = ((double)rng.hi + 0.5) * INV_2P32;
        double u_v2 = ((double)(U32_MASK - rng.hi) + 0.5) * INV_2P32;
        rng = xorshift64_next(rng);
        double u_s = ((double)rng.hi + 0.5) * INV_2P32;
        double z_s = inv_norm(u_s);
        p1 = qe_step_one(hp, p1, u_v1, z_s);
        p2 = qe_step_one(hp, p2, u_v2, -z_s);
    }
    double s_p = det_exp(p1.s_t);
    double s_a = det_exp(p2.s_t);
    double avg_p = p1.sum_s * hp->inv_steps;
    double avg_a = p2.sum_s * hp->inv_steps;
    double ep1 = (s_p > STRIKE) ? (s_p - STRIKE) : 0.0;
    double ep2 = (s_a > STRIKE) ? (s_a - STRIKE) : 0.0;
    double ap1 = (avg_p > STRIKE) ? (avg_p - STRIKE) : 0.0;
    double ap2 = (avg_a > STRIKE) ? (avg_a - STRIKE) : 0.0;
    PairResult res;
    res.euro_pay = 0.5 * (ep1 + ep2);
    res.asian_pay = 0.5 * (ap1 + ap2);
    res.s_p = s_p;
    res.s_a = s_a;
    res.v_p = p1.v_t;
    res.v_a = p2.v_t;
    res.qe_quad = p1.qe_quad + p2.qe_quad;
    res.qe_exp = p1.qe_exp + p2.qe_exp;
    res.rng = rng;
    return res;
}

static int spot_bin(double s) {
    int b = (int)(s * 0.08);
    if (b < 0) {
        return 0;
    }
    if (b >= HIST_BINS) {
        return HIST_BINS - 1;
    }
    return b;
}

static int64_t round_pos_e6(double x) {
    return (int64_t)(x * 1000000.0 + 0.5);
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0) ? (int)acc : def_val;
}

static void print_fixed6(int64_t val_e6) {
    int64_t whole = val_e6 / 1000000;
    int64_t frac = val_e6 % 1000000;
    printf("%lld.%06lld", (long long)whole, (long long)frac);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_pairs = scale * BASE_PAIRS;
    int n_paths = n_pairs * 2;
    HestonParams hp = build_params();
    double disc = det_exp(-RATE * MATURITY);

    U64Split rng;
    rng.hi = 2654435769u;
    rng.lo = 2135587861u;
    for (int w = 0; w < 8; ++w) {
        rng = xorshift64_next(rng);
    }

    int64_t hist[HIST_BINS];
    for (int i = 0; i < HIST_BINS; ++i) {
        hist[i] = 0;
    }

    double sum_euro = 0.0;
    double sum_euro2 = 0.0;
    double sum_asian = 0.0;
    double sum_asian2 = 0.0;
    double sum_st = 0.0;
    double sum_vt = 0.0;
    int64_t qe_quad = 0;
    int64_t qe_exp = 0;
    U64Split path_h;
    path_h.hi = FNV64_OFF_HI;
    path_h.lo = FNV64_OFF_LO;

    for (int p = 0; p < n_pairs; ++p) {
        PairResult pr = sim_antithetic_pair(&hp, rng);
        rng = pr.rng;
        sum_euro = sum_euro + pr.euro_pay;
        sum_euro2 = sum_euro2 + pr.euro_pay * pr.euro_pay;
        sum_asian = sum_asian + pr.asian_pay;
        sum_asian2 = sum_asian2 + pr.asian_pay * pr.asian_pay;
        sum_st = sum_st + pr.s_p + pr.s_a;
        sum_vt = sum_vt + pr.v_p + pr.v_a;
        qe_quad = qe_quad + pr.qe_quad;
        qe_exp = qe_exp + pr.qe_exp;
        int b1 = spot_bin(pr.s_p);
        hist[b1] = hist[b1] + 1;
        int b2 = spot_bin(pr.s_a);
        hist[b2] = hist[b2] + 1;
        uint32_t qe_e3 = (uint32_t)((int64_t)(pr.euro_pay * 1000.0 + 0.5) & U32_MASK);
        uint32_t qa_e3 = (uint32_t)((int64_t)(pr.asian_pay * 1000.0 + 0.5) & U32_MASK);
        path_h = fnv_u32(path_h, qe_e3);
        path_h = fnv_u32(path_h, qa_e3);
    }

    U64Split hist_h;
    hist_h.hi = FNV64_OFF_HI;
    hist_h.lo = FNV64_OFF_LO;
    for (int i = 0; i < HIST_BINS; ++i) {
        hist_h = fnv_u32(hist_h, (uint32_t)(hist[i] & U32_MASK));
    }

    double dn = (double)n_pairs;
    double mean_euro = sum_euro / dn;
    double mean_asian = sum_asian / dn;
    double var_euro = sum_euro2 / dn - mean_euro * mean_euro;
    double var_asian = sum_asian2 / dn - mean_asian * mean_asian;
    double se_euro = disc * sqrt((var_euro > 0.0 ? var_euro : 0.0) / dn);
    double se_asian = disc * sqrt((var_asian > 0.0 ? var_asian : 0.0) / dn);
    double price_euro = disc * mean_euro;
    double price_asian = disc * mean_asian;
    double mean_st = sum_st / (double)n_paths;
    double mean_vt = sum_vt / (double)n_paths;

    printf("bench=fin_heston_mc_option scale=%d pairs=%d paths=%d steps=%d\n", scale, n_pairs,
           n_paths, STEPS);
    printf("prices euro_call=");
    print_fixed6(round_pos_e6(price_euro));
    printf(" asian_call=");
    print_fixed6(round_pos_e6(price_asian));
    printf(" euro_se=");
    print_fixed6(round_pos_e6(se_euro));
    printf(" asian_se=");
    print_fixed6(round_pos_e6(se_asian));
    printf("\nstats qe_quad=%lld qe_exp=%lld mean_sT=", (long long)qe_quad, (long long)qe_exp);
    print_fixed6(round_pos_e6(mean_st));
    printf(" mean_vT=");
    print_fixed6(round_pos_e6(mean_vt));
    printf("\nchecksum hist_fnv64=%08x%08x path_fnv64=%08x%08x\n", hist_h.hi, hist_h.lo, path_h.hi,
           path_h.lo);
    return 0;
}
