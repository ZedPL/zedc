/*
 * Deterministic Quasi-Monte-Carlo Sobol + GBM Option Pricing Benchmark.
 *
 * Prices European Call, European Put, Arithmetic Asian Call, and Up-and-Out
 * European Barrier Call options over N * 4096 32-step GBM paths (1x: N=1,
 * 8x: N=8) using a 2D Gray-code Sobol generator, deterministic Beasley-
 * Springer-Moro rational inverse-normal, Cody-Waite polynomial exp, hardware
 * sqrt, 16-bin terminal-price histogram, and 64-bit FNV-1a checksums.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_PATHS 4096
#define STEP_PAIRS 16
#define STEPS 32
#define HIST_BINS 16

static const double S0 = 100.0;
static const double STRIKE = 100.0;
static const double RATE = 0.05;
static const double SIGMA = 0.20;
static const double MATURITY = 1.0;
static const double BARRIER = 130.0;
static const double INV_2P32 = 1.0 / 4294967296.0;

static const uint64_t U32_MASK = 0xFFFFFFFFULL;
static const uint64_t U24_MASK = 0xFFFFFFULL;
static const uint64_t FNV64_OFF_HI = 3421674724ULL;
static const uint64_t FNV64_OFF_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Fnv64;

static inline uint64_t fnv_next_lo(uint64_t lo, uint64_t b) {
    uint64_t xlo = lo ^ (b & 255ULL);
    return (xlo * 435ULL) & U32_MASK;
}

static inline uint64_t fnv_next_hi(uint64_t hi, uint64_t lo, uint64_t b) {
    uint64_t xlo = lo ^ (b & 255ULL);
    uint64_t carry = (xlo * 435ULL) >> 32;
    uint64_t sh_hi = (xlo & U24_MASK) * 256ULL;
    return (hi * 435ULL + carry + sh_hi) & U32_MASK;
}

static inline Fnv64 fnv64_byte(Fnv64 h, uint64_t b) {
    Fnv64 out;
    out.hi = fnv_next_hi(h.hi, h.lo, b);
    out.lo = fnv_next_lo(h.lo, b);
    return out;
}

static inline Fnv64 fnv64_u32(Fnv64 h, uint64_t v) {
    h = fnv64_byte(h, v & 255ULL);
    h = fnv64_byte(h, (v >> 8) & 255ULL);
    h = fnv64_byte(h, (v >> 16) & 255ULL);
    h = fnv64_byte(h, (v >> 24) & 255ULL);
    return h;
}

static void u32_to_hex(uint64_t v, char out[9]) {
    static const char HEX[] = "0123456789abcdef";
    for (int k = 0; k < 8; ++k) {
        out[k] = HEX[(v >> ((7 - k) * 4)) & 15ULL];
    }
    out[8] = '\0';
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

static inline int ctz32(uint64_t x) {
    int c = 0;
    while ((x & 1ULL) == 0ULL && c < 31) {
        x >>= 1;
        c += 1;
    }
    return c;
}

static inline uint64_t mix32(uint64_t x, uint64_t seed) {
    uint64_t v = (x ^ seed) & U32_MASK;
    v = (v * 668265261ULL) & U32_MASK;
    v = (v ^ (v >> 15)) & U32_MASK;
    v = (v * 374761393ULL) & U32_MASK;
    v = (v ^ (v >> 13)) & U32_MASK;
    return v;
}

/* Deterministic range-reduced log(x) with zero libm drift. */
static double det_ln(double x) {
    int k = 0;
    double m = x;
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
    double p = 1.0 / 15.0;
    p = 1.0 / 13.0 + s2 * p;
    p = 1.0 / 11.0 + s2 * p;
    p = 1.0 / 9.0 + s2 * p;
    p = 1.0 / 7.0 + s2 * p;
    p = 1.0 / 5.0 + s2 * p;
    p = 1.0 / 3.0 + s2 * p;
    p = 1.0 + s2 * p;
    return 2.0 * s * p + (double)k * 0.6931471805599453;
}

/* Deterministic Cody-Waite polynomial exp(x) with zero libm drift. */
static double det_exp(double x) {
    double inv_ln2 = 1.4426950408889634;
    double ln2_hi = 0.6931471805599453;
    double ln2_lo = 2.3190468138462996e-17;
    double shift = x >= 0.0 ? 0.5 : -0.5;
    int64_t k = (int64_t)(x * inv_ln2 + shift);
    double dk = (double)k;
    double r = (x - dk * ln2_hi) - dk * ln2_lo;
    double p = 1.0 / 39916800.0;
    p = 1.0 / 3628800.0 + r * p;
    p = 1.0 / 362880.0 + r * p;
    p = 1.0 / 40320.0 + r * p;
    p = 1.0 / 5040.0 + r * p;
    p = 1.0 / 720.0 + r * p;
    p = 1.0 / 120.0 + r * p;
    p = 1.0 / 24.0 + r * p;
    p = 1.0 / 6.0 + r * p;
    p = 0.5 + r * p;
    p = 1.0 + r * p;
    p = 1.0 + r * p;
    while (k > 0) {
        p = p * 2.0;
        k -= 1;
    }
    while (k < 0) {
        p = p * 0.5;
        k += 1;
    }
    return p;
}

/* Beasley-Springer-Moro rational inverse-normal CDF. */
static double inv_norm(double u) {
    double y = u - 0.5;
    double ay = y < 0.0 ? -y : y;
    if (ay <= 0.42) {
        double r = y * y;
        double num = (((-25.44106049637 * r + 41.39119773534) * r
                       - 18.61500062529) * r + 2.50662823884) * y;
        double den = (((3.13082909833 * r - 21.06224101826) * r
                       + 23.08336743743) * r - 8.47351093090) * r + 1.0;
        return num / den;
    }
    double t = y < 0.0 ? u : (1.0 - u);
    double r = det_ln(-det_ln(t));
    double x = (((((((0.0000003960315187 * r + 0.0000002888167364) * r
                     + 0.0000321767881768) * r + 0.0003951896511919) * r
                   + 0.0038405729373609) * r + 0.0276438810333863) * r
                 + 0.1607979714918209) * r + 0.9761690190917186) * r
               + 0.3374754822726147;
    return y < 0.0 ? -x : x;
}

static void print_fixed6(int64_t val_e6) {
    int64_t whole = val_e6 / 1000000;
    int64_t frac = val_e6 % 1000000;
    printf("%lld.%06lld", (long long)whole, (long long)frac);
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_paths = scale * BASE_PATHS;

    uint64_t v0[32];
    uint64_t v1[32];
    for (int k = 0; k < 32; ++k) {
        v0[k] = 1ULL << (31 - k);
    }
    v1[0] = 1ULL << 31;
    for (int k = 1; k < 32; ++k) {
        v1[k] = v1[k - 1] ^ (v1[k - 1] >> 1);
    }

    double dt = MATURITY / (double)STEPS;
    double sqrt_dt = sqrt(dt);
    double drift = (RATE - 0.5 * SIGMA * SIGMA) * dt;
    double vol_step = SIGMA * sqrt_dt;
    double disc = det_exp(-RATE * MATURITY);

    int64_t hist[HIST_BINS];
    for (int i = 0; i < HIST_BINS; ++i) hist[i] = 0;

    uint64_t x0 = 0;
    uint64_t x1 = 0;
    double sum_call = 0.0;
    double sum_put = 0.0;
    double sum_asian = 0.0;
    double sum_barrier = 0.0;
    int64_t ko_count = 0;
    Fnv64 h = {FNV64_OFF_HI, FNV64_OFF_LO};

    for (int p = 1; p <= n_paths; ++p) {
        int c = ctz32((uint64_t)p);
        x0 ^= v0[c];
        x1 ^= v1[c];
        double s = S0;
        double s_sum = 0.0;
        int ko = 0;
        for (int pair = 0; pair < STEP_PAIRS; ++pair) {
            uint64_t s0 = (506952121ULL * (uint64_t)(pair * 2 + 1)) & U32_MASK;
            uint64_t s1 = (506952121ULL * (uint64_t)(pair * 2 + 2)) & U32_MASK;
            double u0 = ((double)mix32(x0, s0) + 0.5) * INV_2P32;
            double u1 = ((double)mix32(x1, s1) + 0.5) * INV_2P32;
            s = s * det_exp(drift + vol_step * inv_norm(u0));
            if (s >= BARRIER) ko = 1;
            s_sum = s_sum + s;
            s = s * det_exp(drift + vol_step * inv_norm(u1));
            if (s >= BARRIER) ko = 1;
            s_sum = s_sum + s;
        }
        double pay_call = s > STRIKE ? (s - STRIKE) : 0.0;
        double pay_put = STRIKE > s ? (STRIKE - s) : 0.0;
        double avg_s = s_sum / 32.0;
        double pay_asian = avg_s > STRIKE ? (avg_s - STRIKE) : 0.0;
        double pay_bar = (ko == 0 && s > STRIKE) ? (s - STRIKE) : 0.0;

        sum_call += pay_call;
        sum_put += pay_put;
        sum_asian += pay_asian;
        sum_barrier += pay_bar;
        ko_count += ko;

        int64_t bin = (int64_t)((s - 50.0) / 8.0);
        if (bin < 0) bin = 0;
        if (bin > 15) bin = 15;
        hist[bin] += 1;

        int64_t q_call = (int64_t)(pay_call * 1000.0 + 0.5);
        int64_t q_asian = (int64_t)(pay_asian * 1000.0 + 0.5);
        int64_t q_bar = (int64_t)(pay_bar * 1000.0 + 0.5);
        h = fnv64_u32(h, (uint64_t)q_call & U32_MASK);
        h = fnv64_u32(h, (uint64_t)q_asian & U32_MASK);
        h = fnv64_u32(h, (uint64_t)q_bar & U32_MASK);
    }

    Fnv64 hh = {FNV64_OFF_HI, FNV64_OFF_LO};
    for (int i = 0; i < HIST_BINS; ++i) {
        hh = fnv64_u32(hh, (uint64_t)hist[i] & U32_MASK);
    }

    double inv_n = disc / (double)n_paths;
    int64_t call_e6 = (int64_t)(sum_call * inv_n * 1000000.0 + 0.5);
    int64_t put_e6 = (int64_t)(sum_put * inv_n * 1000000.0 + 0.5);
    int64_t asian_e6 = (int64_t)(sum_asian * inv_n * 1000000.0 + 0.5);
    int64_t bar_e6 = (int64_t)(sum_barrier * inv_n * 1000000.0 + 0.5);

    char h_hi[9], h_lo[9], hh_hi[9], hh_lo[9];
    u32_to_hex(h.hi, h_hi);
    u32_to_hex(h.lo, h_lo);
    u32_to_hex(hh.hi, hh_hi);
    u32_to_hex(hh.lo, hh_lo);

    printf("mc_options scale=%d paths=%d steps=%d barrier=130\n",
           scale, n_paths, STEPS);
    printf("prices call=");
    print_fixed6(call_e6);
    printf(" put=");
    print_fixed6(put_e6);
    printf(" asian=");
    print_fixed6(asian_e6);
    printf(" barrier=");
    print_fixed6(bar_e6);
    printf(" knockouts=%lld\n", (long long)ko_count);
    printf("checksum hist_fnv64=%s%s fnv64=%s%s\n", hh_hi, hh_lo, h_hi, h_lo);
    return 0;
}
