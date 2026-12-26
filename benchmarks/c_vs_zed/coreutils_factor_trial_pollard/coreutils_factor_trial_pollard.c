/*
 * Deterministic 52-Bit Composite Semiprime Factorization (`factor` workload):
 * Mod-30 Wheel Trial Division + Pollard-Rho (Brent Cycle-Finding with Batched GCD
 * and 2-Limb Base-2^26 Montgomery Multiplication) + Exact Prime Factor Verification.
 *
 * Bit-exact C99 counterpart to `coreutils_factor_trial_pollard.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_COUNT = 12000,
    LIMB_BITS = 26,
    LIMB_BASE = 67108864,
    LIMB_MASK = 67108863,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 135792468,
    SEED_STRIDE = 26544357,
    TRIAL_LIMIT = 1009,
    RHO_BATCH = 64,
    RHO_MAX_ATTEMPTS = 64,
    WHEEL_PRIME_MIN = 11,
    WHEEL_PRIME_SPAN = 980,
    RHO_PRIME_MIN = 524288,
    RHO_PRIME_MASK = 2097151,
    Q_MARGIN = 4096,
    SMALL_PRIME_COUNT = 12,
    MR_BASE_COUNT = 7
};

static const int64_t BIT51 = 2251799813685248LL;
static const int64_t BIT52 = 4503599627370496LL;
static const int64_t BIT52_MAX = 4503599627370495LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

static const int64_t WHEEL_INC[8] = {4, 2, 4, 2, 4, 6, 2, 6};
static const int64_t SMALL_PRIMES[SMALL_PRIME_COUNT] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37
};
static const int64_t MR_BASES[MR_BASE_COUNT] = {
    2LL, 325LL, 9375LL, 28178LL, 450775LL, 9780504LL, 1795265022LL
};

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n;
    int64_t n0;
    int64_t n1;
    int64_t n_inv;
    int64_t one_m;
    int64_t r2;
} MontCtx;

typedef struct {
    int64_t total_numbers;
    int64_t prime_factor_sum;
    int64_t wheel_hits;
    int64_t rho_hits;
    int64_t verified;
    int64_t verify_err;
    int64_t max_factor;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t abs_diff(int64_t a, int64_t b) {
    return a >= b ? (a - b) : (b - a);
}

static int64_t gcd_i64(int64_t a, int64_t b) {
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int64_t mont_inv26(int64_t n0) {
    int64_t inv = 1;
    for (int i = 0; i < 5; ++i) {
        int64_t prod = (n0 * inv) & (int64_t)LIMB_MASK;
        int64_t term = ((int64_t)LIMB_BASE + 2 - prod) & (int64_t)LIMB_MASK;
        inv = (inv * term) & (int64_t)LIMB_MASK;
    }
    return ((int64_t)LIMB_BASE - inv) & (int64_t)LIMB_MASK;
}

static MontCtx mont_init(int64_t n) {
    MontCtx mc;
    mc.n = n;
    mc.n0 = n & (int64_t)LIMB_MASK;
    mc.n1 = n >> LIMB_BITS;
    mc.n_inv = mont_inv26(mc.n0);
    mc.one_m = BIT52 % n;
    int64_t r = mc.one_m;
    for (int i = 0; i < 52; ++i) {
        int64_t d = r + r;
        r = d >= n ? (d - n) : d;
    }
    mc.r2 = r;
    return mc;
}

static int64_t mont_add(int64_t a, int64_t b, int64_t n) {
    int64_t s = a + b;
    return s >= n ? (s - n) : s;
}

static int64_t mont_mul(int64_t a, int64_t b, MontCtx mc) {
    int64_t a0 = a & (int64_t)LIMB_MASK;
    int64_t a1 = a >> LIMB_BITS;
    int64_t b0 = b & (int64_t)LIMB_MASK;
    int64_t b1 = b >> LIMB_BITS;
    int64_t p0 = a0 * b0;
    int64_t m0 = ((p0 & (int64_t)LIMB_MASK) * mc.n_inv) & (int64_t)LIMB_MASK;
    int64_t c0 = (p0 + m0 * mc.n0) >> LIMB_BITS;
    int64_t s1 = a0 * b1 + m0 * mc.n1 + c0;
    int64_t t0 = s1 & (int64_t)LIMB_MASK;
    int64_t t1 = s1 >> LIMB_BITS;
    int64_t q0 = t0 + a1 * b0;
    int64_t m1 = ((q0 & (int64_t)LIMB_MASK) * mc.n_inv) & (int64_t)LIMB_MASK;
    int64_t c1 = (q0 + m1 * mc.n0) >> LIMB_BITS;
    int64_t s2 = t1 + a1 * b1 + m1 * mc.n1 + c1;
    return s2 >= mc.n ? (s2 - mc.n) : s2;
}

static int64_t mont_pow(int64_t base_m, int64_t exp, MontCtx mc) {
    int64_t res = mc.one_m;
    int64_t b = base_m;
    int64_t e = exp;
    while (e > 0) {
        if ((e & 1) != 0) {
            res = mont_mul(res, b, mc);
        }
        b = mont_mul(b, b, mc);
        e >>= 1;
    }
    return res;
}

static int64_t mr_witness_pass(MontCtx mc, int64_t d, int64_t s, int64_t minus1_m, int64_t base) {
    int64_t a = base % mc.n;
    if (a == 0) {
        return 1;
    }
    int64_t a_m = mont_mul(a, mc.r2, mc);
    int64_t x = mont_pow(a_m, d, mc);
    if (x == mc.one_m || x == minus1_m) {
        return 1;
    }
    for (int64_t r = 1; r < s; ++r) {
        x = mont_mul(x, x, mc);
        if (x == minus1_m) {
            return 1;
        }
    }
    return 0;
}

static int64_t is_prime_52(int64_t n) {
    if (n < 2) {
        return 0;
    }
    for (int i = 0; i < SMALL_PRIME_COUNT; ++i) {
        int64_t p = SMALL_PRIMES[i];
        if (n == p) {
            return 1;
        }
        if (n % p == 0) {
            return 0;
        }
    }
    if (n < 1681) {
        return 1;
    }
    MontCtx mc = mont_init(n);
    int64_t minus1_m = n - mc.one_m;
    int64_t d = n - 1;
    int64_t s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        s += 1;
    }
    for (int i = 0; i < MR_BASE_COUNT; ++i) {
        if (!mr_witness_pass(mc, d, s, minus1_m, MR_BASES[i])) {
            return 0;
        }
    }
    return 1;
}

static int64_t next_prime_52(int64_t start) {
    int64_t cand = start < 3 ? 3 : ((start & 1) == 0 ? (start + 1) : start);
    while (!is_prime_52(cand)) {
        cand += 2;
    }
    return cand;
}

static int64_t gen_semiprime(int64_t idx) {
    int64_t s0 = lcg_next((SEED_BASE + idx * SEED_STRIDE) & (int64_t)M31);
    int64_t s1 = lcg_next(s0);
    int64_t s2 = lcg_next(s1);
    int64_t s3 = lcg_next(s2);
    int64_t p = 0;
    if ((idx & 3) == 0) {
        int64_t p0 = WHEEL_PRIME_MIN + (s1 % WHEEL_PRIME_SPAN);
        p = next_prime_52(p0);
    } else {
        int64_t p0 = RHO_PRIME_MIN + ((s1 >> 4) & (int64_t)RHO_PRIME_MASK);
        p = next_prime_52(p0);
    }
    int64_t q_lo = (BIT51 + p - 1) / p;
    int64_t q_hi = BIT52_MAX / p;
    int64_t q_span = q_hi - q_lo - Q_MARGIN;
    int64_t span = q_span > 1 ? q_span : 1;
    int64_t raw = ((s2 & 1048575LL) << 26) + (s3 & 67108863LL);
    int64_t q0 = q_lo + (raw % span);
    int64_t q = next_prime_52(q0);
    return p * q;
}

static int64_t wheel_find_factor(int64_t n) {
    if ((n & 1) == 0) {
        return 2;
    }
    if (n % 3 == 0) {
        return 3;
    }
    if (n % 5 == 0) {
        return 5;
    }
    int64_t d = 7;
    int64_t wi = 0;
    while (d <= TRIAL_LIMIT && d * d <= n) {
        if (n % d == 0) {
            return d;
        }
        d += WHEEL_INC[wi];
        wi = (wi + 1) & 7;
    }
    return 0;
}

static int64_t brent_step_mont(int64_t v_m, int64_t c_m, MontCtx mc) {
    int64_t sq = mont_mul(v_m, v_m, mc);
    return mont_add(sq, c_m, mc.n);
}

static int64_t brent_try_mont(MontCtx mc, int64_t attempt) {
    int64_t n = mc.n;
    int64_t c0 = (1 + attempt) % n;
    int64_t c = c0 == 0 ? 1 : c0;
    int64_t y0 = (2 + attempt) % n;
    int64_t y_init = y0 == 0 ? 1 : y0;
    int64_t c_m = mont_mul(c, mc.r2, mc);
    int64_t y = mont_mul(y_init, mc.r2, mc);
    int64_t x = y;
    int64_t ys = y;
    int64_t q = mc.one_m;
    int64_t r = 1;
    int64_t g = 1;

    while (g == 1) {
        x = y;
        for (int64_t i = 0; i < r; ++i) {
            y = brent_step_mont(y, c_m, mc);
        }
        int64_t k = 0;
        while (k < r && g == 1) {
            ys = y;
            int64_t rem = r - k;
            int64_t lim = rem < RHO_BATCH ? rem : RHO_BATCH;
            for (int64_t j = 0; j < lim; ++j) {
                y = brent_step_mont(y, c_m, mc);
                q = mont_mul(q, abs_diff(x, y), mc);
            }
            g = gcd_i64(q, n);
            k += lim;
        }
        r <<= 1;
    }

    if (g == n) {
        g = 1;
        while (g == 1) {
            ys = brent_step_mont(ys, c_m, mc);
            g = gcd_i64(abs_diff(x, ys), n);
        }
    }
    return g;
}

static int64_t pollard_rho_mont(int64_t n) {
    MontCtx mc = mont_init(n);
    for (int64_t attempt = 0; attempt < RHO_MAX_ATTEMPTS; ++attempt) {
        int64_t g = brent_try_mont(mc, attempt);
        if (g > 1 && g < n) {
            return g;
        }
    }
    return n;
}

static BenchSummary factor_one(int64_t n, BenchSummary sum) {
    int64_t d = wheel_find_factor(n);
    int64_t hit_wheel = d > 0 ? 1 : 0;
    int64_t f0 = hit_wheel ? d : pollard_rho_mont(n);
    int64_t other = f0 > 0 ? (n / f0) : 0;
    int64_t f1 = f0 <= other ? f0 : other;
    int64_t f2 = f0 <= other ? other : f0;
    int64_t ok = (n >= BIT51 && n <= BIT52_MAX && f1 > 1 && f2 > 1
        && f1 * f2 == n && is_prime_52(f1) && is_prime_52(f2)) ? 1 : 0;

    sum.total_numbers += 1;
    sum.prime_factor_sum += f1 + f2;
    sum.wheel_hits += hit_wheel;
    sum.rho_hits += (1 - hit_wheel);
    sum.verified += ok;
    sum.verify_err += (1 - ok);
    if (f2 > sum.max_factor) {
        sum.max_factor = f2;
    }
    sum.h = fnv_i64(fnv_i64(fnv_i64(sum.h, n), f1), f2);
    return sum;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int c = (unsigned char)s[i] - 48;
        if (c < 0 || c > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + c;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_count = (int64_t)BASE_COUNT * scale;
    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_count; ++i) {
        sum = factor_one(gen_semiprime(i), sum);
    }

    U64 h1 = fnv_i64(
        fnv_i64(fnv_i64(sum.h, sum.total_numbers), sum.prime_factor_sum),
        sum.wheel_hits
    );
    U64 hf = fnv_i64(
        fnv_i64(fnv_i64(h1, sum.rho_hits), sum.verified),
        sum.max_factor
    );
    int ok = (sum.verify_err == 0
        && sum.verified == total_count
        && sum.wheel_hits > 0
        && sum.rho_hits > 0);
    printf(
        "coreutils_factor_trial_pollard scale=%" PRId64 " count=%" PRId64
        " prime_factor_sum=%" PRId64 " wheel_hits=%" PRId64 " rho_hits=%" PRId64
        " verified=%" PRId64 " max_p=%" PRId64 " ok=%d checksum=%08" PRIx64 "%08" PRIx64 "\n",
        scale, sum.total_numbers, sum.prime_factor_sum, sum.wheel_hits, sum.rho_hits,
        sum.verified, sum.max_factor, ok ? 1 : 0, hf.hi, hf.lo
    );
    return ok ? 0 : 1;
}
