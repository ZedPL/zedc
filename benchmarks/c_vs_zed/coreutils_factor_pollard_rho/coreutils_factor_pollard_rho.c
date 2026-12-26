/*
 * 64-Bit Integer Prime Factorization (GNU coreutils `factor` workload):
 * Mod-30 Wheel Trial Division + Deterministic 7-Base Miller-Rabin Primality +
 * Brent's Cycle-Finding Pollard-Rho with Batched GCD & Exact Verification (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_factor_pollard_rho.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_COUNT = 256,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357,
    TRIAL_LIMIT = 1009,
    RHO_BATCH = 64,
    MAX_FACS = 64
};

static const int64_t FAST_MUL_LIMIT = 3037000499LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

static const int64_t WHEEL_INC[8] = {4, 2, 4, 2, 4, 6, 2, 6};
static const int64_t SMALL_PRIMES[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
static const int64_t MR_BASES[7] = {
    2LL, 325LL, 9375LL, 28178LL, 450775LL, 9780504LL, 1795265022LL
};

static const int64_t SPECIAL_NUMS[16] = {
    561LL,
    1105LL,
    1729LL,
    2465LL,
    2821LL,
    6601LL,
    8911LL,
    41041LL,
    341550071728321LL,
    2147483647LL,
    2305843009213693951LL,
    999999999999989LL,
    1000000016000000063LL,
    1125899906842623LL,
    1099511627775LL,
    4294967297LL
};

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t total_numbers;
    int64_t total_factors;
    int64_t prime_inputs;
    int64_t trial_factors;
    int64_t mr_calls;
    int64_t rho_calls;
    int64_t max_factor;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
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

static int64_t mul_mod(int64_t a0, int64_t b0, int64_t m) {
    int64_t a = a0 % m;
    int64_t b = b0 % m;
    if (m <= FAST_MUL_LIMIT) {
        return (a * b) % m;
    }
    int64_t res = 0;
    while (b > 0) {
        if ((b & 1) != 0) {
            int64_t r1 = res + a;
            res = r1 >= m ? (r1 - m) : r1;
        }
        int64_t a2 = a + a;
        a = a2 >= m ? (a2 - m) : a2;
        b >>= 1;
    }
    return res;
}

static int64_t pow_mod(int64_t base0, int64_t exp0, int64_t m) {
    int64_t res = 1 % m;
    int64_t base = base0 % m;
    int64_t exp = exp0;
    while (exp > 0) {
        if ((exp & 1) != 0) {
            res = mul_mod(res, base, m);
        }
        base = mul_mod(base, base, m);
        exp >>= 1;
    }
    return res;
}

static int64_t mr_witness_pass(int64_t n, int64_t d, int64_t s, int64_t base) {
    int64_t a = base % n;
    if (a == 0) {
        return 1;
    }
    int64_t x = pow_mod(a, d, n);
    if (x == 1 || x == n - 1) {
        return 1;
    }
    for (int64_t r = 1; r < s; ++r) {
        x = mul_mod(x, x, n);
        if (x == n - 1) {
            return 1;
        }
    }
    return 0;
}

static int64_t is_prime(int64_t n) {
    if (n < 2) {
        return 0;
    }
    for (int i = 0; i < 12; ++i) {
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
    int64_t d = n - 1;
    int64_t s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        s += 1;
    }
    for (int i = 0; i < 7; ++i) {
        if (!mr_witness_pass(n, d, s, MR_BASES[i])) {
            return 0;
        }
    }
    return 1;
}

static int64_t brent_step(int64_t v, int64_t c, int64_t n) {
    int64_t sq = mul_mod(v, v, n);
    int64_t sum = sq + c;
    return sum >= n ? (sum - n) : sum;
}

static int64_t pollard_brent(int64_t n) {
    if ((n & 1) == 0) {
        return 2;
    }
    for (int64_t attempt = 0; attempt < 64; ++attempt) {
        int64_t c = (1 + attempt) % n;
        if (c == 0) {
            c = 1;
        }
        int64_t y = (2 + attempt) % n;
        if (y == 0) {
            y = 1;
        }
        int64_t r = 1;
        int64_t q = 1;
        int64_t g = 1;
        int64_t x = y;
        int64_t ys = y;
        while (g == 1) {
            x = y;
            for (int64_t i = 0; i < r; ++i) {
                y = brent_step(y, c, n);
            }
            int64_t k = 0;
            while (k < r && g == 1) {
                ys = y;
                int64_t rem = r - k;
                int64_t lim = rem < RHO_BATCH ? rem : RHO_BATCH;
                for (int64_t j = 0; j < lim; ++j) {
                    y = brent_step(y, c, n);
                    q = mul_mod(q, abs_diff(x, y), n);
                }
                g = gcd_i64(q, n);
                k += lim;
            }
            r = r * 2;
        }
        if (g == n) {
            for (;;) {
                ys = brent_step(ys, c, n);
                g = gcd_i64(abs_diff(x, ys), n);
                if (g > 1) {
                    break;
                }
            }
        }
        if (g > 1 && g < n) {
            return g;
        }
    }
    return n;
}

static int64_t gen_number(int64_t idx) {
    int64_t s0 = lcg_next((SEED_BASE + idx * SEED_STRIDE) & M31);
    int64_t s1 = lcg_next(s0);
    int64_t s2 = lcg_next(s1);
    int64_t kind = idx % 4;
    if (kind == 0) {
        int64_t p1 = ((s1 >> 6) & 16777215LL) + 16777216LL;
        int64_t p2 = ((s2 >> 6) & 16777215LL) + 16777216LL;
        p1 = (p1 & ~1LL) + 1;
        p2 = (p2 & ~1LL) + 1;
        return p1 * p2;
    }
    if (kind == 1) {
        int64_t hi = ((s1 >> 2) & 536870911LL) + 134217728LL;
        int64_t lo = ((s2 >> 1) & 1073741823LL);
        int64_t v = hi * 1073741824LL + lo;
        return (v & ~1LL) + 1;
    }
    if (kind == 2) {
        int64_t acc = 1;
        for (int i = 0; i < 10; ++i) {
            if (((s1 >> (i * 2)) & 3) == 0) {
                int64_t p = SMALL_PRIMES[i];
                if (acc <= 1000000000LL) {
                    acc *= p;
                }
            }
        }
        int64_t cof = ((s2 >> 5) & 67108863LL) + 67108864LL;
        cof = (cof & ~1LL) + 1;
        return acc * cof;
    }
    int64_t slot = idx / 4;
    if (slot < 16) {
        return SPECIAL_NUMS[slot];
    }
    int64_t base = ((s1 >> 8) & 4194303LL) + 4194304LL;
    base = (base & ~1LL) + 1;
    if ((slot & 1) == 0) {
        return base * base;
    }
    return base * (base + 2);
}

static void sort_factors(int64_t *facs, int64_t nf) {
    for (int64_t i = 1; i < nf; ++i) {
        int64_t key = facs[i];
        int64_t j = i - 1;
        while (j >= 0 && facs[j] > key) {
            facs[j + 1] = facs[j];
            j -= 1;
        }
        facs[j + 1] = key;
    }
}

static void factor_and_verify(int64_t n0, BenchSummary *sum) {
    int64_t facs[MAX_FACS];
    int64_t nf = 0;
    int64_t trial_f = 0;
    int64_t mr_c = 0;
    int64_t rho_c = 0;
    int64_t n = n0;

    while ((n & 1) == 0) {
        facs[nf++] = 2;
        trial_f += 1;
        n >>= 1;
    }
    while (n % 3 == 0) {
        facs[nf++] = 3;
        trial_f += 1;
        n /= 3;
    }
    while (n % 5 == 0) {
        facs[nf++] = 5;
        trial_f += 1;
        n /= 5;
    }

    int64_t d = 7;
    int64_t wi = 0;
    while (d <= TRIAL_LIMIT && d * d <= n) {
        while (n % d == 0) {
            facs[nf++] = d;
            trial_f += 1;
            n /= d;
        }
        d += WHEEL_INC[wi];
        wi = (wi + 1) & 7;
    }

    if (n > 1) {
        int64_t stk[MAX_FACS];
        int64_t sp = 0;
        stk[sp++] = n;
        while (sp > 0) {
            int64_t cur = stk[--sp];
            if (cur <= 1) {
                continue;
            }
            mr_c += 1;
            if (is_prime(cur)) {
                facs[nf++] = cur;
            } else {
                rho_c += 1;
                int64_t fac = pollard_brent(cur);
                stk[sp++] = fac;
                stk[sp++] = cur / fac;
            }
        }
    }

    sort_factors(facs, nf);

    int64_t rem = n0;
    int64_t prev = 1;
    int64_t err = 0;
    U64 h = fnv_i64(fnv_i64(sum->h, n0), nf);
    int64_t max_f = sum->max_factor;
    for (int64_t i = 0; i < nf; ++i) {
        int64_t p = facs[i];
        if (p < 2 || p < prev || !is_prime(p) || rem % p != 0) {
            err += 1;
        } else {
            rem /= p;
        }
        if (p > max_f) {
            max_f = p;
        }
        prev = p;
        h = fnv_i64(h, p);
    }
    if (rem != 1) {
        err += 1;
    }

    sum->total_numbers += 1;
    sum->total_factors += nf;
    if (nf == 1) {
        sum->prime_inputs += 1;
    }
    sum->trial_factors += trial_f;
    sum->mr_calls += mr_c;
    sum->rho_calls += rho_c;
    sum->max_factor = max_f;
    sum->verify_err += err;
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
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
        int64_t n = gen_number(i);
        factor_and_verify(n, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, sum.total_numbers);
    hf = fnv_i64(hf, sum.total_factors);
    hf = fnv_i64(hf, sum.prime_inputs);
    hf = fnv_i64(hf, sum.trial_factors);
    hf = fnv_i64(hf, sum.mr_calls);
    hf = fnv_i64(hf, sum.rho_calls);
    hf = fnv_i64(hf, sum.max_factor);

    int64_t ok = (sum.verify_err == 0 && sum.total_numbers == total_count &&
                  sum.total_factors >= total_count && sum.rho_calls > 0 && sum.mr_calls > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_factor_pollard_rho scale=%" PRId64 " numbers=%" PRId64
        " factors=%" PRId64 " primes=%" PRId64 " trial_f=%" PRId64
        " mr=%" PRId64 " rho=%" PRId64 " max_p=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.total_numbers,
        sum.total_factors,
        sum.prime_inputs,
        sum.trial_factors,
        sum.mr_calls,
        sum.rho_calls,
        sum.max_factor,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
