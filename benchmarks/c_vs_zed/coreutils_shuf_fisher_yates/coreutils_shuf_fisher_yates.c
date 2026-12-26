/*
 * Coreutils-Style Deterministic Fisher-Yates Permutation (`shuf`) Benchmark (C99):
 * Full 64-bit SplitMix64 Durstenfeld/Knuth Fisher-Yates shuffle over 500,000
 * integer records across deterministic rounds, computing a 64-bit positional
 * weighted checksum, bijection verification (exact sum + XOR), fixed-point and
 * ascending-run statistics, and FNV-1a summary digest.
 *
 * Bit-exact C99 counterpart to `coreutils_shuf_fisher_yates.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_RECORDS = 500000,
    BASE_ROUNDS = 24
};

static const uint64_t SEED_INIT = UINT64_C(0x123456789abcdef0);
static const uint64_t SM_INC = UINT64_C(0x9e3779b97f4a7c15);
static const uint64_t SM_M1 = UINT64_C(0xbf58476d1ce4e5b9);
static const uint64_t SM_M2 = UINT64_C(0x94d049bb133111eb);
static const uint64_t FNV_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV_PRIME = UINT64_C(0x00000100000001b3);

static inline uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += SM_INC);
    z = (z ^ (z >> 30)) * SM_M1;
    z = (z ^ (z >> 27)) * SM_M2;
    return z ^ (z >> 31);
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & UINT64_C(0xff);
        h *= FNV_PRIME;
    }
    return h;
}

static inline uint64_t fnv_u64(uint64_t h, uint64_t u) {
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & UINT64_C(0xff);
        h *= FNV_PRIME;
    }
    return h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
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
        if (argv[i][0] == '-' && argv[i][1] == '-' && argv[i][2] == 's' &&
            argv[i][3] == 'c' && argv[i][4] == 'a' && argv[i][5] == 'l' &&
            argv[i][6] == 'e' && argv[i][7] == '\0' && i + 1 < argc) {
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

typedef struct {
    uint64_t weighted_sum;
    int64_t fixed_pts;
    int64_t asc_runs;
    int64_t verify_err;
} RoundStats;

static RoundStats eval_round(const int64_t *arr, int64_t n) {
    const int64_t expected_sum = (n * (n - 1)) / 2;
    uint64_t wsum = 0;
    int64_t esum = 0;
    int64_t exor = 0;
    int64_t fixed_pts = 0;
    int64_t asc_runs = 0;
    int64_t prev = 0;

    for (int64_t i = 0; i < n; ++i) {
        int64_t v = arr[i];
        wsum += (uint64_t)(i + 1) * (uint64_t)(v + 1);
        esum += v;
        exor ^= v;
        if (v == i) {
            fixed_pts += 1;
        }
        if (i > 0 && v > prev) {
            asc_runs += 1;
        }
        prev = v;
    }

    RoundStats rs;
    rs.weighted_sum = wsum;
    rs.fixed_pts = fixed_pts;
    rs.asc_runs = asc_runs;
    rs.verify_err = (esum == expected_sum && exor == 0) ? 0 : 1;
    return rs;
}

static void shuffle_round(int64_t *arr, int64_t n, uint64_t *rng_state) {
    for (int64_t i = n - 1; i >= 1; --i) {
        uint64_t r = splitmix64_next(rng_state);
        int64_t j = (int64_t)(r % (uint64_t)(i + 1));
        if (i != j) {
            int64_t tmp = arr[i];
            arr[i] = arr[j];
            arr[j] = tmp;
        }
    }
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rounds = (int64_t)BASE_ROUNDS * scale;
    int64_t n = (int64_t)N_RECORDS;

    int64_t *arr = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (arr == NULL) {
        return 2;
    }
    for (int64_t i = 0; i < n; ++i) {
        arr[i] = i;
    }

    uint64_t rng_state = SEED_INIT;
    uint64_t total_wsum = 0;
    uint64_t fnv_h = FNV_OFFSET;
    int64_t total_fixed = 0;
    int64_t total_asc = 0;
    int64_t total_swaps = 0;
    int64_t verify_err = 0;

    for (int64_t r = 0; r < total_rounds; ++r) {
        shuffle_round(arr, n, &rng_state);
        RoundStats rs = eval_round(arr, n);
        total_wsum += rs.weighted_sum;
        total_fixed += rs.fixed_pts;
        total_asc += rs.asc_runs;
        total_swaps += (n - 1);
        verify_err += rs.verify_err;

        fnv_h = fnv_u64(fnv_h, rs.weighted_sum);
        fnv_h = fnv_i64(fnv_h, rs.fixed_pts);
        fnv_h = fnv_i64(fnv_h, rs.asc_runs);
        fnv_h = fnv_i64(fnv_h, arr[0]);
        fnv_h = fnv_i64(fnv_h, arr[n / 2]);
        fnv_h = fnv_i64(fnv_h, arr[n - 1]);
    }

    fnv_h = fnv_i64(fnv_h, total_rounds);
    fnv_h = fnv_i64(fnv_h, total_swaps);
    fnv_h = fnv_i64(fnv_h, total_fixed);
    fnv_h = fnv_i64(fnv_h, total_asc);
    fnv_h = fnv_u64(fnv_h, total_wsum);

    int64_t ok = (verify_err == 0 && total_swaps > 0 && total_asc > 0) ? 1 : 0;

    printf(
        "coreutils_shuf_fisher_yates scale=%" PRId64 " records=%" PRId64
        " rounds=%" PRId64 " swaps=%" PRId64 " fixed_pts=%" PRId64
        " asc_runs=%" PRId64 " ok=%" PRId64
        " weighted_checksum=%016" PRIx64 " fnv_checksum=%016" PRIx64 "\n",
        scale,
        n,
        total_rounds,
        total_swaps,
        total_fixed,
        total_asc,
        ok,
        total_wsum,
        fnv_h
    );

    free(arr);
    return ok ? 0 : 1;
}
