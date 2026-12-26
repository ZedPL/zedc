/*
 * Banded Levenshtein Edit Distance Benchmark (C99).
 *
 * Wave 97 benchmark: w97_bench_11_levenshtein_band
 *   - NUM_PAIRS = 1024 deterministic string pairs
 *   - STR_LEN   = 256 symbols per string (alphabet size 16)
 *   - BAND_W    = 32 half-band width (2 * BAND_W + 1 = 65 active cells per row)
 *   - Double-buffered DP rows with scalar left-cell carry (zero per-pair heap allocation)
 *   - Prints exact sum, min, max of banded distances and FNV-1a 64-bit checksum
 */

#include <stdint.h>
#include <stdio.h>

#define NUM_PAIRS 1024
#define STR_LEN 256
#define BAND_W 32
#define ROW_LEN (STR_LEN + 1)
#define DIST_INF 1024

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define INITIAL_SEED 97110256LL

#define SYM_MASK 15
#define BYTE_MASK 255
#define OP_MASK 3
#define SUB_DELTA_MASK 7
#define PAIR_RATE_MASK 7
#define MUT_BASE 4
#define MUT_STEP 4

#define FNV_OFFSET 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    h ^= (uint64_t)b;
    h *= FNV_PRIME;
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static inline int min3_i32(int a, int b, int c) {
    int m = (a < b) ? a : b;
    return (c < m) ? c : m;
}

static int64_t gen_pair(int64_t seed, int pair_idx, int a[STR_LEN], int b[STR_LEN]) {
    for (int k = 0; k < STR_LEN; k++) {
        seed = lcg_next(seed);
        a[k] = (int)((seed >> 16) & SYM_MASK);
    }

    int mut_thresh = MUT_BASE + (pair_idx & PAIR_RATE_MASK) * MUT_STEP;
    int ai = 0;
    for (int bi = 0; bi < STR_LEN; bi++) {
        seed = lcg_next(seed);
        int r = (int)((seed >> 16) & BYTE_MASK);
        if (ai >= STR_LEN) {
            b[bi] = (int)((seed >> 8) & SYM_MASK);
        } else if (r < mut_thresh) {
            int op = (int)((seed >> 8) & OP_MASK);
            int delta = (int)((seed >> 10) & SUB_DELTA_MASK);
            if (op == 0) {
                b[bi] = (a[ai] + 1 + delta) & SYM_MASK;
                ai = ai + 1;
            } else if (op == 1) {
                b[bi] = (int)((seed >> 10) & SYM_MASK);
            } else if (op == 2) {
                if (ai + 1 < STR_LEN) {
                    b[bi] = a[ai + 1];
                    ai = ai + 2;
                } else {
                    b[bi] = (int)((seed >> 10) & SYM_MASK);
                    ai = STR_LEN;
                }
            } else {
                b[bi] = (a[ai] + 3 + delta) & SYM_MASK;
                ai = ai + 1;
            }
        } else {
            b[bi] = a[ai];
            ai = ai + 1;
        }
    }
    return seed;
}

static int banded_levenshtein(
    const int a[STR_LEN],
    const int b[STR_LEN],
    int dp_a[ROW_LEN],
    int dp_b[ROW_LEN]
) {
    int *prev = dp_a;
    int *curr = dp_b;

    for (int j = 0; j <= STR_LEN; j++) {
        prev[j] = (j <= BAND_W) ? j : DIST_INF;
    }

    for (int i = 1; i <= STR_LEN; i++) {
        int lo = (i > BAND_W) ? (i - BAND_W) : 1;
        int hi = (i + BAND_W < STR_LEN) ? (i + BAND_W) : STR_LEN;
        int left = (i <= BAND_W) ? i : DIST_INF;

        curr[0] = left;
        if (lo > 1) {
            curr[lo - 1] = DIST_INF;
        }

        int ai_sym = a[i - 1];
        for (int j = lo; j <= hi; j++) {
            int cost = (ai_sym == b[j - 1]) ? 0 : 1;
            int sub = prev[j - 1] + cost;
            int del = prev[j] + 1;
            int ins = left + 1;
            int best = min3_i32(sub, del, ins);
            curr[j] = best;
            left = best;
        }

        if (hi < STR_LEN) {
            curr[hi + 1] = DIST_INF;
        }

        int *tmp = prev;
        prev = curr;
        curr = tmp;
    }

    return prev[STR_LEN];
}

int main(void) {
    int a[STR_LEN];
    int b[STR_LEN];
    int dp_a[ROW_LEN];
    int dp_b[ROW_LEN];

    int64_t seed = INITIAL_SEED;
    int64_t sum_dist = 0;
    int min_dist = DIST_INF;
    int max_dist = 0;
    uint64_t dist_hash = FNV_OFFSET;

    for (int p = 0; p < NUM_PAIRS; p++) {
        seed = gen_pair(seed, p, a, b);
        int d = banded_levenshtein(a, b, dp_a, dp_b);
        sum_dist += (int64_t)d;
        if (d < min_dist) {
            min_dist = d;
        }
        if (d > max_dist) {
            max_dist = d;
        }
        dist_hash = fnv64_i64(dist_hash, (int64_t)d);
    }

    printf(
        "w97_levenshtein_band pairs=%d len=%d band=%d sum_dist=%lld "
        "min_dist=%d max_dist=%d fnv64=%016llx\n",
           NUM_PAIRS,
           STR_LEN,
           BAND_W,
           (long long)sum_dist,
           min_dist,
           max_dist,
           (unsigned long long)dist_hash);
    return 0;
}
