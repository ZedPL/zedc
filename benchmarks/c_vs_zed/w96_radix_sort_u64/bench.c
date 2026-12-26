/*
 * 8-Pass LSD 256-Bucket Radix Sort over 262,144 Deterministic 64-Bit Unsigned Keys (C99).
 *
 * Bit-exact C99 reference for `benchmarks/c_vs_zed/w96_radix_sort_u64/bench.zed`.
 * Generates 262,144 strictly distinct 64-bit unsigned keys via a 4-round bijective
 * Feistel network, sorts them with 8-pass LSD 256-bucket radix sort, verifies strict
 * unsigned monotonicity, and prints the index-weighted 64-bit checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_KEYS = 262144,
    N_PASSES = 8,
    N_BUCKETS = 256,
};

static const uint32_t FEISTEL_M1 = 668265261u;
static const uint32_t FEISTEL_M2 = 374761393u;
static const uint32_t FEISTEL_K0 = 0x1a2b3c4du;
static const uint32_t FEISTEL_K1 = 0x2f3e4d5cu;
static const uint32_t FEISTEL_K2 = 0x31415926u;
static const uint32_t FEISTEL_K3 = 0x27182818u;

static inline uint32_t feistel_f(uint32_t x, uint32_t k) {
    uint32_t t = (x ^ k) * FEISTEL_M1;
    t ^= t >> 15;
    t *= FEISTEL_M2;
    t ^= t >> 13;
    return t;
}

static inline uint64_t gen_key(uint32_t idx) {
    uint32_t hi = 0u;
    uint32_t lo = idx;
    hi ^= feistel_f(lo, FEISTEL_K0);
    lo ^= feistel_f(hi, FEISTEL_K1);
    hi ^= feistel_f(lo, FEISTEL_K2);
    lo ^= feistel_f(hi, FEISTEL_K3);
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static void radix_sort_u64(uint64_t *keys, uint64_t *tmp, int n) {
    uint32_t counts[N_BUCKETS];
    uint32_t offsets[N_BUCKETS];
    uint64_t *src = keys;
    uint64_t *dst = tmp;

    for (int pass = 0; pass < N_PASSES; pass++) {
        int shift = pass * 8;
        for (int b = 0; b < N_BUCKETS; b++) {
            counts[b] = 0u;
        }
        for (int i = 0; i < n; i++) {
            uint32_t bucket = (uint32_t)((src[i] >> shift) & 255u);
            counts[bucket]++;
        }
        uint32_t acc = 0u;
        for (int b = 0; b < N_BUCKETS; b++) {
            offsets[b] = acc;
            acc += counts[b];
        }
        for (int i = 0; i < n; i++) {
            uint64_t k = src[i];
            uint32_t bucket = (uint32_t)((k >> shift) & 255u);
            uint32_t pos = offsets[bucket]++;
            dst[pos] = k;
        }
        uint64_t *swap = src;
        src = dst;
        dst = swap;
    }
}

int main(void) {
    uint64_t *keys = (uint64_t *)malloc((size_t)N_KEYS * sizeof(uint64_t));
    uint64_t *tmp = (uint64_t *)malloc((size_t)N_KEYS * sizeof(uint64_t));
    if (keys == NULL || tmp == NULL) {
        free(keys);
        free(tmp);
        return 1;
    }

    for (int i = 0; i < N_KEYS; i++) {
        keys[i] = gen_key((uint32_t)i);
    }

    radix_sort_u64(keys, tmp, N_KEYS);

    int violations = 0;
    uint64_t weighted_sum = 0u;
    uint64_t weighted_xor = 0u;
    for (int i = 0; i < N_KEYS; i++) {
        uint64_t k = keys[i];
        if (i > 0 && !(keys[i - 1] < k)) {
            violations++;
        }
        uint64_t term = k * (uint64_t)(i + 1);
        weighted_sum += term;
        weighted_xor ^= term;
    }

    int strict_mono = (violations == 0) ? 1 : 0;
    uint64_t min_key = keys[0];
    uint64_t max_key = keys[N_KEYS - 1];

    printf(
        "w96_radix_sort_u64 n=%d passes=%d buckets=%d strict_mono=%d violations=%d"
        " min=%016" PRIx64 " max=%016" PRIx64 " weighted_sum=%016" PRIx64
        " weighted_xor=%016" PRIx64 "\n",
        N_KEYS,
        N_PASSES,
        N_BUCKETS,
        strict_mono,
        violations,
        min_key,
        max_key,
        weighted_sum,
        weighted_xor
    );

    free(keys);
    free(tmp);
    return strict_mono ? 0 : 1;
}
