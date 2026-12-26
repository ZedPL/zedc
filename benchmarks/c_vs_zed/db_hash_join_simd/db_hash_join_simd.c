/*
 * In-Memory Linear-Probing Open-Addressed Hash Join Benchmark (C99 Reference).
 *
 * Deterministic workload (fixed seeds, zero external inputs, CLI scale >= 1):
 *   - Build relation: N_BUILD = 65536 rows (unique 30-bit keys, val_a, val_b, dept)
 *   - Hash table: HT_CAP = 131072 (50% load factor) SoA linear-probing open-addressed table
 *     using combined FNV-1a + Murmur3 fmix32 key mixing
 *   - Probe relation: N_PROBE = 262144 rows (75% hits, 25% disjoint misses)
 *   - 4-wide vectorized/unrolled batch hash-mix + linear-probing join + 1024-bucket grouped sum
 *   - Exact split-u32 64-bit FNV-1a aggregate checksum over totals and all 1024 group buckets
 *
 * Bit-exact parity with Pure Zed (`db_hash_join_simd.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BUILD = 65536,
    HT_CAP = 131072,
    HT_MASK = 131071,
    N_PROBE = 262144,
    N_GROUPS = 1024,
    GROUP_MASK = 1023,
    ROUNDS_PER_SCALE = 4,
    EMPTY_KEY = -1,
    PACK_SHIFT = 18,
    PACK_MASK = 262143
};

static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t KEY_BUILD_MASK = 1073741823LL;
static const int64_t KEY_MISS_BIT = 1073741824LL;
static const int64_t BUILD_STRIDE = 2654435761LL;
static const int64_t FNV_OFFSET_32 = 2166136261LL;
static const int64_t FNV_PRIME_32 = 16777619LL;
static const int64_t MURMUR_C1 = 2246822507LL; /* 0x85ebca6b */
static const int64_t MURMUR_C2 = 3266489909LL; /* 0xc2b2ae35 */
static const int64_t U32_MASK = 4294967295LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline int64_t hash_key_mix(int64_t key) {
    int64_t h = (((key ^ FNV_OFFSET_32) & LCG_MASK) * FNV_PRIME_32) & LCG_MASK;
    h = (h ^ (h >> 16)) & LCG_MASK;
    h = (h * MURMUR_C1) & LCG_MASK;
    h = (h ^ (h >> 13)) & LCG_MASK;
    h = (h * MURMUR_C2) & LCG_MASK;
    return (h ^ (h >> 16)) & LCG_MASK;
}

static inline Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t xlo = (uint64_t)h.lo ^ (uint64_t)(v & U32_MASK);
    uint64_t xhi = (uint64_t)h.hi ^ (uint64_t)((v >> 32) & U32_MASK);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static inline int64_t probe_slot(const int64_t *ht_key, int64_t key, int64_t start_slot) {
    int64_t slot = start_slot;
    int64_t steps = 0;
    while (steps < HT_CAP) {
        int64_t k = ht_key[slot];
        int64_t nsteps = steps + 1;
        if (k == key) {
            return (nsteps << PACK_SHIFT) + (slot + 1);
        }
        if (k == EMPTY_KEY) {
            return (nsteps << PACK_SHIFT);
        }
        slot = (slot + 1) & HT_MASK;
        steps = nsteps;
    }
    return (steps << PACK_SHIFT);
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return fallback;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return fallback;
        }
    }
    return acc > 0 ? acc : fallback;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t val = 1;
    int found = 0;
    for (int i = 1; i < argc && !found; ) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            val = parse_pos_int(argv[i + 1], 1);
            found = 1;
            i += 2;
        } else if (argv[i][0] != '-') {
            val = parse_pos_int(argv[i], 1);
            found = 1;
            i += 1;
        } else {
            i += 1;
        }
    }
    if (val < 1) {
        return 1;
    }
    if (val > 8) {
        return 8;
    }
    return val;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t rounds = scale * ROUNDS_PER_SCALE;

    int64_t *b_key = (int64_t *)malloc((size_t)N_BUILD * sizeof(int64_t));
    int64_t *b_val_a = (int64_t *)malloc((size_t)N_BUILD * sizeof(int64_t));
    int64_t *b_val_b = (int64_t *)malloc((size_t)N_BUILD * sizeof(int64_t));
    int64_t *b_dept = (int64_t *)malloc((size_t)N_BUILD * sizeof(int64_t));

    int64_t *ht_key = (int64_t *)malloc((size_t)HT_CAP * sizeof(int64_t));
    int64_t *ht_val_a = (int64_t *)malloc((size_t)HT_CAP * sizeof(int64_t));
    int64_t *ht_val_b = (int64_t *)malloc((size_t)HT_CAP * sizeof(int64_t));
    int64_t *ht_dept = (int64_t *)malloc((size_t)HT_CAP * sizeof(int64_t));

    int64_t *p_key = (int64_t *)malloc((size_t)N_PROBE * sizeof(int64_t));
    int64_t *p_qty = (int64_t *)malloc((size_t)N_PROBE * sizeof(int64_t));
    int64_t *p_price = (int64_t *)malloc((size_t)N_PROBE * sizeof(int64_t));
    int64_t *p_disc = (int64_t *)malloc((size_t)N_PROBE * sizeof(int64_t));

    int64_t *group_sum = (int64_t *)calloc((size_t)N_GROUPS, sizeof(int64_t));

    if (!b_key || !b_val_a || !b_val_b || !b_dept ||
        !ht_key || !ht_val_a || !ht_val_b || !ht_dept ||
        !p_key || !p_qty || !p_price || !p_disc || !group_sum) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t total_matches = 0;
    int64_t total_probes = 0;
    int64_t total_revenue = 0;
    int64_t total_weighted = 0;

    for (int64_t r = 0; r < rounds; ++r) {
        /* 1. Generate 65536 unique build rows */
        int64_t r_off = (r + 1) * 104729LL + 17LL;
        int64_t r_mix = r * 997LL;
        for (int64_t i = 0; i < N_BUILD; ++i) {
            int64_t k = (i * BUILD_STRIDE + r_off) & KEY_BUILD_MASK;
            int64_t s1 = lcg_next(k + i * 31LL + r_mix);
            int64_t s2 = lcg_next(s1);
            b_key[i] = k;
            b_val_a[i] = (s1 & 65535LL) + 100LL;
            b_val_b[i] = (s2 & 1023LL) + 1LL;
            b_dept[i] = (s2 >> 10) & GROUP_MASK;
        }

        /* 2. Clear hash table keys */
        for (int64_t i = 0; i < HT_CAP; ++i) {
            ht_key[i] = EMPTY_KEY;
        }

        /* 3. Build open-addressed linear-probing SoA hash table */
        for (int64_t i = 0; i < N_BUILD; ++i) {
            int64_t k = b_key[i];
            int64_t slot = hash_key_mix(k) & HT_MASK;
            while (ht_key[slot] != EMPTY_KEY) {
                slot = (slot + 1) & HT_MASK;
            }
            ht_key[slot] = k;
            ht_val_a[slot] = b_val_a[i];
            ht_val_b[slot] = b_val_b[i];
            ht_dept[slot] = b_dept[i];
        }

        /* 4. Generate 262144 probe rows (75% match, 25% guaranteed miss) */
        int64_t st = lcg_next(901247LL + (r + 1) * 350377LL);
        for (int64_t i = 0; i < N_PROBE; ++i) {
            int64_t s1 = lcg_next(st);
            int64_t s2 = lcg_next(s1);
            if ((i & 3LL) != 3LL) {
                int64_t tidx = (s1 >> 8) & (N_BUILD - 1);
                p_key[i] = b_key[tidx];
            } else {
                p_key[i] = KEY_MISS_BIT + (s1 & KEY_BUILD_MASK);
            }
            p_qty[i] = (s2 & 31LL) + 1LL;
            p_price[i] = ((s2 >> 5) & 4095LL) + 50LL;
            p_disc[i] = (s2 >> 17) & 31LL;
            st = s2;
        }

        /* 5. 4-wide batched SIMD-style hash-mix + linear-probing join + grouped sum */
        for (int64_t i = 0; i < N_PROBE; i += 4) {
            int64_t k0 = p_key[i];
            int64_t k1 = p_key[i + 1];
            int64_t k2 = p_key[i + 2];
            int64_t k3 = p_key[i + 3];

            int64_t s0 = hash_key_mix(k0) & HT_MASK;
            int64_t s1 = hash_key_mix(k1) & HT_MASK;
            int64_t s2 = hash_key_mix(k2) & HT_MASK;
            int64_t s3 = hash_key_mix(k3) & HT_MASK;

            int64_t r0 = probe_slot(ht_key, k0, s0);
            int64_t r1 = probe_slot(ht_key, k1, s1);
            int64_t r2 = probe_slot(ht_key, k2, s2);
            int64_t r3 = probe_slot(ht_key, k3, s3);

            total_probes += (r0 >> PACK_SHIFT) + (r1 >> PACK_SHIFT) +
                            (r2 >> PACK_SHIFT) + (r3 >> PACK_SHIFT);

            int64_t p0 = r0 & PACK_MASK;
            if (p0 > 0) {
                int64_t sl = p0 - 1;
                int64_t qty = p_qty[i];
                int64_t rev = qty * (p_price[i] - p_disc[i]) + ht_val_a[sl];
                int64_t wt = qty * ht_val_b[sl];
                int64_t d = ht_dept[sl];
                group_sum[d] += rev;
                total_matches += 1;
                total_revenue += rev;
                total_weighted += wt;
            }

            int64_t p1 = r1 & PACK_MASK;
            if (p1 > 0) {
                int64_t sl = p1 - 1;
                int64_t qty = p_qty[i + 1];
                int64_t rev = qty * (p_price[i + 1] - p_disc[i + 1]) + ht_val_a[sl];
                int64_t wt = qty * ht_val_b[sl];
                int64_t d = ht_dept[sl];
                group_sum[d] += rev;
                total_matches += 1;
                total_revenue += rev;
                total_weighted += wt;
            }

            int64_t p2 = r2 & PACK_MASK;
            if (p2 > 0) {
                int64_t sl = p2 - 1;
                int64_t qty = p_qty[i + 2];
                int64_t rev = qty * (p_price[i + 2] - p_disc[i + 2]) + ht_val_a[sl];
                int64_t wt = qty * ht_val_b[sl];
                int64_t d = ht_dept[sl];
                group_sum[d] += rev;
                total_matches += 1;
                total_revenue += rev;
                total_weighted += wt;
            }

            int64_t p3 = r3 & PACK_MASK;
            if (p3 > 0) {
                int64_t sl = p3 - 1;
                int64_t qty = p_qty[i + 3];
                int64_t rev = qty * (p_price[i + 3] - p_disc[i + 3]) + ht_val_a[sl];
                int64_t wt = qty * ht_val_b[sl];
                int64_t d = ht_dept[sl];
                group_sum[d] += rev;
                total_matches += 1;
                total_revenue += rev;
                total_weighted += wt;
            }
        }
    }

    Hash64 h = {3421674724U, 2216829733U};
    h = fnv_step(h, scale);
    h = fnv_step(h, N_BUILD);
    h = fnv_step(h, N_PROBE);
    h = fnv_step(h, HT_CAP);
    h = fnv_step(h, rounds);
    h = fnv_step(h, total_matches);
    h = fnv_step(h, total_probes);
    h = fnv_step(h, total_revenue);
    h = fnv_step(h, total_weighted);
    for (int64_t g = 0; g < N_GROUPS; ++g) {
        h = fnv_step(h, group_sum[g]);
    }

    printf(
        "db_hash_join_simd scale=%" PRId64 " build=%d probe=%d ht_cap=%d rounds=%" PRId64
        " matches=%" PRId64 " probes=%" PRId64 " revenue=%" PRId64 " weighted=%" PRId64
        " fnv64=%08x%08x\n",
        scale,
        N_BUILD,
        N_PROBE,
        HT_CAP,
        rounds,
        total_matches,
        total_probes,
        total_revenue,
        total_weighted,
        h.hi,
        h.lo
    );

    free(b_key);
    free(b_val_a);
    free(b_val_b);
    free(b_dept);
    free(ht_key);
    free(ht_val_a);
    free(ht_val_b);
    free(ht_dept);
    free(p_key);
    free(p_qty);
    free(p_price);
    free(p_disc);
    free(group_sum);

    return 0;
}
