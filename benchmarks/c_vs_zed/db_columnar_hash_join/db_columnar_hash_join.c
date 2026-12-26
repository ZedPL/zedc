/*
 * Columnar Vectorized Hash Join + Bitmap Predicate Filter + Grouped SUM/MIN/MAX
 * Aggregation Benchmark (Strict C99 Reference).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs, 1x and 4x scales):
 *   - Dimension table: N_DIM = 32768 * scale rows (d_key, d_group, d_weight, d_tier)
 *   - Hash table build: open-addressing linear-probing SoA hash table (50% load factor)
 *   - Fact table: N_FACT = 262144 * scale rows (f_key, f_region, f_status, f_qty, f_price, f_disc)
 *   - Phase 1: 32-row chunked columnar bitmap predicate filter (4 predicates -> 32-bit mask)
 *   - Phase 2: bitmap-driven hash join probe (with mask==0 fast-skip) + grouped SUM/MIN/MAX/COUNT
 *   - Phase 3: split-u32 FNV-1a 64-bit checksum over global totals and all active groups
 *
 * Bit-exact parity with pure Zed (`db_columnar_hash_join.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_DIM = 32768,
    BASE_FACT = 262144,
    N_GROUPS = 256,
    WORD_BITS = 32
};

static const int64_t INIT_SEED = 820713LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t KEY_MASK = 1073741823LL;
static const int64_t KEY_XOR = 324478056LL;
static const int64_t MISS_BIT = 1073741824LL;
static const int64_t HASH_MULT = 2654435761LL;
static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;
static const int64_t INF_VAL = 9000000000000000000LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t *d_key;
    int64_t *d_group;
    int64_t *d_weight;
    int64_t *d_tier;
    int64_t n_dim;
} DimTable;

typedef struct {
    int64_t *f_key;
    int64_t *f_region;
    int64_t *f_status;
    int64_t *f_qty;
    int64_t *f_price;
    int64_t *f_disc;
    int64_t n_fact;
} FactTable;

typedef struct {
    int64_t *ht_key;
    int64_t *ht_val;
    int64_t cap;
    int64_t mask;
    int64_t build_probes;
} JoinHashTable;

typedef struct {
    int64_t g_cnt[N_GROUPS];
    int64_t g_sum[N_GROUPS];
    int64_t g_min[N_GROUPS];
    int64_t g_max[N_GROUPS];
    int64_t matched;
    int64_t probes;
} AggResult;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline int64_t hash_slot(int64_t key, int64_t mask) {
    int64_t mixed = key ^ (key >> 15);
    return (mixed * HASH_MULT) & mask;
}

static inline Hash64 fnv64_mix_u32(Hash64 h, int64_t w) {
    int64_t xlo = (h.lo ^ (w & U32_MASK)) & U32_MASK;
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & U32_MASK;
    return out;
}

static inline Hash64 fnv64_mix_i64(Hash64 h, int64_t v) {
    int64_t lo = v & U32_MASK;
    int64_t hi = (v >> 32) & U32_MASK;
    return fnv64_mix_u32(fnv64_mix_u32(h, lo), hi);
}

static int64_t next_pow2_at_least(int64_t target) {
    int64_t cap = 64;
    while (cap < target) {
        cap <<= 1;
    }
    return cap;
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000LL) {
            return 1;
        }
        acc = acc * 10LL + (int64_t)d;
    }
    return (acc > 0 && acc <= 1000000LL) ? acc : 1;
}

static int64_t init_dim_table(DimTable *dim, int64_t n_dim, int64_t seed) {
    dim->n_dim = n_dim;
    dim->d_key = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim->d_group = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim->d_weight = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim->d_tier = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    if (!dim->d_key || !dim->d_group || !dim->d_weight || !dim->d_tier) {
        return -1;
    }
    int64_t s = seed;
    for (int64_t i = 0; i < n_dim; i++) {
        int64_t key = (((i + 1LL) * HASH_MULT) & KEY_MASK) ^ KEY_XOR;
        s = lcg_next(s);
        int64_t grp = (s >> 12) & 255LL;
        int64_t wt = 1LL + ((s >> 20) & 15LL);
        s = lcg_next(s);
        int64_t tier = (s >> 18) & 7LL;
        dim->d_key[i] = key;
        dim->d_group[i] = grp;
        dim->d_weight[i] = wt;
        dim->d_tier[i] = tier;
    }
    return s;
}

static int build_hash_table(const DimTable *dim, JoinHashTable *ht) {
    int64_t cap = next_pow2_at_least(dim->n_dim * 2LL);
    ht->cap = cap;
    ht->mask = cap - 1LL;
    ht->build_probes = 0;
    ht->ht_key = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    ht->ht_val = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    if (!ht->ht_key || !ht->ht_val) {
        return 0;
    }
    for (int64_t i = 0; i < cap; i++) {
        ht->ht_key[i] = -1LL;
        ht->ht_val[i] = 0LL;
    }
    int64_t probes = 0;
    for (int64_t i = 0; i < dim->n_dim; i++) {
        int64_t k = dim->d_key[i];
        int64_t slot = hash_slot(k, ht->mask);
        while (ht->ht_key[slot] != -1LL) {
            slot = (slot + 1LL) & ht->mask;
            probes++;
        }
        probes++;
        ht->ht_key[slot] = k;
        ht->ht_val[slot] = i;
    }
    ht->build_probes = probes;
    return 1;
}

static int init_fact_table(FactTable *fact, const DimTable *dim, int64_t n_fact, int64_t seed) {
    fact->n_fact = n_fact;
    fact->f_key = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact->f_region = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact->f_status = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact->f_qty = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact->f_price = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact->f_disc = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    if (!fact->f_key || !fact->f_region || !fact->f_status ||
        !fact->f_qty || !fact->f_price || !fact->f_disc) {
        return 0;
    }
    int64_t s = seed;
    int64_t n_dim = dim->n_dim;
    for (int64_t r = 0; r < n_fact; r++) {
        s = lcg_next(s);
        int64_t hit_flag = (s >> 16) & 3LL;
        int64_t fk;
        if (hit_flag != 0LL) {
            int64_t idx = (s >> 3) % n_dim;
            fk = dim->d_key[idx];
        } else {
            fk = (s & KEY_MASK) | MISS_BIT;
        }
        int64_t reg = (s >> 18) & 15LL;
        int64_t st = (s >> 22) & 7LL;
        s = lcg_next(s);
        int64_t qty = 1LL + ((s >> 10) & 63LL);
        int64_t price = 100LL + ((s >> 16) & 4095LL);
        int64_t disc = (s >> 26) & 15LL;
        fact->f_key[r] = fk;
        fact->f_region[r] = reg;
        fact->f_status[r] = st;
        fact->f_qty[r] = qty;
        fact->f_price[r] = price;
        fact->f_disc[r] = disc;
    }
    return 1;
}

static int64_t build_predicate_bitmap(const FactTable *fact, int64_t *bitmap, int64_t n_words) {
    int64_t filtered = 0;
    for (int64_t w = 0; w < n_words; w++) {
        int64_t base = w * WORD_BITS;
        int64_t mask = 0;
        for (int64_t b = 0; b < WORD_BITS; b++) {
            int64_t r = base + b;
            int64_t reg = fact->f_region[r];
            int64_t st = fact->f_status[r];
            int64_t qty = fact->f_qty[r];
            int64_t disc = fact->f_disc[r];
            if (reg >= 2LL && reg <= 11LL && st != 0LL && st != 7LL &&
                qty >= 5LL && disc <= 11LL) {
                mask |= (1LL << b);
                filtered++;
            }
        }
        bitmap[w] = mask;
    }
    return filtered;
}

static void probe_and_aggregate(
    const DimTable *dim,
    const JoinHashTable *ht,
    const FactTable *fact,
    const int64_t *bitmap,
    int64_t n_words,
    AggResult *agg
) {
    for (int g = 0; g < N_GROUPS; g++) {
        agg->g_cnt[g] = 0;
        agg->g_sum[g] = 0;
        agg->g_min[g] = INF_VAL;
        agg->g_max[g] = -INF_VAL;
    }
    int64_t matched = 0;
    int64_t probes = 0;
    for (int64_t w = 0; w < n_words; w++) {
        int64_t mask = bitmap[w];
        if (mask == 0LL) {
            continue;
        }
        int64_t base = w * WORD_BITS;
        int64_t b = 0;
        while (mask != 0LL) {
            if ((mask & 1LL) != 0LL) {
                int64_t r = base + b;
                int64_t fk = fact->f_key[r];
                int64_t slot = hash_slot(fk, ht->mask);
                int64_t k = ht->ht_key[slot];
                probes++;
                while (k != -1LL && k != fk) {
                    slot = (slot + 1LL) & ht->mask;
                    k = ht->ht_key[slot];
                    probes++;
                }
                if (k == fk) {
                    int64_t drow = ht->ht_val[slot];
                    int64_t net = fact->f_qty[r] * fact->f_price[r] *
                                  (100LL - fact->f_disc[r]) * dim->d_weight[drow] +
                                  dim->d_tier[drow] * 17LL;
                    int64_t g = dim->d_group[drow];
                    agg->g_cnt[g]++;
                    agg->g_sum[g] += net;
                    if (net < agg->g_min[g]) {
                        agg->g_min[g] = net;
                    }
                    if (net > agg->g_max[g]) {
                        agg->g_max[g] = net;
                    }
                    matched++;
                }
            }
            mask >>= 1;
            b++;
        }
    }
    agg->matched = matched;
    agg->probes = probes;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1LL;
    int64_t n_dim = (int64_t)BASE_DIM * scale;
    int64_t n_fact = (int64_t)BASE_FACT * scale;
    int64_t n_words = n_fact / WORD_BITS;

    DimTable dim;
    int64_t s1 = init_dim_table(&dim, n_dim, INIT_SEED);
    if (s1 < 0) {
        return 1;
    }
    JoinHashTable ht;
    if (!build_hash_table(&dim, &ht)) {
        return 1;
    }
    FactTable fact;
    if (!init_fact_table(&fact, &dim, n_fact, s1)) {
        return 1;
    }
    int64_t *bitmap = (int64_t *)malloc((size_t)n_words * sizeof(int64_t));
    if (!bitmap) {
        return 1;
    }

    int64_t filtered = build_predicate_bitmap(&fact, bitmap, n_words);
    AggResult agg;
    probe_and_aggregate(&dim, &ht, &fact, bitmap, n_words, &agg);

    Hash64 hh;
    hh.hi = FNV_INIT_HI;
    hh.lo = FNV_INIT_LO;
    hh = fnv64_mix_i64(hh, scale);
    hh = fnv64_mix_i64(hh, n_dim);
    hh = fnv64_mix_i64(hh, n_fact);
    hh = fnv64_mix_i64(hh, ht.cap);
    hh = fnv64_mix_i64(hh, ht.build_probes);
    hh = fnv64_mix_i64(hh, filtered);
    hh = fnv64_mix_i64(hh, agg.matched);
    hh = fnv64_mix_i64(hh, agg.probes);

    int64_t active_groups = 0;
    int64_t total_sum = 0;
    int64_t global_min = INF_VAL;
    int64_t global_max = -INF_VAL;
    for (int64_t g = 0; g < N_GROUPS; g++) {
        if (agg.g_cnt[g] > 0) {
            active_groups++;
            total_sum += agg.g_sum[g];
            if (agg.g_min[g] < global_min) {
                global_min = agg.g_min[g];
            }
            if (agg.g_max[g] > global_max) {
                global_max = agg.g_max[g];
            }
            hh = fnv64_mix_i64(hh, g);
            hh = fnv64_mix_i64(hh, agg.g_cnt[g]);
            hh = fnv64_mix_i64(hh, agg.g_sum[g]);
            hh = fnv64_mix_i64(hh, agg.g_min[g]);
            hh = fnv64_mix_i64(hh, agg.g_max[g]);
        }
    }

    int64_t ok = (filtered > 0 && agg.matched > 0 && agg.matched <= filtered &&
                  active_groups > 0 && agg.probes >= filtered &&
                  global_min <= global_max) ? 1LL : 0LL;

    printf("db_columnar_hash_join scale=%" PRId64 " dim=%" PRId64 " fact=%" PRId64
           " ht_cap=%" PRId64 " filtered=%" PRId64 " matched=%" PRId64
           " groups=%" PRId64 " probes=%" PRId64 " sum=%" PRId64 " min=%" PRId64
           " max=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx64 "%08" PRIx64 "\n",
           scale, n_dim, n_fact, ht.cap, filtered, agg.matched, active_groups,
           agg.probes, total_sum, global_min, global_max, ok, hh.hi, hh.lo);

    free(bitmap);
    free(fact.f_key);
    free(fact.f_region);
    free(fact.f_status);
    free(fact.f_qty);
    free(fact.f_price);
    free(fact.f_disc);
    free(ht.ht_key);
    free(ht.ht_val);
    free(dim.d_key);
    free(dim.d_group);
    free(dim.d_weight);
    free(dim.d_tier);
    return ok ? 0 : 1;
}
