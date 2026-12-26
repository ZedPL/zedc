/*
 * Vectorized Columnar Late-Materialization Robin-Hood Hash Join +
 * Multi-Key Hash Aggregation Pipeline Benchmark (Strict C99 Reference).
 *
 * Deterministic workload (fixed LCG seed 901247, zero external inputs, CLI scale >= 1):
 *   - Dimension table: N_DIM = 32768 * scale rows (d_key, d_dept, d_tier, d_margin, d_tax_bp)
 *   - Stage 1: Robin-Hood open-addressing SoA hash table build (50% load factor, PSL tracking)
 *   - Fact table: N_FACT = 262144 * scale rows (f_key, f_region, f_channel, f_flag, f_qty, f_price, f_disc)
 *   - Stage 2a: Vectorized 1024-row batch 4-lane unrolled columnar predicate filter -> selection vector
 *   - Stage 2b: Vectorized Robin-Hood hash join probe with PSL early-exit -> late-mat (fid, did) vectors
 *   - Stage 2c: Late materialization of payload columns + 4-key Robin-Hood hash aggregation
 *   - Stage 3: Split-u32 FNV-1a 64-bit deterministic checksum over global totals and all active groups
 *
 * Bit-exact parity with pure Zed (`columnar_simd_hash_join.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_DIM 32768
#define BASE_FACT 262144
#define VEC_SIZE 1024
#define AGG_CAP 32768
#define AGG_MASK (AGG_CAP - 1)

#define INIT_SEED 901247LL
#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL

#define KEY_MASK 1073741823LL
#define KEY_XOR 439041101LL
#define MISS_BIT 1073741824LL
#define HASH_MULT 2654435761LL
#define INF_VAL 9000000000000000000LL

typedef struct {
    int64_t *d_key;
    int64_t *d_dept;
    int64_t *d_tier;
    int64_t *d_margin;
    int64_t *d_tax_bp;
    int64_t n_dim;
    int64_t next_seed;
} DimTable;

typedef struct {
    int64_t *f_key;
    int64_t *f_region;
    int64_t *f_channel;
    int64_t *f_flag;
    int64_t *f_qty;
    int64_t *f_price;
    int64_t *f_disc;
    int64_t n_fact;
} FactTable;

typedef struct {
    int64_t *ht_key;
    int64_t *ht_row;
    int64_t *ht_psl;
    int64_t cap;
    int64_t mask;
    int64_t build_probes;
    int64_t rh_swaps;
    int64_t max_psl;
} RobinHoodHT;

typedef struct {
    int64_t *agg_key;
    int64_t *agg_psl;
    int64_t *agg_cnt;
    int64_t *agg_rev;
    int64_t *agg_profit;
    int64_t *agg_min;
    int64_t *agg_max;
    int64_t filtered;
    int64_t matched;
    int64_t probes;
    int64_t early_exits;
    int64_t agg_probes;
    int64_t agg_swaps;
} PipelineResult;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline int64_t hash_slot(int64_t key, int64_t mask) {
    int64_t x = (key ^ (key >> 16)) & KEY_MASK;
    return (x * HASH_MULT) & mask;
}

static inline int64_t agg_hash_slot(int64_t key, int64_t mask) {
    int64_t x = ((key ^ (key >> 7)) * HASH_MULT) >> 12;
    return x & mask;
}

static inline uint64_t fnv64_mix_u32(uint64_t h, uint32_t w) {
    h ^= (uint64_t)w;
    h *= 1099511628211ULL;
    return h;
}

static inline uint64_t fnv64_mix_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_mix_u32(h, (uint32_t)(u & 0xffffffffULL));
    h = fnv64_mix_u32(h, (uint32_t)(u >> 32));
    return h;
}

static int64_t next_pow2_at_least(int64_t target) {
    int64_t cap = 64;
    while (cap < target) {
        cap <<= 1;
    }
    return cap;
}

static DimTable init_dim_table(int64_t n_dim, int64_t seed) {
    DimTable dim;
    dim.d_key = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim.d_dept = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim.d_tier = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim.d_margin = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim.d_tax_bp = (int64_t *)malloc((size_t)n_dim * sizeof(int64_t));
    dim.n_dim = n_dim;

    int64_t s = seed;
    for (int64_t i = 0; i < n_dim; i++) {
        int64_t key = ((((i + 1) * HASH_MULT) & KEY_MASK) ^ KEY_XOR) + 1;
        int64_t s1 = lcg_next(s);
        int64_t dept = (s1 >> 11) & 31;
        int64_t tier = (s1 >> 16) & 7;
        int64_t margin = 10 + ((s1 >> 19) % 51);
        int64_t s2 = lcg_next(s1);
        int64_t tax_bp = (s2 >> 10) % 251;
        s = s2;
        dim.d_key[i] = key;
        dim.d_dept[i] = dept;
        dim.d_tier[i] = tier;
        dim.d_margin[i] = margin;
        dim.d_tax_bp[i] = tax_bp;
    }
    dim.next_seed = s;
    return dim;
}

static RobinHoodHT build_robin_hood_ht(const DimTable *dim) {
    RobinHoodHT ht;
    ht.cap = next_pow2_at_least(dim->n_dim * 2);
    ht.mask = ht.cap - 1;
    ht.ht_key = (int64_t *)calloc((size_t)ht.cap, sizeof(int64_t));
    ht.ht_row = (int64_t *)calloc((size_t)ht.cap, sizeof(int64_t));
    ht.ht_psl = (int64_t *)calloc((size_t)ht.cap, sizeof(int64_t));
    ht.build_probes = 0;
    ht.rh_swaps = 0;
    ht.max_psl = 0;

    for (int64_t i = 0; i < dim->n_dim; i++) {
        int64_t cur_k = dim->d_key[i];
        int64_t cur_r = i;
        int64_t cur_psl = 0;
        int64_t pos = hash_slot(cur_k, ht.mask);
        while (ht.ht_key[pos] != 0) {
            ht.build_probes++;
            if (ht.ht_psl[pos] < cur_psl) {
                int64_t tk = ht.ht_key[pos];
                int64_t tr = ht.ht_row[pos];
                int64_t tp = ht.ht_psl[pos];
                ht.ht_key[pos] = cur_k;
                ht.ht_row[pos] = cur_r;
                ht.ht_psl[pos] = cur_psl;
                cur_k = tk;
                cur_r = tr;
                cur_psl = tp;
                ht.rh_swaps++;
            }
            pos = (pos + 1) & ht.mask;
            cur_psl++;
        }
        ht.ht_key[pos] = cur_k;
        ht.ht_row[pos] = cur_r;
        ht.ht_psl[pos] = cur_psl;
        ht.build_probes++;
        if (cur_psl > ht.max_psl) {
            ht.max_psl = cur_psl;
        }
    }
    return ht;
}

static FactTable init_fact_table(const DimTable *dim, int64_t n_fact, int64_t seed) {
    FactTable fact;
    fact.f_key = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.f_region = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.f_channel = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.f_flag = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.f_qty = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.f_price = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.f_disc = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    fact.n_fact = n_fact;

    int64_t n_dim = dim->n_dim;
    int64_t hot_n = n_dim / 8;
    int64_t s = seed;
    for (int64_t r = 0; r < n_fact; r++) {
        int64_t s1 = lcg_next(s);
        int64_t sel_mode = (s1 >> 16) & 3;
        int64_t key;
        if (sel_mode == 0) {
            key = ((s1 & KEY_MASK) | MISS_BIT) + 1;
        } else if (sel_mode == 1 || sel_mode == 2) {
            key = dim->d_key[(s1 >> 3) % hot_n];
        } else {
            key = dim->d_key[(s1 >> 3) % n_dim];
        }
        int64_t reg = (s1 >> 18) & 15;
        int64_t chan = (s1 >> 22) & 7;
        int64_t flag = (s1 >> 25) & 7;
        int64_t s2 = lcg_next(s1);
        int64_t qty = 1 + ((s2 >> 8) & 63);
        int64_t price = 100 + ((s2 >> 14) % 4901);
        int64_t disc = (s2 >> 26) & 31;
        if (disc > 30) {
            disc = 30;
        }
        s = s2;
        fact.f_key[r] = key;
        fact.f_region[r] = reg;
        fact.f_channel[r] = chan;
        fact.f_flag[r] = flag;
        fact.f_qty[r] = qty;
        fact.f_price[r] = price;
        fact.f_disc[r] = disc;
    }
    return fact;
}

static inline int pred_row(const FactTable *fact, int64_t r) {
    int64_t reg = fact->f_region[r];
    int64_t fl = fact->f_flag[r];
    int64_t qty = fact->f_qty[r];
    int64_t ch = fact->f_channel[r];
    return (reg >= 2 && reg <= 13 && fl != 0 && fl != 7 && qty >= 4 && ch < 6);
}

static PipelineResult run_vectorized_pipeline(const DimTable *dim, const RobinHoodHT *ht,
                                              const FactTable *fact) {
    PipelineResult res;
    res.agg_key = (int64_t *)calloc(AGG_CAP, sizeof(int64_t));
    res.agg_psl = (int64_t *)calloc(AGG_CAP, sizeof(int64_t));
    res.agg_cnt = (int64_t *)calloc(AGG_CAP, sizeof(int64_t));
    res.agg_rev = (int64_t *)calloc(AGG_CAP, sizeof(int64_t));
    res.agg_profit = (int64_t *)calloc(AGG_CAP, sizeof(int64_t));
    res.agg_min = (int64_t *)malloc(AGG_CAP * sizeof(int64_t));
    res.agg_max = (int64_t *)calloc(AGG_CAP, sizeof(int64_t));
    for (int64_t i = 0; i < AGG_CAP; i++) {
        res.agg_min[i] = INF_VAL;
    }
    res.filtered = 0;
    res.matched = 0;
    res.probes = 0;
    res.early_exits = 0;
    res.agg_probes = 0;
    res.agg_swaps = 0;

    int64_t sel_fact[VEC_SIZE];
    int64_t match_fact[VEC_SIZE];
    int64_t match_dim[VEC_SIZE];

    const int64_t *ht_key = ht->ht_key;
    const int64_t *ht_row = ht->ht_row;
    const int64_t *ht_psl = ht->ht_psl;
    const int64_t ht_mask = ht->mask;

    for (int64_t base = 0; base < fact->n_fact; base += VEC_SIZE) {
        int64_t end = base + VEC_SIZE;
        if (end > fact->n_fact) {
            end = fact->n_fact;
        }

        /* Stage 2a: Vectorized 4-lane unrolled predicate filter into selection vector */
        int64_t sel_len = 0;
        int64_t r = base;
        for (; r + 4 <= end; r += 4) {
            if (pred_row(fact, r)) sel_fact[sel_len++] = r;
            if (pred_row(fact, r + 1)) sel_fact[sel_len++] = r + 1;
            if (pred_row(fact, r + 2)) sel_fact[sel_len++] = r + 2;
            if (pred_row(fact, r + 3)) sel_fact[sel_len++] = r + 3;
        }
        for (; r < end; r++) {
            if (pred_row(fact, r)) sel_fact[sel_len++] = r;
        }
        res.filtered += sel_len;

        /* Stage 2b: Vectorized Robin-Hood hash join probe with PSL early-exit */
        int64_t m_len = 0;
        for (int64_t i = 0; i < sel_len; i++) {
            int64_t fid = sel_fact[i];
            int64_t fk = fact->f_key[fid];
            int64_t pos = hash_slot(fk, ht_mask);
            int64_t psl = 0;
            for (;;) {
                int64_t k = ht_key[pos];
                res.probes++;
                if (k == fk) {
                    match_fact[m_len] = fid;
                    match_dim[m_len] = ht_row[pos];
                    m_len++;
                    break;
                }
                if (k == 0) {
                    break;
                }
                if (psl > ht_psl[pos]) {
                    res.early_exits++;
                    break;
                }
                pos = (pos + 1) & ht_mask;
                psl++;
            }
        }
        res.matched += m_len;

        /* Stage 2c: Late materialization + 4-key Robin-Hood hash aggregation */
        for (int64_t i = 0; i < m_len; i++) {
            int64_t fid = match_fact[i];
            int64_t did = match_dim[i];
            int64_t qty = fact->f_qty[fid];
            int64_t price = fact->f_price[fid];
            int64_t disc = fact->f_disc[fid];
            int64_t margin = dim->d_margin[did];
            int64_t tax_bp = dim->d_tax_bp[did];
            int64_t net_rev = qty * price * (100 - disc);
            int64_t profit = (net_rev * margin) / 100 - (net_rev * tax_bp) / 10000;

            int64_t gkey = ((fact->f_region[fid] << 11) | (fact->f_channel[fid] << 8) |
                            (dim->d_dept[did] << 3) | dim->d_tier[did]) +
                           1;

            int64_t pos = agg_hash_slot(gkey, AGG_MASK);
            int64_t cur_psl = 0;
            int64_t ck = gkey;
            int64_t ccnt = 1;
            int64_t crev = net_rev;
            int64_t cprof = profit;
            int64_t cmin = net_rev;
            int64_t cmax = net_rev;
            int inserting = 0;

            for (;;) {
                res.agg_probes++;
                int64_t ek = res.agg_key[pos];
                if (ek == 0) {
                    res.agg_key[pos] = ck;
                    res.agg_psl[pos] = cur_psl;
                    res.agg_cnt[pos] = ccnt;
                    res.agg_rev[pos] = crev;
                    res.agg_profit[pos] = cprof;
                    res.agg_min[pos] = cmin;
                    res.agg_max[pos] = cmax;
                    break;
                }
                if (!inserting && ek == ck) {
                    res.agg_cnt[pos] += 1;
                    res.agg_rev[pos] += crev;
                    res.agg_profit[pos] += cprof;
                    if (cmin < res.agg_min[pos]) res.agg_min[pos] = cmin;
                    if (cmax > res.agg_max[pos]) res.agg_max[pos] = cmax;
                    break;
                }
                if (res.agg_psl[pos] < cur_psl) {
                    int64_t tk = res.agg_key[pos];
                    int64_t tp = res.agg_psl[pos];
                    int64_t tc = res.agg_cnt[pos];
                    int64_t tr = res.agg_rev[pos];
                    int64_t tf = res.agg_profit[pos];
                    int64_t tmn = res.agg_min[pos];
                    int64_t tmx = res.agg_max[pos];
                    res.agg_key[pos] = ck;
                    res.agg_psl[pos] = cur_psl;
                    res.agg_cnt[pos] = ccnt;
                    res.agg_rev[pos] = crev;
                    res.agg_profit[pos] = cprof;
                    res.agg_min[pos] = cmin;
                    res.agg_max[pos] = cmax;
                    ck = tk;
                    cur_psl = tp;
                    ccnt = tc;
                    crev = tr;
                    cprof = tf;
                    cmin = tmn;
                    cmax = tmx;
                    inserting = 1;
                    res.agg_swaps++;
                }
                pos = (pos + 1) & AGG_MASK;
                cur_psl++;
            }
        }
    }
    return res;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int64_t)v;
        }
    }

    int64_t n_dim = BASE_DIM * scale;
    int64_t n_fact = BASE_FACT * scale;

    DimTable dim = init_dim_table(n_dim, INIT_SEED);
    RobinHoodHT ht = build_robin_hood_ht(&dim);
    FactTable fact = init_fact_table(&dim, n_fact, dim.next_seed);
    PipelineResult res = run_vectorized_pipeline(&dim, &ht, &fact);

    int64_t active_groups = 0;
    int64_t total_rev = 0;
    int64_t total_profit = 0;
    int64_t global_min = INF_VAL;
    int64_t global_max = 0;
    uint64_t h = 14695981039346656037ULL;

    h = fnv64_mix_i64(h, scale);
    h = fnv64_mix_i64(h, n_dim);
    h = fnv64_mix_i64(h, n_fact);
    h = fnv64_mix_i64(h, ht.cap);
    h = fnv64_mix_i64(h, ht.build_probes);
    h = fnv64_mix_i64(h, ht.rh_swaps);
    h = fnv64_mix_i64(h, ht.max_psl);
    h = fnv64_mix_i64(h, res.filtered);
    h = fnv64_mix_i64(h, res.matched);
    h = fnv64_mix_i64(h, res.probes);
    h = fnv64_mix_i64(h, res.early_exits);
    h = fnv64_mix_i64(h, res.agg_probes);
    h = fnv64_mix_i64(h, res.agg_swaps);

    for (int64_t i = 0; i < AGG_CAP; i++) {
        if (res.agg_key[i] != 0) {
            active_groups++;
            total_rev += res.agg_rev[i];
            total_profit += res.agg_profit[i];
            if (res.agg_min[i] < global_min) global_min = res.agg_min[i];
            if (res.agg_max[i] > global_max) global_max = res.agg_max[i];
            h = fnv64_mix_i64(h, i);
            h = fnv64_mix_i64(h, res.agg_key[i]);
            h = fnv64_mix_i64(h, res.agg_cnt[i]);
            h = fnv64_mix_i64(h, res.agg_rev[i]);
            h = fnv64_mix_i64(h, res.agg_profit[i]);
            h = fnv64_mix_i64(h, res.agg_min[i]);
            h = fnv64_mix_i64(h, res.agg_max[i]);
        }
    }
    if (active_groups == 0) {
        global_min = 0;
    }

    printf("columnar_simd_hash_join scale=%lld dim=%lld fact=%lld ht_cap=%lld agg_cap=%d"
           " filtered=%lld matched=%lld groups=%lld rh_swaps=%lld max_psl=%lld"
           " probes=%lld early_exits=%lld agg_probes=%lld agg_swaps=%lld"
           " total_rev=%lld total_profit=%lld min_rev=%lld max_rev=%lld checksum=%016llx\n",
           (long long)scale, (long long)n_dim, (long long)n_fact, (long long)ht.cap, AGG_CAP,
           (long long)res.filtered, (long long)res.matched, (long long)active_groups,
           (long long)ht.rh_swaps, (long long)ht.max_psl, (long long)res.probes,
           (long long)res.early_exits, (long long)res.agg_probes, (long long)res.agg_swaps,
           (long long)total_rev, (long long)total_profit, (long long)global_min,
           (long long)global_max, (unsigned long long)h);

    free(dim.d_key);
    free(dim.d_dept);
    free(dim.d_tier);
    free(dim.d_margin);
    free(dim.d_tax_bp);
    free(ht.ht_key);
    free(ht.ht_row);
    free(ht.ht_psl);
    free(fact.f_key);
    free(fact.f_region);
    free(fact.f_channel);
    free(fact.f_flag);
    free(fact.f_qty);
    free(fact.f_price);
    free(fact.f_disc);
    free(res.agg_key);
    free(res.agg_psl);
    free(res.agg_cnt);
    free(res.agg_rev);
    free(res.agg_profit);
    free(res.agg_min);
    free(res.agg_max);
    return 0;
}
