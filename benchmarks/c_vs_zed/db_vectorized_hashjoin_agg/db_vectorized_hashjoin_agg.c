/*
 * Columnar Vectorized Robin-Hood Open-Addressing Hash Join + Multi-Key Grouped Aggregation
 * Benchmark (C99 Reference).
 *
 * 49,152-row columnar dimension table built into a 65,536-slot (75% load) Robin-Hood hash table,
 * probed in 1,024-row vectorized batches with late-materialized selection vectors, Robin-Hood
 * early-exit miss termination, and 16,384-slot Robin-Hood multi-key grouped aggregation with
 * bit-exact 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DIM_ROWS = 49152,
    HT_CAP = 65536,
    HT_MASK = 65535,
    AGG_CAP = 16384,
    AGG_MASK = 16383,
    VEC_SIZE = 1024,
    BASE_BATCHES = 512
};

static const int64_t MASK32 = 4294967295LL;
static const int64_t HASH_MUL1 = 668265261LL;
static const int64_t HASH_MUL2 = 374761393LL;
static const int64_t LCG_A = 1664525LL;
static const int64_t LCG_C = 1013904223LL;

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_A + LCG_C) & MASK32;
}

static inline int64_t hash32(int64_t k) {
    int64_t x0 = k & MASK32;
    int64_t x1 = x0 ^ (x0 >> 16);
    int64_t x2 = (x1 * HASH_MUL1) & MASK32;
    int64_t x3 = x2 ^ (x2 >> 13);
    int64_t x4 = (x3 * HASH_MUL2) & MASK32;
    return x4 ^ (x4 >> 16);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    if (acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return 1;
}

typedef struct {
    int64_t dim_key[DIM_ROWS];
    int64_t dim_region[DIM_ROWS];
    int64_t dim_tier[DIM_ROWS];
    int64_t dim_cat[DIM_ROWS];
    int64_t dim_cost[DIM_ROWS];
    int64_t dim_active[DIM_ROWS];

    int64_t ht_key[HT_CAP];
    int64_t ht_row[HT_CAP];
    int64_t ht_psl[HT_CAP];

    int64_t agg_key[AGG_CAP];
    int64_t agg_psl[AGG_CAP];
    int64_t agg_cnt[AGG_CAP];
    int64_t agg_sum_qty[AGG_CAP];
    int64_t agg_sum_net[AGG_CAP];
    int64_t agg_sum_margin[AGG_CAP];
    int64_t agg_min_net[AGG_CAP];
    int64_t agg_max_net[AGG_CAP];

    int64_t f_key[VEC_SIZE];
    int64_t f_qty[VEC_SIZE];
    int64_t f_price[VEC_SIZE];
    int64_t f_disc[VEC_SIZE];
    int64_t f_chan[VEC_SIZE];
    int64_t f_sel[VEC_SIZE];
    int64_t m_fact[VEC_SIZE];
    int64_t m_dim[VEC_SIZE];
} Engine;

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int batches = BASE_BATCHES * scale;
    int64_t fact_rows = (int64_t)batches * (int64_t)VEC_SIZE;

    Engine *e = (Engine *)malloc(sizeof(Engine));
    if (e == NULL) {
        return 1;
    }

    for (int i = 0; i < HT_CAP; i++) {
        e->ht_key[i] = -1;
        e->ht_row[i] = -1;
        e->ht_psl[i] = 0;
    }
    for (int i = 0; i < AGG_CAP; i++) {
        e->agg_key[i] = -1;
        e->agg_psl[i] = 0;
        e->agg_cnt[i] = 0;
        e->agg_sum_qty[i] = 0;
        e->agg_sum_net[i] = 0;
        e->agg_sum_margin[i] = 0;
        e->agg_min_net[i] = 0;
        e->agg_max_net[i] = 0;
    }

    /* 1. Populate columnar dimension table deterministically */
    int64_t rng = 2463534242LL;
    for (int i = 0; i < DIM_ROWS; i++) {
        rng = lcg_next(rng);
        int64_t k = (((int64_t)i * 2654435761LL) & 1048575LL) + 1LL;
        int64_t r1 = rng;
        rng = lcg_next(rng);
        int64_t r2 = rng;
        e->dim_key[i] = k;
        e->dim_region[i] = (r1 >> 16) & 15LL;
        e->dim_tier[i] = (r1 >> 20) & 7LL;
        e->dim_cat[i] = (r1 >> 23) & 31LL;
        e->dim_cost[i] = 100LL + ((r2 >> 8) % 4901LL);
        e->dim_active[i] = ((r2 >> 24) % 20LL) < 17LL ? 1LL : 0LL;
    }

    /* 2. Build Robin-Hood open-addressing hash table on dim_key */
    int64_t build_probes = 0;
    int64_t build_swaps = 0;
    int64_t build_max_psl = 0;
    for (int i = 0; i < DIM_ROWS; i++) {
        int64_t cur_key = e->dim_key[i];
        int64_t cur_row = (int64_t)i;
        int64_t cur_psl = 0;
        int64_t slot = hash32(cur_key) & HT_MASK;
        for (;;) {
            build_probes++;
            int64_t sk = e->ht_key[slot];
            if (sk == -1) {
                e->ht_key[slot] = cur_key;
                e->ht_row[slot] = cur_row;
                e->ht_psl[slot] = cur_psl;
                if (cur_psl > build_max_psl) {
                    build_max_psl = cur_psl;
                }
                break;
            }
            int64_t sp = e->ht_psl[slot];
            if (cur_psl > sp) {
                int64_t sr = e->ht_row[slot];
                e->ht_key[slot] = cur_key;
                e->ht_row[slot] = cur_row;
                e->ht_psl[slot] = cur_psl;
                if (cur_psl > build_max_psl) {
                    build_max_psl = cur_psl;
                }
                cur_key = sk;
                cur_row = sr;
                cur_psl = sp;
                build_swaps++;
            }
            slot = (slot + 1) & HT_MASK;
            cur_psl++;
        }
    }

    /* 3. Vectorized batch scan -> filter -> Robin-Hood join probe -> multi-key aggregation */
    int64_t filtered_rows = 0;
    int64_t join_matches = 0;
    int64_t probe_steps = 0;
    int64_t probe_early_exits = 0;
    int64_t agg_groups = 0;
    int64_t agg_swaps = 0;
    int64_t agg_max_psl = 0;

    int64_t frng = 1357924681LL;
    for (int b = 0; b < batches; b++) {
        /* Stage A: Generate vectorized batch + predicate filter into selection vector */
        int sel_cnt = 0;
        for (int i = 0; i < VEC_SIZE; i++) {
            frng = lcg_next(frng);
            int64_t r1 = frng;
            frng = lcg_next(frng);
            int64_t r2 = frng;

            int64_t mode = (r1 >> 28) & 15LL;
            int64_t k;
            if (mode < 5LL) {
                /* Hot Zipf-like subset of dimension keys */
                int64_t idx = (r1 >> 12) & 4095LL;
                k = e->dim_key[idx];
            } else if (mode < 13LL) {
                /* Uniform dimension keys */
                int64_t idx = ((r1 >> 8) * 3LL + (r2 & 3LL)) % (int64_t)DIM_ROWS;
                k = e->dim_key[idx];
            } else {
                /* Non-matching probe keys */
                k = 2000001LL + ((r1 >> 6) & 262143LL);
            }

            int64_t qty = 1LL + ((r2 >> 4) & 63LL);
            int64_t price = 200LL + ((r2 >> 10) % 19801LL);
            int64_t disc = (r2 >> 25) % 26LL;
            int64_t chan = (r2 >> 2) & 3LL;

            e->f_key[i] = k;
            e->f_qty[i] = qty;
            e->f_price[i] = price;
            e->f_disc[i] = disc;
            e->f_chan[i] = chan;

            if (qty >= 4LL && disc <= 20LL) {
                e->f_sel[sel_cnt] = (int64_t)i;
                sel_cnt++;
            }
        }
        filtered_rows += (int64_t)sel_cnt;

        /* Stage B: Vectorized Robin-Hood hash probe with early termination */
        int mc = 0;
        for (int s = 0; s < sel_cnt; s++) {
            int64_t fi = e->f_sel[s];
            int64_t k = e->f_key[fi];
            int64_t slot = hash32(k) & HT_MASK;
            int64_t psl = 0;
            for (;;) {
                probe_steps++;
                int64_t sk = e->ht_key[slot];
                if (sk == -1) {
                    break;
                }
                if (sk == k) {
                    int64_t dr = e->ht_row[slot];
                    if (e->dim_active[dr] == 1LL) {
                        e->m_fact[mc] = fi;
                        e->m_dim[mc] = dr;
                        mc++;
                    }
                    break;
                }
                if (psl > e->ht_psl[slot]) {
                    probe_early_exits++;
                    break;
                }
                slot = (slot + 1) & HT_MASK;
                psl++;
            }
        }
        join_matches += (int64_t)mc;

        /* Stage C & D: Composite multi-key packing + Robin-Hood grouped aggregation */
        for (int j = 0; j < mc; j++) {
            int64_t fi = e->m_fact[j];
            int64_t dr = e->m_dim[j];

            int64_t gkey = (e->dim_region[dr] << 10)
                         | (e->dim_tier[dr] << 7)
                         | (e->f_chan[fi] << 5)
                         | (e->dim_cat[dr] >> 1);
            int64_t qty = e->f_qty[fi];
            int64_t gross = qty * e->f_price[fi];
            int64_t net = (gross * (100LL - e->f_disc[fi])) / 100LL;
            int64_t margin = net - qty * e->dim_cost[dr];

            int64_t cur_key = gkey;
            int64_t cur_psl = 0;
            int64_t cur_cnt = 1LL;
            int64_t cur_qty = qty;
            int64_t cur_net = net;
            int64_t cur_mar = margin;
            int64_t cur_min = net;
            int64_t cur_max = net;

            int64_t slot = hash32(cur_key) & AGG_MASK;
            for (;;) {
                int64_t sk = e->agg_key[slot];
                if (sk == -1) {
                    e->agg_key[slot] = cur_key;
                    e->agg_psl[slot] = cur_psl;
                    e->agg_cnt[slot] = cur_cnt;
                    e->agg_sum_qty[slot] = cur_qty;
                    e->agg_sum_net[slot] = cur_net;
                    e->agg_sum_margin[slot] = cur_mar;
                    e->agg_min_net[slot] = cur_min;
                    e->agg_max_net[slot] = cur_max;
                    agg_groups++;
                    if (cur_psl > agg_max_psl) {
                        agg_max_psl = cur_psl;
                    }
                    break;
                }
                if (sk == cur_key) {
                    e->agg_cnt[slot] += cur_cnt;
                    e->agg_sum_qty[slot] += cur_qty;
                    e->agg_sum_net[slot] += cur_net;
                    e->agg_sum_margin[slot] += cur_mar;
                    if (cur_min < e->agg_min_net[slot]) {
                        e->agg_min_net[slot] = cur_min;
                    }
                    if (cur_max > e->agg_max_net[slot]) {
                        e->agg_max_net[slot] = cur_max;
                    }
                    break;
                }
                int64_t sp = e->agg_psl[slot];
                if (cur_psl > sp) {
                    int64_t tk = sk;
                    int64_t tp = sp;
                    int64_t tc = e->agg_cnt[slot];
                    int64_t tq = e->agg_sum_qty[slot];
                    int64_t tn = e->agg_sum_net[slot];
                    int64_t tm = e->agg_sum_margin[slot];
                    int64_t tmn = e->agg_min_net[slot];
                    int64_t tmx = e->agg_max_net[slot];

                    e->agg_key[slot] = cur_key;
                    e->agg_psl[slot] = cur_psl;
                    e->agg_cnt[slot] = cur_cnt;
                    e->agg_sum_qty[slot] = cur_qty;
                    e->agg_sum_net[slot] = cur_net;
                    e->agg_sum_margin[slot] = cur_mar;
                    e->agg_min_net[slot] = cur_min;
                    e->agg_max_net[slot] = cur_max;

                    if (cur_psl > agg_max_psl) {
                        agg_max_psl = cur_psl;
                    }
                    cur_key = tk;
                    cur_psl = tp;
                    cur_cnt = tc;
                    cur_qty = tq;
                    cur_net = tn;
                    cur_mar = tm;
                    cur_min = tmn;
                    cur_max = tmx;
                    agg_swaps++;
                }
                slot = (slot + 1) & AGG_MASK;
                cur_psl++;
            }
        }
    }

    /* 4. Compute deterministic 64-bit FNV-1a checksums and summary stats */
    uint64_t ht_h = 14695981039346656037ULL;
    for (int i = 0; i < HT_CAP; i++) {
        if (e->ht_key[i] != -1) {
            ht_h = fnv64_step(ht_h, (int64_t)i);
            ht_h = fnv64_step(ht_h, e->ht_key[i]);
            ht_h = fnv64_step(ht_h, e->ht_row[i]);
            ht_h = fnv64_step(ht_h, e->ht_psl[i]);
        }
    }

    uint64_t agg_h = 14695981039346656037ULL;
    int64_t tot_qty = 0;
    int64_t tot_net = 0;
    int64_t tot_margin = 0;
    int64_t top_key = -1;
    int64_t top_net = -1;

    for (int i = 0; i < AGG_CAP; i++) {
        int64_t ak = e->agg_key[i];
        if (ak != -1) {
            int64_t ac = e->agg_cnt[i];
            int64_t aq = e->agg_sum_qty[i];
            int64_t an = e->agg_sum_net[i];
            int64_t am = e->agg_sum_margin[i];
            int64_t amn = e->agg_min_net[i];
            int64_t amx = e->agg_max_net[i];

            agg_h = fnv64_step(agg_h, (int64_t)i);
            agg_h = fnv64_step(agg_h, ak);
            agg_h = fnv64_step(agg_h, ac);
            agg_h = fnv64_step(agg_h, aq);
            agg_h = fnv64_step(agg_h, an);
            agg_h = fnv64_step(agg_h, am);
            agg_h = fnv64_step(agg_h, amn);
            agg_h = fnv64_step(agg_h, amx);

            tot_qty += aq;
            tot_net += an;
            tot_margin += am;
            if (an > top_net || (an == top_net && (top_key == -1 || ak < top_key))) {
                top_net = an;
                top_key = ak;
            }
        }
    }

    printf("db_vectorized_hashjoin_agg scale=%d dim_rows=%d ht_cap=%d batches=%d vec_size=%d fact_rows=%lld\n",
           scale, DIM_ROWS, HT_CAP, batches, VEC_SIZE, (long long)fact_rows);
    printf("build probes=%lld swaps=%lld max_psl=%lld\n",
           (long long)build_probes, (long long)build_swaps, (long long)build_max_psl);
    printf("probe filtered=%lld matches=%lld steps=%lld early_exits=%lld\n",
           (long long)filtered_rows, (long long)join_matches, (long long)probe_steps, (long long)probe_early_exits);
    printf("agg groups=%lld swaps=%lld max_psl=%lld top_key=%lld top_net=%lld\n",
           (long long)agg_groups, (long long)agg_swaps, (long long)agg_max_psl, (long long)top_key, (long long)top_net);
    printf("result tot_qty=%lld tot_net=%lld tot_margin=%lld ht_fnv64=%016llx agg_fnv64=%016llx\n",
           (long long)tot_qty, (long long)tot_net, (long long)tot_margin,
           (unsigned long long)ht_h, (unsigned long long)agg_h);

    free(e);
    return 0;
}
