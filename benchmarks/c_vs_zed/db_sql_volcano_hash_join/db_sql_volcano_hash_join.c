/*
 * Columnar SQL Volcano Executor: Filter + Robin-Hood Hash Join + Grouped
 * Multi-Aggregate (SUM/MIN/MAX/COUNT) + Top-K Sort (C99).
 *
 * Bit-exact C99 counterpart to `db_sql_volcano_hash_join.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_QUERIES = 16,
    BATCH_SIZE = 256,
    TOP_K = 16,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 19349663,
    HASH_MUL1 = 73244475,
    HASH_MUL2 = 45875231
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n_rows;
    int64_t *key;
    int64_t *cat;
    int64_t *region;
    int64_t *weight;
    int64_t *active;
} DimTable;

typedef struct {
    int64_t n_rows;
    int64_t *fk;
    int64_t *qty;
    int64_t *disc;
    int64_t *day;
    int64_t *flag;
} FactTable;

typedef struct {
    int64_t cap;
    int64_t mask;
    int64_t count;
    int64_t swaps;
    int64_t max_psl;
    int64_t *state;
    int64_t *key;
    int64_t *psl;
    int64_t *cat;
    int64_t *weight;
    int64_t *region;
} JoinHT;

typedef struct {
    int64_t cap;
    int64_t mask;
    int64_t groups;
    int64_t swaps;
    int64_t *state;
    int64_t *key;
    int64_t *psl;
    int64_t *sum_v;
    int64_t *min_v;
    int64_t *max_v;
    int64_t *cnt_v;
} AggHT;

typedef struct {
    int64_t len;
    int64_t *key;
    int64_t *sum_v;
    int64_t *min_v;
    int64_t *max_v;
    int64_t *cnt_v;
} TopKResult;

typedef struct {
    int64_t build_rows;
    int64_t probe_rows;
    int64_t filtered_rows;
    int64_t joined_rows;
    int64_t total_groups;
    int64_t total_topk;
    int64_t probe_steps;
    int64_t rh_swaps;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t *alloc_i64(int64_t n) {
    size_t cnt = n > 0 ? (size_t)n : 1;
    int64_t *p = (int64_t *)calloc(cnt, sizeof(int64_t));
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    return p;
}

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static int64_t hash_key(int64_t k) {
    int64_t x = ((k ^ (k >> 16)) & M31) * (int64_t)HASH_MUL1;
    int64_t y = ((x & M31) ^ ((x >> 15) & M31)) * (int64_t)HASH_MUL2;
    return (y ^ (y >> 16)) & M31;
}

static int64_t next_pow2(int64_t n) {
    int64_t p = 1;
    while (p < n) {
        p *= 2;
    }
    return p;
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

static DimTable gen_dim_table(int64_t q, int64_t *s_io) {
    int64_t n_dim = 2048 + (q % 4) * 512;
    int64_t n_cats = 32 + (q % 4) * 16;
    int64_t key_base = 100000 + q * 4096;
    int64_t s = *s_io;

    DimTable d;
    d.n_rows = n_dim;
    d.key = alloc_i64(n_dim);
    d.cat = alloc_i64(n_dim);
    d.region = alloc_i64(n_dim);
    d.weight = alloc_i64(n_dim);
    d.active = alloc_i64(n_dim);

    for (int64_t i = 0; i < n_dim; ++i) {
        s = lcg_next(s);
        int64_t cat = (s >> 8) % n_cats;
        s = lcg_next(s);
        int64_t reg = (s >> 10) & 7;
        s = lcg_next(s);
        int64_t wt = 10 + ((s >> 8) % 491);
        s = lcg_next(s);
        int64_t act = ((s >> 12) & 3) != 0 ? 1 : 0;
        d.key[i] = key_base + i * 3 + (i & 1);
        d.cat[i] = cat;
        d.region[i] = reg;
        d.weight[i] = wt;
        d.active[i] = act;
    }

    *s_io = s;
    return d;
}

static FactTable gen_fact_table(int64_t q, const DimTable *dim, int64_t *s_io) {
    int64_t n_fact = 16384 + (q % 4) * 4096;
    int64_t n_dim = dim->n_rows;
    int64_t hot_n = n_dim / 8;
    int64_t s = *s_io;

    FactTable f;
    f.n_rows = n_fact;
    f.fk = alloc_i64(n_fact);
    f.qty = alloc_i64(n_fact);
    f.disc = alloc_i64(n_fact);
    f.day = alloc_i64(n_fact);
    f.flag = alloc_i64(n_fact);

    for (int64_t i = 0; i < n_fact; ++i) {
        s = lcg_next(s);
        int64_t mode = (s >> 12) % 10;
        s = lcg_next(s);
        int64_t fk = 0;
        if (mode < 5) {
            int64_t idx = (s >> 8) % hot_n;
            fk = dim->key[idx];
        } else if (mode < 8) {
            int64_t idx = (s >> 8) % n_dim;
            fk = dim->key[idx];
        } else {
            fk = 9000000 + ((s >> 8) % 50000);
        }
        s = lcg_next(s);
        int64_t qty = 1 + ((s >> 8) % 50);
        s = lcg_next(s);
        int64_t disc = ((s >> 10) % 26) * 100;
        s = lcg_next(s);
        int64_t day = (s >> 8) % 365;
        s = lcg_next(s);
        int64_t flag = (s >> 12) & 3;
        f.fk[i] = fk;
        f.qty[i] = qty;
        f.disc[i] = disc;
        f.day[i] = day;
        f.flag[i] = flag;
    }

    *s_io = s;
    return f;
}

static JoinHT build_join_ht(const DimTable *dim, int64_t excl_reg, int64_t min_wt) {
    int64_t cap = next_pow2(dim->n_rows * 2);
    int64_t mask = cap - 1;

    JoinHT ht;
    ht.cap = cap;
    ht.mask = mask;
    ht.count = 0;
    ht.swaps = 0;
    ht.max_psl = 0;
    ht.state = alloc_i64(cap);
    ht.key = alloc_i64(cap);
    ht.psl = alloc_i64(cap);
    ht.cat = alloc_i64(cap);
    ht.weight = alloc_i64(cap);
    ht.region = alloc_i64(cap);

    for (int64_t base = 0; base < dim->n_rows; base += BATCH_SIZE) {
        int64_t lim = base + BATCH_SIZE;
        if (lim > dim->n_rows) {
            lim = dim->n_rows;
        }
        for (int64_t r = base; r < lim; ++r) {
            if (dim->active[r] != 1 || dim->region[r] == excl_reg || dim->weight[r] < min_wt) {
                continue;
            }
            int64_t ck = dim->key[r];
            int64_t cc = dim->cat[r];
            int64_t cw = dim->weight[r];
            int64_t cr = dim->region[r];
            int64_t cp = 0;
            int64_t pos = hash_key(ck) & mask;

            while (1) {
                if (ht.state[pos] == 0) {
                    ht.state[pos] = 1;
                    ht.key[pos] = ck;
                    ht.psl[pos] = cp;
                    ht.cat[pos] = cc;
                    ht.weight[pos] = cw;
                    ht.region[pos] = cr;
                    ht.count += 1;
                    if (cp > ht.max_psl) {
                        ht.max_psl = cp;
                    }
                    break;
                }
                if (ht.psl[pos] < cp) {
                    int64_t tk = ht.key[pos];
                    int64_t tp = ht.psl[pos];
                    int64_t tc = ht.cat[pos];
                    int64_t tw = ht.weight[pos];
                    int64_t tr = ht.region[pos];
                    ht.key[pos] = ck;
                    ht.psl[pos] = cp;
                    ht.cat[pos] = cc;
                    ht.weight[pos] = cw;
                    ht.region[pos] = cr;
                    if (cp > ht.max_psl) {
                        ht.max_psl = cp;
                    }
                    ck = tk;
                    cp = tp;
                    cc = tc;
                    cw = tw;
                    cr = tr;
                    ht.swaps += 1;
                }
                pos = (pos + 1) & mask;
                cp += 1;
            }
        }
    }

    return ht;
}

static void agg_upsert(AggHT *agg, int64_t gkey, int64_t val) {
    int64_t ck = gkey;
    int64_t cp = 0;
    int64_t cs = val;
    int64_t cmin = val;
    int64_t cmax = val;
    int64_t ccnt = 1;
    int64_t pos = hash_key(ck) & agg->mask;

    while (1) {
        if (agg->state[pos] == 0) {
            agg->state[pos] = 1;
            agg->key[pos] = ck;
            agg->psl[pos] = cp;
            agg->sum_v[pos] = cs;
            agg->min_v[pos] = cmin;
            agg->max_v[pos] = cmax;
            agg->cnt_v[pos] = ccnt;
            agg->groups += 1;
            return;
        }
        if (agg->key[pos] == ck) {
            agg->sum_v[pos] += cs;
            if (cmin < agg->min_v[pos]) {
                agg->min_v[pos] = cmin;
            }
            if (cmax > agg->max_v[pos]) {
                agg->max_v[pos] = cmax;
            }
            agg->cnt_v[pos] += ccnt;
            return;
        }
        if (agg->psl[pos] < cp) {
            int64_t tk = agg->key[pos];
            int64_t tp = agg->psl[pos];
            int64_t ts = agg->sum_v[pos];
            int64_t tmin = agg->min_v[pos];
            int64_t tmax = agg->max_v[pos];
            int64_t tcnt = agg->cnt_v[pos];
            agg->key[pos] = ck;
            agg->psl[pos] = cp;
            agg->sum_v[pos] = cs;
            agg->min_v[pos] = cmin;
            agg->max_v[pos] = cmax;
            agg->cnt_v[pos] = ccnt;
            ck = tk;
            cp = tp;
            cs = ts;
            cmin = tmin;
            cmax = tmax;
            ccnt = tcnt;
            agg->swaps += 1;
        }
        pos = (pos + 1) & agg->mask;
        cp += 1;
    }
}

static int64_t group_better(
    int64_t ak,
    int64_t as,
    int64_t amax,
    int64_t acnt,
    int64_t bk,
    int64_t bs,
    int64_t bmax,
    int64_t bcnt
) {
    if (as != bs) {
        return as > bs ? 1 : 0;
    }
    if (acnt != bcnt) {
        return acnt > bcnt ? 1 : 0;
    }
    if (amax != bmax) {
        return amax > bmax ? 1 : 0;
    }
    return ak < bk ? 1 : 0;
}

static TopKResult compute_topk(const AggHT *agg, int64_t k_lim) {
    TopKResult res;
    res.len = 0;
    res.key = alloc_i64(k_lim);
    res.sum_v = alloc_i64(k_lim);
    res.min_v = alloc_i64(k_lim);
    res.max_v = alloc_i64(k_lim);
    res.cnt_v = alloc_i64(k_lim);

    for (int64_t slot = 0; slot < agg->cap; ++slot) {
        if (agg->state[slot] == 0) {
            continue;
        }
        int64_t gk = agg->key[slot];
        int64_t gs = agg->sum_v[slot];
        int64_t gmin = agg->min_v[slot];
        int64_t gmax = agg->max_v[slot];
        int64_t gcnt = agg->cnt_v[slot];

        if (res.len == k_lim &&
            !group_better(
                gk,
                gs,
                gmax,
                gcnt,
                res.key[k_lim - 1],
                res.sum_v[k_lim - 1],
                res.max_v[k_lim - 1],
                res.cnt_v[k_lim - 1]
            )) {
            continue;
        }

        int64_t ins = res.len < k_lim ? res.len : k_lim - 1;
        if (res.len < k_lim) {
            res.len += 1;
        }
        while (ins > 0 &&
               group_better(
                   gk,
                   gs,
                   gmax,
                   gcnt,
                   res.key[ins - 1],
                   res.sum_v[ins - 1],
                   res.max_v[ins - 1],
                   res.cnt_v[ins - 1]
               )) {
            res.key[ins] = res.key[ins - 1];
            res.sum_v[ins] = res.sum_v[ins - 1];
            res.min_v[ins] = res.min_v[ins - 1];
            res.max_v[ins] = res.max_v[ins - 1];
            res.cnt_v[ins] = res.cnt_v[ins - 1];
            ins -= 1;
        }
        res.key[ins] = gk;
        res.sum_v[ins] = gs;
        res.min_v[ins] = gmin;
        res.max_v[ins] = gmax;
        res.cnt_v[ins] = gcnt;
    }

    return res;
}

static void run_query(int64_t q, BenchSummary *sum) {
    int64_t s = lcg_next((SEED_BASE + q * SEED_STRIDE) & M31);
    DimTable dim = gen_dim_table(q, &s);
    FactTable fact = gen_fact_table(q, &dim, &s);

    int64_t excl_reg = q & 7;
    int64_t min_wt = 40 + (q % 5) * 20;
    int64_t day_lo = (q % 6) * 20;
    int64_t day_hi = day_lo + 220;
    int64_t min_qty = 2 + (q % 4);

    JoinHT jht = build_join_ht(&dim, excl_reg, min_wt);

    AggHT agg;
    agg.cap = 2048;
    agg.mask = agg.cap - 1;
    agg.groups = 0;
    agg.swaps = 0;
    agg.state = alloc_i64(agg.cap);
    agg.key = alloc_i64(agg.cap);
    agg.psl = alloc_i64(agg.cap);
    agg.sum_v = alloc_i64(agg.cap);
    agg.min_v = alloc_i64(agg.cap);
    agg.max_v = alloc_i64(agg.cap);
    agg.cnt_v = alloc_i64(agg.cap);

    int64_t *b_gkey = alloc_i64(BATCH_SIZE);
    int64_t *b_val = alloc_i64(BATCH_SIZE);

    int64_t filtered = 0;
    int64_t joined = 0;
    int64_t probe_steps = 0;

    for (int64_t base = 0; base < fact.n_rows; base += BATCH_SIZE) {
        int64_t lim = base + BATCH_SIZE;
        if (lim > fact.n_rows) {
            lim = fact.n_rows;
        }
        int64_t b_len = 0;
        for (int64_t r = base; r < lim; ++r) {
            if (fact.day[r] < day_lo || fact.day[r] > day_hi || fact.flag[r] == 0 ||
                fact.qty[r] < min_qty) {
                continue;
            }
            filtered += 1;
            int64_t fk = fact.fk[r];
            int64_t pos = hash_key(fk) & jht.mask;
            int64_t dist = 0;
            while (jht.state[pos] != 0 && dist <= jht.psl[pos]) {
                probe_steps += 1;
                if (jht.key[pos] == fk) {
                    int64_t gkey = jht.cat[pos] * 8 + jht.region[pos];
                    int64_t val = (fact.qty[r] * jht.weight[pos] * (10000 - fact.disc[r])) / 10000;
                    b_gkey[b_len] = gkey;
                    b_val[b_len] = val;
                    b_len += 1;
                    joined += 1;
                    break;
                }
                pos = (pos + 1) & jht.mask;
                dist += 1;
            }
        }
        for (int64_t bi = 0; bi < b_len; ++bi) {
            agg_upsert(&agg, b_gkey[bi], b_val[bi]);
        }
    }

    TopKResult topk = compute_topk(&agg, TOP_K);

    int64_t inv_err = 0;
    int64_t cnt_sum = 0;
    for (int64_t slot = 0; slot < agg.cap; ++slot) {
        if (agg.state[slot] == 0) {
            continue;
        }
        cnt_sum += agg.cnt_v[slot];
        if (agg.min_v[slot] > agg.max_v[slot] ||
            agg.min_v[slot] * agg.cnt_v[slot] > agg.sum_v[slot] ||
            agg.max_v[slot] * agg.cnt_v[slot] < agg.sum_v[slot]) {
            inv_err += 1;
        }
    }
    if (cnt_sum != joined) {
        inv_err += 1;
    }
    int64_t exp_topk = agg.groups < TOP_K ? agg.groups : TOP_K;
    if (topk.len != exp_topk) {
        inv_err += 1;
    }
    for (int64_t i = 1; i < topk.len; ++i) {
        if (!group_better(
                topk.key[i - 1],
                topk.sum_v[i - 1],
                topk.max_v[i - 1],
                topk.cnt_v[i - 1],
                topk.key[i],
                topk.sum_v[i],
                topk.max_v[i],
                topk.cnt_v[i]
            )) {
            inv_err += 1;
        }
    }

    U64 h = sum->h;
    h = fnv_i64(h, jht.count);
    h = fnv_i64(h, filtered);
    h = fnv_i64(h, joined);
    h = fnv_i64(h, agg.groups);
    h = fnv_i64(h, jht.max_psl);
    for (int64_t i = 0; i < topk.len; ++i) {
        h = fnv_i64(h, topk.key[i]);
        h = fnv_i64(h, topk.sum_v[i]);
        h = fnv_i64(h, topk.min_v[i]);
        h = fnv_i64(h, topk.max_v[i]);
        h = fnv_i64(h, topk.cnt_v[i]);
    }

    sum->build_rows += jht.count;
    sum->probe_rows += fact.n_rows;
    sum->filtered_rows += filtered;
    sum->joined_rows += joined;
    sum->total_groups += agg.groups;
    sum->total_topk += topk.len;
    sum->probe_steps += probe_steps;
    sum->rh_swaps += jht.swaps + agg.swaps;
    sum->verify_err += inv_err;
    sum->h = h;

    free(dim.key);
    free(dim.cat);
    free(dim.region);
    free(dim.weight);
    free(dim.active);
    free(fact.fk);
    free(fact.qty);
    free(fact.disc);
    free(fact.day);
    free(fact.flag);
    free(jht.state);
    free(jht.key);
    free(jht.psl);
    free(jht.cat);
    free(jht.weight);
    free(jht.region);
    free(agg.state);
    free(agg.key);
    free(agg.psl);
    free(agg.sum_v);
    free(agg.min_v);
    free(agg.max_v);
    free(agg.cnt_v);
    free(b_gkey);
    free(b_val);
    free(topk.key);
    free(topk.sum_v);
    free(topk.min_v);
    free(topk.max_v);
    free(topk.cnt_v);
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
    int64_t total_queries = (int64_t)BASE_QUERIES * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t q = 0; q < total_queries; ++q) {
        run_query(q, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_queries);
    hf = fnv_i64(hf, sum.build_rows);
    hf = fnv_i64(hf, sum.filtered_rows);
    hf = fnv_i64(hf, sum.joined_rows);
    hf = fnv_i64(hf, sum.total_groups);
    hf = fnv_i64(hf, sum.probe_steps);
    hf = fnv_i64(hf, sum.rh_swaps);

    int64_t ok = (sum.verify_err == 0 && sum.joined_rows > 0 && sum.total_groups > 0 &&
                  sum.total_topk > 0)
                     ? 1
                     : 0;

    printf(
        "db_sql_volcano_hash_join scale=%" PRId64 " queries=%" PRId64
        " build=%" PRId64 " probe=%" PRId64 " filtered=%" PRId64
        " joined=%" PRId64 " groups=%" PRId64 " topk=%" PRId64
        " probe_steps=%" PRId64 " rh_swaps=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_queries,
        sum.build_rows,
        sum.probe_rows,
        sum.filtered_rows,
        sum.joined_rows,
        sum.total_groups,
        sum.total_topk,
        sum.probe_steps,
        sum.rh_swaps,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
