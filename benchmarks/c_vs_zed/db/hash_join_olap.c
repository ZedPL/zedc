/*
 * Deterministic TPC-H-Style Columnar OLAP Hash-Join & Multi-Key Group-By Benchmark (C99).
 *
 * Generates columnar dimension (16k * scale) and fact (200k * scale) tables, executes a suite of
 * 16 analytical OLAP queries featuring dimension predicate filtering, open-addressing
 * linear-probing hash-join build/probe, multi-column fact predicate pushdown, open-addressing
 * multi-key hash aggregation (SUM/MIN/MAX/COUNT), and deterministic Top-K sorting, printing exact
 * row/group counts and an FNV-1a 64-bit checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_DIM_ROWS 16000LL
#define BASE_FACT_ROWS 200000LL
#define NUM_QUERIES 16LL
#define AGG_CAP 8192LL
#define AGG_MASK 8191LL
#define TOP_K 16LL
#define MAX_SCALE 1024LL

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL

#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t n;
    int64_t *dim_key;
    int64_t *region;
    int64_t *segment;
    int64_t *tier;
    int64_t *supply_cost;
    int64_t *active_flag;
} DimTable;

typedef struct {
    int64_t n;
    int64_t *dim_key;
    int64_t *ship_date;
    int64_t *ship_mode;
    int64_t *qty;
    int64_t *unit_price;
    int64_t *discount;
    int64_t *tax;
} FactTable;

typedef struct {
    int64_t cap;
    int64_t mask;
    int64_t build_rows;
    int64_t build_probes;
    int64_t *keys;
    int64_t *vals;
} JoinHt;

typedef struct {
    int64_t key_a[AGG_CAP];
    int64_t key_b[AGG_CAP];
    int64_t occ[AGG_CAP];
    int64_t cnt[AGG_CAP];
    int64_t sum_qty[AGG_CAP];
    int64_t sum_rev[AGG_CAP];
    int64_t sum_profit[AGG_CAP];
    int64_t min_rev[AGG_CAP];
    int64_t max_rev[AGG_CAP];
    int64_t groups;
    int64_t fact_passed;
    int64_t matched;
    int64_t join_probes;
    int64_t agg_probes;
} AggTable;

typedef struct {
    int64_t active;
    int64_t fact_passed;
    int64_t tot_cnt;
    int64_t tot_qty;
    int64_t tot_rev;
    int64_t tot_profit;
    int64_t min_rev;
    int64_t max_rev;
    int64_t topk_rev;
    int64_t join_probes;
    int64_t agg_probes;
    int64_t top1_ka;
    int64_t top1_kb;
    int64_t top1_rev;
    int64_t valid;
    uint64_t fnv;
} QuerySummary;

static int64_t *xmalloc_i64(int64_t n) {
    if (n <= 0) {
        fprintf(stderr, "invalid allocation size\n");
        exit(1);
    }
    int64_t *p = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (p == NULL) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static int64_t *xcalloc_i64(int64_t n) {
    if (n <= 0) {
        fprintf(stderr, "invalid allocation size\n");
        exit(1);
    }
    int64_t *p = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (p == NULL) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int64_t mix_key(int64_t k) {
    int64_t a = ((k ^ (k >> 16)) * 668265263LL) & LCG_MASK;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & LCG_MASK;
    return b ^ (b >> 15);
}

static int64_t next_pow2(int64_t v) {
    int64_t p = 16;
    while (p < v) {
        p *= 2;
    }
    return p;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t x) {
    uint64_t u = (uint64_t)x;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    int saw = 0;
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            return (saw && acc > 0) ? acc : fallback;
        }
        acc = acc * 10 + (*p - '0');
        saw = 1;
    }
    return (saw && acc > 0) ? acc : fallback;
}

static int valid_dim(const DimTable *d) {
    return d != NULL && d->n > 0 && d->dim_key != NULL && d->region != NULL &&
           d->segment != NULL && d->tier != NULL && d->supply_cost != NULL &&
           d->active_flag != NULL;
}

static int valid_fact(const FactTable *f) {
    return f != NULL && f->n > 0 && f->dim_key != NULL && f->ship_date != NULL &&
           f->ship_mode != NULL && f->qty != NULL && f->unit_price != NULL &&
           f->discount != NULL && f->tax != NULL;
}

static DimTable gen_dim(int64_t n_dim) {
    DimTable d;
    d.n = n_dim;
    d.dim_key = xmalloc_i64(n_dim);
    d.region = xmalloc_i64(n_dim);
    d.segment = xmalloc_i64(n_dim);
    d.tier = xmalloc_i64(n_dim);
    d.supply_cost = xmalloc_i64(n_dim);
    d.active_flag = xmalloc_i64(n_dim);

    int64_t s = 246813579LL;
    for (int64_t i = 0; i < n_dim; i++) {
        d.dim_key[i] = i + 1;
        s = lcg_next(s);
        d.region[i] = (s >> 8) % 5LL;
        s = lcg_next(s);
        d.segment[i] = (s >> 8) % 5LL;
        s = lcg_next(s);
        d.tier[i] = (s >> 11) & 3LL;
        s = lcg_next(s);
        d.supply_cost[i] = 100LL + ((s >> 4) % 5000LL);
        s = lcg_next(s);
        d.active_flag[i] = (s >> 8) % 10LL;
    }
    for (int64_t i = n_dim - 1; i > 0; i--) {
        s = lcg_next(s);
        int64_t j = (s >> 4) % (i + 1);
        int64_t tmp = d.dim_key[i];
        d.dim_key[i] = d.dim_key[j];
        d.dim_key[j] = tmp;
    }
    return d;
}

static FactTable gen_fact(int64_t n_fact, int64_t n_dim) {
    FactTable f;
    f.n = n_fact;
    f.dim_key = xmalloc_i64(n_fact);
    f.ship_date = xmalloc_i64(n_fact);
    f.ship_mode = xmalloc_i64(n_fact);
    f.qty = xmalloc_i64(n_fact);
    f.unit_price = xmalloc_i64(n_fact);
    f.discount = xmalloc_i64(n_fact);
    f.tax = xmalloc_i64(n_fact);

    int64_t s = 975318642LL;
    for (int64_t i = 0; i < n_fact; i++) {
        s = lcg_next(s);
        int64_t sel = (s >> 8) % 100LL;
        s = lcg_next(s);
        if (sel < 90) {
            f.dim_key[i] = ((s >> 4) % n_dim) + 1;
        } else {
            f.dim_key[i] = n_dim + 1 + ((s >> 8) & 4095LL);
        }
        s = lcg_next(s);
        f.ship_date[i] = (s >> 8) % 2555LL;
        s = lcg_next(s);
        f.ship_mode[i] = (s >> 11) & 3LL;
        s = lcg_next(s);
        f.qty[i] = ((s >> 8) % 50LL) + 1;
        s = lcg_next(s);
        f.unit_price[i] = 500LL + ((s >> 4) % 25000LL);
        s = lcg_next(s);
        f.discount[i] = (s >> 8) % 11LL;
        s = lcg_next(s);
        f.tax[i] = (s >> 8) % 9LL;
    }
    return f;
}

static JoinHt build_dim_ht(const DimTable *d, int64_t min_flag, int64_t excl_region) {
    int64_t cnt = 0;
    for (int64_t i = 0; i < d->n; i++) {
        if (d->active_flag[i] >= min_flag && d->region[i] != excl_region) {
            cnt += 1;
        }
    }
    int64_t cap = next_pow2(cnt * 2 + 16);
    int64_t mask = cap - 1;
    int64_t *keys = xcalloc_i64(cap);
    int64_t *vals = xcalloc_i64(cap);
    int64_t probes = 0;

    for (int64_t i = 0; i < d->n; i++) {
        if (d->active_flag[i] >= min_flag && d->region[i] != excl_region) {
            int64_t k = d->dim_key[i];
            int64_t slot = mix_key(k) & mask;
            while (keys[slot] != 0) {
                slot = (slot + 1) & mask;
                probes += 1;
            }
            probes += 1;
            keys[slot] = k;
            vals[slot] = i;
        }
    }

    JoinHt ht;
    ht.cap = cap;
    ht.mask = mask;
    ht.build_rows = cnt;
    ht.build_probes = probes;
    ht.keys = keys;
    ht.vals = vals;
    return ht;
}

static int group_better(const AggTable *agg, int64_t sa, int64_t sb) {
    if (agg->sum_rev[sa] != agg->sum_rev[sb]) {
        return agg->sum_rev[sa] > agg->sum_rev[sb];
    }
    if (agg->sum_profit[sa] != agg->sum_profit[sb]) {
        return agg->sum_profit[sa] > agg->sum_profit[sb];
    }
    if (agg->cnt[sa] != agg->cnt[sb]) {
        return agg->cnt[sa] > agg->cnt[sb];
    }
    if (agg->key_a[sa] != agg->key_a[sb]) {
        return agg->key_a[sa] < agg->key_a[sb];
    }
    return agg->key_b[sa] < agg->key_b[sb];
}

static QuerySummary run_query(
    const DimTable *d,
    const FactTable *f,
    int64_t q,
    uint64_t fnv_in
) {
    QuerySummary out;
    out.active = 0;
    out.fact_passed = 0;
    out.tot_cnt = 0;
    out.tot_qty = 0;
    out.tot_rev = 0;
    out.tot_profit = 0;
    out.min_rev = 0;
    out.max_rev = 0;
    out.topk_rev = 0;
    out.join_probes = 0;
    out.agg_probes = 0;
    out.top1_ka = -1;
    out.top1_kb = -1;
    out.top1_rev = 0;
    out.valid = 0;
    out.fnv = fnv_in;

    if (!valid_dim(d) || !valid_fact(f)) {
        return out;
    }

    int64_t min_flag = q % 3LL;
    int64_t excl_region = ((q & 1LL) == 1LL) ? ((q + 2LL) % 5LL) : -1LL;
    int64_t date_lo = 120LL + (q % 12LL) * 95LL;
    int64_t date_hi = date_lo + 1460LL;
    int64_t disc_lo = q % 3LL;
    int64_t disc_hi = 7LL + (q % 4LL);
    int64_t min_qty = 1LL + (q % 4LL) * 3LL;

    JoinHt ht = build_dim_ht(d, min_flag, excl_region);

    AggTable *agg = (AggTable *)calloc(1u, sizeof(AggTable));
    if (agg == NULL) {
        fprintf(stderr, "oom\n");
        exit(1);
    }

    int64_t mask = ht.mask;
    const int64_t *ht_k = ht.keys;
    const int64_t *ht_v = ht.vals;

    for (int64_t i = 0; i < f->n; i++) {
        int64_t sd = f->ship_date[i];
        int64_t disc = f->discount[i];
        int64_t qty = f->qty[i];
        if (sd >= date_lo && sd < date_hi && disc >= disc_lo && disc <= disc_hi && qty >= min_qty) {
            agg->fact_passed += 1;
            int64_t fk = f->dim_key[i];
            int64_t slot = mix_key(fk) & mask;
            int64_t di = -1;
            while (1) {
                int64_t hk = ht_k[slot];
                agg->join_probes += 1;
                if (hk == 0) {
                    break;
                }
                if (hk == fk) {
                    di = ht_v[slot];
                    break;
                }
                slot = (slot + 1) & mask;
            }
            if (di >= 0) {
                agg->matched += 1;
                int64_t ext = qty * f->unit_price[i];
                int64_t rev = ext * (100LL - disc);
                int64_t cost = qty * d->supply_cost[di] * 100LL;
                int64_t profit = rev - cost;

                int64_t ship_year = (sd - date_lo) / 365LL;
                int64_t ka = d->region[di] * 20LL + d->segment[di] * 4LL + d->tier[di];
                int64_t kb = f->ship_mode[i] * 4LL + ship_year;

                int64_t aslot = mix_key(ka * 31LL + kb + 1LL) & AGG_MASK;
                while (1) {
                    agg->agg_probes += 1;
                    if (agg->occ[aslot] == 0) {
                        agg->occ[aslot] = 1;
                        agg->key_a[aslot] = ka;
                        agg->key_b[aslot] = kb;
                        agg->cnt[aslot] = 1;
                        agg->sum_qty[aslot] = qty;
                        agg->sum_rev[aslot] = rev;
                        agg->sum_profit[aslot] = profit;
                        agg->min_rev[aslot] = rev;
                        agg->max_rev[aslot] = rev;
                        agg->groups += 1;
                        break;
                    }
                    if (agg->key_a[aslot] == ka && agg->key_b[aslot] == kb) {
                        agg->cnt[aslot] += 1;
                        agg->sum_qty[aslot] += qty;
                        agg->sum_rev[aslot] += rev;
                        agg->sum_profit[aslot] += profit;
                        if (rev < agg->min_rev[aslot]) {
                            agg->min_rev[aslot] = rev;
                        }
                        if (rev > agg->max_rev[aslot]) {
                            agg->max_rev[aslot] = rev;
                        }
                        break;
                    }
                    aslot = (aslot + 1) & AGG_MASK;
                }
            }
        }
    }

    int64_t dense[AGG_CAP];
    int64_t active = 0;
    int64_t tot_cnt = 0;
    int64_t tot_qty = 0;
    int64_t tot_rev = 0;
    int64_t tot_profit = 0;
    int64_t min_rev = 0;
    int64_t max_rev = 0;
    int has_min = 0;

    for (int64_t s = 0; s < AGG_CAP; s++) {
        if (agg->occ[s] != 0) {
            dense[active] = s;
            active += 1;
            tot_cnt += agg->cnt[s];
            tot_qty += agg->sum_qty[s];
            tot_rev += agg->sum_rev[s];
            tot_profit += agg->sum_profit[s];
            if (!has_min || agg->min_rev[s] < min_rev) {
                min_rev = agg->min_rev[s];
            }
            if (!has_min || agg->max_rev[s] > max_rev) {
                max_rev = agg->max_rev[s];
            }
            has_min = 1;
        }
    }

    int64_t k_eff = (active < TOP_K) ? active : TOP_K;
    for (int64_t rank = 0; rank < k_eff; rank++) {
        int64_t best = rank;
        for (int64_t j = rank + 1; j < active; j++) {
            if (group_better(agg, dense[j], dense[best])) {
                best = j;
            }
        }
        int64_t tmp = dense[rank];
        dense[rank] = dense[best];
        dense[best] = tmp;
    }

    uint64_t h = fnv_in;
    h = fnv_i64(h, q);
    h = fnv_i64(h, ht.build_rows);
    h = fnv_i64(h, agg->fact_passed);
    h = fnv_i64(h, agg->matched);
    h = fnv_i64(h, active);
    h = fnv_i64(h, tot_qty);
    h = fnv_i64(h, tot_rev);
    h = fnv_i64(h, tot_profit);
    h = fnv_i64(h, min_rev);
    h = fnv_i64(h, max_rev);

    int64_t topk_rev = 0;
    for (int64_t rank = 0; rank < k_eff; rank++) {
        int64_t s = dense[rank];
        topk_rev += agg->sum_rev[s];
        h = fnv_i64(h, agg->key_a[s]);
        h = fnv_i64(h, agg->key_b[s]);
        h = fnv_i64(h, agg->cnt[s]);
        h = fnv_i64(h, agg->sum_qty[s]);
        h = fnv_i64(h, agg->sum_rev[s]);
        h = fnv_i64(h, agg->sum_profit[s]);
        h = fnv_i64(h, agg->min_rev[s]);
        h = fnv_i64(h, agg->max_rev[s]);
    }

    out.active = active;
    out.fact_passed = agg->fact_passed;
    out.tot_cnt = tot_cnt;
    out.tot_qty = tot_qty;
    out.tot_rev = tot_rev;
    out.tot_profit = tot_profit;
    out.min_rev = min_rev;
    out.max_rev = max_rev;
    out.topk_rev = topk_rev;
    out.join_probes = agg->join_probes;
    out.agg_probes = agg->agg_probes;
    if (k_eff > 0) {
        int64_t s0 = dense[0];
        out.top1_ka = agg->key_a[s0];
        out.top1_kb = agg->key_b[s0];
        out.top1_rev = agg->sum_rev[s0];
    }
    out.valid = (tot_cnt == agg->matched && active == agg->groups) ? 1 : 0;
    out.fnv = h;

    free(ht.keys);
    free(ht.vals);
    free(agg);
    return out;
}

static void free_dim(DimTable *d) {
    free(d->dim_key);
    free(d->region);
    free(d->segment);
    free(d->tier);
    free(d->supply_cost);
    free(d->active_flag);
}

static void free_fact(FactTable *f) {
    free(f->dim_key);
    free(f->ship_date);
    free(f->ship_mode);
    free(f->qty);
    free(f->unit_price);
    free(f->discount);
    free(f->tax);
}

int main(int argc, char **argv) {
    int64_t raw_scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t scale = (raw_scale > MAX_SCALE) ? MAX_SCALE : raw_scale;
    int64_t n_dim = scale * BASE_DIM_ROWS;
    int64_t n_fact = scale * BASE_FACT_ROWS;

    DimTable dim = gen_dim(n_dim);
    FactTable fact = gen_fact(n_fact, n_dim);

    uint64_t h = FNV_OFFSET;
    h = fnv_i64(h, scale);
    h = fnv_i64(h, n_dim);
    h = fnv_i64(h, n_fact);

    int64_t total_fact_passed = 0;
    int64_t total_groups = 0;
    int64_t total_matched = 0;
    int64_t total_qty = 0;
    int64_t total_rev = 0;
    int64_t total_profit = 0;
    int64_t total_topk_rev = 0;
    int64_t total_join_probes = 0;
    int64_t total_agg_probes = 0;
    int64_t global_min_rev = 0;
    int64_t global_max_rev = 0;
    int64_t last_top1_ka = -1;
    int64_t last_top1_kb = -1;
    int64_t last_top1_rev = 0;
    int64_t verify_ok = 1;

    for (int64_t q = 0; q < NUM_QUERIES; q++) {
        QuerySummary qs = run_query(&dim, &fact, q, h);
        h = qs.fnv;
        total_fact_passed += qs.fact_passed;
        total_groups += qs.active;
        total_matched += qs.tot_cnt;
        total_qty += qs.tot_qty;
        total_rev += qs.tot_rev;
        total_profit += qs.tot_profit;
        total_topk_rev += qs.topk_rev;
        total_join_probes += qs.join_probes;
        total_agg_probes += qs.agg_probes;
        if (q == 0 || qs.min_rev < global_min_rev) {
            global_min_rev = qs.min_rev;
        }
        if (q == 0 || qs.max_rev > global_max_rev) {
            global_max_rev = qs.max_rev;
        }
        last_top1_ka = qs.top1_ka;
        last_top1_kb = qs.top1_kb;
        last_top1_rev = qs.top1_rev;
        if (qs.valid != 1) {
            verify_ok = 0;
        }
    }

    printf(
        "hash_join_olap scale=%" PRId64 " dim_rows=%" PRId64 " fact_rows=%" PRId64
        " queries=%" PRId64 " fact_passed=%" PRId64 " matched_rows=%" PRId64
        " total_groups=%" PRId64 " sum_qty=%" PRId64 " sum_rev=%" PRId64
        " sum_profit=%" PRId64 " topk_rev=%" PRId64 " min_rev=%" PRId64
        " max_rev=%" PRId64 " join_probes=%" PRId64 " agg_probes=%" PRId64
        " top1=%" PRId64 ":%" PRId64 ":%" PRId64 " verify=%" PRId64 "/1 fnv64=%016" PRIx64 "\n",
        scale,
        n_dim,
        n_fact,
        (int64_t)NUM_QUERIES,
        total_fact_passed,
        total_matched,
        total_groups,
        total_qty,
        total_rev,
        total_profit,
        total_topk_rev,
        global_min_rev,
        global_max_rev,
        total_join_probes,
        total_agg_probes,
        last_top1_ka,
        last_top1_kb,
        last_top1_rev,
        verify_ok,
        h
    );

    free_dim(&dim);
    free_fact(&fact);
    return (verify_ok == 1) ? 0 : 1;
}
