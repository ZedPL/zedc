/*
 * Deterministic Columnar Dictionary-Encoded Table Scan with Predicate Filter
 * and Open-Addressing Hash-Group Aggregation Benchmark (C99 Reference).
 *
 * Workload:
 *  - Synthetic columnar fact table with dictionary-encoded SKU prices/costs/tiers
 *    and region tax rates, organized into 1024-row batches with min/max zone maps.
 *  - 3 multi-predicate OLAP aggregation queries featuring zone-map batch pruning,
 *    dictionary-level predicate pushdown, 4-wide unrolled selection vector filter,
 *    late-materialization decode, open-addressing linear-probing hash aggregation,
 *    and HAVING filtering with deterministic FNV-1a 64-bit digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BATCH_LEN = 1024,
    BATCHES_PER_SCALE = 192,
    N_REG = 16,
    N_CAT = 32,
    N_CHAN = 8,
    N_SKU = 64,
    MAX_GROUPS = 8192,
    HT_CAP = 16384,
    HT_MASK = 16383
};

static const int64_t LCG_A = 1103515245LL;
static const int64_t LCG_C = 12345LL;
static const int64_t LCG_MASK = 2147483647LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    int64_t dict_price[N_SKU];
    int64_t dict_cost[N_SKU];
    int64_t dict_tier[N_SKU];
    int64_t dict_tax[N_REG];
    int64_t *col_day;
    int64_t *col_reg;
    int64_t *col_cat;
    int64_t *col_chan;
    int64_t *col_sku;
    int64_t *col_qty;
    int64_t *col_disc;
    int64_t *zm_min;
    int64_t *zm_max;
    int64_t n_batches;
    int64_t n_rows;
} ColumnTable;

typedef struct {
    int64_t day_lo;
    int64_t day_hi;
    int64_t reg_mask;
    int64_t cat_mask;
    int64_t min_qty;
    int64_t max_disc;
    int64_t min_tier;
    int64_t min_price;
    int64_t having_cnt;
} QuerySpec;

typedef struct {
    int64_t ht_key[HT_CAP];
    int64_t ht_gid[HT_CAP];
    int64_t g_key[MAX_GROUPS];
    int64_t g_cnt[MAX_GROUPS];
    int64_t g_qty[MAX_GROUPS];
    int64_t g_gross[MAX_GROUPS];
    int64_t g_net[MAX_GROUPS];
    int64_t g_tax[MAX_GROUPS];
    int64_t g_margin[MAX_GROUPS];
    int64_t g_min_net[MAX_GROUPS];
    int64_t g_max_net[MAX_GROUPS];
    int64_t num_groups;
    int64_t batches_pruned;
    int64_t rows_scanned;
    int64_t rows_passed;
    int64_t ht_probes;
    int64_t ht_collisions;
    int64_t qual_groups;
    int64_t top_key;
    int64_t top_net;
    int64_t total_net;
    int64_t total_margin;
    Hash64 digest;
} QueryResult;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_A + LCG_C) & LCG_MASK;
}

static inline uint64_t h32(int64_t x) {
    uint64_t u = (uint64_t)x & M32;
    uint64_t h1 = ((u ^ (u >> 16)) * 1597334677ULL) & M32;
    uint64_t h2 = ((h1 ^ (h1 >> 13)) * 1103515245ULL) & M32;
    return h2 ^ (h2 >> 16);
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        hi = (hi * 435ULL + (p >> 32) + ((x & 16777215ULL) << 8)) & M32;
        lo = p & M32;
    }
    Hash64 out = {hi, lo};
    return out;
}

static void fnv64_hex(Hash64 h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint64_t part = (i < 8) ? h.hi : h.lo;
        int shift = (7 - (i & 7)) * 4;
        out[i] = HEX[(part >> shift) & 15ULL];
    }
    out[16] = '\0';
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        int64_t d = (int64_t)(*p - '0');
        if (acc > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 1;
}

static int build_table(ColumnTable *t, int64_t scale) {
    t->n_batches = BATCHES_PER_SCALE * scale;
    t->n_rows = t->n_batches * BATCH_LEN;

    int64_t rng = 135792468LL;
    for (int64_t i = 0; i < N_SKU; i++) {
        rng = lcg_next(rng);
        int64_t price = 500 + (rng % 19500);
        rng = lcg_next(rng);
        int64_t margin_bps = 1500 + (rng % 4500);
        int64_t cost = price - (price * margin_bps) / 10000;
        t->dict_price[i] = price;
        t->dict_cost[i] = cost;
        t->dict_tier[i] = (i + (rng & 3)) & 3;
    }
    for (int64_t r = 0; r < N_REG; r++) {
        rng = lcg_next(rng);
        t->dict_tax[r] = 400 + (rng % 700);
    }

    size_t nr = (size_t)t->n_rows;
    size_t nb = (size_t)t->n_batches;
    t->col_day = (int64_t *)malloc(nr * sizeof(int64_t));
    t->col_reg = (int64_t *)malloc(nr * sizeof(int64_t));
    t->col_cat = (int64_t *)malloc(nr * sizeof(int64_t));
    t->col_chan = (int64_t *)malloc(nr * sizeof(int64_t));
    t->col_sku = (int64_t *)malloc(nr * sizeof(int64_t));
    t->col_qty = (int64_t *)malloc(nr * sizeof(int64_t));
    t->col_disc = (int64_t *)malloc(nr * sizeof(int64_t));
    t->zm_min = (int64_t *)malloc(nb * sizeof(int64_t));
    t->zm_max = (int64_t *)malloc(nb * sizeof(int64_t));
    if (!t->col_day || !t->col_reg || !t->col_cat || !t->col_chan ||
        !t->col_sku || !t->col_qty || !t->col_disc || !t->zm_min || !t->zm_max) {
        return 0;
    }

    for (int64_t b = 0; b < t->n_batches; b++) {
        int64_t day_base = (b * 11) % 330;
        int64_t bmin = 1000000;
        int64_t bmax = -1;
        int64_t row_off = b * BATCH_LEN;
        for (int64_t j = 0; j < BATCH_LEN; j++) {
            int64_t idx = row_off + j;
            int64_t r1 = lcg_next(rng);
            int64_t r2 = lcg_next(r1);
            int64_t r3 = lcg_next(r2);
            rng = r3;

            int64_t day = day_base + (r1 % 35);
            if (day < bmin) {
                bmin = day;
            }
            if (day > bmax) {
                bmax = day;
            }
            t->col_day[idx] = day;
            t->col_reg[idx] = (r1 >> 8) & 15;
            t->col_cat[idx] = (r2 >> 6) & 31;
            t->col_chan[idx] = (r2 >> 14) & 7;
            t->col_sku[idx] = (r3 >> 4) & 63;
            t->col_qty[idx] = 1 + ((r3 >> 12) & 31);
            t->col_disc[idx] = ((r3 >> 18) % 26) * 100;
        }
        t->zm_min[b] = bmin;
        t->zm_max[b] = bmax;
    }
    return 1;
}

static void free_table(ColumnTable *t) {
    free(t->col_day);
    free(t->col_reg);
    free(t->col_cat);
    free(t->col_chan);
    free(t->col_sku);
    free(t->col_qty);
    free(t->col_disc);
    free(t->zm_min);
    free(t->zm_max);
}

static inline int64_t row_passes(
    const ColumnTable *t,
    const QuerySpec *q,
    const int64_t sku_ok[N_SKU],
    int64_t idx
) {
    int64_t d = t->col_day[idx];
    int64_t r = t->col_reg[idx];
    int64_t c = t->col_cat[idx];
    int64_t s = t->col_sku[idx];
    int64_t qty = t->col_qty[idx];
    int64_t disc = t->col_disc[idx];
    int64_t ok_day = (d >= q->day_lo && d <= q->day_hi);
    int64_t ok_reg = ((q->reg_mask >> r) & 1LL) != 0;
    int64_t ok_cat = ((q->cat_mask >> c) & 1LL) != 0;
    int64_t ok_num = (qty >= q->min_qty && disc <= q->max_disc && sku_ok[s] != 0);
    return ok_day & ok_reg & ok_cat & ok_num;
}

static int64_t filter_batch_4x(
    const ColumnTable *t,
    const QuerySpec *q,
    const int64_t sku_ok[N_SKU],
    int64_t base,
    int64_t sel[BATCH_LEN]
) {
    int64_t n = 0;
    for (int64_t j = 0; j < BATCH_LEN; j += 4) {
        int64_t i0 = base + j;
        int64_t p0 = row_passes(t, q, sku_ok, i0);
        int64_t p1 = row_passes(t, q, sku_ok, i0 + 1);
        int64_t p2 = row_passes(t, q, sku_ok, i0 + 2);
        int64_t p3 = row_passes(t, q, sku_ok, i0 + 3);
        if (p0) {
            sel[n++] = i0;
        }
        if (p1) {
            sel[n++] = i0 + 1;
        }
        if (p2) {
            sel[n++] = i0 + 2;
        }
        if (p3) {
            sel[n++] = i0 + 3;
        }
    }
    return n;
}

static void agg_selected(
    const ColumnTable *t,
    const int64_t sel[BATCH_LEN],
    int64_t sel_len,
    QueryResult *res
) {
    for (int64_t p = 0; p < sel_len; p++) {
        int64_t idx = sel[p];
        int64_t sku = t->col_sku[idx];
        int64_t reg = t->col_reg[idx];
        int64_t cat = t->col_cat[idx];
        int64_t chan = t->col_chan[idx];
        int64_t qty = t->col_qty[idx];
        int64_t disc = t->col_disc[idx];

        int64_t gross = t->dict_price[sku] * qty;
        int64_t net = gross - (gross * disc) / 10000;
        int64_t tax = (net * t->dict_tax[reg]) / 10000;
        int64_t margin = net - t->dict_cost[sku] * qty;
        int64_t pos_m = (margin > 0) ? 1 : 0;
        int64_t gkey = reg * 512 + cat * 16 + chan * 2 + pos_m;

        int64_t slot = (int64_t)(h32(gkey) & (uint64_t)HT_MASK);
        int64_t steps = 0;
        int64_t gid = -1;
        while (1) {
            int64_t cur_k = res->ht_key[slot];
            if (cur_k == gkey) {
                gid = res->ht_gid[slot];
                break;
            }
            if (cur_k == -1) {
                gid = res->num_groups++;
                res->ht_key[slot] = gkey;
                res->ht_gid[slot] = gid;
                res->g_key[gid] = gkey;
                res->g_cnt[gid] = 0;
                res->g_qty[gid] = 0;
                res->g_gross[gid] = 0;
                res->g_net[gid] = 0;
                res->g_tax[gid] = 0;
                res->g_margin[gid] = 0;
                res->g_min_net[gid] = net;
                res->g_max_net[gid] = net;
                break;
            }
            steps++;
            slot = (slot + 1) & HT_MASK;
        }
        res->ht_probes += steps + 1;
        if (steps > 0) {
            res->ht_collisions++;
        }

        res->g_cnt[gid] += 1;
        res->g_qty[gid] += qty;
        res->g_gross[gid] += gross;
        res->g_net[gid] += net;
        res->g_tax[gid] += tax;
        res->g_margin[gid] += margin;
        if (net < res->g_min_net[gid]) {
            res->g_min_net[gid] = net;
        }
        if (net > res->g_max_net[gid]) {
            res->g_max_net[gid] = net;
        }
    }
}

static void run_query(const ColumnTable *t, const QuerySpec *q, QueryResult *res) {
    for (int64_t i = 0; i < HT_CAP; i++) {
        res->ht_key[i] = -1;
        res->ht_gid[i] = -1;
    }
    res->num_groups = 0;
    res->batches_pruned = 0;
    res->rows_scanned = 0;
    res->rows_passed = 0;
    res->ht_probes = 0;
    res->ht_collisions = 0;

    int64_t sku_ok[N_SKU];
    for (int64_t s = 0; s < N_SKU; s++) {
        sku_ok[s] = (t->dict_tier[s] >= q->min_tier && t->dict_price[s] >= q->min_price) ? 1 : 0;
    }

    int64_t sel[BATCH_LEN];
    for (int64_t b = 0; b < t->n_batches; b++) {
        if (t->zm_max[b] < q->day_lo || t->zm_min[b] > q->day_hi) {
            res->batches_pruned++;
            continue;
        }
        res->rows_scanned += BATCH_LEN;
        int64_t sel_len = filter_batch_4x(t, q, sku_ok, b * BATCH_LEN, sel);
        res->rows_passed += sel_len;
        if (sel_len > 0) {
            agg_selected(t, sel, sel_len, res);
        }
    }

    Hash64 h = {FNV_INIT_HI, FNV_INIT_LO};
    int64_t qual = 0;
    int64_t top_key = -1;
    int64_t top_net = -1;
    int64_t tot_net = 0;
    int64_t tot_margin = 0;
    for (int64_t g = 0; g < res->num_groups; g++) {
        if (res->g_cnt[g] >= q->having_cnt) {
            qual++;
            int64_t gn = res->g_net[g];
            int64_t gk = res->g_key[g];
            tot_net += gn;
            tot_margin += res->g_margin[g];
            if (gn > top_net || (gn == top_net && (top_key < 0 || gk < top_key))) {
                top_net = gn;
                top_key = gk;
            }
            h = fnv64_i64(h, gk);
            h = fnv64_i64(h, res->g_cnt[g]);
            h = fnv64_i64(h, res->g_qty[g]);
            h = fnv64_i64(h, res->g_gross[g]);
            h = fnv64_i64(h, gn);
            h = fnv64_i64(h, res->g_tax[g]);
            h = fnv64_i64(h, res->g_margin[g]);
            h = fnv64_i64(h, res->g_min_net[g]);
            h = fnv64_i64(h, res->g_max_net[g]);
        }
    }
    res->qual_groups = qual;
    res->top_key = top_key;
    res->top_net = top_net;
    res->total_net = tot_net;
    res->total_margin = tot_margin;
    res->digest = h;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    ColumnTable tab;
    if (!build_table(&tab, scale)) {
        return 1;
    }

    QuerySpec queries[3] = {
        {30, 210, 65535LL, 1431655765LL, 4, 1800, 1, 2500, 2 * scale},
        {90, 310, 43690LL, 3435973836LL, 2, 2200, 0, 1000, 2 * scale},
        {0, 260, 61680LL, 4042322160LL, 6, 1500, 2, 5000, 1 * scale}
    };

    QueryResult *res = (QueryResult *)malloc(sizeof(QueryResult));
    if (!res) {
        free_table(&tab);
        return 1;
    }

    int64_t sum_pruned = 0;
    int64_t sum_scanned = 0;
    int64_t sum_passed = 0;
    int64_t sum_groups = 0;
    int64_t sum_qual = 0;
    int64_t sum_probes = 0;
    int64_t sum_coll = 0;
    int64_t sum_net = 0;
    int64_t sum_margin = 0;
    Hash64 all_h = {FNV_INIT_HI, FNV_INIT_LO};

    printf("db_columnar_simd_agg scale=%lld batches=%lld rows=%lld batch_len=%d ht_cap=%d\n",
           (long long)scale, (long long)tab.n_batches, (long long)tab.n_rows, BATCH_LEN, HT_CAP);

    for (int qi = 0; qi < 3; qi++) {
        run_query(&tab, &queries[qi], res);
        char hex[17];
        fnv64_hex(res->digest, hex);
        printf("q%d pruned=%lld scanned=%lld passed=%lld groups=%lld qual=%lld probes=%lld coll=%lld top_key=%lld top_net=%lld fnv64=%s\n",
               qi, (long long)res->batches_pruned, (long long)res->rows_scanned,
               (long long)res->rows_passed, (long long)res->num_groups,
               (long long)res->qual_groups, (long long)res->ht_probes,
               (long long)res->ht_collisions, (long long)res->top_key,
               (long long)res->top_net, hex);
        sum_pruned += res->batches_pruned;
        sum_scanned += res->rows_scanned;
        sum_passed += res->rows_passed;
        sum_groups += res->num_groups;
        sum_qual += res->qual_groups;
        sum_probes += res->ht_probes;
        sum_coll += res->ht_collisions;
        sum_net += res->total_net;
        sum_margin += res->total_margin;
        all_h = fnv64_i64(all_h, (int64_t)res->digest.hi);
        all_h = fnv64_i64(all_h, (int64_t)res->digest.lo);
        all_h = fnv64_i64(all_h, res->total_net);
        all_h = fnv64_i64(all_h, res->total_margin);
    }

    char total_hex[17];
    fnv64_hex(all_h, total_hex);
    printf("total pruned=%lld scanned=%lld passed=%lld groups=%lld qual=%lld probes=%lld coll=%lld net=%lld margin=%lld fnv64=%s\n",
           (long long)sum_pruned, (long long)sum_scanned, (long long)sum_passed,
           (long long)sum_groups, (long long)sum_qual, (long long)sum_probes,
           (long long)sum_coll, (long long)sum_net, (long long)sum_margin, total_hex);

    free(res);
    free_table(&tab);
    return 0;
}
