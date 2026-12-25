/*
 * Deterministic Vectorized Columnar Hash-Join & Open-Addressing Group-By Aggregation Benchmark (C99).
 *
 * Generates synthetic TPC-H-style columnar `orders` and `lineitem` tables, pushes down date
 * predicates during 64-way radix partitioning, builds per-partition open-addressing linear-probing
 * hash tables, probes in 1024-row vectorized batches, and aggregates SUM/MIN/MAX/COUNT per composite
 * group key in an open-addressing linear-probing hash table, printing matched rows and FNV-1a checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_ORDERS 65536LL
#define BASE_LINEITEMS 262144LL
#define RADIX_PARTS 64LL
#define RADIX_MASK 63LL
#define VEC_SIZE 1024LL
#define AGG_CAP 8192LL
#define AGG_MASK 8191LL

#define O_DATE_LO 365LL
#define O_DATE_HI 1825LL
#define L_DATE_LO 400LL
#define L_DATE_HI 2100LL

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define SCALE_MASK 1048575LL

#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t n;
    int64_t *key;
    int64_t *date;
    int64_t *seg;
    int64_t *prio;
} OrdersCols;

typedef struct {
    int64_t n;
    int64_t *okey;
    int64_t *date;
    int64_t *meta;
    int64_t *qty;
    int64_t *ext;
    int64_t *disc;
    int64_t *tax;
} LineitemCols;

typedef struct {
    int64_t total;
    int64_t offsets[RADIX_PARTS + 1];
    int64_t *key;
    int64_t *seg;
    int64_t *prio;
    int64_t *year;
} PartOrders;

typedef struct {
    int64_t total;
    int64_t offsets[RADIX_PARTS + 1];
    int64_t *okey;
    int64_t *meta;
    int64_t *qty;
    int64_t *ext;
    int64_t *disc;
    int64_t *tax;
} PartLineitem;

typedef struct {
    int64_t key[AGG_CAP];
    int64_t cnt[AGG_CAP];
    int64_t sum_qty[AGG_CAP];
    int64_t sum_rev[AGG_CAP];
    int64_t sum_chg[AGG_CAP];
    int64_t min_rev[AGG_CAP];
    int64_t max_rev[AGG_CAP];
    int64_t groups;
    int64_t matched;
    int64_t join_probes;
    int64_t agg_probes;
} AggTable;

static int64_t *xmalloc_i64(int64_t n) {
    size_t sz = (n > 0) ? (size_t)n : 1u;
    int64_t *p = (int64_t *)malloc(sz * sizeof(int64_t));
    if (p == NULL) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static int64_t *xcalloc_i64(int64_t n) {
    size_t sz = (n > 0) ? (size_t)n : 1u;
    int64_t *p = (int64_t *)calloc(sz, sizeof(int64_t));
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

static OrdersCols gen_orders(int64_t n_orders) {
    OrdersCols o;
    o.n = n_orders;
    o.key = xmalloc_i64(n_orders);
    o.date = xmalloc_i64(n_orders);
    o.seg = xmalloc_i64(n_orders);
    o.prio = xmalloc_i64(n_orders);

    int64_t s = 135792468LL;
    for (int64_t i = 0; i < n_orders; i++) {
        o.key[i] = i + 1;
        s = lcg_next(s);
        o.date[i] = (s >> 8) % 2555LL;
        s = lcg_next(s);
        o.seg[i] = (s >> 8) % 5LL;
        s = lcg_next(s);
        o.prio[i] = (s >> 11) & 3LL;
    }
    for (int64_t i = n_orders - 1; i > 0; i--) {
        s = lcg_next(s);
        int64_t j = (s >> 4) % (i + 1);
        int64_t tmp = o.key[i];
        o.key[i] = o.key[j];
        o.key[j] = tmp;
    }
    return o;
}

static LineitemCols gen_lineitems(int64_t n_lineitems, int64_t n_orders) {
    LineitemCols li;
    li.n = n_lineitems;
    li.okey = xmalloc_i64(n_lineitems);
    li.date = xmalloc_i64(n_lineitems);
    li.meta = xmalloc_i64(n_lineitems);
    li.qty = xmalloc_i64(n_lineitems);
    li.ext = xmalloc_i64(n_lineitems);
    li.disc = xmalloc_i64(n_lineitems);
    li.tax = xmalloc_i64(n_lineitems);

    int64_t s = 987654321LL;
    for (int64_t i = 0; i < n_lineitems; i++) {
        s = lcg_next(s);
        int64_t sel = (s >> 8) % 100LL;
        s = lcg_next(s);
        if (sel < 92) {
            li.okey[i] = ((s >> 4) % n_orders) + 1;
        } else {
            li.okey[i] = n_orders + 1 + ((s >> 8) & 4095LL);
        }
        s = lcg_next(s);
        li.date[i] = (s >> 8) % 2555LL;
        s = lcg_next(s);
        int64_t rflag = (s >> 8) % 3LL;
        s = lcg_next(s);
        int64_t lstat = (s >> 11) & 1LL;
        s = lcg_next(s);
        int64_t smode = (s >> 8) % 7LL;
        li.meta[i] = rflag * 14LL + lstat * 7LL + smode;
        s = lcg_next(s);
        int64_t q = ((s >> 8) % 50LL) + 1;
        li.qty[i] = q;
        s = lcg_next(s);
        int64_t unit_price = 9000LL + ((s >> 4) % 91000LL);
        li.ext[i] = q * unit_price;
        s = lcg_next(s);
        li.disc[i] = (s >> 8) % 11LL;
        s = lcg_next(s);
        li.tax[i] = (s >> 8) % 9LL;
    }
    return li;
}

static PartOrders partition_orders(const OrdersCols *o) {
    PartOrders po;
    int64_t counts[RADIX_PARTS];
    int64_t cursor[RADIX_PARTS];
    for (int64_t p = 0; p < RADIX_PARTS; p++) {
        counts[p] = 0;
    }
    for (int64_t i = 0; i < o->n; i++) {
        int64_t d = o->date[i];
        if (d >= O_DATE_LO && d < O_DATE_HI) {
            int64_t p = mix_key(o->key[i]) & RADIX_MASK;
            counts[p] += 1;
        }
    }
    int64_t total = 0;
    for (int64_t p = 0; p < RADIX_PARTS; p++) {
        po.offsets[p] = total;
        cursor[p] = total;
        total += counts[p];
    }
    po.offsets[RADIX_PARTS] = total;
    po.total = total;
    po.key = xmalloc_i64(total);
    po.seg = xmalloc_i64(total);
    po.prio = xmalloc_i64(total);
    po.year = xmalloc_i64(total);

    for (int64_t i = 0; i < o->n; i++) {
        int64_t d = o->date[i];
        if (d >= O_DATE_LO && d < O_DATE_HI) {
            int64_t k = o->key[i];
            int64_t p = mix_key(k) & RADIX_MASK;
            int64_t pos = cursor[p];
            cursor[p] = pos + 1;
            po.key[pos] = k;
            po.seg[pos] = o->seg[i];
            po.prio[pos] = o->prio[i];
            po.year[pos] = d / 365LL;
        }
    }
    return po;
}

static PartLineitem partition_lineitems(const LineitemCols *li) {
    PartLineitem pl;
    int64_t counts[RADIX_PARTS];
    int64_t cursor[RADIX_PARTS];
    for (int64_t p = 0; p < RADIX_PARTS; p++) {
        counts[p] = 0;
    }
    for (int64_t i = 0; i < li->n; i++) {
        int64_t d = li->date[i];
        if (d >= L_DATE_LO && d < L_DATE_HI) {
            int64_t p = mix_key(li->okey[i]) & RADIX_MASK;
            counts[p] += 1;
        }
    }
    int64_t total = 0;
    for (int64_t p = 0; p < RADIX_PARTS; p++) {
        pl.offsets[p] = total;
        cursor[p] = total;
        total += counts[p];
    }
    pl.offsets[RADIX_PARTS] = total;
    pl.total = total;
    pl.okey = xmalloc_i64(total);
    pl.meta = xmalloc_i64(total);
    pl.qty = xmalloc_i64(total);
    pl.ext = xmalloc_i64(total);
    pl.disc = xmalloc_i64(total);
    pl.tax = xmalloc_i64(total);

    for (int64_t i = 0; i < li->n; i++) {
        int64_t d = li->date[i];
        if (d >= L_DATE_LO && d < L_DATE_HI) {
            int64_t k = li->okey[i];
            int64_t p = mix_key(k) & RADIX_MASK;
            int64_t pos = cursor[p];
            cursor[p] = pos + 1;
            pl.okey[pos] = k;
            pl.meta[pos] = li->meta[i];
            pl.qty[pos] = li->qty[i];
            pl.ext[pos] = li->ext[i];
            pl.disc[pos] = li->disc[i];
            pl.tax[pos] = li->tax[i];
        }
    }
    return pl;
}

static void agg_update_batch(AggTable *agg, const PartOrders *po, const PartLineitem *pl,
                             const int64_t *sel_li, const int64_t *sel_oi, int64_t n_match) {
    for (int64_t m = 0; m < n_match; m++) {
        int64_t li = sel_li[m];
        int64_t oi = sel_oi[m];
        int64_t gkey = (((po->seg[oi] * 4LL + po->prio[oi]) * 5LL + po->year[oi]) * 42LL +
                        pl->meta[li]) + 1LL;
        int64_t qty = pl->qty[li];
        int64_t disc_price = (pl->ext[li] * (100LL - pl->disc[li])) / 100LL;
        int64_t charge = (disc_price * (100LL + pl->tax[li])) / 100LL;

        int64_t slot = mix_key(gkey) & AGG_MASK;
        for (;;) {
            agg->agg_probes += 1;
            int64_t cur = agg->key[slot];
            if (cur == gkey) {
                agg->cnt[slot] += 1;
                agg->sum_qty[slot] += qty;
                agg->sum_rev[slot] += disc_price;
                agg->sum_chg[slot] += charge;
                if (disc_price < agg->min_rev[slot]) {
                    agg->min_rev[slot] = disc_price;
                }
                if (disc_price > agg->max_rev[slot]) {
                    agg->max_rev[slot] = disc_price;
                }
                break;
            }
            if (cur == 0) {
                agg->key[slot] = gkey;
                agg->cnt[slot] = 1;
                agg->sum_qty[slot] = qty;
                agg->sum_rev[slot] = disc_price;
                agg->sum_chg[slot] = charge;
                agg->min_rev[slot] = disc_price;
                agg->max_rev[slot] = disc_price;
                agg->groups += 1;
                break;
            }
            slot = (slot + 1) & AGG_MASK;
        }
    }
}

static void run_partition_join(int64_t p, const PartOrders *po, const PartLineitem *pl,
                               AggTable *agg, int64_t *sel_li, int64_t *sel_oi) {
    int64_t b_lo = po->offsets[p];
    int64_t b_hi = po->offsets[p + 1];
    int64_t p_lo = pl->offsets[p];
    int64_t p_hi = pl->offsets[p + 1];
    if (b_lo >= b_hi || p_lo >= p_hi) {
        return;
    }
    int64_t cap = next_pow2((b_hi - b_lo) * 2LL);
    int64_t mask = cap - 1;
    int64_t *ht_k = xcalloc_i64(cap);
    int64_t *ht_v = xmalloc_i64(cap);

    for (int64_t oi = b_lo; oi < b_hi; oi++) {
        int64_t k = po->key[oi];
        int64_t slot = (mix_key(k) >> 6) & mask;
        while (ht_k[slot] != 0) {
            slot = (slot + 1) & mask;
        }
        ht_k[slot] = k;
        ht_v[slot] = oi;
    }

    for (int64_t base = p_lo; base < p_hi; base += VEC_SIZE) {
        int64_t end = base + VEC_SIZE;
        if (end > p_hi) {
            end = p_hi;
        }
        int64_t n_match = 0;
        for (int64_t li = base; li < end; li++) {
            int64_t k = pl->okey[li];
            int64_t slot = (mix_key(k) >> 6) & mask;
            for (;;) {
                agg->join_probes += 1;
                int64_t cur = ht_k[slot];
                if (cur == k) {
                    sel_li[n_match] = li;
                    sel_oi[n_match] = ht_v[slot];
                    n_match += 1;
                    break;
                }
                if (cur == 0) {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
        agg->matched += n_match;
        if (n_match > 0) {
            agg_update_batch(agg, po, pl, sel_li, sel_oi, n_match);
        }
    }

    free(ht_k);
    free(ht_v);
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & SCALE_MASK;
    int64_t n_orders = scale * BASE_ORDERS;
    int64_t n_lineitems = scale * BASE_LINEITEMS;

    OrdersCols o = gen_orders(n_orders);
    LineitemCols li = gen_lineitems(n_lineitems, n_orders);
    PartOrders po = partition_orders(&o);
    PartLineitem pl = partition_lineitems(&li);

    AggTable *agg = (AggTable *)calloc(1, sizeof(AggTable));
    if (agg == NULL) {
        fprintf(stderr, "oom\n");
        return 1;
    }
    int64_t sel_li[VEC_SIZE];
    int64_t sel_oi[VEC_SIZE];

    for (int64_t p = 0; p < RADIX_PARTS; p++) {
        run_partition_join(p, &po, &pl, agg, sel_li, sel_oi);
    }

    int64_t tot_cnt = 0;
    int64_t tot_qty = 0;
    int64_t tot_rev = 0;
    int64_t tot_chg = 0;
    int64_t min_rev = 0;
    int64_t max_rev = 0;
    int64_t active = 0;
    int has_min = 0;

    for (int64_t s = 0; s < AGG_CAP; s++) {
        if (agg->key[s] != 0) {
            active += 1;
            tot_cnt += agg->cnt[s];
            tot_qty += agg->sum_qty[s];
            tot_rev += agg->sum_rev[s];
            tot_chg += agg->sum_chg[s];
            if (!has_min || agg->min_rev[s] < min_rev) {
                min_rev = agg->min_rev[s];
            }
            if (!has_min || agg->max_rev[s] > max_rev) {
                max_rev = agg->max_rev[s];
            }
            has_min = 1;
        }
    }

    int64_t verify_ok = (tot_cnt == agg->matched && active == agg->groups) ? 1 : 0;
    uint64_t h = FNV_OFFSET;
    h = fnv_i64(h, scale);
    h = fnv_i64(h, n_orders);
    h = fnv_i64(h, n_lineitems);
    h = fnv_i64(h, agg->matched);
    h = fnv_i64(h, agg->groups);
    h = fnv_i64(h, tot_cnt);
    h = fnv_i64(h, tot_qty);
    h = fnv_i64(h, tot_rev);
    h = fnv_i64(h, tot_chg);
    h = fnv_i64(h, min_rev);
    h = fnv_i64(h, max_rev);
    for (int64_t s = 0; s < AGG_CAP; s++) {
        if (agg->key[s] != 0) {
            h = fnv_i64(h, agg->key[s]);
            h = fnv_i64(h, agg->cnt[s]);
            h = fnv_i64(h, agg->sum_qty[s]);
            h = fnv_i64(h, agg->sum_rev[s]);
            h = fnv_i64(h, agg->sum_chg[s]);
            h = fnv_i64(h, agg->min_rev[s]);
            h = fnv_i64(h, agg->max_rev[s]);
        }
    }

    printf("columnar_hash_agg scale=%" PRId64 " orders=%" PRId64 " lineitems=%" PRId64
           " matched_rows=%" PRId64 " groups=%" PRId64 " sum_qty=%" PRId64
           " sum_rev=%" PRId64 " sum_chg=%" PRId64 " min_rev=%" PRId64
           " max_rev=%" PRId64 " join_probes=%" PRId64 " agg_probes=%" PRId64
           " verify=%" PRId64 "/1 fnv64=%016" PRIx64 "\n",
           scale, n_orders, n_lineitems, agg->matched, agg->groups, tot_qty, tot_rev, tot_chg,
           min_rev, max_rev, agg->join_probes, agg->agg_probes, verify_ok, h);

    free(agg);
    free(o.key);
    free(o.date);
    free(o.seg);
    free(o.prio);
    free(li.okey);
    free(li.date);
    free(li.meta);
    free(li.qty);
    free(li.ext);
    free(li.disc);
    free(li.tax);
    free(po.key);
    free(po.seg);
    free(po.prio);
    free(po.year);
    free(pl.okey);
    free(pl.meta);
    free(pl.qty);
    free(pl.ext);
    free(pl.disc);
    free(pl.tax);
    return 0;
}
