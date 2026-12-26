/*
 * Columnar Bitpacked Dictionary-Encoded Table Scan + Multi-Predicate SIMD-Style
 * Filter + Grouped SUM/MIN/MAX Open-Addressing Hash Aggregation Benchmark (C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - N_ROWS = 65536 rows stored in 5 bitpacked dictionary-encoded columns:
 *       * col_region   : 4-bit codes (0..15),   8 lanes/word (8192 words)
 *       * col_category : 6-bit codes (0..63),   8 lanes/word (8192 words)
 *       * col_status   : 5-bit codes (0..31),   8 lanes/word (8192 words)
 *       * col_discount : 4-bit codes (0..15),   8 lanes/word (8192 words)
 *       * col_amount   : 12-bit codes (0..4095), 4 lanes/word (16384 words)
 *   - N_QUERIES = 64 distinct multi-predicate analytical queries:
 *       1. 8-lane vectorized bitpack unpack + 3 code-level predicates producing
 *          an 8-bit selection bitmask with fast-skip when mask == 0.
 *       2. Late-materialized dictionary decode of amount/discount/region_adj
 *          and 4th revenue threshold predicate.
 *       3. Open-addressing linear-probing hash aggregation (4096 slots) computing
 *          per-group COUNT, SUM, MIN, and MAX on composite (region, cat, status)
 *          keys, folded into a split-u32 FNV-1a 64-bit checksum.
 *
 * Bit-exact parity with Pure Zed (`db_bitpacked_simd_filter_agg.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_ROWS = 65536,
    N_WORDS8 = 8192,
    N_WORDS4 = 16384,
    N_QUERIES = 64,
    HT_SIZE = 4096,
    HT_MASK = 4095,
    PRICE_DICT_LEN = 4096,
    SMALL_DICT_LEN = 16
};

static const int64_t INIT_SEED = 75013LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;
static const int64_t HASH_MULT = 2654435761LL;
static const int64_t INF_VAL = 9000000000000000000LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t *col_region;
    int64_t *col_category;
    int64_t *col_status;
    int64_t *col_discount;
    int64_t *col_amount;
    int64_t *dict_price;
    int64_t *dict_disc;
    int64_t *dict_region_adj;
} Table;

typedef struct {
    int64_t *key;
    int64_t *cnt;
    int64_t *sum;
    int64_t *mn;
    int64_t *mx;
} HashTable;

typedef struct {
    int64_t matched;
    int64_t groups;
    int64_t probes;
    int64_t sum;
    int64_t mn;
    int64_t mx;
    Hash64 hh;
} BenchStats;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static Hash64 fnv64_mix_u32(Hash64 h, int64_t w) {
    int64_t xlo = (h.lo ^ (w & U32_MASK)) & U32_MASK;
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & U32_MASK;
    return out;
}

static Hash64 fnv64_mix_i64(Hash64 h, int64_t v) {
    int64_t lo = v & U32_MASK;
    int64_t hi = ((uint64_t)v >> 32) & (uint64_t)U32_MASK;
    return fnv64_mix_u32(fnv64_mix_u32(h, lo), hi);
}

static void init_table(Table *t) {
    for (int64_t i = 0; i < SMALL_DICT_LEN; i++) {
        t->dict_region_adj[i] = ((i * 31LL + 17LL) % 451LL) - 150LL;
        t->dict_disc[i] = (i * 7LL + 3LL) % 31LL;
    }
    int64_t s = INIT_SEED;
    for (int64_t i = 0; i < PRICE_DICT_LEN; i++) {
        s = lcg_next(s);
        t->dict_price[i] = 50LL + ((s >> 10) % 5000LL);
    }
    for (int64_t w = 0; w < N_WORDS8; w++) {
        int64_t wr = 0, wc = 0, ws = 0, wd = 0, wa0 = 0, wa1 = 0;
        for (int64_t lane = 0; lane < 8; lane++) {
            s = lcg_next(s);
            int64_t rc = (s >> 16) & 15LL;
            int64_t cc = ((lane & 1LL) == 0LL) ? ((s >> 12) & 31LL) : ((s >> 12) & 63LL);
            s = lcg_next(s);
            int64_t sc = (s >> 15) & 31LL;
            int64_t dc = (s >> 17) & 15LL;
            int64_t ac = (s >> 10) & 4095LL;
            wr |= rc << (lane * 4LL);
            wc |= cc << (lane * 6LL);
            ws |= sc << (lane * 5LL);
            wd |= dc << (lane * 4LL);
            if (lane < 4) {
                wa0 |= ac << (lane * 12LL);
            } else {
                wa1 |= ac << ((lane - 4LL) * 12LL);
            }
        }
        t->col_region[w] = wr;
        t->col_category[w] = wc;
        t->col_status[w] = ws;
        t->col_discount[w] = wd;
        t->col_amount[w * 2LL] = wa0;
        t->col_amount[w * 2LL + 1LL] = wa1;
    }
}

static int64_t ht_insert(HashTable *ht, int64_t gkey, int64_t val, int64_t *new_group) {
    int64_t slot = ((gkey * HASH_MULT) >> 20) & HT_MASK;
    int64_t probes = 1;
    while (ht->key[slot] != -1LL && ht->key[slot] != gkey) {
        slot = (slot + 1LL) & HT_MASK;
        probes += 1;
    }
    if (ht->key[slot] == -1LL) {
        ht->key[slot] = gkey;
        ht->cnt[slot] = 1LL;
        ht->sum[slot] = val;
        ht->mn[slot] = val;
        ht->mx[slot] = val;
        *new_group = 1LL;
    } else {
        ht->cnt[slot] += 1LL;
        ht->sum[slot] += val;
        if (val < ht->mn[slot]) ht->mn[slot] = val;
        if (val > ht->mx[slot]) ht->mx[slot] = val;
        *new_group = 0LL;
    }
    return probes;
}

static void run_query(const Table *t, HashTable *ht, int64_t q, BenchStats *st) {
    int64_t r_lo = q % 5LL;
    int64_t r_hi = r_lo + 7LL + (q % 4LL);
    int64_t qmix = (q * LCG_MUL + LCG_INC) & 65535LL;
    int64_t cat_mask = (1431655765LL | (qmix << (q % 16LL))) & U32_MASK;
    int64_t cat_cap = 40LL + (q % 24LL);
    int64_t excl_status = (q * 7LL + 3LL) % 32LL;
    int64_t min_net_rev = 50000LL + (q % 17LL) * 12500LL;

    int64_t q_matched = 0;
    int64_t q_groups = 0;
    int64_t q_probes = 0;

    for (int64_t w = 0; w < N_WORDS8; w++) {
        int64_t wr = t->col_region[w];
        int64_t wc = t->col_category[w];
        int64_t ws = t->col_status[w];
        int64_t sel_mask = 0;

        for (int64_t lane = 0; lane < 8; lane++) {
            int64_t rc = (wr >> (lane * 4LL)) & 15LL;
            int64_t cc = (wc >> (lane * 6LL)) & 63LL;
            int64_t sc = (ws >> (lane * 5LL)) & 31LL;
            int64_t cat_ok = (cc < cat_cap) && (((cat_mask >> (cc & 31LL)) & 1LL) != 0LL);
            int64_t reg_ok = (rc >= r_lo) && (rc <= r_hi);
            int64_t st_ok = (sc != excl_status) && ((sc & 3LL) != 0LL);
            if (reg_ok && cat_ok && st_ok) {
                sel_mask |= (1LL << lane);
            }
        }

        if (sel_mask != 0LL) {
            int64_t wd = t->col_discount[w];
            int64_t wa0 = t->col_amount[w * 2LL];
            int64_t wa1 = t->col_amount[w * 2LL + 1LL];
            for (int64_t lane = 0; lane < 8; lane++) {
                if (((sel_mask >> lane) & 1LL) != 0LL) {
                    int64_t rc = (wr >> (lane * 4LL)) & 15LL;
                    int64_t cc = (wc >> (lane * 6LL)) & 63LL;
                    int64_t sc = (ws >> (lane * 5LL)) & 31LL;
                    int64_t dc = (wd >> (lane * 4LL)) & 15LL;
                    int64_t ac = (lane < 4) ? ((wa0 >> (lane * 12LL)) & 4095LL)
                                            : ((wa1 >> ((lane - 4LL) * 12LL)) & 4095LL);
                    int64_t net_rev = t->dict_price[ac] * (100LL - t->dict_disc[dc])
                                      + t->dict_region_adj[rc];
                    if (net_rev >= min_net_rev) {
                        int64_t gkey = (rc << 8) | (cc << 2) | (sc & 3LL);
                        int64_t is_new = 0;
                        q_probes += ht_insert(ht, gkey, net_rev, &is_new);
                        q_groups += is_new;
                        q_matched += 1;
                    }
                }
            }
        }
    }

    Hash64 hh = fnv64_mix_i64(st->hh, q);
    int64_t g_sum = st->sum;
    int64_t g_min = st->mn;
    int64_t g_max = st->mx;
    for (int64_t slot = 0; slot < HT_SIZE; slot++) {
        int64_t k = ht->key[slot];
        if (k != -1LL) {
            int64_t c = ht->cnt[slot];
            int64_t sm = ht->sum[slot];
            int64_t mn = ht->mn[slot];
            int64_t mx = ht->mx[slot];
            hh = fnv64_mix_i64(hh, k);
            hh = fnv64_mix_i64(hh, c);
            hh = fnv64_mix_i64(hh, sm);
            hh = fnv64_mix_i64(hh, mn);
            hh = fnv64_mix_i64(hh, mx);
            g_sum += sm;
            if (mn < g_min) g_min = mn;
            if (mx > g_max) g_max = mx;
            ht->key[slot] = -1LL;
        }
    }
    st->matched += q_matched;
    st->groups += q_groups;
    st->probes += q_probes;
    st->sum = g_sum;
    st->mn = g_min;
    st->mx = g_max;
    st->hh = hh;
}

int main(void) {
    Table tbl;
    tbl.col_region = (int64_t *)calloc(N_WORDS8, sizeof(int64_t));
    tbl.col_category = (int64_t *)calloc(N_WORDS8, sizeof(int64_t));
    tbl.col_status = (int64_t *)calloc(N_WORDS8, sizeof(int64_t));
    tbl.col_discount = (int64_t *)calloc(N_WORDS8, sizeof(int64_t));
    tbl.col_amount = (int64_t *)calloc(N_WORDS4, sizeof(int64_t));
    tbl.dict_price = (int64_t *)calloc(PRICE_DICT_LEN, sizeof(int64_t));
    tbl.dict_disc = (int64_t *)calloc(SMALL_DICT_LEN, sizeof(int64_t));
    tbl.dict_region_adj = (int64_t *)calloc(SMALL_DICT_LEN, sizeof(int64_t));

    HashTable ht;
    ht.key = (int64_t *)malloc(HT_SIZE * sizeof(int64_t));
    ht.cnt = (int64_t *)calloc(HT_SIZE, sizeof(int64_t));
    ht.sum = (int64_t *)calloc(HT_SIZE, sizeof(int64_t));
    ht.mn = (int64_t *)calloc(HT_SIZE, sizeof(int64_t));
    ht.mx = (int64_t *)calloc(HT_SIZE, sizeof(int64_t));

    if (!tbl.col_region || !tbl.col_category || !tbl.col_status || !tbl.col_discount ||
        !tbl.col_amount || !tbl.dict_price || !tbl.dict_disc || !tbl.dict_region_adj ||
        !ht.key || !ht.cnt || !ht.sum || !ht.mn || !ht.mx) {
        return 1;
    }

    for (int64_t i = 0; i < HT_SIZE; i++) {
        ht.key[i] = -1LL;
    }
    init_table(&tbl);

    BenchStats st;
    st.matched = 0;
    st.groups = 0;
    st.probes = 0;
    st.sum = 0;
    st.mn = INF_VAL;
    st.mx = -INF_VAL;
    st.hh.hi = FNV_INIT_HI;
    st.hh.lo = FNV_INIT_LO;

    for (int64_t q = 0; q < N_QUERIES; q++) {
        run_query(&tbl, &ht, q, &st);
    }

    int64_t ok = (st.matched > 0 && st.groups > 0 && st.probes >= st.matched &&
                  st.mn <= st.mx) ? 1LL : 0LL;
    printf("db_bitpacked_simd_filter_agg rows=%d queries=%d matched=%" PRId64
           " groups=%" PRId64 " probes=%" PRId64 " sum=%" PRId64 " min=%" PRId64
           " max=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx64 "%08" PRIx64 "\n",
           N_ROWS, N_QUERIES, st.matched, st.groups, st.probes, st.sum, st.mn, st.mx,
           ok, st.hh.hi, st.hh.lo);

    free(tbl.col_region);
    free(tbl.col_category);
    free(tbl.col_status);
    free(tbl.col_discount);
    free(tbl.col_amount);
    free(tbl.dict_price);
    free(tbl.dict_disc);
    free(tbl.dict_region_adj);
    free(ht.key);
    free(ht.cnt);
    free(ht.sum);
    free(ht.mn);
    free(ht.mx);
    return ok ? 0 : 1;
}
