/*
 * Columnar OLAP Engine Benchmark: Vectorized Predicate Filter + Dictionary-Encoded
 * Robin-Hood Hash Group-By Aggregation (C99 Reference).
 *
 * Processes 262,144 columnar rows across 8 parameterized OLAP passes (each pass evaluating
 * 3 rolling predicate windows into a single 1024-group Robin-Hood hash table):
 *   1. Vectorized 1024-row batch predicate filter producing a dense selection vector.
 *   2. Dictionary key decoding (1024 distinct 31-bit canonical group keys) and
 *      vectorized net-revenue / taxed-charge projection.
 *   3. Robin-Hood open-addressing hash group-by aggregation (COUNT / SUM / MIN / MAX)
 *      in a 2048-slot table (50% load factor) with PSL tracking and exact invariant checks.
 *   4. Deterministic 64-bit FNV-1a checksum over pass aggregates and hash-table state.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_ROWS = 262144,
    N_DICT = 1024,
    N_PASSES = 8,
    N_WINDOWS = 3,
    VEC_SIZE = 1024,
    HT_CAP = 2048,
    HT_MASK = 2047
};

static const uint64_t U32_MASK = 0xffffffffULL;
static const uint64_t U31_MASK = 0x7fffffffULL;
static const uint64_t INIT_SEED = 1369961417ULL;
static const int64_t INF_MAX = 9000000000000000000LL;
static const int64_t INF_MIN = -9000000000000000000LL;

static inline uint64_t xorshift32(uint64_t s0) {
    uint64_t s1 = (s0 ^ ((s0 << 13) & U32_MASK)) & U32_MASK;
    uint64_t s2 = s1 ^ (s1 >> 17);
    return (s2 ^ ((s2 << 5) & U32_MASK)) & U32_MASK;
}

static inline uint64_t mix_key(uint64_t k) {
    uint64_t x = k & U31_MASK;
    x = ((x ^ (x >> 16)) * 668265263ULL) & U31_MASK;
    x = ((x ^ (x >> 13)) * 374761393ULL) & U31_MASK;
    return (x ^ (x >> 15)) & U31_MASK;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffU);
        h *= 0x100000001b3ULL;
    }
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

typedef struct {
    int64_t dict_key[N_DICT];
    int64_t *dict_code;
    int64_t *ts;
    int64_t *flag;
    int64_t *qty;
    int64_t *price;
    int64_t *disc;
} ColumnTable;

typedef struct {
    int64_t key[HT_CAP];
    int64_t psl[HT_CAP];
    int64_t cnt[HT_CAP];
    int64_t sum_qty[HT_CAP];
    int64_t sum_rev[HT_CAP];
    int64_t mn[HT_CAP];
    int64_t mx[HT_CAP];
} RobinHoodHt;

typedef struct {
    int64_t matched;
    int64_t groups;
    int64_t sum_qty;
    int64_t sum_rev;
    int64_t min_rev;
    int64_t max_rev;
    int64_t probes;
    int64_t swaps;
    int64_t max_psl;
    int64_t verify_ok;
    uint64_t hash;
} PassResult;

static void init_table(ColumnTable *t) {
    uint64_t s = INIT_SEED;
    for (int64_t d = 0; d < N_DICT; d++) {
        int64_t region = (d >> 6) & 15;
        int64_t cat = (d >> 2) & 15;
        int64_t bucket = d & 3;
        t->dict_key[d] = ((region + 1) << 16) | ((cat + 1) << 8) | (bucket + 1) | (d << 21);
    }

    for (int64_t i = 0; i < N_ROWS; i++) {
        s = xorshift32(s);
        int64_t code = (int64_t)(s & 1023ULL);
        s = xorshift32(s);
        int64_t ts = (int64_t)(s % 3650ULL);
        s = xorshift32(s);
        int64_t flag = (int64_t)(s & 15ULL);
        s = xorshift32(s);
        int64_t qty = (int64_t)((s & 63ULL) + 1ULL);
        s = xorshift32(s);
        int64_t price = (int64_t)(100ULL + (s % 9901ULL));
        s = xorshift32(s);
        int64_t disc = (int64_t)(s % 2501ULL);

        t->dict_code[i] = code;
        t->ts[i] = ts;
        t->flag[i] = flag;
        t->qty[i] = qty;
        t->price[i] = price;
        t->disc[i] = disc;
    }
}

static PassResult run_pass(const ColumnTable *t, int64_t pass, uint64_t h_in, RobinHoodHt *ht) {
    memset(ht, 0, sizeof(*ht));

    uint64_t pass_salt = (uint64_t)((pass + 1) * 668265263ULL) & U31_MASK;

    int64_t sel[VEC_SIZE];
    int64_t batch_key[VEC_SIZE];
    int64_t batch_qty[VEC_SIZE];
    int64_t batch_val[VEC_SIZE];

    int64_t matched = 0;
    int64_t groups = 0;
    int64_t probes = 0;
    int64_t swaps = 0;
    int64_t max_psl = 0;
    int64_t pass_qty_ref = 0;
    int64_t pass_sum_ref = 0;
    int64_t pass_min_ref = INF_MAX;
    int64_t pass_max_ref = INF_MIN;

    for (int64_t w = 0; w < N_WINDOWS; w++) {
        int64_t lo_ts = 60 + pass * 45 + w * 95;
        int64_t hi_ts = lo_ts + 2950;
        int64_t min_qty = 2 + ((pass + w) & 3) * 2;
        int64_t max_price = 9800 - ((pass + w) & 3) * 160;
        int64_t req_mask = 7 + ((pass + w) & 1) * 4;
        int64_t rev_scale = 1 + ((pass + w) & 3);

        for (int64_t base = 0; base < N_ROWS; base += VEC_SIZE) {
            int64_t end = base + VEC_SIZE;
            if (end > N_ROWS) {
                end = N_ROWS;
            }

            /* Stage 1: Vectorized batch predicate filter into dense selection vector. */
            int64_t n_sel = 0;
            for (int64_t r = base; r < end; r++) {
                int64_t tv = t->ts[r];
                int64_t fv = t->flag[r];
                int64_t qv = t->qty[r];
                int64_t pv = t->price[r];
                int64_t ok = (tv >= lo_ts) & (tv <= hi_ts) & ((fv & req_mask) != 0) &
                             (qv >= min_qty) & (pv <= max_price);
                if (ok) {
                    sel[n_sel] = r;
                    n_sel++;
                }
            }

            /* Stage 2: Batch dictionary decode & net-revenue projection. */
            for (int64_t m = 0; m < n_sel; m++) {
                int64_t r = sel[m];
                int64_t code = t->dict_code[r];
                int64_t gkey = t->dict_key[code];
                int64_t qv = t->qty[r];
                int64_t gross = qv * t->price[r];
                int64_t net = (gross * (10000 - t->disc[r])) / 10000;
                int64_t val = net * rev_scale + (t->flag[r] * 17) + w * 31;
                batch_key[m] = gkey;
                batch_qty[m] = qv;
                batch_val[m] = val;
                pass_qty_ref += qv;
                pass_sum_ref += val;
                if (val < pass_min_ref) {
                    pass_min_ref = val;
                }
                if (val > pass_max_ref) {
                    pass_max_ref = val;
                }
            }

            matched += n_sel;

            /* Stage 3: Robin-Hood hash group-by aggregation (count / sum / min / max). */
            for (int64_t m = 0; m < n_sel; m++) {
                int64_t ck = batch_key[m];
                int64_t cq = batch_qty[m];
                int64_t val = batch_val[m];
                int64_t slot = (int64_t)(mix_key((uint64_t)ck ^ pass_salt) & (uint64_t)HT_MASK);
                int64_t cp = 1;
                int64_t cc = 1;
                int64_t cs = val;
                int64_t cmn = val;
                int64_t cmx = val;
                int64_t stealing = 0;

                for (;;) {
                    probes++;
                    if (cp > max_psl) {
                        max_psl = cp;
                    }
                    int64_t sp = ht->psl[slot];
                    if (sp == 0) {
                        ht->key[slot] = ck;
                        ht->psl[slot] = cp;
                        ht->cnt[slot] = cc;
                        ht->sum_qty[slot] = cq;
                        ht->sum_rev[slot] = cs;
                        ht->mn[slot] = cmn;
                        ht->mx[slot] = cmx;
                        groups++;
                        break;
                    }
                    int64_t sk = ht->key[slot];
                    if (stealing == 0 && sk == ck) {
                        ht->cnt[slot] += cc;
                        ht->sum_qty[slot] += cq;
                        ht->sum_rev[slot] += cs;
                        if (cmn < ht->mn[slot]) {
                            ht->mn[slot] = cmn;
                        }
                        if (cmx > ht->mx[slot]) {
                            ht->mx[slot] = cmx;
                        }
                        break;
                    }
                    if (cp > sp) {
                        int64_t sc = ht->cnt[slot];
                        int64_t sq = ht->sum_qty[slot];
                        int64_t ss = ht->sum_rev[slot];
                        int64_t smn = ht->mn[slot];
                        int64_t smx = ht->mx[slot];
                        ht->key[slot] = ck;
                        ht->psl[slot] = cp;
                        ht->cnt[slot] = cc;
                        ht->sum_qty[slot] = cq;
                        ht->sum_rev[slot] = cs;
                        ht->mn[slot] = cmn;
                        ht->mx[slot] = cmx;
                        ck = sk;
                        cp = sp + 1;
                        cc = sc;
                        cq = sq;
                        cs = ss;
                        cmn = smn;
                        cmx = smx;
                        stealing = 1;
                        swaps++;
                        slot = (slot + 1) & HT_MASK;
                    } else {
                        cp++;
                        slot = (slot + 1) & HT_MASK;
                    }
                }
            }
        }
    }

    /* Stage 4: Scan hash table, verify invariants, and fold into FNV-1a checksum. */
    int64_t scan_groups = 0;
    int64_t scan_cnt = 0;
    int64_t scan_qty = 0;
    int64_t scan_sum = 0;
    int64_t scan_min = INF_MAX;
    int64_t scan_max = INF_MIN;
    uint64_t h = h_in;

    for (int64_t s = 0; s < HT_CAP; s++) {
        if (ht->psl[s] != 0) {
            scan_groups++;
            scan_cnt += ht->cnt[s];
            scan_qty += ht->sum_qty[s];
            scan_sum += ht->sum_rev[s];
            if (ht->mn[s] < scan_min) {
                scan_min = ht->mn[s];
            }
            if (ht->mx[s] > scan_max) {
                scan_max = ht->mx[s];
            }
            h = fnv_i64(h, s);
            h = fnv_i64(h, ht->key[s]);
            h = fnv_i64(h, ht->psl[s]);
            h = fnv_i64(h, ht->cnt[s]);
            h = fnv_i64(h, ht->sum_qty[s]);
            h = fnv_i64(h, ht->sum_rev[s]);
            h = fnv_i64(h, ht->mn[s]);
            h = fnv_i64(h, ht->mx[s]);
        }
    }

    int64_t ok = (scan_groups == groups && scan_cnt == matched && scan_qty == pass_qty_ref &&
                  scan_sum == pass_sum_ref && scan_min == pass_min_ref && scan_max == pass_max_ref)
                     ? 1
                     : 0;

    h = fnv_i64(h, matched);
    h = fnv_i64(h, groups);
    h = fnv_i64(h, scan_qty);
    h = fnv_i64(h, scan_sum);
    h = fnv_i64(h, scan_min);
    h = fnv_i64(h, scan_max);
    h = fnv_i64(h, probes);
    h = fnv_i64(h, swaps);
    h = fnv_i64(h, max_psl);

    PassResult res;
    res.matched = matched;
    res.groups = groups;
    res.sum_qty = scan_qty;
    res.sum_rev = scan_sum;
    res.min_rev = scan_min;
    res.max_rev = scan_max;
    res.probes = probes;
    res.swaps = swaps;
    res.max_psl = max_psl;
    res.verify_ok = ok;
    res.hash = h;
    return res;
}

int main(void) {
    ColumnTable t;
    t.dict_code = (int64_t *)malloc((size_t)N_ROWS * sizeof(int64_t));
    t.ts = (int64_t *)malloc((size_t)N_ROWS * sizeof(int64_t));
    t.flag = (int64_t *)malloc((size_t)N_ROWS * sizeof(int64_t));
    t.qty = (int64_t *)malloc((size_t)N_ROWS * sizeof(int64_t));
    t.price = (int64_t *)malloc((size_t)N_ROWS * sizeof(int64_t));
    t.disc = (int64_t *)malloc((size_t)N_ROWS * sizeof(int64_t));
    RobinHoodHt *ht = (RobinHoodHt *)malloc(sizeof(RobinHoodHt));
    if (!t.dict_code || !t.ts || !t.flag || !t.qty || !t.price || !t.disc || !ht) {
        free(t.dict_code);
        free(t.ts);
        free(t.flag);
        free(t.qty);
        free(t.price);
        free(t.disc);
        free(ht);
        return 1;
    }

    init_table(&t);

    int64_t tot_matched = 0;
    int64_t tot_groups = 0;
    int64_t tot_sum_qty = 0;
    int64_t tot_sum_rev = 0;
    int64_t global_min_rev = INF_MAX;
    int64_t global_max_rev = INF_MIN;
    int64_t tot_probes = 0;
    int64_t tot_swaps = 0;
    int64_t global_max_psl = 0;
    int64_t verify_ok = 0;
    uint64_t h = 0xcbf29ce484222325ULL;

    for (int64_t p = 0; p < N_PASSES; p++) {
        PassResult pr = run_pass(&t, p, h, ht);
        tot_matched += pr.matched;
        tot_groups += pr.groups;
        tot_sum_qty += pr.sum_qty;
        tot_sum_rev += pr.sum_rev;
        if (pr.min_rev < global_min_rev) {
            global_min_rev = pr.min_rev;
        }
        if (pr.max_rev > global_max_rev) {
            global_max_rev = pr.max_rev;
        }
        tot_probes += pr.probes;
        tot_swaps += pr.swaps;
        if (pr.max_psl > global_max_psl) {
            global_max_psl = pr.max_psl;
        }
        verify_ok += pr.verify_ok;
        h = pr.hash;
    }

    printf("columnar_simd_agg rows=%d passes=%d dict=%d matched=%" PRId64 " groups=%" PRId64
           " sum_qty=%" PRId64 " sum_rev=%" PRId64 " min_rev=%" PRId64 " max_rev=%" PRId64
           " probes=%" PRId64 " swaps=%" PRId64 " max_psl=%" PRId64 " verify=%" PRId64
           "/%d fnv64=%016" PRIx64 "\n",
           N_ROWS, N_PASSES, N_DICT, tot_matched, tot_groups, tot_sum_qty, tot_sum_rev,
           global_min_rev, global_max_rev, tot_probes, tot_swaps, global_max_psl, verify_ok,
           N_PASSES, h);

    free(ht);
    free(t.dict_code);
    free(t.ts);
    free(t.flag);
    free(t.qty);
    free(t.price);
    free(t.disc);
    return verify_ok == N_PASSES ? 0 : 1;
}
