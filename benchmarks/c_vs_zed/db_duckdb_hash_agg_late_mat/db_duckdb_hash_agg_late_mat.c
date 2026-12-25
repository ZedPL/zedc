/*
 * Deterministic DuckDB-Style Columnar Vectorized Hash-Table Group-By Aggregation
 * with Row-Group Zone-Map Pruning, Two-Stage Selection Vectors, Late Materialization,
 * Salt-Tagged Linear Probing, and HAVING + Top-1 Aggregation Digest.
 *
 * Paired 1:1 with `db_duckdb_hash_agg_late_mat.zed` (bit-identical stdout at scale 1 and 8).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    VEC_SIZE = 2048,
    RG_VECS = 8,
    RG_ROWS = VEC_SIZE * RG_VECS,
    RGS_PER_SCALE = 32,
    HT_CAP = 32768,
    HT_MASK = 32767,
    MAX_GROUPS = 16384,
    N_QUERIES = 3
};

static const int64_t M31 = 2147483647LL;
static const int64_t M32 = 4294967295LL;
static const int64_t INF_MIN = 9000000000000LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t day_lo;
    int64_t day_hi;
    int64_t reg_mask;
    int64_t chan_mask;
    int64_t having_cnt;
    int64_t having_rev;
} QuerySpec;

typedef struct {
    int64_t pruned_rg;
    int64_t pruned_rows;
    int64_t scanned_rows;
    int64_t sel1_rows;
    int64_t sel2_rows;
    int64_t late_saved;
    int64_t groups;
    int64_t qual;
    int64_t probes;
    int64_t coll;
    int64_t total_rev;
    int64_t total_margin;
    int64_t top_key;
    int64_t top_rev;
    Hash64 digest;
} QueryOut;

typedef struct {
    int64_t col_day[VEC_SIZE];
    int64_t col_reg[VEC_SIZE];
    int64_t col_chan[VEC_SIZE];
    int64_t sel1[VEC_SIZE];
    int64_t sel2[VEC_SIZE];
    int64_t vec_keys[VEC_SIZE];
    int64_t vec_hash[VEC_SIZE];
    int64_t vec_gids[VEC_SIZE];
    int64_t ht_salt[HT_CAP];
    int64_t ht_key[HT_CAP];
    int64_t ht_gid[HT_CAP];
    int64_t g_key[MAX_GROUPS];
    int64_t g_cnt[MAX_GROUPS];
    int64_t g_qty[MAX_GROUPS];
    int64_t g_rev[MAX_GROUPS];
    int64_t g_margin[MAX_GROUPS];
    int64_t g_min[MAX_GROUPS];
    int64_t g_max[MAX_GROUPS];
} WorkBuf;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & M31;
}

static inline int64_t mix31(int64_t x) {
    int64_t a = ((x ^ (x >> 7)) * 668265263LL) & M31;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & M31;
    return b ^ (b >> 16);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        hi = nhi;
        lo = p & M32;
    }
    Hash64 out = {hi, lo};
    return out;
}

static void rg_zonemap(int64_t rg, int64_t *min_day, int64_t *max_day, int64_t *reg_mask) {
    int64_t base = ((rg * 13LL) & 31LL) * 10LL + 1LL;
    *min_day = base;
    *max_day = base + 44LL;
    int64_t s = mix31(rg * 911LL + 17LL);
    *reg_mask = ((s & 65535LL) | ((s >> 12) & 65535LL) | 255LL) & 65535LL;
}

static void fill_filter_cols(WorkBuf *wb, int64_t rg, int64_t v, int64_t base_day) {
    int64_t rng = mix31(rg * 1315423LL + v * 265443LL + 97531LL);
    for (int i = 0; i < VEC_SIZE; i++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        wb->col_day[i] = base_day + (r1 % 45LL);
        wb->col_reg[i] = (r1 >> 16) & 15LL;
        wb->col_chan[i] = (r2 >> 18) & 7LL;
        rng = r2;
    }
}

static int64_t filter_stage1_day(WorkBuf *wb, int64_t day_lo, int64_t day_hi) {
    int64_t n1 = 0;
    for (int i = 0; i < VEC_SIZE; i++) {
        int64_t d = wb->col_day[i];
        if (d >= day_lo && d <= day_hi) {
            wb->sel1[n1] = i;
            n1++;
        }
    }
    return n1;
}

static int64_t filter_stage2_reg_chan(WorkBuf *wb, int64_t n1, int64_t reg_mask, int64_t chan_mask) {
    int64_t n2 = 0;
    for (int64_t i = 0; i < n1; i++) {
        int64_t r = wb->sel1[i];
        int64_t rm = 1LL << wb->col_reg[r];
        int64_t cm = 1LL << wb->col_chan[r];
        if ((reg_mask & rm) != 0 && (chan_mask & cm) != 0) {
            wb->sel2[n2] = r;
            n2++;
        }
    }
    return n2;
}

static void late_mat_keys_and_hash(WorkBuf *wb, int64_t rg, int64_t v, int64_t n2) {
    int64_t row_base = (rg * RG_VECS + v) * VEC_SIZE;
    for (int64_t i = 0; i < n2; i++) {
        int64_t r = wb->sel2[i];
        int64_t h = mix31(row_base + r + 104729LL);
        int64_t dept = (h & 31LL) + ((h >> 22) & 15LL);
        int64_t cat = ((h >> 5) & 15LL) + ((h >> 19) & 7LL);
        int64_t tier = (h >> 10) & 7LL;
        int64_t key = dept * 256LL + cat * 8LL + tier;
        wb->vec_keys[i] = key;
        wb->vec_hash[i] = mix31(key + 1337LL);
    }
}

static void probe_and_insert_groups(
    WorkBuf *wb,
    int64_t n2,
    int64_t *n_groups,
    int64_t *probes,
    int64_t *coll
) {
    int64_t ng = *n_groups;
    int64_t pr = *probes;
    int64_t co = *coll;
    for (int64_t i = 0; i < n2; i++) {
        int64_t key = wb->vec_keys[i];
        int64_t h = wb->vec_hash[i];
        int64_t salt = ((h >> 22) & 255LL) + 1LL;
        int64_t slot = h & HT_MASK;
        int64_t gid = -1;
        while (gid < 0) {
            pr++;
            int64_t s = wb->ht_salt[slot];
            if (s == 0) {
                gid = ng;
                ng++;
                wb->ht_salt[slot] = salt;
                wb->ht_key[slot] = key;
                wb->ht_gid[slot] = gid;
                wb->g_key[gid] = key;
                wb->g_cnt[gid] = 0;
                wb->g_qty[gid] = 0;
                wb->g_rev[gid] = 0;
                wb->g_margin[gid] = 0;
                wb->g_min[gid] = INF_MIN;
                wb->g_max[gid] = 0;
            } else if (s == salt && wb->ht_key[slot] == key) {
                gid = wb->ht_gid[slot];
            } else {
                co++;
                slot = (slot + 1LL) & HT_MASK;
            }
        }
        wb->vec_gids[i] = gid;
    }
    *n_groups = ng;
    *probes = pr;
    *coll = co;
}

static void late_mat_aggregate(WorkBuf *wb, int64_t rg, int64_t v, int64_t n2) {
    int64_t row_base = (rg * RG_VECS + v) * VEC_SIZE;
    for (int64_t i = 0; i < n2; i++) {
        int64_t r = wb->sel2[i];
        int64_t gid = wb->vec_gids[i];
        int64_t p1 = mix31((row_base + r) * 3LL + 77777LL);
        int64_t qty = (p1 & 31LL) + 1LL;
        int64_t price = 500LL + ((p1 >> 5) % 24500LL);
        int64_t disc = (p1 >> 20) % 26LL;
        int64_t gross = qty * price;
        int64_t net_rev = gross - (gross * disc) / 100LL;
        int64_t cost_pct = 40LL + ((p1 >> 14) % 31LL);
        int64_t cost = (price * cost_pct) / 100LL;
        int64_t margin = net_rev - qty * cost;
        wb->g_cnt[gid] += 1LL;
        wb->g_qty[gid] += qty;
        wb->g_rev[gid] += net_rev;
        wb->g_margin[gid] += margin;
        if (net_rev < wb->g_min[gid]) {
            wb->g_min[gid] = net_rev;
        }
        if (net_rev > wb->g_max[gid]) {
            wb->g_max[gid] = net_rev;
        }
    }
}

static QueryOut finalize_query(
    WorkBuf *wb,
    QuerySpec q,
    int64_t n_groups,
    int64_t pruned_rg,
    int64_t pruned_rows,
    int64_t scanned_rows,
    int64_t sel1_rows,
    int64_t sel2_rows,
    int64_t late_saved,
    int64_t probes,
    int64_t coll
) {
    int64_t qual = 0;
    int64_t total_rev = 0;
    int64_t total_margin = 0;
    int64_t top_key = -1;
    int64_t top_rev = -1;
    Hash64 h = {3421674724LL, 2216829733LL};
    for (int64_t g = 0; g < n_groups; g++) {
        int64_t cnt = wb->g_cnt[g];
        int64_t rev = wb->g_rev[g];
        if (cnt >= q.having_cnt && rev >= q.having_rev) {
            int64_t k = wb->g_key[g];
            int64_t m = wb->g_margin[g];
            qual++;
            total_rev += rev;
            total_margin += m;
            if (rev > top_rev || (rev == top_rev && (top_key < 0 || k < top_key))) {
                top_rev = rev;
                top_key = k;
            }
            h = fnv64_i64(h, k);
            h = fnv64_i64(h, cnt);
            h = fnv64_i64(h, wb->g_qty[g]);
            h = fnv64_i64(h, rev);
            h = fnv64_i64(h, m);
            h = fnv64_i64(h, wb->g_min[g]);
            h = fnv64_i64(h, wb->g_max[g]);
        }
    }
    QueryOut out = {
        pruned_rg, pruned_rows, scanned_rows, sel1_rows, sel2_rows, late_saved,
        n_groups, qual, probes, coll, total_rev, total_margin, top_key, top_rev, h
    };
    return out;
}

static QueryOut run_query(WorkBuf *wb, int64_t total_rgs, QuerySpec q) {
    for (int i = 0; i < HT_CAP; i++) {
        wb->ht_salt[i] = 0;
    }
    int64_t n_groups = 0;
    int64_t pruned_rg = 0;
    int64_t pruned_rows = 0;
    int64_t scanned_rows = 0;
    int64_t sel1_rows = 0;
    int64_t sel2_rows = 0;
    int64_t late_saved = 0;
    int64_t probes = 0;
    int64_t coll = 0;
    for (int64_t rg = 0; rg < total_rgs; rg++) {
        int64_t min_d = 0, max_d = 0, rmask = 0;
        rg_zonemap(rg, &min_d, &max_d, &rmask);
        if (max_d < q.day_lo || min_d > q.day_hi || (rmask & q.reg_mask) == 0) {
            pruned_rg++;
            pruned_rows += RG_ROWS;
        } else {
            for (int64_t v = 0; v < RG_VECS; v++) {
                fill_filter_cols(wb, rg, v, min_d);
                scanned_rows += VEC_SIZE;
                int64_t n1 = filter_stage1_day(wb, q.day_lo, q.day_hi);
                sel1_rows += n1;
                int64_t n2 = filter_stage2_reg_chan(wb, n1, q.reg_mask, q.chan_mask);
                sel2_rows += n2;
                late_saved += VEC_SIZE - n2;
                if (n2 > 0) {
                    late_mat_keys_and_hash(wb, rg, v, n2);
                    probe_and_insert_groups(wb, n2, &n_groups, &probes, &coll);
                    late_mat_aggregate(wb, rg, v, n2);
                }
            }
        }
    }
    return finalize_query(
        wb, q, n_groups, pruned_rg, pruned_rows, scanned_rows,
        sel1_rows, sel2_rows, late_saved, probes, coll
    );
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t a = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        int b = (int)(unsigned char)(*p) - 48;
        if (b < 0 || b > 9 || a > 1000000LL) {
            return 1;
        }
        a = a * 10LL + b;
    }
    return (a > 0 && a <= 1000000LL) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rgs = RGS_PER_SCALE * scale;
    int64_t total_rows = total_rgs * RG_ROWS;
    WorkBuf *wb = (WorkBuf *)calloc(1, sizeof(WorkBuf));
    if (wb == NULL) {
        return 1;
    }
    QuerySpec qs[N_QUERIES] = {
        {60, 220, 43690, 85, 2 * scale, 100000 * scale},
        {140, 310, 52428, 170, 2 * scale, 120000 * scale},
        {25, 275, 61680, 105, 3 * scale, 150000 * scale}
    };
    printf(
        "db_duckdb_hash_agg_late_mat scale=%lld rgs=%lld rows=%lld vec=%d ht_cap=%d\n",
        (long long)scale, (long long)total_rgs, (long long)total_rows, VEC_SIZE, HT_CAP
    );
    int64_t s_prg = 0, s_prow = 0, s_scan = 0, s_s1 = 0, s_s2 = 0, s_lsav = 0;
    int64_t s_grp = 0, s_qual = 0, s_pr = 0, s_co = 0, s_rev = 0, s_mar = 0;
    Hash64 ah = {3421674724LL, 2216829733LL};
    for (int qi = 0; qi < N_QUERIES; qi++) {
        QueryOut o = run_query(wb, total_rgs, qs[qi]);
        printf(
            "q%d pruned_rg=%lld scanned=%lld sel1=%lld sel2=%lld late_saved=%lld"
            " groups=%lld qual=%lld probes=%lld coll=%lld top_key=%lld top_rev=%lld"
            " fnv64=%08llx%08llx\n",
            qi, (long long)o.pruned_rg, (long long)o.scanned_rows, (long long)o.sel1_rows,
            (long long)o.sel2_rows, (long long)o.late_saved, (long long)o.groups,
            (long long)o.qual, (long long)o.probes, (long long)o.coll,
            (long long)o.top_key, (long long)o.top_rev,
            (unsigned long long)o.digest.hi, (unsigned long long)o.digest.lo
        );
        s_prg += o.pruned_rg;
        s_prow += o.pruned_rows;
        s_scan += o.scanned_rows;
        s_s1 += o.sel1_rows;
        s_s2 += o.sel2_rows;
        s_lsav += o.late_saved;
        s_grp += o.groups;
        s_qual += o.qual;
        s_pr += o.probes;
        s_co += o.coll;
        s_rev += o.total_rev;
        s_mar += o.total_margin;
        ah = fnv64_i64(ah, o.digest.hi);
        ah = fnv64_i64(ah, o.digest.lo);
        ah = fnv64_i64(ah, o.total_rev);
        ah = fnv64_i64(ah, o.total_margin);
    }
    printf(
        "total pruned_rg=%lld pruned_rows=%lld scanned=%lld sel1=%lld sel2=%lld"
        " late_saved=%lld groups=%lld qual=%lld probes=%lld coll=%lld"
        " rev=%lld margin=%lld fnv64=%08llx%08llx\n",
        (long long)s_prg, (long long)s_prow, (long long)s_scan, (long long)s_s1,
        (long long)s_s2, (long long)s_lsav, (long long)s_grp, (long long)s_qual,
        (long long)s_pr, (long long)s_co, (long long)s_rev, (long long)s_mar,
        (unsigned long long)ah.hi, (unsigned long long)ah.lo
    );
    free(wb);
    return 0;
}
