/* In-memory TPC-H-style 3-table hash-join + multi-key group-by SQL engine benchmark.
 *
 * SQL equivalent:
 *   SELECT c.c_nation, o.o_priority, c.c_segment,
 *          COUNT(*) AS cnt,
 *          SUM((l.l_qty * l.l_price * (100 - l.l_discount)) / 100) AS revenue,
 *          MIN((l.l_qty * l.l_price * (100 - l.l_discount)) / 100) AS min_rev,
 *          MAX((l.l_qty * l.l_price * (100 - l.l_discount)) / 100) AS max_rev
 *   FROM lineitems l
 *   INNER JOIN orders o ON l.l_orderkey = o.o_orderkey
 *   INNER JOIN customers c ON o.o_custkey = c.c_custkey
 *   WHERE c.c_segment != 4 AND c.c_acctbal >= 0
 *     AND o.o_orderdate < 1800 AND o.o_status != 2
 *     AND l.l_shipdate >= 900 AND l.l_returnflag != 2
 *   GROUP BY c.c_nation, o.o_priority, c.c_segment
 *   ORDER BY revenue DESC, cnt DESC, group_key ASC
 *   LIMIT 10
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_CUST = 1024,
    BASE_ORD = 4096,
    BASE_LINE = 65536,
    AGG_CAP = 1024,
    AGG_MASK = 1023,
    TOP_K = 10
};

static const int64_t INF_VAL = 1000000000000LL;
static const uint32_t FNV_OFFSET = 2166136261u;
static const uint32_t FNV_PRIME = 16777619u;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint32_t fnv_step(uint32_t h, int64_t v) {
    uint32_t low = (uint32_t)((uint64_t)v & 0xFFFFFFFFu);
    return (h ^ low) * FNV_PRIME;
}

static inline int next_pow2(int n) {
    int p = 16;
    while (p < n) {
        p *= 2;
    }
    return p;
}

static inline int hash_key(int64_t key, int mask) {
    int64_t k = key & 2147483647LL;
    return (int)(((k * 2654435761LL) >> 13) & (int64_t)mask);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

static void build_customers(
    int n_cust,
    int64_t *c_key,
    int64_t *c_nation,
    int64_t *c_seg,
    int64_t *c_bal
) {
    int64_t s = 135792468LL;
    for (int i = 0; i < n_cust; i++) {
        c_key[i] = (int64_t)i * 7LL + 13LL;
        s = lcg_next(s);
        c_nation[i] = (s >> 4) % 25LL;
        s = lcg_next(s);
        c_seg[i] = (s >> 4) % 5LL;
        s = lcg_next(s);
        c_bal[i] = ((s >> 4) % 10000LL) - 1000LL;
    }
}

static void build_orders(
    int n_ord,
    int n_cust,
    const int64_t *c_key,
    int64_t *o_key,
    int64_t *o_ckey,
    int64_t *o_date,
    int64_t *o_prio,
    int64_t *o_stat
) {
    int64_t s = 246813579LL;
    for (int i = 0; i < n_ord; i++) {
        o_key[i] = (int64_t)i * 11LL + 29LL;
        s = lcg_next(s);
        int64_t sel = (s >> 4) % 20LL;
        s = lcg_next(s);
        int64_t cidx = (s >> 3) % (int64_t)n_cust;
        o_ckey[i] = (sel < 17) ? c_key[cidx] : ((int64_t)n_cust * 7LL + 1001LL + (int64_t)i);
        s = lcg_next(s);
        o_date[i] = (s >> 4) % 2555LL;
        s = lcg_next(s);
        o_prio[i] = (s >> 4) % 5LL;
        s = lcg_next(s);
        o_stat[i] = (s >> 4) % 3LL;
    }
}

static void build_lineitems(
    int n_line,
    int n_ord,
    const int64_t *o_key,
    const int64_t *o_date,
    int64_t *l_okey,
    int64_t *l_ship,
    int64_t *l_qty,
    int64_t *l_price,
    int64_t *l_disc,
    int64_t *l_ret
) {
    int64_t s = 987654321LL;
    for (int i = 0; i < n_line; i++) {
        s = lcg_next(s);
        int64_t sel = (s >> 4) % 10LL;
        s = lcg_next(s);
        int64_t oidx = (s >> 3) % (int64_t)n_ord;
        s = lcg_next(s);
        int64_t off = ((s >> 4) % 120LL) + 1LL;
        if (sel < 9) {
            l_okey[i] = o_key[oidx];
            l_ship[i] = o_date[oidx] + off;
        } else {
            l_okey[i] = (int64_t)n_ord * 11LL + 2003LL + (int64_t)i;
            l_ship[i] = (s >> 4) % 2555LL;
        }
        s = lcg_next(s);
        l_qty[i] = ((s >> 4) % 50LL) + 1LL;
        s = lcg_next(s);
        l_price[i] = ((s >> 4) % 2401LL) + 100LL;
        s = lcg_next(s);
        l_disc[i] = (s >> 4) % 11LL;
        s = lcg_next(s);
        l_ret[i] = (s >> 4) % 3LL;
    }
}

static int64_t build_cust_ht(
    int n_cust,
    int cap,
    const int64_t *c_key,
    const int64_t *c_seg,
    const int64_t *c_bal,
    int64_t *ht_key,
    int64_t *ht_row
) {
    int mask = cap - 1;
    for (int i = 0; i < cap; i++) {
        ht_key[i] = -1;
        ht_row[i] = -1;
    }
    int64_t kept = 0;
    for (int i = 0; i < n_cust; i++) {
        if (c_seg[i] != 4 && c_bal[i] >= 0) {
            int64_t k = c_key[i];
            int sl = hash_key(k, mask);
            while (ht_key[sl] != -1) {
                sl = (sl + 1) & mask;
            }
            ht_key[sl] = k;
            ht_row[sl] = i;
            kept++;
        }
    }
    return kept;
}

static int64_t build_ord_ht(
    int n_ord,
    int cust_mask,
    int ord_cap,
    const int64_t *o_key,
    const int64_t *o_ckey,
    const int64_t *o_date,
    const int64_t *o_stat,
    const int64_t *cht_key,
    const int64_t *cht_row,
    int64_t *oht_key,
    int64_t *oht_orow,
    int64_t *oht_crow,
    int64_t *out_probes
) {
    int ord_mask = ord_cap - 1;
    for (int i = 0; i < ord_cap; i++) {
        oht_key[i] = -1;
        oht_orow[i] = -1;
        oht_crow[i] = -1;
    }
    int64_t kept = 0;
    int64_t probes = 0;
    for (int i = 0; i < n_ord; i++) {
        if (o_date[i] >= 1800 || o_stat[i] == 2) continue;
        int64_t ck = o_ckey[i];
        int sl = hash_key(ck, cust_mask);
        int64_t crow = -1;
        while (1) {
            probes++;
            int64_t hk = cht_key[sl];
            if (hk == ck) {
                crow = cht_row[sl];
                break;
            }
            if (hk == -1) break;
            sl = (sl + 1) & cust_mask;
        }
        if (crow >= 0) {
            int64_t ok = o_key[i];
            int osl = hash_key(ok, ord_mask);
            while (oht_key[osl] != -1) {
                osl = (osl + 1) & ord_mask;
            }
            oht_key[osl] = ok;
            oht_orow[osl] = i;
            oht_crow[osl] = crow;
            kept++;
        }
    }
    *out_probes = probes;
    return kept;
}

static int group_better(int64_t s1, int64_t c1, int64_t k1, int64_t s2, int64_t c2, int64_t k2) {
    if (s1 != s2) return s1 > s2;
    if (c1 != c2) return c1 > c2;
    return k1 < k2;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_cust = BASE_CUST * scale;
    int n_ord = BASE_ORD * scale;
    int n_line = BASE_LINE * scale;
    int cust_cap = next_pow2(n_cust * 2);
    int ord_cap = next_pow2(n_ord * 2);
    int ord_mask = ord_cap - 1;

    int64_t *c_key = (int64_t *)malloc((size_t)n_cust * sizeof(int64_t));
    int64_t *c_nation = (int64_t *)malloc((size_t)n_cust * sizeof(int64_t));
    int64_t *c_seg = (int64_t *)malloc((size_t)n_cust * sizeof(int64_t));
    int64_t *c_bal = (int64_t *)malloc((size_t)n_cust * sizeof(int64_t));
    int64_t *o_key = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    int64_t *o_ckey = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    int64_t *o_date = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    int64_t *o_prio = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    int64_t *o_stat = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    int64_t *l_okey = (int64_t *)malloc((size_t)n_line * sizeof(int64_t));
    int64_t *l_ship = (int64_t *)malloc((size_t)n_line * sizeof(int64_t));
    int64_t *l_qty = (int64_t *)malloc((size_t)n_line * sizeof(int64_t));
    int64_t *l_price = (int64_t *)malloc((size_t)n_line * sizeof(int64_t));
    int64_t *l_disc = (int64_t *)malloc((size_t)n_line * sizeof(int64_t));
    int64_t *l_ret = (int64_t *)malloc((size_t)n_line * sizeof(int64_t));
    int64_t *cht_key = (int64_t *)malloc((size_t)cust_cap * sizeof(int64_t));
    int64_t *cht_row = (int64_t *)malloc((size_t)cust_cap * sizeof(int64_t));
    int64_t *oht_key = (int64_t *)malloc((size_t)ord_cap * sizeof(int64_t));
    int64_t *oht_orow = (int64_t *)malloc((size_t)ord_cap * sizeof(int64_t));
    int64_t *oht_crow = (int64_t *)malloc((size_t)ord_cap * sizeof(int64_t));

    if (!c_key || !c_nation || !c_seg || !c_bal || !o_key || !o_ckey || !o_date || !o_prio ||
        !o_stat || !l_okey || !l_ship || !l_qty || !l_price || !l_disc || !l_ret || !cht_key ||
        !cht_row || !oht_key || !oht_orow || !oht_crow) {
        return 1;
    }

    build_customers(n_cust, c_key, c_nation, c_seg, c_bal);
    build_orders(n_ord, n_cust, c_key, o_key, o_ckey, o_date, o_prio, o_stat);
    build_lineitems(n_line, n_ord, o_key, o_date, l_okey, l_ship, l_qty, l_price, l_disc, l_ret);

    int64_t cust_kept = build_cust_ht(n_cust, cust_cap, c_key, c_seg, c_bal, cht_key, cht_row);
    int64_t ord_probes = 0;
    int64_t ord_kept = build_ord_ht(
        n_ord, cust_cap - 1, ord_cap, o_key, o_ckey, o_date, o_stat,
        cht_key, cht_row, oht_key, oht_orow, oht_crow, &ord_probes
    );

    int64_t agg_key[AGG_CAP];
    int64_t agg_cnt[AGG_CAP];
    int64_t agg_sum[AGG_CAP];
    int64_t agg_mn[AGG_CAP];
    int64_t agg_mx[AGG_CAP];
    for (int i = 0; i < AGG_CAP; i++) {
        agg_key[i] = -1;
        agg_cnt[i] = 0;
        agg_sum[i] = 0;
        agg_mn[i] = INF_VAL;
        agg_mx[i] = -INF_VAL;
    }

    int64_t matched = 0;
    int64_t line_probes = 0;
    int64_t agg_probes = 0;
    for (int i = 0; i < n_line; i++) {
        if (l_ship[i] < 900 || l_ret[i] == 2) continue;
        int64_t lk = l_okey[i];
        int sl = hash_key(lk, ord_mask);
        int64_t orow = -1;
        int64_t crow = -1;
        while (1) {
            line_probes++;
            int64_t hk = oht_key[sl];
            if (hk == lk) {
                orow = oht_orow[sl];
                crow = oht_crow[sl];
                break;
            }
            if (hk == -1) break;
            sl = (sl + 1) & ord_mask;
        }
        if (orow >= 0) {
            int64_t rev = (l_qty[i] * l_price[i] * (100LL - l_disc[i])) / 100LL;
            int64_t gkey = (c_nation[crow] * 5LL + o_prio[orow]) * 5LL + c_seg[crow];
            int asl = hash_key(gkey, AGG_MASK);
            while (1) {
                agg_probes++;
                int64_t ak = agg_key[asl];
                if (ak == gkey) {
                    agg_cnt[asl] += 1;
                    agg_sum[asl] += rev;
                    if (rev < agg_mn[asl]) agg_mn[asl] = rev;
                    if (rev > agg_mx[asl]) agg_mx[asl] = rev;
                    break;
                }
                if (ak == -1) {
                    agg_key[asl] = gkey;
                    agg_cnt[asl] = 1;
                    agg_sum[asl] = rev;
                    agg_mn[asl] = rev;
                    agg_mx[asl] = rev;
                    break;
                }
                asl = (asl + 1) & AGG_MASK;
            }
            matched++;
        }
    }

    int64_t gk[AGG_CAP], gc[AGG_CAP], gs[AGG_CAP], gmn[AGG_CAP], gmx[AGG_CAP];
    int ng = 0;
    for (int i = 0; i < AGG_CAP; i++) {
        if (agg_key[i] != -1) {
            gk[ng] = agg_key[i];
            gc[ng] = agg_cnt[i];
            gs[ng] = agg_sum[i];
            gmn[ng] = agg_mn[i];
            gmx[ng] = agg_mx[i];
            ng++;
        }
    }

    for (int i = 1; i < ng; i++) {
        int64_t tk = gk[i], tc = gc[i], ts = gs[i], tmn = gmn[i], tmx = gmx[i];
        int j = i - 1;
        while (j >= 0 && group_better(ts, tc, tk, gs[j], gc[j], gk[j])) {
            gk[j + 1] = gk[j];
            gc[j + 1] = gc[j];
            gs[j + 1] = gs[j];
            gmn[j + 1] = gmn[j];
            gmx[j + 1] = gmx[j];
            j--;
        }
        gk[j + 1] = tk;
        gc[j + 1] = tc;
        gs[j + 1] = ts;
        gmn[j + 1] = tmn;
        gmx[j + 1] = tmx;
    }

    int64_t total_rev = 0;
    int64_t min_all = INF_VAL;
    int64_t max_all = -INF_VAL;
    uint32_t chk = FNV_OFFSET;
    for (int i = 0; i < ng; i++) {
        total_rev += gs[i];
        if (gmn[i] < min_all) min_all = gmn[i];
        if (gmx[i] > max_all) max_all = gmx[i];
        chk = fnv_step(chk, gk[i]);
        chk = fnv_step(chk, gc[i]);
        chk = fnv_step(chk, gs[i]);
        chk = fnv_step(chk, gmn[i]);
        chk = fnv_step(chk, gmx[i]);
    }
    if (ng == 0) {
        min_all = 0;
        max_all = 0;
    }

    int64_t total_probes = ord_probes + line_probes + agg_probes;
    printf("bench=sql_engine scale=%d cust=%d ord=%d line=%d\n", scale, n_cust, n_ord, n_line);
    printf("pipeline cust_kept=%lld ord_kept=%lld matched=%lld groups=%d probes=%lld\n",
           (long long)cust_kept, (long long)ord_kept, (long long)matched, ng,
           (long long)total_probes);
    int k_show = (ng < TOP_K) ? ng : TOP_K;
    for (int i = 0; i < k_show; i++) {
        printf("top%d key=%lld cnt=%lld rev=%lld min=%lld max=%lld\n",
               i, (long long)gk[i], (long long)gc[i], (long long)gs[i],
               (long long)gmn[i], (long long)gmx[i]);
    }
    printf("result total_rev=%lld min_all=%lld max_all=%lld checksum=%08x\n",
           (long long)total_rev, (long long)min_all, (long long)max_all, chk);

    free(c_key); free(c_nation); free(c_seg); free(c_bal);
    free(o_key); free(o_ckey); free(o_date); free(o_prio); free(o_stat);
    free(l_okey); free(l_ship); free(l_qty); free(l_price); free(l_disc); free(l_ret);
    free(cht_key); free(cht_row); free(oht_key); free(oht_orow); free(oht_crow);
    return 0;
}
