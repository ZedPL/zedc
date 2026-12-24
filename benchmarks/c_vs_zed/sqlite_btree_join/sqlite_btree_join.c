/*
 * In-Memory Relational Hash-Join + Sort-Merge Join + Grouped Aggregation +
 * Order-16 B-Tree Index Range-Lookup Execution Engine (ISO C99).
 *
 * Runs `scale` deterministic rounds (default 1; supports 1 and 8 in < 5s) over
 * synthetic TPC-H-style customers (512), orders (2048), and lineitems (6144):
 *   1. Predicate pushdown + open-addressed Hash-Join (customers >< orders)
 *   2. Predicate pushdown + Heapsort + two-pointer Sort-Merge Join (co >< lineitems)
 *   3. Streaming GROUP BY (mktsegment, returnflag, linestatus) SUM/COUNT/MIN/MAX
 *   4. Order-16 B-Tree index build over orders + 128 range lookups + invariant check
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_CUST 512
#define N_ORD 2048
#define N_LINE 6144
#define HT_CAP 1024
#define HT_MASK 1023
#define N_GROUPS 30
#define MAX_KEYS 15
#define MAX_NODES 512
#define N_RANGES 128
#define LCG_MASK 2147483647LL
#define INF_VAL 1000000000000LL

typedef struct {
    int64_t custkey[N_CUST];
    int64_t mktseg[N_CUST];
    int64_t acctbal[N_CUST];
} Customers;

typedef struct {
    int64_t orderkey[N_ORD];
    int64_t custkey[N_ORD];
    int64_t orderdate[N_ORD];
    int64_t totalprice[N_ORD];
} Orders;

typedef struct {
    int64_t orderkey[N_LINE];
    int64_t shipdate[N_LINE];
    int64_t retflag[N_LINE];
    int64_t linestat[N_LINE];
    int64_t quantity[N_LINE];
    int64_t revenue[N_LINE];
} Lineitems;

typedef struct {
    int64_t nkeys[MAX_NODES];
    int64_t next_leaf[MAX_NODES];
    int64_t keys[MAX_NODES * 16];
    int64_t vals[MAX_NODES * 16];
    int64_t child[MAX_NODES * 16];
    int64_t root;
    int64_t num_nodes;
    int64_t height;
    int64_t leaves;
    int64_t leaf_splits;
    int64_t int_splits;
} BTree;

typedef struct {
    int64_t hj_build;
    int64_t hj_probe;
    int64_t hj_out;
    int64_t sm_right;
    int64_t sm_out;
    int64_t agg_cnt;
    int64_t agg_sum;
    int64_t agg_min;
    int64_t agg_max;
    int64_t bt_nodes;
    int64_t bt_leaves;
    int64_t bt_splits;
    int64_t bt_rows;
    int64_t bt_sum;
    int64_t bt_min;
    int64_t bt_max;
    int64_t invariants_ok;
    uint64_t fnv;
} BenchStats;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; i++) {
        h ^= (uint64_t)((v >> (i * 8)) & 0xFFU);
        h *= 0x100000001b3ULL;
    }
    return h;
}

static uint64_t fnv_u64(uint64_t h, uint64_t v) {
    h = fnv_u32(h, (uint32_t)(v & 0xFFFFFFFFULL));
    return fnv_u32(h, (uint32_t)((v >> 32) & 0xFFFFFFFFULL));
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static int64_t lower_bound(const int64_t *arr, int64_t base, int64_t n, int64_t key) {
    int64_t lo = 0, hi = n;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (arr[base + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void sift_down(int64_t *a, int64_t start, int64_t end) {
    int64_t root = start;
    for (;;) {
        int64_t ch = root * 2 + 1;
        if (ch >= end) break;
        int64_t best = root;
        if (a[best] < a[ch]) best = ch;
        if (ch + 1 < end && a[best] < a[ch + 1]) best = ch + 1;
        if (best == root) break;
        int64_t tmp = a[root];
        a[root] = a[best];
        a[best] = tmp;
        root = best;
    }
}

static void heapsort_i64(int64_t *a, int64_t n) {
    for (int64_t start = n / 2 - 1; start >= 0; start--) {
        sift_down(a, start, n);
    }
    for (int64_t end = n - 1; end > 0; end--) {
        int64_t tmp = a[0];
        a[0] = a[end];
        a[end] = tmp;
        sift_down(a, 0, end);
    }
}

static int64_t gen_tables(int64_t round, Customers *c, Orders *o, Lineitems *l) {
    int64_t s = (246813579LL + round * 26544357LL) & LCG_MASK;
    for (int64_t i = 0; i < N_CUST; i++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        c->custkey[i] = i + 1;
        c->mktseg[i] = (s1 >> 4) % 5;
        c->acctbal[i] = ((s2 >> 4) % 1100000) - 100000;
        s = s2;
    }
    for (int64_t i = 0; i < N_ORD; i++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        int64_t perm = (i * 15731LL + 101LL + round * 37LL) & 2047LL;
        o->orderkey[i] = perm * 8 + ((s1 >> 4) & 7) + 1;
        o->custkey[i] = ((s2 >> 4) & 511) + 1;
        o->orderdate[i] = (s3 >> 4) % 2556;
        o->totalprice[i] = ((s4 >> 4) % 450000) + 5000;
        s = s4;
    }
    for (int64_t i = 0; i < N_LINE; i++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        int64_t oi = (s1 >> 4) & 2047;
        int64_t qty = ((s3 >> 4) % 50) + 1;
        int64_t uprice = ((s3 >> 12) % 9000) + 1000;
        int64_t ext = qty * uprice;
        int64_t disc = (s4 >> 4) % 11;
        l->orderkey[i] = o->orderkey[oi];
        l->shipdate[i] = o->orderdate[oi] + 1 + ((s2 >> 4) % 120);
        l->retflag[i] = (s2 >> 12) % 3;
        l->linestat[i] = (s2 >> 16) & 1;
        l->quantity[i] = qty;
        l->revenue[i] = (ext * (100 - disc)) / 100;
        s = s4;
    }
    return s;
}

static void hash_join_co(
    const Customers *c,
    const Orders *o,
    int64_t *co_out,
    int64_t *out_build,
    int64_t *out_probe,
    int64_t *out_rows
) {
    int64_t ht_key[HT_CAP];
    int64_t ht_seg[HT_CAP];
    for (int64_t i = 0; i < HT_CAP; i++) {
        ht_key[i] = 0;
        ht_seg[i] = 0;
    }
    int64_t bcnt = 0;
    for (int64_t i = 0; i < N_CUST; i++) {
        if (c->mktseg[i] <= 2 && c->acctbal[i] >= 0) {
            int64_t k = c->custkey[i];
            int64_t slot = (k * 2654435761LL) & HT_MASK;
            while (ht_key[slot] != 0) {
                slot = (slot + 1) & HT_MASK;
            }
            ht_key[slot] = k;
            ht_seg[slot] = c->mktseg[i];
            bcnt++;
        }
    }
    int64_t pcnt = 0;
    int64_t rcnt = 0;
    for (int64_t i = 0; i < N_ORD; i++) {
        int64_t od = o->orderdate[i];
        if (od >= 365 && od < 1825) {
            pcnt++;
            int64_t ck = o->custkey[i];
            int64_t slot = (ck * 2654435761LL) & HT_MASK;
            while (ht_key[slot] != 0 && ht_key[slot] != ck) {
                slot = (slot + 1) & HT_MASK;
            }
            if (ht_key[slot] == ck) {
                co_out[rcnt++] = (o->orderkey[i] << 3) + ht_seg[slot];
            }
        }
    }
    *out_build = bcnt;
    *out_probe = pcnt;
    *out_rows = rcnt;
}

static void split_child(BTree *bt, int64_t p, int64_t ci) {
    int64_t pb = p << 4;
    int64_t y = bt->child[pb + ci];
    int64_t yb = y << 4;
    int64_t z = bt->num_nodes++;
    int64_t zb = z << 4;
    int64_t old_nl = bt->next_leaf[y];
    int64_t yl = (old_nl >= -1) ? 1 : 0;
    int64_t pn = bt->nkeys[p];
    int64_t sep = bt->keys[yb + (yl ? 8 : 7)];

    for (int64_t k = 0; k < 7; k++) bt->keys[zb + k] = bt->keys[yb + 8 + k];
    if (yl) {
        for (int64_t k = 0; k < 7; k++) bt->vals[zb + k] = bt->vals[yb + 8 + k];
        bt->next_leaf[z] = old_nl;
        bt->next_leaf[y] = z;
        bt->leaves++;
        bt->leaf_splits++;
    } else {
        for (int64_t k = 0; k < 8; k++) bt->child[zb + k] = bt->child[yb + 8 + k];
        bt->next_leaf[z] = -2;
        bt->int_splits++;
    }
    bt->nkeys[y] = yl ? 8 : 7;
    bt->nkeys[z] = 7;

    for (int64_t j = pn - 1; j >= ci; j--) bt->keys[pb + j + 1] = bt->keys[pb + j];
    bt->keys[pb + ci] = sep;
    for (int64_t j = pn; j >= ci + 1; j--) bt->child[pb + j + 1] = bt->child[pb + j];
    bt->child[pb + ci + 1] = z;
    bt->nkeys[p] = pn + 1;
}

static void btree_insert(BTree *bt, int64_t key, int64_t val) {
    if (bt->nkeys[bt->root] == MAX_KEYS) {
        int64_t nr = bt->num_nodes++;
        bt->nkeys[nr] = 0;
        bt->next_leaf[nr] = -2;
        bt->child[nr << 4] = bt->root;
        bt->root = nr;
        bt->height++;
        split_child(bt, nr, 0);
    }
    int64_t u = bt->root;
    for (;;) {
        int64_t ub = u << 4;
        int64_t un = bt->nkeys[u];
        if (bt->next_leaf[u] != -2) {
            int64_t pos = lower_bound(bt->keys, ub, un, key);
            for (int64_t j = un - 1; j >= pos; j--) {
                bt->keys[ub + j + 1] = bt->keys[ub + j];
                bt->vals[ub + j + 1] = bt->vals[ub + j];
            }
            bt->keys[ub + pos] = key;
            bt->vals[ub + pos] = val;
            bt->nkeys[u] = un + 1;
            break;
        } else {
            int64_t ci = lower_bound(bt->keys, ub, un, key + 1);
            int64_t c0 = bt->child[ub + ci];
            if (bt->nkeys[c0] == MAX_KEYS) {
                split_child(bt, u, ci);
                if (key >= bt->keys[ub + ci]) ci++;
                u = bt->child[ub + ci];
            } else {
                u = c0;
            }
        }
    }
}

static void build_btree(const Orders *o, BTree *bt) {
    for (int64_t i = 0; i < MAX_NODES; i++) {
        bt->nkeys[i] = 0;
        bt->next_leaf[i] = -2;
    }
    for (int64_t i = 0; i < MAX_NODES * 16; i++) {
        bt->keys[i] = 0;
        bt->vals[i] = 0;
        bt->child[i] = -1;
    }
    bt->next_leaf[0] = -1;
    bt->root = 0;
    bt->num_nodes = 1;
    bt->height = 1;
    bt->leaves = 1;
    bt->leaf_splits = 0;
    bt->int_splits = 0;
    for (int64_t i = 0; i < N_ORD; i++) {
        btree_insert(bt, o->orderkey[i], o->totalprice[i]);
    }
}

static int64_t verify_btree(const BTree *bt) {
    int64_t u = bt->root;
    while (bt->next_leaf[u] == -2) u = bt->child[u << 4];
    int64_t prev = -1;
    int64_t ent = 0;
    int64_t lc = 0;
    int64_t ok = 1;
    while (u >= 0 && ok) {
        int64_t ub = u << 4;
        int64_t un = bt->nkeys[u];
        for (int64_t k = 0; k < un; k++) {
            int64_t cur = bt->keys[ub + k];
            if (cur <= prev) ok = 0;
            prev = cur;
            ent++;
        }
        lc++;
        u = bt->next_leaf[u];
    }
    return (ok && ent == N_ORD && lc == bt->leaves) ? 1 : 0;
}

static void run_round(int64_t round, BenchStats *st) {
    static Customers cust;
    static Orders ord;
    static Lineitems line;
    static BTree bt;
    int64_t co_arr[N_ORD];
    int64_t li_arr[N_LINE];
    int64_t g_cnt[N_GROUPS];
    int64_t g_sum[N_GROUPS];
    int64_t g_min[N_GROUPS];
    int64_t g_max[N_GROUPS];

    int64_t s = gen_tables(round, &cust, &ord, &line);

    int64_t hb = 0, hp = 0, ho = 0;
    hash_join_co(&cust, &ord, co_arr, &hb, &hp, &ho);

    int64_t lr = 0;
    for (int64_t i = 0; i < N_LINE; i++) {
        if (line.shipdate[i] > 500 && line.quantity[i] <= 40) {
            int64_t sub = line.retflag[i] * 2 + line.linestat[i];
            li_arr[lr++] = (line.orderkey[i] << 24) + (sub << 20) + line.revenue[i];
        }
    }
    heapsort_i64(co_arr, ho);
    heapsort_i64(li_arr, lr);

    for (int64_t g = 0; g < N_GROUPS; g++) {
        g_cnt[g] = 0;
        g_sum[g] = 0;
        g_min[g] = INF_VAL;
        g_max[g] = 0;
    }

    int64_t i = 0, j = 0, sm_out = 0;
    while (i < ho && j < lr) {
        int64_t ck = co_arr[i] >> 3;
        int64_t lk = li_arr[j] >> 24;
        if (ck < lk) {
            i++;
        } else if (ck > lk) {
            j++;
        } else {
            int64_t seg = co_arr[i] & 7;
            while (j < lr && (li_arr[j] >> 24) == ck) {
                int64_t sub = (li_arr[j] >> 20) & 15;
                int64_t rev = li_arr[j] & 1048575;
                int64_t g = seg * 6 + sub;
                if (g_cnt[g] == 0 || rev < g_min[g]) g_min[g] = rev;
                if (g_cnt[g] == 0 || rev > g_max[g]) g_max[g] = rev;
                g_cnt[g]++;
                g_sum[g] += rev;
                sm_out++;
                j++;
            }
            i++;
        }
    }

    uint64_t h = st->fnv;
    h = fnv_u32(h, (uint32_t)hb);
    h = fnv_u32(h, (uint32_t)hp);
    h = fnv_u32(h, (uint32_t)ho);
    h = fnv_u32(h, (uint32_t)lr);
    h = fnv_u32(h, (uint32_t)sm_out);

    for (int64_t g = 0; g < N_GROUPS; g++) {
        int64_t c0 = g_cnt[g];
        int64_t s0 = g_sum[g];
        int64_t mn0 = (c0 > 0) ? g_min[g] : 0;
        int64_t mx0 = (c0 > 0) ? g_max[g] : 0;
        h = fnv_u32(h, (uint32_t)c0);
        h = fnv_u64(h, (uint64_t)s0);
        h = fnv_u32(h, (uint32_t)mn0);
        h = fnv_u32(h, (uint32_t)mx0);
        st->agg_cnt += c0;
        st->agg_sum += s0;
        if (c0 > 0 && mn0 < st->agg_min) st->agg_min = mn0;
        if (c0 > 0 && mx0 > st->agg_max) st->agg_max = mx0;
    }

    build_btree(&ord, &bt);
    int64_t ok = verify_btree(&bt);

    int64_t bt_rows = 0, bt_sum = 0;
    for (int64_t q = 0; q < N_RANGES; q++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        s = s3;
        int64_t lo_k = ((s1 >> 4) % 15000) + 1;
        int64_t hi_k = lo_k + ((s2 >> 4) % 1024) + 64;
        int64_t min_p = ((s3 >> 4) % 200000) + 10000;

        int64_t u = bt.root;
        while (bt.next_leaf[u] == -2) {
            int64_t ub = u << 4;
            int64_t ci = lower_bound(bt.keys, ub, bt.nkeys[u], lo_k + 1);
            u = bt.child[ub + ci];
        }
        int64_t q_rows = 0, q_sum = 0;
        int64_t done = 0;
        while (u >= 0 && !done) {
            int64_t ub = u << 4;
            int64_t un = bt.nkeys[u];
            int64_t pos = lower_bound(bt.keys, ub, un, lo_k);
            for (int64_t k = pos; k < un; k++) {
                int64_t cur_k = bt.keys[ub + k];
                if (cur_k > hi_k) {
                    done = 1;
                    break;
                }
                int64_t cur_v = bt.vals[ub + k];
                if (cur_v >= min_p) {
                    q_rows++;
                    q_sum += cur_v;
                    if (cur_v < st->bt_min) st->bt_min = cur_v;
                    if (cur_v > st->bt_max) st->bt_max = cur_v;
                }
            }
            u = bt.next_leaf[u];
        }
        bt_rows += q_rows;
        bt_sum += q_sum;
        h = fnv_u32(h, (uint32_t)q_rows);
        h = fnv_u64(h, (uint64_t)q_sum);
    }

    h = fnv_u32(h, (uint32_t)bt.num_nodes);
    h = fnv_u32(h, (uint32_t)bt.leaves);
    h = fnv_u32(h, (uint32_t)ok);

    st->hj_build += hb;
    st->hj_probe += hp;
    st->hj_out += ho;
    st->sm_right += lr;
    st->sm_out += sm_out;
    st->bt_nodes += bt.num_nodes;
    st->bt_leaves += bt.leaves;
    st->bt_splits += bt.leaf_splits + bt.int_splits;
    st->bt_rows += bt_rows;
    st->bt_sum += bt_sum;
    st->invariants_ok = (st->invariants_ok && ok) ? 1 : 0;
    st->fnv = h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    BenchStats st = {0};
    st.agg_min = INF_VAL;
    st.bt_min = INF_VAL;
    st.invariants_ok = 1;
    st.fnv = 0xcbf29ce484222325ULL;

    for (int64_t r = 0; r < scale; r++) {
        run_round(r, &st);
    }
    int64_t amin = (st.agg_cnt > 0) ? st.agg_min : 0;
    int64_t bmin = (st.bt_rows > 0) ? st.bt_min : 0;

    printf(
        "sqlite_btree_join scale=%lld rounds=%lld cust=%d ord=%d line=%d ranges=%d\n"
        "joins hj_build=%lld hj_probe=%lld hj_out=%lld sm_right=%lld sm_out=%lld\n"
        "agg groups=%d count=%lld sum=%lld min=%lld max=%lld\n"
        "btree nodes=%lld leaves=%lld splits=%lld range_rows=%lld range_sum=%lld "
        "range_min=%lld range_max=%lld invariants=%s fnv64=%016llx\n",
        (long long)scale,
        (long long)scale,
        N_CUST,
        N_ORD,
        N_LINE,
        N_RANGES,
        (long long)st.hj_build,
        (long long)st.hj_probe,
        (long long)st.hj_out,
        (long long)st.sm_right,
        (long long)st.sm_out,
        N_GROUPS,
        (long long)st.agg_cnt,
        (long long)st.agg_sum,
        (long long)amin,
        (long long)st.agg_max,
        (long long)st.bt_nodes,
        (long long)st.bt_leaves,
        (long long)st.bt_splits,
        (long long)st.bt_rows,
        (long long)st.bt_sum,
        (long long)bmin,
        (long long)st.bt_max,
        st.invariants_ok ? "PASS" : "FAIL",
        (unsigned long long)st.fnv
    );
    return st.invariants_ok ? 0 : 1;
}
