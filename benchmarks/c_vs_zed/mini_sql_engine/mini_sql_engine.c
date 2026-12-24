/*
 * In-Memory Columnar/Volcano Mini-SQL Execution Engine Benchmark (C99 Reference).
 *
 * Implements a deterministic SQL query tokenizer, parser, filter-pushdown planner,
 * columnar late-materialization selection-vector filter pushdown, open-addressing
 * hash-join & hash-aggregation, binary min-heap Top-16 sort, and semi/anti-join
 * filtered bucket histogram over TPC-H-like `orders` (N * 4096 rows) and `customers`
 * (512 rows) tables. Pure 64-bit integer arithmetic (zero float) with split-32
 * 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ROWS_PER_SCALE = 4096,
    NUM_CUST = 512,
    CUST_HT_CAP = 1024,
    CUST_HT_MASK = 1023,
    Q1_AGG_CAP = 64,
    Q1_AGG_MASK = 63,
    Q2_AGG_CAP = 1024,
    Q2_AGG_MASK = 1023,
    MAX_TOKS = 128,
    MAX_PREDS = 16
};

static const int64_t INF_VAL = 1000000000000LL;
static const uint32_t FNV64_OFF_HI = 3421674724u;
static const uint32_t FNV64_OFF_LO = 2216829733u;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int64_t cust_id[NUM_CUST];
    int64_t tier[NUM_CUST];
    int64_t nation_id[NUM_CUST];
} Customers;

typedef struct {
    int n;
    int64_t *order_id;
    int64_t *cust_id;
    int64_t *region_id;
    int64_t *qty;
    int64_t *price_cents;
    int64_t *discount_bp;
    int64_t *ship_day;
} Orders;

typedef struct {
    int join_mode;
    int limit_k;
    int tok_cnt;
    int n_ord_preds;
    int n_cust_preds;
    int64_t ord_preds[MAX_PREDS * 3];
    int64_t cust_preds[MAX_PREDS * 3];
} QueryPlan;

typedef struct {
    int64_t rows;
    int64_t groups;
    int64_t tot_qty;
    int64_t tot_rev;
    int64_t min_p;
    int64_t max_p;
    int64_t probes;
    Fnv64 chk;
} Q1Res;

typedef struct {
    int64_t rows;
    int64_t distinct;
    int64_t tot_rev;
    int64_t probes;
    int top_len;
    int64_t top[32];
    Fnv64 chk;
} Q2Res;

typedef struct {
    int64_t semi_rows;
    int64_t anti_rows;
    int64_t semi_rev;
    int64_t anti_rev;
    int64_t probes;
    int64_t hist[80];
    Fnv64 chk;
} Q3Res;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline int hash_key(int64_t key, int mask) {
    int64_t k = key & 2147483647LL;
    return (int)(((k * 2654435761LL) >> 13) & (int64_t)mask);
}

static inline Fnv64 fnv64_init(void) {
    Fnv64 h = {FNV64_OFF_HI, FNV64_OFF_LO};
    return h;
}

static inline Fnv64 fnv64_u32(Fnv64 h, uint32_t v) {
    uint64_t xlo = (uint64_t)(h.lo ^ v);
    uint64_t prod = xlo * 435ULL;
    uint64_t hi = (uint64_t)h.hi * 435ULL + (prod >> 32) + ((xlo & 0xFFFFFFULL) << 8);
    Fnv64 r = {(uint32_t)(hi & 0xFFFFFFFFULL), (uint32_t)(prod & 0xFFFFFFFFULL)};
    return r;
}

static inline Fnv64 fnv64_i64(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    return fnv64_u32(h, (uint32_t)((u >> 32) & 0xFFFFFFFFULL));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void build_customers(Customers *c) {
    int64_t s = 135792468LL;
    for (int i = 0; i < NUM_CUST; i++) {
        c->cust_id[i] = (int64_t)i * 17LL + 101LL;
        s = lcg_next(s);
        c->tier[i] = (s >> 4) & 3LL;
        s = lcg_next(s);
        c->nation_id[i] = (s >> 4) & 15LL;
    }
}

static int build_orders(Orders *o, int n_ord, const Customers *c) {
    o->n = n_ord;
    o->order_id = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    o->cust_id = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    o->region_id = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    o->qty = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    o->price_cents = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    o->discount_bp = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    o->ship_day = (int64_t *)malloc((size_t)n_ord * sizeof(int64_t));
    if (!o->order_id || !o->cust_id || !o->region_id || !o->qty ||
        !o->price_cents || !o->discount_bp || !o->ship_day) {
        return 0;
    }
    int64_t s = 246813579LL;
    for (int i = 0; i < n_ord; i++) {
        o->order_id[i] = (int64_t)i * 13LL + 1001LL;
        s = lcg_next(s);
        int64_t sel = (s >> 4) % 20LL;
        s = lcg_next(s);
        int64_t cidx = (s >> 4) & 511LL;
        o->cust_id[i] = (sel < 17) ? c->cust_id[cidx] : (9001LL + ((int64_t)i % 257LL) * 19LL);
        s = lcg_next(s);
        o->region_id[i] = (s >> 4) & 7LL;
        s = lcg_next(s);
        o->qty[i] = ((s >> 4) % 40LL) + 1LL;
        s = lcg_next(s);
        o->price_cents[i] = ((s >> 4) % 25000LL) + 500LL;
        s = lcg_next(s);
        o->discount_bp[i] = (s >> 4) % 1501LL;
        s = lcg_next(s);
        o->ship_day[i] = ((s >> 4) % 3650LL) + 1LL;
    }
    return 1;
}

static void free_orders(Orders *o) {
    free(o->order_id);
    free(o->cust_id);
    free(o->region_id);
    free(o->qty);
    free(o->price_cents);
    free(o->discount_bp);
    free(o->ship_day);
}

static int word_eq(const char *sql, int a, int b, const char *lit) {
    int len = b - a;
    if ((int)strlen(lit) != len) {
        return 0;
    }
    return memcmp(sql + a, lit, (size_t)len) == 0;
}

static int64_t classify_word(const char *sql, int a, int b) {
    if (word_eq(sql, a, b, "SELECT")) return 1 * 8 + 1;
    if (word_eq(sql, a, b, "FROM")) return 2 * 8 + 1;
    if (word_eq(sql, a, b, "JOIN")) return 3 * 8 + 1;
    if (word_eq(sql, a, b, "SEMIANTI")) return 4 * 8 + 1;
    if (word_eq(sql, a, b, "ON")) return 5 * 8 + 1;
    if (word_eq(sql, a, b, "WHERE")) return 6 * 8 + 1;
    if (word_eq(sql, a, b, "AND")) return 7 * 8 + 1;
    if (word_eq(sql, a, b, "GROUP")) return 8 * 8 + 1;
    if (word_eq(sql, a, b, "BY")) return 9 * 8 + 1;
    if (word_eq(sql, a, b, "ORDER")) return 10 * 8 + 1;
    if (word_eq(sql, a, b, "DESC")) return 11 * 8 + 1;
    if (word_eq(sql, a, b, "LIMIT")) return 12 * 8 + 1;
    if (word_eq(sql, a, b, "COUNT")) return 13 * 8 + 1;
    if (word_eq(sql, a, b, "SUM")) return 14 * 8 + 1;
    if (word_eq(sql, a, b, "MIN")) return 15 * 8 + 1;
    if (word_eq(sql, a, b, "MAX")) return 16 * 8 + 1;
    if (word_eq(sql, a, b, "HIST")) return 17 * 8 + 1;
    if (word_eq(sql, a, b, "order_id")) return 0 * 8 + 2;
    if (word_eq(sql, a, b, "cust_id")) return 1 * 8 + 2;
    if (word_eq(sql, a, b, "region_id")) return 2 * 8 + 2;
    if (word_eq(sql, a, b, "qty")) return 3 * 8 + 2;
    if (word_eq(sql, a, b, "price_cents")) return 4 * 8 + 2;
    if (word_eq(sql, a, b, "discount_bp")) return 5 * 8 + 2;
    if (word_eq(sql, a, b, "ship_day")) return 6 * 8 + 2;
    if (word_eq(sql, a, b, "tier")) return 7 * 8 + 2;
    if (word_eq(sql, a, b, "nation_id")) return 8 * 8 + 2;
    if (word_eq(sql, a, b, "revenue")) return 9 * 8 + 2;
    if (word_eq(sql, a, b, "orders")) return 1 * 8 + 3;
    if (word_eq(sql, a, b, "customers")) return 2 * 8 + 3;
    return 0;
}

static int is_ident_start(int c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

static int tokenize_sql(const char *sql, int64_t *toks) {
    int n = (int)strlen(sql);
    int p = 0;
    int nt = 0;
    while (p < n && nt < MAX_TOKS) {
        int c = (unsigned char)sql[p];
        if (c <= 32) {
            p++;
        } else if (is_ident_start(c)) {
            int p0 = p;
            p++;
            while (p < n && (is_ident_start((unsigned char)sql[p]) ||
                             (sql[p] >= '0' && sql[p] <= '9'))) {
                p++;
            }
            toks[nt++] = classify_word(sql, p0, p);
        } else if (c >= '0' && c <= '9') {
            int64_t v = 0;
            while (p < n && sql[p] >= '0' && sql[p] <= '9') {
                v = v * 10 + (int64_t)(sql[p] - '0');
                p++;
            }
            toks[nt++] = v * 8 + 4;
        } else if (c == '>' && p + 1 < n && sql[p + 1] == '=') {
            toks[nt++] = 6 * 8 + 5; p += 2;
        } else if (c == '<' && p + 1 < n && sql[p + 1] == '=') {
            toks[nt++] = 4 * 8 + 5; p += 2;
        } else if (c == '!' && p + 1 < n && sql[p + 1] == '=') {
            toks[nt++] = 2 * 8 + 5; p += 2;
        } else if (c == '=' || c == '<' || c == '>') {
            int64_t op = (c == '=') ? 1 : (c == '<' ? 3 : 5);
            toks[nt++] = op * 8 + 5; p++;
        } else {
            toks[nt++] = (int64_t)c * 8 + 6; p++;
        }
    }
    return nt;
}

static QueryPlan compile_plan(const char *sql) {
    int64_t toks[MAX_TOKS];
    int nt = tokenize_sql(sql, toks);
    QueryPlan plan;
    memset(&plan, 0, sizeof(plan));
    plan.tok_cnt = nt;
    int in_where = 0;
    int i = 0;
    while (i < nt) {
        int k = (int)(toks[i] & 7);
        int64_t v = toks[i] >> 3;
        if (k == 1 && v == 4) {
            plan.join_mode = 1;
            i++;
        } else if (k == 1 && v == 6) {
            in_where = 1;
            i++;
        } else if (k == 1 && (v == 8 || v == 10)) {
            in_where = 0;
            i++;
        } else if (k == 1 && v == 12 && i + 1 < nt && (toks[i + 1] & 7) == 4) {
            plan.limit_k = (int)(toks[i + 1] >> 3);
            i += 2;
        } else if (in_where && k == 2 && i + 2 < nt &&
                   (toks[i + 1] & 7) == 5 && (toks[i + 2] & 7) == 4) {
            int64_t op = toks[i + 1] >> 3;
            int64_t lit = toks[i + 2] >> 3;
            if (v <= 6 && plan.n_ord_preds < MAX_PREDS) {
                int b = plan.n_ord_preds * 3;
                plan.ord_preds[b] = v;
                plan.ord_preds[b + 1] = op;
                plan.ord_preds[b + 2] = lit;
                plan.n_ord_preds++;
            } else if ((v == 7 || v == 8) && plan.n_cust_preds < MAX_PREDS) {
                int b = plan.n_cust_preds * 3;
                plan.cust_preds[b] = v;
                plan.cust_preds[b + 1] = op;
                plan.cust_preds[b + 2] = lit;
                plan.n_cust_preds++;
            }
            i += 3;
        } else {
            i++;
        }
    }
    return plan;
}

static inline int cmp_ok(int64_t lhs, int64_t op, int64_t rhs) {
    if (op == 6) return lhs >= rhs;
    if (op == 4) return lhs <= rhs;
    if (op == 3) return lhs < rhs;
    if (op == 5) return lhs > rhs;
    if (op == 1) return lhs == rhs;
    return lhs != rhs;
}

static inline const int64_t *ord_col(const Orders *o, int64_t col) {
    if (col == 0) return o->order_id;
    if (col == 1) return o->cust_id;
    if (col == 2) return o->region_id;
    if (col == 3) return o->qty;
    if (col == 4) return o->price_cents;
    if (col == 5) return o->discount_bp;
    return o->ship_day;
}

static int filter_orders(const Orders *o, const QueryPlan *p, int *sel) {
    if (p->n_ord_preds == 0) {
        for (int r = 0; r < o->n; r++) sel[r] = r;
        return o->n;
    }
    const int64_t *c0 = ord_col(o, p->ord_preds[0]);
    int64_t op0 = p->ord_preds[1];
    int64_t rhs0 = p->ord_preds[2];
    int nsel = 0;
    for (int r = 0; r < o->n; r++) {
        if (cmp_ok(c0[r], op0, rhs0)) {
            sel[nsel++] = r;
        }
    }
    for (int pi = 1; pi < p->n_ord_preds; pi++) {
        const int64_t *col = ord_col(o, p->ord_preds[pi * 3]);
        int64_t op = p->ord_preds[pi * 3 + 1];
        int64_t rhs = p->ord_preds[pi * 3 + 2];
        int w = 0;
        for (int i = 0; i < nsel; i++) {
            int r = sel[i];
            if (cmp_ok(col[r], op, rhs)) {
                sel[w++] = r;
            }
        }
        nsel = w;
    }
    return nsel;
}

static inline int find_slot(const int64_t *arr, int stride, int mask, int64_t key, int64_t *steps) {
    int sl = hash_key(key, mask);
    int64_t st = 0;
    while (1) {
        st++;
        int64_t ak = arr[sl * stride];
        if (ak == key || ak == -1) {
            *steps = st;
            return sl;
        }
        sl = (sl + 1) & mask;
    }
}

static void build_cust_ht(const Customers *c, const QueryPlan *p, int64_t *ht) {
    for (int i = 0; i < CUST_HT_CAP * 2; i++) {
        ht[i] = -1;
    }
    for (int i = 0; i < NUM_CUST; i++) {
        int ok = 1;
        for (int pi = 0; pi < p->n_cust_preds; pi++) {
            int b = pi * 3;
            int64_t lhs = (p->cust_preds[b] == 7) ? c->tier[i] : c->nation_id[i];
            if (!cmp_ok(lhs, p->cust_preds[b + 1], p->cust_preds[b + 2])) {
                ok = 0;
                break;
            }
        }
        if (ok) {
            int64_t cid = c->cust_id[i];
            int64_t st = 0;
            int sl = find_slot(ht, 2, CUST_HT_MASK, cid, &st);
            ht[sl * 2] = cid;
            ht[sl * 2 + 1] = i;
        }
    }
}

static Q1Res exec_q1(const Orders *o, const Customers *c, const QueryPlan *plan, int *sel) {
    int64_t ht[CUST_HT_CAP * 2];
    build_cust_ht(c, plan, ht);
    int nsel = filter_orders(o, plan, sel);

    int64_t agg[Q1_AGG_CAP * 6];
    for (int s = 0; s < Q1_AGG_CAP; s++) {
        agg[s * 6] = -1;
        agg[s * 6 + 1] = 0;
        agg[s * 6 + 2] = 0;
        agg[s * 6 + 3] = 0;
        agg[s * 6 + 4] = INF_VAL;
        agg[s * 6 + 5] = 0;
    }

    int64_t rows = 0;
    int64_t probes = 0;
    for (int k = 0; k < nsel; k++) {
        int r = sel[k];
        int64_t p1 = 0;
        int hsl = find_slot(ht, 2, CUST_HT_MASK, o->cust_id[r], &p1);
        probes += p1;
        int64_t crow = ht[hsl * 2 + 1];
        if (crow >= 0) {
            int64_t qty = o->qty[r];
            int64_t price = o->price_cents[r];
            int64_t rev = (qty * price * (10000LL - o->discount_bp[r])) / 10000LL;
            int64_t gkey = o->region_id[r] * 4LL + c->tier[crow];
            int64_t p2 = 0;
            int asl = find_slot(agg, 6, Q1_AGG_MASK, gkey, &p2);
            probes += p2;
            int b = asl * 6;
            if (agg[b] == -1) {
                agg[b] = gkey;
                agg[b + 1] = 1;
                agg[b + 2] = qty;
                agg[b + 3] = rev;
                agg[b + 4] = price;
                agg[b + 5] = price;
            } else {
                agg[b + 1] += 1;
                agg[b + 2] += qty;
                agg[b + 3] += rev;
                if (price < agg[b + 4]) agg[b + 4] = price;
                if (price > agg[b + 5]) agg[b + 5] = price;
            }
            rows++;
        }
    }

    Q1Res res;
    res.rows = rows;
    res.groups = 0;
    res.tot_qty = 0;
    res.tot_rev = 0;
    res.min_p = INF_VAL;
    res.max_p = 0;
    res.probes = probes;
    Fnv64 h = fnv64_i64(fnv64_i64(fnv64_init(), rows), probes);
    for (int gk = 0; gk < 32; gk++) {
        int64_t st = 0;
        int sl = find_slot(agg, 6, Q1_AGG_MASK, gk, &st);
        int b = sl * 6;
        if (agg[b] == gk) {
            res.groups++;
            res.tot_qty += agg[b + 2];
            res.tot_rev += agg[b + 3];
            if (agg[b + 4] < res.min_p) res.min_p = agg[b + 4];
            if (agg[b + 5] > res.max_p) res.max_p = agg[b + 5];
            for (int f = 0; f < 6; f++) {
                h = fnv64_i64(h, agg[b + f]);
            }
        }
    }
    if (res.groups == 0) res.min_p = 0;
    res.chk = h;
    return res;
}

static inline int worse_pair(int64_t r1, int64_t c1, int64_t r2, int64_t c2) {
    return (r1 < r2) || (r1 == r2 && c1 > c2);
}

static void heap_sift_down(int64_t *hp, int hlen, int idx) {
    while (idx * 2 + 1 < hlen) {
        int l = idx * 2 + 1;
        int r = l + 1;
        int sm = (r < hlen && worse_pair(hp[r * 2], hp[r * 2 + 1], hp[l * 2], hp[l * 2 + 1])) ? r : l;
        if (worse_pair(hp[sm * 2], hp[sm * 2 + 1], hp[idx * 2], hp[idx * 2 + 1])) {
            int64_t tr = hp[idx * 2], tc = hp[idx * 2 + 1];
            hp[idx * 2] = hp[sm * 2]; hp[idx * 2 + 1] = hp[sm * 2 + 1];
            hp[sm * 2] = tr; hp[sm * 2 + 1] = tc;
            idx = sm;
        } else {
            break;
        }
    }
}

static void heapify(int64_t *hp, int n) {
    for (int j = (n >> 1) - 1; j >= 0; j--) {
        heap_sift_down(hp, n, j);
    }
}

static int extract_topk(const int64_t *agg, int k_lim, int64_t *hp) {
    int hlen = 0;
    for (int s = 0; s < Q2_AGG_CAP; s++) {
        int64_t cid = agg[s * 2];
        if (cid != -1) {
            int64_t rev = agg[s * 2 + 1];
            if (hlen < k_lim) {
                hp[hlen * 2] = rev;
                hp[hlen * 2 + 1] = cid;
                hlen++;
                if (hlen == k_lim) heapify(hp, k_lim);
            } else if (worse_pair(hp[0], hp[1], rev, cid)) {
                hp[0] = rev;
                hp[1] = cid;
                heap_sift_down(hp, hlen, 0);
            }
        }
    }
    if (hlen < k_lim) heapify(hp, hlen);
    for (int m = hlen - 1; m >= 1; m--) {
        int64_t tr = hp[0], tc = hp[1];
        hp[0] = hp[m * 2]; hp[1] = hp[m * 2 + 1];
        hp[m * 2] = tr; hp[m * 2 + 1] = tc;
        heap_sift_down(hp, m, 0);
    }
    return hlen;
}

static Q2Res exec_q2(const Orders *o, const Customers *c, const QueryPlan *plan, int *sel) {
    int64_t ht[CUST_HT_CAP * 2];
    build_cust_ht(c, plan, ht);
    int nsel = filter_orders(o, plan, sel);

    int64_t agg[Q2_AGG_CAP * 2];
    for (int s = 0; s < Q2_AGG_CAP; s++) {
        agg[s * 2] = -1;
        agg[s * 2 + 1] = 0;
    }

    int64_t rows = 0, distinct = 0, tot_rev = 0, probes = 0;
    for (int k = 0; k < nsel; k++) {
        int r = sel[k];
        int64_t cid = o->cust_id[r];
        int64_t p1 = 0;
        int hsl = find_slot(ht, 2, CUST_HT_MASK, cid, &p1);
        probes += p1;
        if (ht[hsl * 2 + 1] >= 0) {
            int64_t rev = (o->qty[r] * o->price_cents[r] * (10000LL - o->discount_bp[r])) / 10000LL;
            int64_t p2 = 0;
            int asl = find_slot(agg, 2, Q2_AGG_MASK, cid, &p2);
            probes += p2;
            if (agg[asl * 2] == -1) {
                agg[asl * 2] = cid;
                agg[asl * 2 + 1] = rev;
                distinct++;
            } else {
                agg[asl * 2 + 1] += rev;
            }
            rows++;
            tot_rev += rev;
        }
    }

    Q2Res res;
    res.rows = rows;
    res.distinct = distinct;
    res.tot_rev = tot_rev;
    res.probes = probes;
    int k_lim = (plan->limit_k > 0 && plan->limit_k <= 16) ? plan->limit_k : 16;
    res.top_len = extract_topk(agg, k_lim, res.top);
    Fnv64 h = fnv64_i64(fnv64_i64(fnv64_i64(fnv64_init(), rows), distinct), tot_rev);
    h = fnv64_i64(h, probes);
    for (int i = 0; i < res.top_len; i++) {
        h = fnv64_i64(fnv64_i64(h, res.top[i * 2 + 1]), res.top[i * 2]);
    }
    res.chk = h;
    return res;
}

static inline int rev_bucket(int64_t rev) {
    if (rev < 100000LL) return 0;
    if (rev < 250000LL) return 1;
    if (rev < 500000LL) return 2;
    return 3;
}

static Q3Res exec_q3(const Orders *o, const Customers *c, const QueryPlan *plan, int *sel) {
    int64_t ht[CUST_HT_CAP * 2];
    build_cust_ht(c, plan, ht);
    int nsel = filter_orders(o, plan, sel);

    Q3Res res;
    memset(&res, 0, sizeof(res));
    for (int k = 0; k < nsel; k++) {
        int r = sel[k];
        int64_t rev = (o->qty[r] * o->price_cents[r] * (10000LL - o->discount_bp[r])) / 10000LL;
        int reg = (int)o->region_id[r];
        int bkt = rev_bucket(rev);
        int64_t p1 = 0;
        int hsl = find_slot(ht, 2, CUST_HT_MASK, o->cust_id[r], &p1);
        res.probes += p1;
        if (ht[hsl * 2 + 1] >= 0) {
            res.hist[reg * 4 + bkt] += 1;
            res.hist[64 + reg] += rev;
            res.semi_rows++;
            res.semi_rev += rev;
        } else {
            res.hist[32 + reg * 4 + bkt] += 1;
            res.hist[72 + reg] += rev;
            res.anti_rows++;
            res.anti_rev += rev;
        }
    }

    Fnv64 h = fnv64_i64(fnv64_i64(fnv64_init(), res.semi_rows), res.anti_rows);
    h = fnv64_i64(fnv64_i64(fnv64_i64(h, res.semi_rev), res.anti_rev), res.probes);
    for (int i = 0; i < 80; i++) {
        h = fnv64_i64(h, res.hist[i]);
    }
    res.chk = h;
    return res;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_ord = scale * ROWS_PER_SCALE;

    Customers cust;
    Orders ord;
    build_customers(&cust);
    if (!build_orders(&ord, n_ord, &cust)) {
        return 1;
    }
    int *sel = (int *)malloc((size_t)n_ord * sizeof(int));
    if (!sel) {
        free_orders(&ord);
        return 1;
    }

    const char *sql1 =
        "SELECT region_id, tier, COUNT(*), SUM(qty), SUM(revenue), MIN(price_cents), "
        "MAX(price_cents) FROM orders JOIN customers ON cust_id "
        "WHERE qty >= 5 AND ship_day >= 400 AND discount_bp <= 1200 AND tier >= 1 "
        "GROUP BY region_id, tier";
    const char *sql2 =
        "SELECT cust_id, SUM(revenue) FROM orders JOIN customers ON cust_id "
        "WHERE ship_day >= 600 AND discount_bp <= 900 "
        "GROUP BY cust_id ORDER BY revenue DESC LIMIT 16";
    const char *sql3 =
        "SELECT region_id, HIST(revenue) FROM orders SEMIANTI customers ON cust_id "
        "WHERE ship_day >= 300 AND discount_bp <= 1100 AND tier >= 2 AND nation_id < 10 "
        "GROUP BY region_id";

    QueryPlan p1 = compile_plan(sql1);
    QueryPlan p2 = compile_plan(sql2);
    QueryPlan p3 = compile_plan(sql3);

    Q1Res r1 = exec_q1(&ord, &cust, &p1, sel);
    Q2Res r2 = exec_q2(&ord, &cust, &p2, sel);
    Q3Res r3 = exec_q3(&ord, &cust, &p3, sel);

    Fnv64 hall = fnv64_init();
    hall = fnv64_u32(fnv64_u32(hall, r1.chk.hi), r1.chk.lo);
    hall = fnv64_u32(fnv64_u32(hall, r2.chk.hi), r2.chk.lo);
    hall = fnv64_u32(fnv64_u32(hall, r3.chk.hi), r3.chk.lo);

    printf("mini_sql_engine scale=%d orders=%d customers=%d\n", scale, n_ord, NUM_CUST);
    printf("plans q1_toks=%d q1_push=%d/%d q2_toks=%d q2_push=%d/%d q3_toks=%d q3_push=%d/%d\n",
           p1.tok_cnt, p1.n_ord_preds, p1.n_cust_preds,
           p2.tok_cnt, p2.n_ord_preds, p2.n_cust_preds,
           p3.tok_cnt, p3.n_ord_preds, p3.n_cust_preds);
    printf("q1 rows=%lld groups=%lld sum_qty=%lld sum_rev=%lld min_price=%lld max_price=%lld "
           "probes=%lld fnv64=%08x%08x\n",
           (long long)r1.rows, (long long)r1.groups, (long long)r1.tot_qty,
           (long long)r1.tot_rev, (long long)r1.min_p, (long long)r1.max_p,
           (long long)r1.probes, r1.chk.hi, r1.chk.lo);
    printf("q2 rows=%lld distinct=%lld sum_rev=%lld top_k=%d probes=%lld fnv64=%08x%08x\n",
           (long long)r2.rows, (long long)r2.distinct, (long long)r2.tot_rev,
           r2.top_len, (long long)r2.probes, r2.chk.hi, r2.chk.lo);
    for (int i = 0; i < r2.top_len; i++) {
        printf("q2_top%d cust=%lld rev=%lld\n",
               i, (long long)r2.top[i * 2 + 1], (long long)r2.top[i * 2]);
    }
    printf("q3 semi_rows=%lld anti_rows=%lld semi_rev=%lld anti_rev=%lld probes=%lld "
           "fnv64=%08x%08x\n",
           (long long)r3.semi_rows, (long long)r3.anti_rows, (long long)r3.semi_rev,
           (long long)r3.anti_rev, (long long)r3.probes, r3.chk.hi, r3.chk.lo);
    for (int reg = 0; reg < 8; reg++) {
        int sb = reg * 4;
        int ab = 32 + reg * 4;
        printf("q3_reg%d semi=%lld,%lld,%lld,%lld anti=%lld,%lld,%lld,%lld\n",
               reg,
               (long long)r3.hist[sb], (long long)r3.hist[sb + 1],
               (long long)r3.hist[sb + 2], (long long)r3.hist[sb + 3],
               (long long)r3.hist[ab], (long long)r3.hist[ab + 1],
               (long long)r3.hist[ab + 2], (long long)r3.hist[ab + 3]);
    }
    int64_t total_rows = r1.rows + r2.rows + r3.semi_rows + r3.anti_rows;
    int64_t total_rev = r1.tot_rev + r2.tot_rev + r3.semi_rev + r3.anti_rev;
    printf("result total_rows=%lld total_rev=%lld fnv64=%08x%08x\n",
           (long long)total_rows, (long long)total_rev, hall.hi, hall.lo);

    free(sel);
    free_orders(&ord);
    return 0;
}
