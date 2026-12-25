/*
 * Deterministic SQLite-Style System-R Join-Order Optimizer & Vectorized Execution Benchmark (C99).
 *
 * Evaluates `scale * 64` multi-table relational queries (8 relations, 256-subset System-R DP):
 *   1. System-R dynamic programming join-order optimizer over all 2^8 - 1 non-empty relation subsets,
 *      tracking interesting orders (sorted primary key) and selecting among 3 physical join
 *      operators: Vectorized Hash Join, Vectorized Sort-Merge Join, and Vectorized Tiled NLJ.
 *   2. Vectorized columnar execution engine (batch size 64) executing the optimal plan tree
 *      bottom-up with base-table predicate pushdown, chained hash build/probe, iterative stable
 *      merge sort + duplicate-aware merge join, and tiled nested-loop join.
 *   3. Compares optimal DP plan cost against naive left-deep hash plan cost and hashes all
 *      plan statistics and materialized output tuples with 64-bit FNV-1a (bit-identical to Zed).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_REL = 8,
    N_MASK = 256,
    QUERIES_PER_SCALE = 64,
    BASE_MAX_ROWS = 256,
    INTER_CAP = 2048,
    VEC_BATCH = 64,
    HASH_CAP = 2048,
    HASH_MASK = 2047,
    OP_HASH = 0,
    OP_MERGE = 1,
    OP_NLJ = 2
};

static const int64_t INF_COST = 1000000000000000LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int rows[N_REL];
    int ndv[N_REL];
    int sorted_flag[N_REL];
    int f_thr[N_REL];
    int est_card[N_REL];
    int adj[N_REL * N_REL];
    int base_k0[N_REL * BASE_MAX_ROWS];
    int base_k1[N_REL * BASE_MAX_ROWS];
    int base_val[N_REL * BASE_MAX_ROWS];
} QueryData;

typedef struct {
    int64_t cost[N_MASK];
    int card[N_MASK];
    int ndv[N_MASK];
    int sorted[N_MASK];
    int left[N_MASK];
    int right[N_MASK];
    int op[N_MASK];
    int64_t naive_cost;
} PlanData;

typedef struct {
    int *buf_k0;
    int *buf_k1;
    int *buf_val;
    int *tmp_k0;
    int *tmp_k1;
    int *tmp_val;
    int *h_head;
    int *h_next;
    int slot_len[N_REL];
    int slot_sorted[N_REL];
} ExecState;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline int ilog2_pos(int x) {
    int k = 1;
    int v = x;
    while (v > 1) {
        v >>= 1;
        k++;
    }
    return k;
}

static inline int popcnt8(int m) {
    int c = 0;
    for (int i = 0; i < N_REL; i++) {
        if ((m >> i) & 1) {
            c++;
        }
    }
    return c;
}

static inline int ctz8(int m) {
    for (int i = 0; i < N_REL; i++) {
        if ((m >> i) & 1) {
            return i;
        }
    }
    return 0;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(u >> 32));
    return h;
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
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

static void gen_query(QueryData *q, int64_t seed0) {
    int64_t s = seed0;
    for (int i = 0; i < N_REL * N_REL; i++) {
        q->adj[i] = 0;
    }
    for (int i = 0; i < N_REL; i++) {
        s = lcg_next(s);
        int rows = ((s % 4) == 0) ? (int)(12 + ((s / 4) % 17)) : (int)(72 + ((s / 4) % 185));
        s = lcg_next(s);
        int ndv = (rows * 3) / 4;
        if (ndv < 16) {
            ndv = 16;
        }
        ndv = ndv + (int)(s % 17) - 8;
        if (ndv < 12) {
            ndv = 12;
        }
        s = lcg_next(s);
        int sf = ((s % 3) == 0) ? 1 : 0;
        s = lcg_next(s);
        int thr = 5 + (int)(s % 5);
        int est = (rows * thr + 5) / 10;
        if (est < 1) {
            est = 1;
        }
        q->rows[i] = rows;
        q->ndv[i] = ndv;
        q->sorted_flag[i] = sf;
        q->f_thr[i] = thr;
        q->est_card[i] = est;

        int base = i * BASE_MAX_ROWS;
        for (int r = 0; r < rows; r++) {
            s = lcg_next(s);
            int k0 = sf ? ((r * ndv) / rows) : (int)(s % ndv);
            s = lcg_next(s);
            int k1 = (int)(s % 64);
            s = lcg_next(s);
            int val = (int)(s % 100000);
            q->base_k0[base + r] = k0;
            q->base_k1[base + r] = k1;
            q->base_val[base + r] = val;
        }
    }
    for (int i = 1; i < N_REL; i++) {
        s = lcg_next(s);
        int p = (int)(s % i);
        int d = (q->ndv[i] > q->ndv[p]) ? q->ndv[i] : q->ndv[p];
        q->adj[i * N_REL + p] = d;
        q->adj[p * N_REL + i] = d;
    }
    for (int e = 0; e < 3; e++) {
        s = lcg_next(s);
        int u = (int)(s % N_REL);
        s = lcg_next(s);
        int v = (int)(s % N_REL);
        if (u != v && q->adj[u * N_REL + v] == 0) {
            int d = (q->ndv[u] > q->ndv[v]) ? q->ndv[u] : q->ndv[v];
            q->adj[u * N_REL + v] = d;
            q->adj[v * N_REL + u] = d;
        }
    }
}

static int has_join_edge(const QueryData *q, int m1, int m2) {
    for (int u = 0; u < N_REL; u++) {
        if (!((m1 >> u) & 1)) {
            continue;
        }
        for (int v = 0; v < N_REL; v++) {
            if (((m2 >> v) & 1) && q->adj[u * N_REL + v] > 0) {
                return 1;
            }
        }
    }
    return 0;
}

static void plan_system_r(const QueryData *q, PlanData *p) {
    for (int m = 0; m < N_MASK; m++) {
        p->cost[m] = INF_COST;
        p->card[m] = 1;
        p->ndv[m] = 1;
        p->sorted[m] = 0;
        p->left[m] = 0;
        p->right[m] = 0;
        p->op[m] = -1;
    }
    for (int i = 0; i < N_REL; i++) {
        int m = 1 << i;
        p->card[m] = q->est_card[i];
        p->ndv[m] = q->ndv[i];
        p->sorted[m] = q->sorted_flag[i];
        p->cost[m] = (int64_t)q->rows[i] * 4LL + (int64_t)q->est_card[i] * 2LL;
    }

    for (int sz = 2; sz <= N_REL; sz++) {
        for (int mask = 1; mask < N_MASK; mask++) {
            if (popcnt8(mask) != sz) {
                continue;
            }
            int64_t best_c = INF_COST;
            int best_card = 1;
            int best_ndv = 1;
            int best_s = 0;
            int best_l = 0;
            int best_r = 0;
            int best_op = OP_HASH;

            int sub = (mask - 1) & mask;
            while (sub > 0) {
                int oth = mask ^ sub;
                int edge = has_join_edge(q, sub, oth);
                int cl = p->card[sub];
                int cr = p->card[oth];
                int nl = p->ndv[sub];
                int nr = p->ndv[oth];
                int denom = (nl > nr) ? nl : nr;
                if (denom < 1) {
                    denom = 1;
                }
                int64_t raw_out = edge ? (((int64_t)cl * (int64_t)cr + (int64_t)(denom / 2)) / (int64_t)denom)
                                       : ((int64_t)cl * (int64_t)cr);
                if (raw_out < 1) {
                    raw_out = 1;
                }
                if (raw_out > INTER_CAP) {
                    raw_out = INTER_CAP;
                }
                int out_c = (int)raw_out;
                int out_n = (nl < nr) ? nl : nr;
                int64_t c_base = p->cost[sub] + p->cost[oth] + (edge ? 0LL : 5000000LL);

                int64_t c_hash = c_base + (int64_t)cr * 22LL + (int64_t)cl * 14LL + (int64_t)out_c * 6LL + 180LL;
                if (c_hash < best_c) {
                    best_c = c_hash;
                    best_card = out_c;
                    best_ndv = out_n;
                    best_s = 0;
                    best_l = sub;
                    best_r = oth;
                    best_op = OP_HASH;
                }

                int64_t sl = p->sorted[sub] ? 0LL : (int64_t)cl * (int64_t)ilog2_pos(cl) * 9LL;
                int64_t sr = p->sorted[oth] ? 0LL : (int64_t)cr * (int64_t)ilog2_pos(cr) * 9LL;
                int64_t c_merge = c_base + sl + sr + (int64_t)(cl + cr) * 8LL + (int64_t)out_c * 5LL;
                if (c_merge < best_c) {
                    best_c = c_merge;
                    best_card = out_c;
                    best_ndv = out_n;
                    best_s = 1;
                    best_l = sub;
                    best_r = oth;
                    best_op = OP_MERGE;
                }

                int64_t c_nlj = c_base + (int64_t)cl * (int64_t)cr * 2LL + (int64_t)out_c * 4LL;
                if (c_nlj < best_c) {
                    best_c = c_nlj;
                    best_card = out_c;
                    best_ndv = out_n;
                    best_s = p->sorted[sub];
                    best_l = sub;
                    best_r = oth;
                    best_op = OP_NLJ;
                }

                sub = (sub - 1) & mask;
            }

            p->cost[mask] = best_c;
            p->card[mask] = best_card;
            p->ndv[mask] = best_ndv;
            p->sorted[mask] = best_s;
            p->left[mask] = best_l;
            p->right[mask] = best_r;
            p->op[mask] = best_op;
        }
    }

    int cur_m = 1;
    int64_t nc = p->cost[1];
    int ncard = p->card[1];
    int nndv = p->ndv[1];
    for (int i = 1; i < N_REL; i++) {
        int rm = 1 << i;
        int edge = has_join_edge(q, cur_m, rm);
        int cr = p->card[rm];
        int nr = p->ndv[rm];
        int denom = (nndv > nr) ? nndv : nr;
        if (denom < 1) {
            denom = 1;
        }
        int64_t raw_out = edge ? (((int64_t)ncard * (int64_t)cr + (int64_t)(denom / 2)) / (int64_t)denom)
                               : ((int64_t)ncard * (int64_t)cr);
        if (raw_out < 1) {
            raw_out = 1;
        }
        if (raw_out > INTER_CAP) {
            raw_out = INTER_CAP;
        }
        int out_c = (int)raw_out;
        nc = nc + p->cost[rm] + (edge ? 0LL : 5000000LL) + (int64_t)cr * 22LL + (int64_t)ncard * 14LL +
             (int64_t)out_c * 6LL + 180LL;
        ncard = out_c;
        if (nr < nndv) {
            nndv = nr;
        }
        cur_m |= rm;
    }
    p->naive_cost = nc;
}

static void exec_scan(const QueryData *q, ExecState *st, int rel, int sp) {
    int rows = q->rows[rel];
    int thr = q->f_thr[rel];
    int src_base = rel * BASE_MAX_ROWS;
    int dst_base = sp * INTER_CAP;
    int out_n = 0;
    int sel[VEC_BATCH];

    for (int off = 0; off < rows; off += VEC_BATCH) {
        int end = off + VEC_BATCH;
        if (end > rows) {
            end = rows;
        }
        int sc = 0;
        for (int r = off; r < end; r++) {
            if ((q->base_val[src_base + r] % 10) < thr) {
                sel[sc++] = r;
            }
        }
        for (int k = 0; k < sc; k++) {
            int r = sel[k];
            st->buf_k0[dst_base + out_n] = q->base_k0[src_base + r];
            st->buf_k1[dst_base + out_n] = q->base_k1[src_base + r];
            st->buf_val[dst_base + out_n] = q->base_val[src_base + r];
            out_n++;
        }
    }
    st->slot_len[sp] = out_n;
    st->slot_sorted[sp] = q->sorted_flag[rel];
}

static void merge_sort_slot(ExecState *st, int sp) {
    int n = st->slot_len[sp];
    if (n <= 1) {
        st->slot_sorted[sp] = 1;
        return;
    }
    int base = sp * INTER_CAP;
    for (int width = 1; width < n; width <<= 1) {
        for (int left = 0; left < n; left += (width << 1)) {
            int mid = left + width;
            if (mid > n) {
                mid = n;
            }
            int right = left + (width << 1);
            if (right > n) {
                right = n;
            }
            int i = left;
            int j = mid;
            int k = left;
            while (i < mid && j < right) {
                if (st->buf_k0[base + i] <= st->buf_k0[base + j]) {
                    st->tmp_k0[k] = st->buf_k0[base + i];
                    st->tmp_k1[k] = st->buf_k1[base + i];
                    st->tmp_val[k] = st->buf_val[base + i];
                    i++;
                } else {
                    st->tmp_k0[k] = st->buf_k0[base + j];
                    st->tmp_k1[k] = st->buf_k1[base + j];
                    st->tmp_val[k] = st->buf_val[base + j];
                    j++;
                }
                k++;
            }
            while (i < mid) {
                st->tmp_k0[k] = st->buf_k0[base + i];
                st->tmp_k1[k] = st->buf_k1[base + i];
                st->tmp_val[k] = st->buf_val[base + i];
                i++;
                k++;
            }
            while (j < right) {
                st->tmp_k0[k] = st->buf_k0[base + j];
                st->tmp_k1[k] = st->buf_k1[base + j];
                st->tmp_val[k] = st->buf_val[base + j];
                j++;
                k++;
            }
        }
        for (int i = 0; i < n; i++) {
            st->buf_k0[base + i] = st->tmp_k0[i];
            st->buf_k1[base + i] = st->tmp_k1[i];
            st->buf_val[base + i] = st->tmp_val[i];
        }
    }
    st->slot_sorted[sp] = 1;
}

static void copy_tmp_to_slot(ExecState *st, int sp, int out_n, int sorted) {
    int base = sp * INTER_CAP;
    for (int i = 0; i < out_n; i++) {
        st->buf_k0[base + i] = st->tmp_k0[i];
        st->buf_k1[base + i] = st->tmp_k1[i];
        st->buf_val[base + i] = st->tmp_val[i];
    }
    st->slot_len[sp] = out_n;
    st->slot_sorted[sp] = sorted;
}

static void exec_hash_join(ExecState *st, int ls, int rs) {
    int nl = st->slot_len[ls];
    int nr = st->slot_len[rs];
    int lb = ls * INTER_CAP;
    int rb = rs * INTER_CAP;

    for (int b = 0; b < HASH_CAP; b++) {
        st->h_head[b] = -1;
    }
    for (int off = 0; off < nr; off += VEC_BATCH) {
        int end = off + VEC_BATCH;
        if (end > nr) {
            end = nr;
        }
        for (int j = off; j < end; j++) {
            int key = st->buf_k0[rb + j];
            int b = (int)(((int64_t)key * 2654435761LL) & HASH_MASK);
            st->h_next[j] = st->h_head[b];
            st->h_head[b] = j;
        }
    }
    int out_n = 0;
    for (int off = 0; off < nl && out_n < INTER_CAP; off += VEC_BATCH) {
        int end = off + VEC_BATCH;
        if (end > nl) {
            end = nl;
        }
        for (int i = off; i < end && out_n < INTER_CAP; i++) {
            int lk0 = st->buf_k0[lb + i];
            int lk1 = st->buf_k1[lb + i];
            int lv = st->buf_val[lb + i];
            int b = (int)(((int64_t)lk0 * 2654435761LL) & HASH_MASK);
            int j = st->h_head[b];
            while (j >= 0 && out_n < INTER_CAP) {
                if (st->buf_k0[rb + j] == lk0) {
                    st->tmp_k0[out_n] = lk0;
                    st->tmp_k1[out_n] = lk1 ^ st->buf_k1[rb + j];
                    st->tmp_val[out_n] = (int)(((int64_t)lv * 31LL + (int64_t)st->buf_val[rb + j] + (int64_t)lk0 * 7LL) & 1073741823LL);
                    out_n++;
                }
                j = st->h_next[j];
            }
        }
    }
    copy_tmp_to_slot(st, ls, out_n, 0);
}

static void exec_merge_join(ExecState *st, int ls, int rs) {
    if (!st->slot_sorted[ls]) {
        merge_sort_slot(st, ls);
    }
    if (!st->slot_sorted[rs]) {
        merge_sort_slot(st, rs);
    }
    int nl = st->slot_len[ls];
    int nr = st->slot_len[rs];
    int lb = ls * INTER_CAP;
    int rb = rs * INTER_CAP;
    int i = 0;
    int j = 0;
    int out_n = 0;

    while (i < nl && j < nr && out_n < INTER_CAP) {
        int kl = st->buf_k0[lb + i];
        int kr = st->buf_k0[rb + j];
        if (kl < kr) {
            i++;
        } else if (kl > kr) {
            j++;
        } else {
            int ie = i + 1;
            while (ie < nl && st->buf_k0[lb + ie] == kl) {
                ie++;
            }
            int je = j + 1;
            while (je < nr && st->buf_k0[rb + je] == kr) {
                je++;
            }
            for (int a = i; a < ie && out_n < INTER_CAP; a++) {
                int lk1 = st->buf_k1[lb + a];
                int lv = st->buf_val[lb + a];
                for (int b = j; b < je && out_n < INTER_CAP; b++) {
                    st->tmp_k0[out_n] = kl;
                    st->tmp_k1[out_n] = lk1 ^ st->buf_k1[rb + b];
                    st->tmp_val[out_n] = (int)(((int64_t)lv * 31LL + (int64_t)st->buf_val[rb + b] + (int64_t)kl * 7LL) & 1073741823LL);
                    out_n++;
                }
            }
            i = ie;
            j = je;
        }
    }
    copy_tmp_to_slot(st, ls, out_n, 1);
}

static void exec_nlj(ExecState *st, int ls, int rs) {
    int nl = st->slot_len[ls];
    int nr = st->slot_len[rs];
    int lb = ls * INTER_CAP;
    int rb = rs * INTER_CAP;
    int out_n = 0;

    for (int off = 0; off < nl && out_n < INTER_CAP; off += VEC_BATCH) {
        int end = off + VEC_BATCH;
        if (end > nl) {
            end = nl;
        }
        for (int i = off; i < end && out_n < INTER_CAP; i++) {
            int lk0 = st->buf_k0[lb + i];
            int lk1 = st->buf_k1[lb + i];
            int lv = st->buf_val[lb + i];
            for (int j = 0; j < nr && out_n < INTER_CAP; j++) {
                if (st->buf_k0[rb + j] == lk0) {
                    st->tmp_k0[out_n] = lk0;
                    st->tmp_k1[out_n] = lk1 ^ st->buf_k1[rb + j];
                    st->tmp_val[out_n] = (int)(((int64_t)lv * 31LL + (int64_t)st->buf_val[rb + j] + (int64_t)lk0 * 7LL) & 1073741823LL);
                    out_n++;
                }
            }
        }
    }
    copy_tmp_to_slot(st, ls, out_n, st->slot_sorted[ls]);
}

static void exec_plan(const QueryData *q, const PlanData *p, ExecState *st,
                      int64_t *hash_ops, int64_t *merge_ops, int64_t *nlj_ops) {
    int stk_mask[16];
    int stk_stage[16];
    int top = 1;
    int sp = 0;
    stk_mask[0] = N_MASK - 1;
    stk_stage[0] = 0;

    while (top > 0) {
        int m = stk_mask[top - 1];
        int stage = stk_stage[top - 1];
        int op = p->op[m];
        if (op < 0) {
            exec_scan(q, st, ctz8(m), sp);
            sp++;
            top--;
        } else if (stage == 0) {
            stk_stage[top - 1] = 1;
            stk_mask[top] = p->left[m];
            stk_stage[top] = 0;
            top++;
        } else if (stage == 1) {
            stk_stage[top - 1] = 2;
            stk_mask[top] = p->right[m];
            stk_stage[top] = 0;
            top++;
        } else {
            top--;
            int ls = sp - 2;
            int rs = sp - 1;
            if (op == OP_HASH) {
                exec_hash_join(st, ls, rs);
                (*hash_ops)++;
            } else if (op == OP_MERGE) {
                exec_merge_join(st, ls, rs);
                (*merge_ops)++;
            } else {
                exec_nlj(st, ls, rs);
                (*nlj_ops)++;
            }
            sp--;
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_queries = scale * QUERIES_PER_SCALE;

    ExecState st;
    st.buf_k0 = (int *)malloc((size_t)(N_REL * INTER_CAP) * sizeof(int));
    st.buf_k1 = (int *)malloc((size_t)(N_REL * INTER_CAP) * sizeof(int));
    st.buf_val = (int *)malloc((size_t)(N_REL * INTER_CAP) * sizeof(int));
    st.tmp_k0 = (int *)malloc((size_t)INTER_CAP * sizeof(int));
    st.tmp_k1 = (int *)malloc((size_t)INTER_CAP * sizeof(int));
    st.tmp_val = (int *)malloc((size_t)INTER_CAP * sizeof(int));
    st.h_head = (int *)malloc((size_t)HASH_CAP * sizeof(int));
    st.h_next = (int *)malloc((size_t)INTER_CAP * sizeof(int));
    if (!st.buf_k0 || !st.buf_k1 || !st.buf_val || !st.tmp_k0 || !st.tmp_k1 ||
        !st.tmp_val || !st.h_head || !st.h_next) {
        free(st.buf_k0);
        free(st.buf_k1);
        free(st.buf_val);
        free(st.tmp_k0);
        free(st.tmp_k1);
        free(st.tmp_val);
        free(st.h_head);
        free(st.h_next);
        return 1;
    }

    QueryData q;
    PlanData p;
    int64_t naive_cost_sum = 0;
    int64_t opt_cost_sum = 0;
    int64_t hash_ops = 0;
    int64_t merge_ops = 0;
    int64_t nlj_ops = 0;
    int64_t total_rows = 0;
    int64_t total_val_sum = 0;
    uint64_t h = FNV64_OFFSET;

    for (int qi = 0; qi < n_queries; qi++) {
        int64_t seed = (4242421LL + (int64_t)qi * 2654435LL) & 2147483647LL;
        gen_query(&q, seed);
        plan_system_r(&q, &p);
        int64_t qh = 0, qm = 0, qn = 0;
        exec_plan(&q, &p, &st, &qh, &qm, &qn);

        int root_n = st.slot_len[0];
        int64_t q_val_sum = 0;
        for (int i = 0; i < root_n; i++) {
            q_val_sum += (int64_t)st.buf_val[i];
            h = fnv64_i64(h, (int64_t)st.buf_k0[i]);
            h = fnv64_i64(h, (int64_t)st.buf_k1[i]);
            h = fnv64_i64(h, (int64_t)st.buf_val[i]);
        }
        int64_t opt_c = p.cost[N_MASK - 1];
        naive_cost_sum += p.naive_cost;
        opt_cost_sum += opt_c;
        hash_ops += qh;
        merge_ops += qm;
        nlj_ops += qn;
        total_rows += (int64_t)root_n;
        total_val_sum += q_val_sum;

        h = fnv64_i64(h, opt_c);
        h = fnv64_i64(h, p.naive_cost);
        h = fnv64_i64(h, (int64_t)root_n);
        h = fnv64_i64(h, q_val_sum);
    }

    h = fnv64_i64(h, hash_ops);
    h = fnv64_i64(h, merge_ops);
    h = fnv64_i64(h, nlj_ops);

    printf(
        "sqlite_query_opt scale=%d queries=%d rels=%d masks=%d batch=%d\n",
        scale, n_queries, N_REL, N_MASK, VEC_BATCH
    );
    printf(
        "result naive_cost=%lld opt_cost=%lld hash_joins=%lld merge_joins=%lld "
        "nl_joins=%lld out_rows=%lld val_sum=%lld fnv64=%016llx\n",
        (long long)naive_cost_sum,
        (long long)opt_cost_sum,
        (long long)hash_ops,
        (long long)merge_ops,
        (long long)nlj_ops,
        (long long)total_rows,
        (long long)total_val_sum,
        (unsigned long long)h
    );

    free(st.buf_k0);
    free(st.buf_k1);
    free(st.buf_val);
    free(st.tmp_k0);
    free(st.tmp_k1);
    free(st.tmp_val);
    free(st.h_head);
    free(st.h_next);
    return 0;
}
