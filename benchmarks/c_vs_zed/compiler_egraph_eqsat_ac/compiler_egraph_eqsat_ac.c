/*
 * Deterministic Compiler E-Graph Equality Saturation (AC) Benchmark:
 * Associative-Commutative E-Graph with Union-Find Rebuild & Congruence Closure,
 * E-Matching Pattern Matcher (AC reassociation, distributivity, factoring,
 * strength reduction, algebraic identities, constant folding), and Fixed-Point
 * Bottom-Up AST Cost Extraction.
 * Bit-identical C99 reference for compiler_egraph_eqsat_ac.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define OP_CONST 0
#define OP_VAR 1
#define OP_ADD 2
#define OP_MUL 3
#define OP_SUB 4
#define OP_SHL 5
#define OP_NEG 6
#define OP_BAND 7

#define MAX_CLS 1024
#define MAX_NODES 2048
#define HT_SZ 4096
#define HT_MASK 4095
#define MAX_RW 1024
#define MAX_ITERS 8
#define INF_COST 1000000000
#define EXPRS_PER_SCALE 32

#define M32 UINT64_C(4294967295)
#define M24 UINT64_C(16777215)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 fnv_u32(U64 h, uint32_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        uint64_t x = lo ^ ((v >> (k * 8)) & 255u);
        uint64_t p = x * 435u;
        hi = (hi * 435u + (p >> 32) + (x & M24) * 256u) & M32;
        lo = p & M32;
    }
    U64 out = {(uint32_t)hi, (uint32_t)lo};
    return out;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(uv & M32));
    return fnv_u32(h, (uint32_t)((uv >> 32) & M32));
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

static int op_is_ac(int op) {
    return op == OP_ADD || op == OP_MUL || op == OP_BAND;
}

static int op_cost(int op) {
    if (op <= OP_VAR) return 1;
    if (op == OP_MUL) return 8;
    if (op == OP_ADD || op == OP_SUB) return 3;
    return 2;
}

static int node_hash(int op, int a, int b) {
    int64_t h = ((int64_t)(op + 1) * 2654435761LL + (int64_t)(a + 3) * 2246822519LL +
                 (int64_t)(b + 5) * 3266489917LL) &
                4294967295LL;
    return (int)((h ^ (h >> 16)) & HT_MASK);
}

typedef struct {
    int uf[MAX_CLS];
    int cval[MAX_CLS];
    int cls_head[MAX_CLS];
    int n_op[MAX_NODES];
    int n_a[MAX_NODES];
    int n_b[MAX_NODES];
    int n_cls[MAX_NODES];
    int n_next[MAX_NODES];
    int ht_nid[HT_SZ];
    int n_cls_cnt;
    int n_nodes;
    int live_nodes;
    int unions;
    int cong_merges;
    int rebuilds;
} EGraph;

typedef struct {
    int data[MAX_RW * 5];
    int len;
} RwBuf;

static void eg_init(EGraph *eg) {
    for (int i = 0; i < MAX_CLS; i++) {
        eg->uf[i] = i;
        eg->cval[i] = -1;
        eg->cls_head[i] = -1;
    }
    for (int i = 0; i < MAX_NODES; i++) {
        eg->n_op[i] = -1;
        eg->n_a[i] = -1;
        eg->n_b[i] = -1;
        eg->n_cls[i] = -1;
        eg->n_next[i] = -1;
    }
    for (int i = 0; i < HT_SZ; i++) {
        eg->ht_nid[i] = -1;
    }
    eg->n_cls_cnt = 0;
    eg->n_nodes = 0;
    eg->live_nodes = 0;
    eg->unions = 0;
    eg->cong_merges = 0;
    eg->rebuilds = 0;
}

static int uf_find(const EGraph *eg, int x) {
    int cur = x;
    while (eg->uf[cur] != cur) {
        cur = eg->uf[cur];
    }
    return cur;
}

static int uf_union(EGraph *eg, int a, int b) {
    int ra = uf_find(eg, a);
    int rb = uf_find(eg, b);
    if (ra == rb) return 0;
    int lo = ra < rb ? ra : rb;
    int hi = ra < rb ? rb : ra;
    eg->uf[hi] = lo;
    if (eg->cval[lo] < 0 && eg->cval[hi] >= 0) {
        eg->cval[lo] = eg->cval[hi];
    }
    eg->unions++;
    return 1;
}

static int eg_add_node(EGraph *eg, int op, int a, int b) {
    if (op >= OP_ADD) {
        a = uf_find(eg, a);
        if (op != OP_NEG) {
            b = uf_find(eg, b);
        } else {
            b = -1;
        }
        if (op_is_ac(op) && a > b) {
            int tmp = a;
            a = b;
            b = tmp;
        }
    } else {
        b = -1;
    }
    int slot = node_hash(op, a, b);
    for (int p = 0; p < HT_SZ; p++) {
        int idx = (slot + p) & HT_MASK;
        int nid = eg->ht_nid[idx];
        if (nid < 0) {
            if (eg->n_nodes >= MAX_NODES || eg->n_cls_cnt >= MAX_CLS) return -1;
            int id = eg->n_nodes++;
            int c = eg->n_cls_cnt++;
            eg->uf[c] = c;
            eg->cval[c] = (op == OP_CONST) ? a : -1;
            eg->n_op[id] = op;
            eg->n_a[id] = a;
            eg->n_b[id] = b;
            eg->n_cls[id] = c;
            eg->n_next[id] = eg->cls_head[c];
            eg->cls_head[c] = id;
            eg->ht_nid[idx] = id;
            eg->live_nodes++;
            return c;
        }
        if (eg->n_op[nid] == op && eg->n_a[nid] == a && eg->n_b[nid] == b) {
            return uf_find(eg, eg->n_cls[nid]);
        }
    }
    return -1;
}

static void eg_rebuild(EGraph *eg) {
    int merged = 1;
    while (merged) {
        merged = 0;
        for (int i = 0; i < eg->n_cls_cnt; i++) {
            int r = uf_find(eg, i);
            eg->uf[i] = r;
            if (eg->cval[i] >= 0 && eg->cval[r] < 0) {
                eg->cval[r] = eg->cval[i];
            }
        }
        for (int i = 0; i < HT_SZ; i++) eg->ht_nid[i] = -1;
        for (int i = 0; i < eg->n_cls_cnt; i++) eg->cls_head[i] = -1;
        int live = 0;
        for (int nid = 0; nid < eg->n_nodes; nid++) {
            int op = eg->n_op[nid];
            if (op < 0) continue;
            int c = uf_find(eg, eg->n_cls[nid]);
            int a = eg->n_a[nid];
            int b = eg->n_b[nid];
            if (op >= OP_ADD) {
                a = uf_find(eg, a);
                if (op != OP_NEG) {
                    b = uf_find(eg, b);
                } else {
                    b = -1;
                }
                if (op_is_ac(op) && a > b) {
                    int tmp = a;
                    a = b;
                    b = tmp;
                }
            }
            eg->n_cls[nid] = c;
            eg->n_a[nid] = a;
            eg->n_b[nid] = b;
            int slot = node_hash(op, a, b);
            for (int p = 0; p < HT_SZ; p++) {
                int idx = (slot + p) & HT_MASK;
                int prev = eg->ht_nid[idx];
                if (prev < 0) {
                    eg->ht_nid[idx] = nid;
                    eg->n_next[nid] = eg->cls_head[c];
                    eg->cls_head[c] = nid;
                    if (op == OP_CONST && eg->cval[c] < 0) {
                        eg->cval[c] = a;
                    }
                    live++;
                    break;
                }
                if (eg->n_op[prev] == op && eg->n_a[prev] == a && eg->n_b[prev] == b) {
                    int pc = uf_find(eg, eg->n_cls[prev]);
                    if (pc != c) {
                        uf_union(eg, pc, c);
                        eg->cong_merges++;
                        merged = 1;
                    }
                    eg->n_op[nid] = -1;
                    break;
                }
            }
        }
        eg->live_nodes = live;
        eg->rebuilds++;
    }
}

static void rw_push(RwBuf *rb, int lhs, int tag, int a, int b, int c) {
    if (rb->len >= MAX_RW) return;
    int off = rb->len * 5;
    rb->data[off] = lhs;
    rb->data[off + 1] = tag;
    rb->data[off + 2] = a;
    rb->data[off + 3] = b;
    rb->data[off + 4] = c;
    rb->len++;
}

static void match_local_rules(const EGraph *eg, int nid, RwBuf *rb) {
    int op = eg->n_op[nid];
    int c = eg->n_cls[nid];
    int a = eg->n_a[nid];
    int b = eg->n_b[nid];
    int ca = (op >= OP_ADD) ? eg->cval[a] : -1;
    int cb = (op >= OP_ADD && op != OP_NEG) ? eg->cval[b] : -1;

    /* Constant folding */
    if (op == OP_NEG && ca >= 0) {
        rw_push(rb, c, 1, OP_CONST, (65536 - ca) & 65535, -1);
    } else if (op >= OP_ADD && op != OP_NEG && ca >= 0 && cb >= 0) {
        int fv = -1;
        if (op == OP_ADD) fv = (ca + cb) & 65535;
        else if (op == OP_MUL) fv = (ca * cb) & 65535;
        else if (op == OP_SUB) fv = (ca - cb + 65536) & 65535;
        else if (op == OP_SHL) fv = (cb >= 0 && cb <= 15) ? ((ca << cb) & 65535) : 0;
        else if (op == OP_BAND) fv = ca & cb;
        if (fv >= 0) rw_push(rb, c, 1, OP_CONST, fv, -1);
    }

    /* Algebraic identities, annihilators, strength reduction */
    if (op == OP_ADD) {
        if (ca == 0) rw_push(rb, c, 0, b, -1, -1);
        if (cb == 0) rw_push(rb, c, 0, a, -1, -1);
        if (a == b) rw_push(rb, c, 82, a, 1, -1);
    } else if (op == OP_MUL) {
        if (ca == 0 || cb == 0) rw_push(rb, c, 1, OP_CONST, 0, -1);
        if (ca == 1) rw_push(rb, c, 0, b, -1, -1);
        if (cb == 1) rw_push(rb, c, 0, a, -1, -1);
        if (ca == 2) rw_push(rb, c, 82, b, 1, -1);
        else if (ca == 4) rw_push(rb, c, 82, b, 2, -1);
        else if (ca == 8) rw_push(rb, c, 82, b, 3, -1);
        if (cb == 2) rw_push(rb, c, 82, a, 1, -1);
        else if (cb == 4) rw_push(rb, c, 82, a, 2, -1);
        else if (cb == 8) rw_push(rb, c, 82, a, 3, -1);
    } else if (op == OP_SUB) {
        if (cb == 0) rw_push(rb, c, 0, a, -1, -1);
        if (a == b) rw_push(rb, c, 1, OP_CONST, 0, -1);
        rw_push(rb, c, 84, a, b, -1);
    } else if (op == OP_SHL) {
        if (cb == 0) rw_push(rb, c, 0, a, -1, -1);
        if (cb == 1) rw_push(rb, c, 83, a, 2, -1);
        else if (cb == 2) rw_push(rb, c, 83, a, 4, -1);
        else if (cb == 3) rw_push(rb, c, 83, a, 8, -1);
    } else if (op == OP_BAND) {
        if (ca == 0 || cb == 0) rw_push(rb, c, 1, OP_CONST, 0, -1);
        if (a == b) rw_push(rb, c, 0, a, -1, -1);
    }
}

static void match_nested_rules(const EGraph *eg, int nid, RwBuf *rb) {
    int op = eg->n_op[nid];
    int c = eg->n_cls[nid];
    int a = eg->n_a[nid];
    int b = eg->n_b[nid];

    if (op == OP_NEG) {
        for (int s = eg->cls_head[a]; s >= 0; s = eg->n_next[s]) {
            int sop = eg->n_op[s];
            if (sop == OP_NEG) rw_push(rb, c, 0, eg->n_a[s], -1, -1);
            else if (sop == OP_ADD) rw_push(rb, c, 81, eg->n_a[s], eg->n_b[s], -1);
            else if (sop == OP_MUL) rw_push(rb, c, 85, eg->n_a[s], eg->n_b[s], -1);
        }
        return;
    }

    if (op == OP_SHL) {
        int cb = eg->cval[b];
        if (cb >= 0 && cb <= 7) {
            for (int s = eg->cls_head[a]; s >= 0; s = eg->n_next[s]) {
                if (eg->n_op[s] == OP_SHL) {
                    int c1 = eg->cval[eg->n_b[s]];
                    if (c1 >= 0 && c1 <= 7 && c1 + cb <= 15) {
                        rw_push(rb, c, 82, eg->n_a[s], c1 + cb, -1);
                    }
                }
            }
        }
        return;
    }

    /* AC reassociation: (x op y) op z -> x op (y op z) and y op (x op z) */
    if (op_is_ac(op)) {
        int tag = 10 + op * 8 + op;
        for (int side = 0; side < 2; side++) {
            int ch = (side == 0) ? a : b;
            int oth = (side == 0) ? b : a;
            int lim = 0;
            for (int s = eg->cls_head[ch]; s >= 0 && lim < 6; s = eg->n_next[s]) {
                if (eg->n_op[s] == op) {
                    int x = eg->n_a[s];
                    int y = eg->n_b[s];
                    rw_push(rb, c, tag, x, y, oth);
                    if (x != y) rw_push(rb, c, tag, y, x, oth);
                    lim++;
                }
            }
        }
    }

    /* ADD with NEG: x + (-x) -> 0, x + (-y) -> x - y; and factoring (x*y) + (x*z) -> x*(y+z) */
    if (op == OP_ADD) {
        for (int side = 0; side < 2; side++) {
            int ch = (side == 0) ? a : b;
            int oth = (side == 0) ? b : a;
            for (int s = eg->cls_head[ch]; s >= 0; s = eg->n_next[s]) {
                if (eg->n_op[s] == OP_NEG) {
                    int y = eg->n_a[s];
                    if (y == oth) rw_push(rb, c, 1, OP_CONST, 0, -1);
                    else rw_push(rb, c, 1, OP_SUB, oth, y);
                }
            }
        }
        int la = 0;
        for (int sa = eg->cls_head[a]; sa >= 0 && la < 6; sa = eg->n_next[sa]) {
            if (eg->n_op[sa] != OP_MUL) continue;
            la++;
            int xa = eg->n_a[sa], ya = eg->n_b[sa];
            int lb = 0;
            for (int sb = eg->cls_head[b]; sb >= 0 && lb < 6; sb = eg->n_next[sb]) {
                if (eg->n_op[sb] != OP_MUL) continue;
                lb++;
                int xb = eg->n_a[sb], yb = eg->n_b[sb];
                int ftag = 10 + OP_MUL * 8 + OP_ADD;
                if (xa == xb) rw_push(rb, c, ftag, xa, ya, yb);
                else if (xa == yb) rw_push(rb, c, ftag, xa, ya, xb);
                else if (ya == xb) rw_push(rb, c, ftag, ya, xa, yb);
                else if (ya == yb) rw_push(rb, c, ftag, ya, xa, xb);
            }
        }
    }

    /* Distributivity: x * (y + z) -> (x * y) + (x * z) */
    if (op == OP_MUL) {
        for (int side = 0; side < 2; side++) {
            int ch = (side == 0) ? a : b;
            int oth = (side == 0) ? b : a;
            int lim = 0;
            for (int s = eg->cls_head[ch]; s >= 0 && lim < 4; s = eg->n_next[s]) {
                if (eg->n_op[s] == OP_ADD) {
                    rw_push(rb, c, 80, oth, eg->n_a[s], eg->n_b[s]);
                    lim++;
                }
            }
        }
    }
}

static int apply_rewrites(EGraph *eg, const RwBuf *rb) {
    int applied = 0;
    for (int i = 0; i < rb->len; i++) {
        int off = i * 5;
        int lhs = rb->data[off];
        int tag = rb->data[off + 1];
        int a = rb->data[off + 2];
        int b = rb->data[off + 3];
        int c = rb->data[off + 4];
        int rhs = -1;
        if (tag == 0) {
            rhs = a;
        } else if (tag == 1) {
            rhs = eg_add_node(eg, a, b, c);
        } else if (tag >= 10 && tag < 74) {
            int op1 = (tag - 10) / 8;
            int op2 = (tag - 10) % 8;
            int t = eg_add_node(eg, op2, b, c);
            if (t >= 0) rhs = eg_add_node(eg, op1, a, t);
        } else if (tag == 80) {
            int t1 = eg_add_node(eg, OP_MUL, a, b);
            int t2 = eg_add_node(eg, OP_MUL, a, c);
            if (t1 >= 0 && t2 >= 0) rhs = eg_add_node(eg, OP_ADD, t1, t2);
        } else if (tag == 81) {
            int t1 = eg_add_node(eg, OP_NEG, a, -1);
            int t2 = eg_add_node(eg, OP_NEG, b, -1);
            if (t1 >= 0 && t2 >= 0) rhs = eg_add_node(eg, OP_ADD, t1, t2);
        } else if (tag == 82) {
            int tc = eg_add_node(eg, OP_CONST, b, -1);
            if (tc >= 0) rhs = eg_add_node(eg, OP_SHL, a, tc);
        } else if (tag == 83) {
            int tc = eg_add_node(eg, OP_CONST, b, -1);
            if (tc >= 0) rhs = eg_add_node(eg, OP_MUL, a, tc);
        } else if (tag == 84) {
            int tn = eg_add_node(eg, OP_NEG, b, -1);
            if (tn >= 0) rhs = eg_add_node(eg, OP_ADD, a, tn);
        } else if (tag == 85) {
            int tn = eg_add_node(eg, OP_NEG, a, -1);
            if (tn >= 0) rhs = eg_add_node(eg, OP_MUL, tn, b);
        }
        if (rhs >= 0) {
            if (uf_union(eg, lhs, rhs)) applied++;
        }
    }
    return applied;
}

static int gen_expr(EGraph *eg, int64_t seed0) {
    int pool[32];
    int n_pool = 0;
    int64_t s = seed0;
    for (int i = 0; i < 6; i++) {
        pool[n_pool++] = eg_add_node(eg, OP_VAR, i, -1);
    }
    const int consts[6] = {0, 1, 2, 3, 4, 8};
    for (int i = 0; i < 6; i++) {
        pool[n_pool++] = eg_add_node(eg, OP_CONST, consts[i], -1);
    }
    for (int step = 0; step < 18; step++) {
        int64_t s0 = lcg_next(s);
        int64_t s1 = lcg_next(s0);
        int64_t s2 = lcg_next(s1);
        int r0 = (int)((s0 >> 16) & 1023);
        int r1 = (int)((s1 >> 16) & 1023);
        int r2 = (int)((s2 >> 16) & 1023);
        int ia = pool[r1 % n_pool];
        int ib = pool[r2 % n_pool];
        int k = r0 % 10;
        int nc;
        if (k < 3) nc = eg_add_node(eg, OP_ADD, ia, ib);
        else if (k < 6) nc = eg_add_node(eg, OP_MUL, ia, ib);
        else if (k == 6) nc = eg_add_node(eg, OP_SUB, ia, ib);
        else if (k == 7) nc = eg_add_node(eg, OP_SHL, ia, pool[6 + (r2 % 4)]);
        else if (k == 8) nc = eg_add_node(eg, OP_NEG, ia, -1);
        else nc = eg_add_node(eg, OP_BAND, ia, ib);
        pool[n_pool++] = nc;
        s = s2;
    }
    int r_left = eg_add_node(eg, OP_ADD, pool[n_pool - 1], pool[n_pool - 2]);
    int r_right = eg_add_node(eg, OP_MUL, pool[n_pool - 3], pool[8]);
    return eg_add_node(eg, OP_ADD, r_left, r_right);
}

static U64 extract_and_hash(const EGraph *eg, int root, U64 h, int *out_cost, int *out_iters) {
    int cost[MAX_CLS];
    int best[MAX_CLS];
    for (int i = 0; i < eg->n_cls_cnt; i++) {
        cost[i] = INF_COST;
        best[i] = -1;
    }
    int iters = 0;
    int changed = 1;
    while (changed && iters < eg->n_cls_cnt) {
        changed = 0;
        iters++;
        for (int nid = 0; nid < eg->n_nodes; nid++) {
            int op = eg->n_op[nid];
            if (op < 0) continue;
            int c = eg->n_cls[nid];
            int nc = INF_COST;
            if (op <= OP_VAR) {
                nc = op_cost(op);
            } else if (op == OP_NEG) {
                int ca = cost[eg->n_a[nid]];
                if (ca < INF_COST) nc = op_cost(op) + ca;
            } else {
                int ca = cost[eg->n_a[nid]];
                int cb = cost[eg->n_b[nid]];
                if (ca < INF_COST && cb < INF_COST) nc = op_cost(op) + ca + cb;
            }
            if (nc < cost[c] || (nc == cost[c] && nc < INF_COST && (best[c] < 0 || nid < best[c]))) {
                cost[c] = nc;
                best[c] = nid;
                changed = 1;
            }
        }
    }
    int rc = uf_find(eg, root);
    *out_cost = cost[rc];
    *out_iters = iters;

    int stk_c[64];
    int stk_d[64];
    int sp = 1;
    stk_c[0] = rc;
    stk_d[0] = 0;
    while (sp > 0) {
        sp--;
        int cur = stk_c[sp];
        int dep = stk_d[sp];
        int bn = best[cur];
        if (bn < 0 || dep > 24) {
            h = fnv_i64(h, -1);
            continue;
        }
        int op = eg->n_op[bn];
        h = fnv_i64(h, op * 131 + dep);
        if (op <= OP_VAR) {
            h = fnv_i64(h, eg->n_a[bn]);
        } else if (op == OP_NEG) {
            if (sp < 63) {
                stk_c[sp] = eg->n_a[bn];
                stk_d[sp] = dep + 1;
                sp++;
            }
        } else {
            if (sp < 62) {
                stk_c[sp] = eg->n_b[bn];
                stk_d[sp] = dep + 1;
                sp++;
                stk_c[sp] = eg->n_a[bn];
                stk_d[sp] = dep + 1;
                sp++;
            }
        }
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_exprs = scale * EXPRS_PER_SCALE;
    EGraph eg;
    RwBuf rb;
    U64 h = {3421674724u, 2216829733u};
    int64_t tot_nodes = 0;
    int64_t tot_unions = 0;
    int64_t tot_cong = 0;
    int64_t tot_rebuilds = 0;
    int64_t tot_matches = 0;
    int64_t tot_init_cost = 0;
    int64_t tot_opt_cost = 0;
    int64_t tot_ext_iters = 0;

    for (int ei = 0; ei < n_exprs; ei++) {
        eg_init(&eg);
        int64_t seed = (135792468LL + (int64_t)ei * 2654435761LL) & 2147483647LL;
        int root = gen_expr(&eg, seed);
        eg_rebuild(&eg);
        int init_cost = 0, dummy_it = 0;
        extract_and_hash(&eg, root, h, &init_cost, &dummy_it);

        for (int it = 0; it < MAX_ITERS; it++) {
            rb.len = 0;
            for (int nid = 0; nid < eg.n_nodes; nid++) {
                if (eg.n_op[nid] < 0) continue;
                match_local_rules(&eg, nid, &rb);
                match_nested_rules(&eg, nid, &rb);
            }
            tot_matches += rb.len;
            int prev_nodes = eg.n_nodes;
            int prev_unions = eg.unions;
            apply_rewrites(&eg, &rb);
            eg_rebuild(&eg);
            if (eg.n_nodes == prev_nodes && eg.unions == prev_unions) break;
            if (eg.n_nodes >= MAX_NODES - 32) break;
        }

        int opt_cost = 0, ext_it = 0;
        h = extract_and_hash(&eg, root, h, &opt_cost, &ext_it);
        h = fnv_i64(fnv_i64(h, opt_cost), eg.live_nodes);
        tot_nodes += eg.live_nodes;
        tot_unions += eg.unions;
        tot_cong += eg.cong_merges;
        tot_rebuilds += eg.rebuilds;
        tot_init_cost += init_cost;
        tot_opt_cost += opt_cost;
        tot_ext_iters += ext_it;
    }

    printf("compiler_egraph_eqsat_ac scale=%d exprs=%d max_iters=%d\n", scale, n_exprs, MAX_ITERS);
    printf("egraph live_nodes=%lld unions=%lld cong_merges=%lld rebuilds=%lld matches=%lld\n",
           (long long)tot_nodes, (long long)tot_unions, (long long)tot_cong,
           (long long)tot_rebuilds, (long long)tot_matches);
    printf("extract init_cost=%lld opt_cost=%lld saved=%lld ext_iters=%lld fnv64=%08x%08x\n",
           (long long)tot_init_cost, (long long)tot_opt_cost,
           (long long)(tot_init_cost - tot_opt_cost), (long long)tot_ext_iters, h.hi, h.lo);
    return 0;
}
