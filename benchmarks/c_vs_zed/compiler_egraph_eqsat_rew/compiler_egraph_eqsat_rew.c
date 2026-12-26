/*
 * Deterministic Union-Find Congruence-Closure E-Graph Equality Saturation +
 * Cost-Model AST Extraction Benchmark (C99 Reference).
 *
 * Workload:
 *   For `48 * scale` deterministic arithmetic IR expressions:
 *   1. Build an initial expression DAG in a flat-array e-graph with canonical
 *      hashconsing (open-addressing table, commutative operand ordering) and
 *      per-e-class constant-folding analysis.
 *   2. Run up to 10 equality-saturation iterations:
 *      - E-match 24 algebraic, identity, cancellation, strength-reduction,
 *        associativity, and factoring/distributivity rewrite rules plus
 *        e-class constant folding into a flat pending-rewrite buffer.
 *      - Apply rewrites (interning new e-nodes and unioning equivalent classes
 *        with union-by-smallest-ID + two-pass path compression).
 *      - Run fixed-point congruence-closure rebuilding (re-canonicalizing live
 *        e-nodes, rebuilding the hashcons table, deduplicating congruent nodes,
 *        and propagating congruence merges until fixpoint).
 *   3. Run fixed-point bottom-up cost-model AST extraction and pre-order AST
 *      traversal, folding all outputs into a 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    OP_CONST = 0,
    OP_VAR   = 1,
    OP_ADD   = 2,
    OP_SUB   = 3,
    OP_MUL   = 4,
    OP_SHL   = 5,
    OP_SHR   = 6,
    OP_DIV   = 7,
    OP_NEG   = 8,
    OP_SQR   = 9
};

enum {
    MAX_CLASSES   = 1024,
    MAX_NODES     = 2048,
    HASH_SIZE     = 4096,
    HASH_MASK     = 4095,
    MAX_RW        = 1024,
    MAX_ITERS     = 10,
    MAX_EXT_ITERS = 64,
    NODE_CAP      = 1984,
    CONST_BOUND   = 1000000,
    INF_COST      = 1000000000
};

/* Rewrite action tags */
enum {
    RW_UNION_CLASS = 0,  /* union(lhs_class, a) */
    RW_ADD_NODE    = 1,  /* add_node(op=a, c0=b, c1=c) then union(lhs_class, res) */
    RW_ADD_NESTED  = 2   /* inner = add_node(op=a, c0=b, c1=c); outer = add_node(op=|d|, ...); union */
};

typedef struct {
    int64_t parent[MAX_CLASSES];
    int64_t has_const[MAX_CLASSES];
    int64_t const_val[MAX_CLASSES];
    /* nodes[id*5 + 0..4]: op (-1=dead), a, b, ec, next_in_class */
    int64_t nodes[MAX_NODES * 5];
    int64_t cls_head[MAX_CLASSES];
    int64_t ht[HASH_SIZE];
    /* stats[0..9]: n_classes, n_nodes, live_nodes, unions, cong_merges,
       rebuilds, const_folds, rw_matched, rw_applied, hash_probes */
    int64_t st[10];
} EGraph;

typedef struct {
    /* 7 ints per entry: lhs, tag, a, b, c, d, e */
    int64_t data[MAX_RW * 7];
    int64_t len;
} RwBuf;

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t op_cost(int64_t op) {
    if (op == OP_CONST || op == OP_VAR || op == OP_SHL || op == OP_SHR || op == OP_NEG) {
        return 1;
    }
    if (op == OP_ADD || op == OP_SUB) {
        return 2;
    }
    if (op == OP_SQR) {
        return 4;
    }
    if (op == OP_MUL) {
        return 6;
    }
    return 18; /* OP_DIV */
}

static int64_t is_comm(int64_t op) {
    return (op == OP_ADD || op == OP_MUL) ? 1 : 0;
}

static int64_t is_binary(int64_t op) {
    return (op >= OP_ADD && op <= OP_DIV) ? 1 : 0;
}

static int64_t is_unary(int64_t op) {
    return (op == OP_NEG || op == OP_SQR) ? 1 : 0;
}

static int64_t pow2_shift(int64_t v) {
    if (v == 2) return 1;
    if (v == 4) return 2;
    if (v == 8) return 3;
    if (v == 16) return 4;
    return -1;
}

static int64_t i64_abs(int64_t x) {
    return x < 0 ? -x : x;
}

static int64_t node_hash(int64_t op, int64_t a, int64_t b) {
    int64_t h = (op * 2654435761LL)
        ^ (((a + 104729LL) & 2147483647LL) * 40503LL)
        ^ (((b + 65521LL) & 2147483647LL) * 1315423911LL);
    h = (h ^ (h >> 16)) & HASH_MASK;
    return h;
}

static void eg_init(EGraph *eg) {
    for (int i = 0; i < MAX_CLASSES; i++) {
        eg->parent[i] = i;
        eg->has_const[i] = 0;
        eg->const_val[i] = 0;
        eg->cls_head[i] = -1;
    }
    for (int i = 0; i < MAX_NODES * 5; i++) {
        eg->nodes[i] = -1;
    }
    for (int i = 0; i < HASH_SIZE; i++) {
        eg->ht[i] = -1;
    }
    for (int i = 0; i < 10; i++) {
        eg->st[i] = 0;
    }
}

static int64_t uf_find_ro(const EGraph *eg, int64_t x) {
    int64_t r = x;
    while (eg->parent[r] != r) {
        r = eg->parent[r];
    }
    return r;
}

static int64_t uf_find(EGraph *eg, int64_t x) {
    int64_t r = x;
    while (eg->parent[r] != r) {
        r = eg->parent[r];
    }
    int64_t cur = x;
    while (eg->parent[cur] != r) {
        int64_t nxt = eg->parent[cur];
        eg->parent[cur] = r;
        cur = nxt;
    }
    return r;
}

static int64_t uf_union(EGraph *eg, int64_t x, int64_t y) {
    int64_t rx = uf_find(eg, x);
    int64_t ry = uf_find(eg, y);
    if (rx == ry) {
        return rx;
    }
    int64_t keep = rx < ry ? rx : ry;
    int64_t drop = rx < ry ? ry : rx;
    eg->parent[drop] = keep;
    if (eg->has_const[keep] == 0 && eg->has_const[drop] != 0) {
        eg->has_const[keep] = 1;
        eg->const_val[keep] = eg->const_val[drop];
    }
    eg->st[3] += 1;
    return keep;
}

static int64_t eg_ht_lookup(EGraph *eg, int64_t op, int64_t a, int64_t b) {
    int64_t slot = node_hash(op, a, b);
    for (int probe = 0; probe < HASH_SIZE; probe++) {
        eg->st[9] += 1;
        int64_t nid = eg->ht[slot];
        if (nid < 0) {
            return -1;
        }
        int64_t o = nid * 5;
        if (eg->nodes[o] == op && eg->nodes[o + 1] == a && eg->nodes[o + 2] == b) {
            return nid;
        }
        slot = (slot + 1) & HASH_MASK;
    }
    return -1;
}

static void eg_ht_insert(EGraph *eg, int64_t nid, int64_t op, int64_t a, int64_t b) {
    int64_t slot = node_hash(op, a, b);
    for (int probe = 0; probe < HASH_SIZE; probe++) {
        eg->st[9] += 1;
        if (eg->ht[slot] < 0) {
            eg->ht[slot] = nid;
            return;
        }
        slot = (slot + 1) & HASH_MASK;
    }
}

static int64_t eg_add_node(EGraph *eg, int64_t op, int64_t a0, int64_t b0) {
    int64_t a = a0;
    int64_t b = b0;
    if (is_binary(op)) {
        a = uf_find(eg, a);
        b = uf_find(eg, b);
        if (is_comm(op) && a > b) {
            int64_t t = a;
            a = b;
            b = t;
        }
    } else if (is_unary(op)) {
        a = uf_find(eg, a);
        b = -1;
    } else {
        b = -1;
    }

    int64_t existing = eg_ht_lookup(eg, op, a, b);
    if (existing >= 0) {
        return uf_find(eg, eg->nodes[existing * 5 + 3]);
    }
    if (eg->st[1] >= MAX_NODES || eg->st[0] >= MAX_CLASSES) {
        return -1;
    }
    int64_t nid = eg->st[1];
    int64_t cid = eg->st[0];
    eg->st[1] = nid + 1;
    eg->st[0] = cid + 1;
    eg->st[2] += 1;

    int64_t o = nid * 5;
    eg->nodes[o + 0] = op;
    eg->nodes[o + 1] = a;
    eg->nodes[o + 2] = b;
    eg->nodes[o + 3] = cid;
    eg->nodes[o + 4] = -1;

    eg->parent[cid] = cid;
    eg->cls_head[cid] = nid;
    if (op == OP_CONST) {
        eg->has_const[cid] = 1;
        eg->const_val[cid] = a;
    }
    eg_ht_insert(eg, nid, op, a, b);
    return cid;
}

static void eg_rebuild(EGraph *eg) {
    int64_t changed = 1;
    while (changed != 0) {
        changed = 0;
        eg->st[5] += 1;

        for (int i = 0; i < HASH_SIZE; i++) {
            eg->ht[i] = -1;
        }
        int64_t n_cls = eg->st[0];
        for (int i = 0; i < n_cls; i++) {
            eg->cls_head[i] = -1;
        }

        int64_t n_nodes = eg->st[1];
        for (int64_t nid = 0; nid < n_nodes; nid++) {
            int64_t o = nid * 5;
            int64_t op = eg->nodes[o];
            if (op < 0) {
                continue;
            }
            int64_t a = eg->nodes[o + 1];
            int64_t b = eg->nodes[o + 2];
            int64_t ec = uf_find(eg, eg->nodes[o + 3]);
            if (is_binary(op)) {
                a = uf_find(eg, a);
                b = uf_find(eg, b);
                if (is_comm(op) && a > b) {
                    int64_t t = a;
                    a = b;
                    b = t;
                }
            } else if (is_unary(op)) {
                a = uf_find(eg, a);
                b = -1;
            } else {
                b = -1;
            }
            eg->nodes[o + 1] = a;
            eg->nodes[o + 2] = b;
            eg->nodes[o + 3] = ec;

            int64_t prev = eg_ht_lookup(eg, op, a, b);
            if (prev >= 0) {
                int64_t pec = uf_find(eg, eg->nodes[prev * 5 + 3]);
                eg->nodes[o] = -1;
                eg->nodes[o + 4] = -1;
                eg->st[2] -= 1;
                if (pec != ec) {
                    uf_union(eg, pec, ec);
                    eg->st[4] += 1;
                    changed = 1;
                }
            } else {
                eg_ht_insert(eg, nid, op, a, b);
                eg->nodes[o + 4] = eg->cls_head[ec];
                eg->cls_head[ec] = nid;
            }
        }
    }

    int64_t n_cls = eg->st[0];
    for (int i = 0; i < n_cls; i++) {
        eg->cls_head[i] = -1;
    }
    int64_t n_nodes = eg->st[1];
    for (int64_t nid = 0; nid < n_nodes; nid++) {
        int64_t o = nid * 5;
        if (eg->nodes[o] < 0) {
            continue;
        }
        int64_t ec = uf_find(eg, eg->nodes[o + 3]);
        eg->nodes[o + 3] = ec;
        eg->nodes[o + 4] = eg->cls_head[ec];
        eg->cls_head[ec] = nid;
    }
}

static void rw_push(RwBuf *rb, int64_t lhs, int64_t tag, int64_t a, int64_t b, int64_t c, int64_t d, int64_t e) {
    if (rb->len >= MAX_RW) {
        return;
    }
    int64_t o = rb->len * 7;
    rb->data[o + 0] = lhs;
    rb->data[o + 1] = tag;
    rb->data[o + 2] = a;
    rb->data[o + 3] = b;
    rb->data[o + 4] = c;
    rb->data[o + 5] = d;
    rb->data[o + 6] = e;
    rb->len += 1;
}

static void match_node_local(const EGraph *eg, int64_t nid, RwBuf *rb) {
    int64_t o = nid * 5;
    int64_t op = eg->nodes[o];
    if (op <= OP_VAR) {
        return;
    }
    int64_t a = eg->nodes[o + 1];
    int64_t b = eg->nodes[o + 2];
    int64_t ec = eg->nodes[o + 3];

    int64_t ha = eg->has_const[a];
    int64_t va = eg->const_val[a];
    int64_t hb = (b >= 0) ? eg->has_const[b] : 0;
    int64_t vb = (b >= 0) ? eg->const_val[b] : 0;

    if (is_unary(op) && ha != 0) {
        int64_t fv = (op == OP_NEG) ? -va : (va * va);
        if (i64_abs(fv) <= CONST_BOUND && eg->has_const[ec] == 0) {
            rw_push(rb, ec, RW_ADD_NODE, OP_CONST, fv, -1, 1, 0);
        }
    } else if (is_binary(op) && ha != 0 && hb != 0 && eg->has_const[ec] == 0) {
        int64_t ok = 0;
        int64_t fv = 0;
        if (op == OP_ADD) {
            fv = va + vb;
            ok = 1;
        } else if (op == OP_SUB) {
            fv = va - vb;
            ok = 1;
        } else if (op == OP_MUL) {
            if (i64_abs(va) <= 1000 && i64_abs(vb) <= 1000) {
                fv = va * vb;
                ok = 1;
            }
        } else if (op == OP_SHL) {
            if (vb >= 0 && vb <= 12 && i64_abs(va) <= 200) {
                fv = va * (1LL << vb);
                ok = 1;
            }
        } else if (op == OP_SHR) {
            if (vb >= 0 && vb <= 15 && va >= 0) {
                fv = va >> vb;
                ok = 1;
            }
        } else if (op == OP_DIV) {
            if (vb > 0 && va >= 0) {
                fv = va / vb;
                ok = 1;
            }
        }
        if (ok != 0 && i64_abs(fv) <= CONST_BOUND) {
            rw_push(rb, ec, RW_ADD_NODE, OP_CONST, fv, -1, 1, 0);
        }
    }

    if (op == OP_ADD) {
        if (ha != 0 && va == 0) rw_push(rb, ec, RW_UNION_CLASS, b, 0, 0, 0, 0);
        if (hb != 0 && vb == 0) rw_push(rb, ec, RW_UNION_CLASS, a, 0, 0, 0, 0);
        if (a == b) {
            rw_push(rb, ec, RW_ADD_NESTED, OP_CONST, 1, -1, OP_SHL, a);
        }
    } else if (op == OP_SUB) {
        if (hb != 0 && vb == 0) rw_push(rb, ec, RW_UNION_CLASS, a, 0, 0, 0, 0);
        if (a == b) rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 0, -1, 0, 0);
        if (ha != 0 && va == 0) rw_push(rb, ec, RW_ADD_NODE, OP_NEG, b, -1, 0, 0);
    } else if (op == OP_MUL) {
        if ((ha != 0 && va == 0) || (hb != 0 && vb == 0)) {
            rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 0, -1, 0, 0);
        }
        if (ha != 0 && va == 1) rw_push(rb, ec, RW_UNION_CLASS, b, 0, 0, 0, 0);
        if (hb != 0 && vb == 1) rw_push(rb, ec, RW_UNION_CLASS, a, 0, 0, 0, 0);
        if (ha != 0 && va == -1) rw_push(rb, ec, RW_ADD_NODE, OP_NEG, b, -1, 0, 0);
        if (hb != 0 && vb == -1) rw_push(rb, ec, RW_ADD_NODE, OP_NEG, a, -1, 0, 0);
        if (a == b) {
            rw_push(rb, ec, RW_ADD_NODE, OP_SQR, a, -1, 0, 0);
        }
        if (hb != 0) {
            int64_t sh = pow2_shift(vb);
            if (sh > 0) {
                rw_push(rb, ec, RW_ADD_NESTED, OP_CONST, sh, -1, OP_SHL, a);
            }
        }
        if (ha != 0) {
            int64_t sh = pow2_shift(va);
            if (sh > 0) {
                rw_push(rb, ec, RW_ADD_NESTED, OP_CONST, sh, -1, OP_SHL, b);
            }
        }
    } else if (op == OP_DIV) {
        if (hb != 0 && vb == 1) rw_push(rb, ec, RW_UNION_CLASS, a, 0, 0, 0, 0);
        if (ha != 0 && va == 0 && hb != 0 && vb > 0) {
            rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 0, -1, 0, 0);
        }
        if (a == b && hb != 0 && vb > 0) {
            rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 1, -1, 0, 0);
        }
        if (hb != 0) {
            int64_t sh = pow2_shift(vb);
            if (sh > 0) {
                rw_push(rb, ec, RW_ADD_NESTED, OP_CONST, sh, -1, OP_SHR, a);
            }
        }
    } else if (op == OP_SHL || op == OP_SHR) {
        if (hb != 0 && vb == 0) rw_push(rb, ec, RW_UNION_CLASS, a, 0, 0, 0, 0);
        if (ha != 0 && va == 0) rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 0, -1, 0, 0);
    }
}

static void match_node_nested(const EGraph *eg, int64_t nid, RwBuf *rb) {
    int64_t o = nid * 5;
    int64_t op = eg->nodes[o];
    if (op <= OP_VAR) {
        return;
    }
    int64_t a = eg->nodes[o + 1];
    int64_t b = eg->nodes[o + 2];
    int64_t ec = eg->nodes[o + 3];

    if (op == OP_NEG) {
        int64_t c = eg->cls_head[a];
        while (c >= 0) {
            int64_t co = c * 5;
            if (eg->nodes[co] == OP_NEG) {
                rw_push(rb, ec, RW_UNION_CLASS, eg->nodes[co + 1], 0, 0, 0, 0);
            }
            c = eg->nodes[co + 4];
        }
        return;
    }

    if (op == OP_ADD) {
        int64_t ca = eg->cls_head[a];
        while (ca >= 0) {
            int64_t co = ca * 5;
            int64_t cop = eg->nodes[co];
            int64_t x = eg->nodes[co + 1];
            int64_t y = eg->nodes[co + 2];
            if (cop == OP_ADD) {
                rw_push(rb, ec, RW_ADD_NESTED, OP_ADD, y, b, OP_ADD, x);
            } else if (cop == OP_SUB && y == b) {
                rw_push(rb, ec, RW_UNION_CLASS, x, 0, 0, 0, 0);
            } else if (cop == OP_NEG) {
                if (x == b) {
                    rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 0, -1, 0, 0);
                } else {
                    rw_push(rb, ec, RW_ADD_NODE, OP_SUB, b, x, 0, 0);
                }
            } else if (cop == OP_MUL) {
                int64_t cb = eg->cls_head[b];
                while (cb >= 0) {
                    int64_t bo = cb * 5;
                    if (eg->nodes[bo] == OP_MUL) {
                        int64_t u = eg->nodes[bo + 1];
                        int64_t v = eg->nodes[bo + 2];
                        if (x == u) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_ADD, y, v, OP_MUL, x);
                        } else if (x == v) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_ADD, y, u, OP_MUL, x);
                        } else if (y == u) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_ADD, x, v, OP_MUL, y);
                        } else if (y == v) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_ADD, x, u, OP_MUL, y);
                        }
                    }
                    cb = eg->nodes[bo + 4];
                }
            } else if (cop == OP_SHL) {
                int64_t cb = eg->cls_head[b];
                while (cb >= 0) {
                    int64_t bo = cb * 5;
                    if (eg->nodes[bo] == OP_SHL && eg->nodes[bo + 2] == y) {
                        int64_t u = eg->nodes[bo + 1];
                        rw_push(rb, ec, RW_ADD_NESTED, OP_ADD, x, u, -OP_SHL, y);
                    }
                    cb = eg->nodes[bo + 4];
                }
            }
            ca = eg->nodes[co + 4];
        }
        int64_t cb = eg->cls_head[b];
        while (cb >= 0) {
            int64_t bo = cb * 5;
            int64_t bop = eg->nodes[bo];
            int64_t x = eg->nodes[bo + 1];
            int64_t y = eg->nodes[bo + 2];
            if (bop == OP_SUB && y == a) {
                rw_push(rb, ec, RW_UNION_CLASS, x, 0, 0, 0, 0);
            } else if (bop == OP_NEG) {
                if (x == a) {
                    rw_push(rb, ec, RW_ADD_NODE, OP_CONST, 0, -1, 0, 0);
                } else {
                    rw_push(rb, ec, RW_ADD_NODE, OP_SUB, a, x, 0, 0);
                }
            }
            cb = eg->nodes[bo + 4];
        }
    } else if (op == OP_SUB) {
        int64_t ca = eg->cls_head[a];
        while (ca >= 0) {
            int64_t co = ca * 5;
            int64_t cop = eg->nodes[co];
            int64_t x = eg->nodes[co + 1];
            int64_t y = eg->nodes[co + 2];
            if (cop == OP_ADD) {
                if (y == b) rw_push(rb, ec, RW_UNION_CLASS, x, 0, 0, 0, 0);
                if (x == b) rw_push(rb, ec, RW_UNION_CLASS, y, 0, 0, 0, 0);
            } else if (cop == OP_MUL) {
                int64_t cb = eg->cls_head[b];
                while (cb >= 0) {
                    int64_t bo = cb * 5;
                    if (eg->nodes[bo] == OP_MUL) {
                        int64_t u = eg->nodes[bo + 1];
                        int64_t v = eg->nodes[bo + 2];
                        if (x == u) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_SUB, y, v, OP_MUL, x);
                        } else if (x == v) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_SUB, y, u, OP_MUL, x);
                        } else if (y == u) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_SUB, x, v, OP_MUL, y);
                        } else if (y == v) {
                            rw_push(rb, ec, RW_ADD_NESTED, OP_SUB, x, u, OP_MUL, y);
                        }
                    }
                    cb = eg->nodes[bo + 4];
                }
            }
            ca = eg->nodes[co + 4];
        }
        int64_t cb = eg->cls_head[b];
        while (cb >= 0) {
            int64_t bo = cb * 5;
            if (eg->nodes[bo] == OP_NEG) {
                rw_push(rb, ec, RW_ADD_NODE, OP_ADD, a, eg->nodes[bo + 1], 0, 0);
            }
            cb = eg->nodes[bo + 4];
        }
    } else if (op == OP_MUL) {
        int64_t ca = eg->cls_head[a];
        while (ca >= 0) {
            int64_t co = ca * 5;
            if (eg->nodes[co] == OP_MUL) {
                int64_t x = eg->nodes[co + 1];
                int64_t y = eg->nodes[co + 2];
                rw_push(rb, ec, RW_ADD_NESTED, OP_MUL, y, b, OP_MUL, x);
            }
            ca = eg->nodes[co + 4];
        }
    } else if (op == OP_DIV) {
        if (eg->has_const[b] != 0 && eg->const_val[b] > 0) {
            int64_t ca = eg->cls_head[a];
            while (ca >= 0) {
                int64_t co = ca * 5;
                if (eg->nodes[co] == OP_MUL) {
                    int64_t x = eg->nodes[co + 1];
                    int64_t y = eg->nodes[co + 2];
                    if (y == b) rw_push(rb, ec, RW_UNION_CLASS, x, 0, 0, 0, 0);
                    if (x == b) rw_push(rb, ec, RW_UNION_CLASS, y, 0, 0, 0, 0);
                }
                ca = eg->nodes[co + 4];
            }
        }
    } else if (op == OP_SHL || op == OP_SHR) {
        if (eg->has_const[b] != 0) {
            int64_t k2 = eg->const_val[b];
            if (k2 >= 0 && k2 <= 12) {
                int64_t ca = eg->cls_head[a];
                while (ca >= 0) {
                    int64_t co = ca * 5;
                    if (eg->nodes[co] == op) {
                        int64_t x = eg->nodes[co + 1];
                        int64_t c1 = eg->nodes[co + 2];
                        if (eg->has_const[c1] != 0) {
                            int64_t k1 = eg->const_val[c1];
                            if (k1 >= 0 && k1 + k2 <= 12) {
                                rw_push(rb, ec, RW_ADD_NESTED, OP_CONST, k1 + k2, -1, op, x);
                            }
                        }
                    } else if (op == OP_SHR && eg->nodes[co] == OP_SHL) {
                        int64_t x = eg->nodes[co + 1];
                        int64_t c1 = eg->nodes[co + 2];
                        if (c1 == b && k2 <= 8) {
                            rw_push(rb, ec, RW_UNION_CLASS, x, 0, 0, 0, 0);
                        }
                    }
                    ca = eg->nodes[co + 4];
                }
            }
        }
    }
}

static void apply_rewrites(EGraph *eg, const RwBuf *rb) {
    eg->st[7] += rb->len;
    for (int64_t i = 0; i < rb->len; i++) {
        int64_t o = i * 7;
        int64_t lhs = rb->data[o + 0];
        int64_t tag = rb->data[o + 1];
        int64_t a   = rb->data[o + 2];
        int64_t b   = rb->data[o + 3];
        int64_t c   = rb->data[o + 4];
        int64_t d   = rb->data[o + 5];
        int64_t e   = rb->data[o + 6];

        if (tag == RW_UNION_CLASS) {
            if (uf_find(eg, lhs) != uf_find(eg, a)) {
                uf_union(eg, lhs, a);
                eg->st[8] += 1;
            }
        } else if (tag == RW_ADD_NODE) {
            int64_t res = eg_add_node(eg, a, b, c);
            if (res >= 0 && uf_find(eg, lhs) != uf_find(eg, res)) {
                uf_union(eg, lhs, res);
                eg->st[8] += 1;
                if (d != 0) {
                    eg->st[6] += 1;
                }
            }
        } else if (tag == RW_ADD_NESTED) {
            int64_t inner = eg_add_node(eg, a, b, c);
            if (inner >= 0) {
                int64_t outer = -1;
                if (d < 0) {
                    outer = eg_add_node(eg, -d, inner, e);
                } else {
                    outer = eg_add_node(eg, d, e, inner);
                }
                if (outer >= 0 && uf_find(eg, lhs) != uf_find(eg, outer)) {
                    uf_union(eg, lhs, outer);
                    eg->st[8] += 1;
                }
            }
        }
    }
}

static int64_t gen_expr(EGraph *eg, int64_t seed) {
    int64_t s = seed;
    int64_t pool[40];
    int64_t plen = 0;

    for (int i = 0; i < 4; i++) {
        s = lcg_next(s);
        int64_t v = (s >> 8) & 7;
        pool[plen++] = eg_add_node(eg, OP_VAR, v, -1);
    }
    int64_t consts[4] = {0, 1, 2, 4};
    for (int i = 0; i < 4; i++) {
        s = lcg_next(s);
        int64_t cv = ((s >> 12) & 1) ? consts[i] : ((((s >> 8) & 3) + 1) * 2);
        pool[plen++] = eg_add_node(eg, OP_CONST, cv, -1);
    }

    for (int step = 0; step < 22; step++) {
        s = lcg_next(s);
        int64_t kind = (s >> 10) % 10;
        s = lcg_next(s);
        int64_t x = pool[(s >> 8) % plen];
        s = lcg_next(s);
        int64_t y = pool[(s >> 8) % plen];
        s = lcg_next(s);
        int64_t z = pool[(s >> 8) % plen];

        int64_t res = x;
        if (kind == 0) {
            int64_t m1 = eg_add_node(eg, OP_MUL, x, y);
            int64_t m2 = eg_add_node(eg, OP_MUL, x, z);
            res = eg_add_node(eg, OP_ADD, m1, m2);
        } else if (kind == 1) {
            int64_t p2 = 1LL << (((s >> 16) % 3) + 1);
            int64_t ck = eg_add_node(eg, OP_CONST, p2, -1);
            res = eg_add_node(eg, OP_MUL, x, ck);
        } else if (kind == 2) {
            int64_t p2 = 1LL << ((s >> 16) % 4);
            int64_t ck = eg_add_node(eg, OP_CONST, p2, -1);
            res = eg_add_node(eg, OP_DIV, x, ck);
        } else if (kind == 3) {
            int64_t a1 = eg_add_node(eg, OP_ADD, x, y);
            res = eg_add_node(eg, OP_SUB, a1, y);
        } else if (kind == 4) {
            int64_t n1 = eg_add_node(eg, OP_NEG, x, -1);
            res = eg_add_node(eg, OP_NEG, n1, -1);
        } else if (kind == 5) {
            int64_t k1 = eg_add_node(eg, OP_CONST, ((s >> 14) % 3) + 1, -1);
            int64_t k2 = eg_add_node(eg, OP_CONST, ((s >> 17) % 3) + 1, -1);
            int64_t s1 = eg_add_node(eg, OP_SHL, x, k1);
            res = eg_add_node(eg, OP_SHL, s1, k2);
        } else if (kind == 6) {
            res = eg_add_node(eg, OP_MUL, x, x);
        } else if (kind == 7) {
            int64_t ck = eg_add_node(eg, OP_CONST, ((s >> 15) % 5) + 2, -1);
            int64_t m1 = eg_add_node(eg, OP_MUL, x, ck);
            res = eg_add_node(eg, OP_DIV, m1, ck);
        } else if (kind == 8) {
            int64_t a1 = eg_add_node(eg, OP_ADD, x, y);
            res = eg_add_node(eg, OP_ADD, a1, z);
        } else {
            int64_t m1 = eg_add_node(eg, OP_MUL, x, y);
            int64_t m2 = eg_add_node(eg, OP_MUL, x, z);
            res = eg_add_node(eg, OP_SUB, m1, m2);
        }

        if (res >= 0 && plen < 40) {
            pool[plen++] = res;
        }
    }

    int64_t r0 = eg_add_node(eg, OP_ADD, pool[plen - 4], pool[plen - 3]);
    int64_t r1 = eg_add_node(eg, OP_SUB, pool[plen - 2], pool[plen - 1]);
    return eg_add_node(eg, OP_ADD, r0, r1);
}

typedef struct {
    int64_t cost;
    int64_t ext_iters;
    int64_t ast_nodes;
    int64_t ast_depth;
    uint64_t hash;
} ExtResult;

static ExtResult extract_and_hash(const EGraph *eg, int64_t root_in, uint64_t h_in) {
    int64_t best_cost[MAX_CLASSES];
    int64_t best_node[MAX_CLASSES];
    int64_t n_cls = eg->st[0];
    int64_t n_nodes = eg->st[1];

    for (int i = 0; i < n_cls; i++) {
        best_cost[i] = INF_COST;
        best_node[i] = -1;
    }

    int64_t iters = 0;
    for (int it = 0; it < MAX_EXT_ITERS; it++) {
        iters += 1;
        int64_t improved = 0;
        for (int64_t nid = 0; nid < n_nodes; nid++) {
            int64_t o = nid * 5;
            int64_t op = eg->nodes[o];
            if (op < 0) {
                continue;
            }
            int64_t ec = uf_find_ro(eg, eg->nodes[o + 3]);
            int64_t c = op_cost(op);
            if (is_binary(op)) {
                int64_t ca = best_cost[uf_find_ro(eg, eg->nodes[o + 1])];
                int64_t cb = best_cost[uf_find_ro(eg, eg->nodes[o + 2])];
                if (ca >= INF_COST || cb >= INF_COST) {
                    continue;
                }
                c += ca + cb;
            } else if (is_unary(op)) {
                int64_t ca = best_cost[uf_find_ro(eg, eg->nodes[o + 1])];
                if (ca >= INF_COST) {
                    continue;
                }
                c += ca;
            }
            if (c < best_cost[ec]) {
                best_cost[ec] = c;
                best_node[ec] = nid;
                improved = 1;
            }
        }
        if (improved == 0) {
            break;
        }
    }

    int64_t root = uf_find_ro(eg, root_in);
    int64_t stk_cls[256];
    int64_t stk_dep[256];
    int64_t sp = 0;
    stk_cls[sp] = root;
    stk_dep[sp] = 1;
    sp += 1;

    uint64_t h = h_in;
    int64_t ast_nodes = 0;
    int64_t max_depth = 0;
    while (sp > 0 && ast_nodes < 512) {
        sp -= 1;
        int64_t c = stk_cls[sp];
        int64_t d = stk_dep[sp];
        if (d > max_depth) {
            max_depth = d;
        }
        int64_t nid = best_node[c];
        if (nid < 0) {
            continue;
        }
        int64_t o = nid * 5;
        int64_t op = eg->nodes[o];
        int64_t a = eg->nodes[o + 1];
        int64_t b = eg->nodes[o + 2];
        ast_nodes += 1;
        h = fnv64_i64(h, op);
        if (op == OP_CONST || op == OP_VAR) {
            h = fnv64_i64(h, a);
        } else if (is_unary(op)) {
            if (sp < 255 && d < 48) {
                stk_cls[sp] = uf_find_ro(eg, a);
                stk_dep[sp] = d + 1;
                sp += 1;
            }
        } else if (is_binary(op)) {
            if (sp < 254 && d < 48) {
                stk_cls[sp] = uf_find_ro(eg, b);
                stk_dep[sp] = d + 1;
                sp += 1;
                stk_cls[sp] = uf_find_ro(eg, a);
                stk_dep[sp] = d + 1;
                sp += 1;
            }
        }
    }

    ExtResult r;
    r.cost = best_cost[root];
    r.ext_iters = iters;
    r.ast_nodes = ast_nodes;
    r.ast_depth = max_depth;
    r.hash = h;
    return r;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int64_t)v;
        }
    }
    int64_t n_exprs = 48 * scale;

    EGraph *eg = (EGraph *)calloc(1, sizeof(EGraph));
    RwBuf *rb = (RwBuf *)calloc(1, sizeof(RwBuf));
    if (!eg || !rb) {
        free(eg);
        free(rb);
        return 1;
    }

    uint64_t h = 14695981039346656037ULL;
    int64_t tot_live = 0;
    int64_t tot_unions = 0;
    int64_t tot_cong = 0;
    int64_t tot_rebuilds = 0;
    int64_t tot_cfolds = 0;
    int64_t tot_matched = 0;
    int64_t tot_applied = 0;
    int64_t tot_init_cost = 0;
    int64_t tot_opt_cost = 0;
    int64_t tot_ext_iters = 0;
    int64_t tot_ast_nodes = 0;

    for (int64_t ei = 0; ei < n_exprs; ei++) {
        eg_init(eg);
        int64_t seed = (135792468LL + ei * 2654435761LL) & 2147483647LL;
        int64_t root = gen_expr(eg, seed);
        eg_rebuild(eg);

        ExtResult init_ext = extract_and_hash(eg, root, h);
        tot_init_cost += init_ext.cost;

        for (int it = 0; it < MAX_ITERS; it++) {
            rb->len = 0;
            int64_t n_nodes = eg->st[1];
            for (int64_t nid = 0; nid < n_nodes; nid++) {
                if (eg->nodes[nid * 5] < 0) {
                    continue;
                }
                match_node_local(eg, nid, rb);
                match_node_nested(eg, nid, rb);
            }
            int64_t prev_nodes = eg->st[1];
            int64_t prev_unions = eg->st[3];
            apply_rewrites(eg, rb);
            eg_rebuild(eg);
            if ((eg->st[1] == prev_nodes && eg->st[3] == prev_unions) || eg->st[1] >= NODE_CAP) {
                break;
            }
        }

        ExtResult opt_ext = extract_and_hash(eg, root, h);
        h = fnv64_i64(fnv64_i64(opt_ext.hash, opt_ext.cost), eg->st[2]);

        tot_live += eg->st[2];
        tot_unions += eg->st[3];
        tot_cong += eg->st[4];
        tot_rebuilds += eg->st[5];
        tot_cfolds += eg->st[6];
        tot_matched += eg->st[7];
        tot_applied += eg->st[8];
        tot_opt_cost += opt_ext.cost;
        tot_ext_iters += opt_ext.ext_iters;
        tot_ast_nodes += opt_ext.ast_nodes;
    }

    printf("compiler_egraph_eqsat_rew scale=%lld exprs=%lld max_iters=%d\n",
           (long long)scale, (long long)n_exprs, MAX_ITERS);
    printf("egraph live_nodes=%lld unions=%lld cong_merges=%lld rebuilds=%lld const_folds=%lld matched=%lld applied=%lld\n",
           (long long)tot_live, (long long)tot_unions, (long long)tot_cong,
           (long long)tot_rebuilds, (long long)tot_cfolds,
           (long long)tot_matched, (long long)tot_applied);
    printf("extract init_cost=%lld opt_cost=%lld saved=%lld ext_iters=%lld ast_nodes=%lld fnv64=%016llx\n",
           (long long)tot_init_cost, (long long)tot_opt_cost,
           (long long)(tot_init_cost - tot_opt_cost),
           (long long)tot_ext_iters, (long long)tot_ast_nodes,
           (unsigned long long)h);

    free(eg);
    free(rb);
    return 0;
}
