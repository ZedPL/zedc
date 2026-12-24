/*
 * Flat-Arena First-Order Term Unification & Backtracking SLD Resolution Benchmark (C99 Reference).
 *
 * Implements Robinson first-order term unification with iterative occurs-check, a trailing undo
 * stack, and an iterative choice-point SLD resolution engine with persistent goal-continuation
 * frames inside a single flat 32768-slot int64 arena. Solves N * 32 deterministic logic puzzles
 * spanning append 3-way splits (with indirect 2-hop occurs-check traps), naive/accumulator list
 * reverse & palindrome prefixes, 8-node graph 3-coloring (SAT and K4 UNSAT), and 5/6-Queens via
 * Peano-indexed Horn clauses.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MEM_SIZE = 32768,
    HEAP_OFF = 0,
    HEAP_CAP = 4096,
    GHEAP_OFF = 16384,
    GHEAP_CAP = 2048,
    TRAIL_OFF = 26624,
    TRAIL_CAP = 2048,
    USTK_OFF = 28672,
    USTK_CAP = 512,
    OSTK_OFF = 29696,
    OSTK_CAP = 512,
    CP_OFF = 30208,
    CP_CAP = 256,
    REG_OFF = 32256
};

enum {
    TAG_VAR = 0,
    TAG_ATOM = 1,
    TAG_UNARY = 2,
    TAG_CONS = 3
};

enum {
    FUN_CONS = 1,
    FUN_EDGE = 2,
    FUN_S = 1
};

enum {
    PRED_UNIFY = 1,
    PRED_APPEND = 2,
    PRED_NREV = 3,
    PRED_REV_ACC = 4,
    PRED_COLOR = 5,
    PRED_DIFF = 6,
    PRED_COLOR_EDGES = 7,
    PRED_SELECT = 8,
    PRED_SAFE = 9,
    PRED_NO_ATTACK = 10,
    PRED_QUEENS = 11,
    PRED_OCCURS_CYCLE = 12
};

enum {
    R_HP = 0,
    R_TSP = 1,
    R_GHP = 2,
    R_GOAL = 3,
    R_CSP = 4,
    R_UNIF = 5,
    R_BINDS = 6,
    R_OCC_CHK = 7,
    R_OCC_REJ = 8,
    R_RES_STEPS = 9,
    R_BT = 10,
    R_SOLS = 11,
    R_H_HI = 12,
    R_H_LO = 13,
    R_QVAR = 14,
    R_MAX_SOL = 15,
    R_PEAK_HP = 16
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t U24_MASK = 16777215LL;
static const int64_t FNV64_OFF_HI = 3421674724LL;
static const int64_t FNV64_OFF_LO = 2216829733LL;

static inline int64_t gr(const int64_t *m, int r) { return m[REG_OFF + r]; }
static inline void sr(int64_t *m, int r, int64_t v) { m[REG_OFF + r] = v; }

static void fnv64_byte(int64_t *m, int64_t b) {
    int64_t hi = gr(m, R_H_HI);
    int64_t lo = gr(m, R_H_LO);
    int64_t xlo = lo ^ (b & 255LL);
    int64_t prod = xlo * 435LL;
    int64_t carry = prod >> 32;
    int64_t sh_hi = (xlo & U24_MASK) * 256LL;
    sr(m, R_H_HI, (hi * 435LL + carry + sh_hi) & U32_MASK);
    sr(m, R_H_LO, prod & U32_MASK);
}

static void fnv64_u32(int64_t *m, int64_t v) {
    fnv64_byte(m, v & 255LL);
    fnv64_byte(m, (v >> 8) & 255LL);
    fnv64_byte(m, (v >> 16) & 255LL);
    fnv64_byte(m, (v >> 24) & 255LL);
}

static int64_t alloc_node(int64_t *m, int64_t tag, int64_t a0, int64_t a1, int64_t a2) {
    int64_t hp = gr(m, R_HP);
    int64_t base = HEAP_OFF + hp * 4;
    m[base] = tag;
    m[base + 1] = a0;
    m[base + 2] = a1;
    m[base + 3] = a2;
    int64_t nhp = hp + 1;
    sr(m, R_HP, nhp);
    if (nhp > gr(m, R_PEAK_HP)) {
        sr(m, R_PEAK_HP, nhp);
    }
    return hp;
}

static int64_t mk_var(int64_t *m) { return alloc_node(m, TAG_VAR, -1, 0, 0); }
static int64_t mk_atom(int64_t *m, int64_t v) { return alloc_node(m, TAG_ATOM, v, 0, 0); }
static int64_t mk_unary(int64_t *m, int64_t f, int64_t x) { return alloc_node(m, TAG_UNARY, f, x, 0); }
static int64_t mk_bin(int64_t *m, int64_t f, int64_t x, int64_t y) { return alloc_node(m, TAG_CONS, f, x, y); }

static int64_t deref(const int64_t *m, int64_t idx) {
    while (idx >= 0) {
        int64_t base = HEAP_OFF + idx * 4;
        if (m[base] == TAG_VAR && m[base + 1] >= 0) {
            idx = m[base + 1];
        } else {
            break;
        }
    }
    return idx;
}

static int occurs_in(int64_t *m, int64_t var_idx, int64_t term_idx) {
    sr(m, R_OCC_CHK, gr(m, R_OCC_CHK) + 1);
    int64_t osp = 0;
    m[OSTK_OFF + osp] = term_idx;
    osp++;
    while (osp > 0) {
        osp--;
        int64_t cur = deref(m, m[OSTK_OFF + osp]);
        if (cur == var_idx) {
            sr(m, R_OCC_REJ, gr(m, R_OCC_REJ) + 1);
            return 1;
        }
        int64_t base = HEAP_OFF + cur * 4;
        int64_t tag = m[base];
        if (tag == TAG_UNARY) {
            m[OSTK_OFF + osp] = m[base + 2];
            osp++;
        } else if (tag == TAG_CONS) {
            m[OSTK_OFF + osp] = m[base + 3];
            osp++;
            m[OSTK_OFF + osp] = m[base + 2];
            osp++;
        }
    }
    return 0;
}

static void unwind_trail(int64_t *m, int64_t target_tsp) {
    int64_t tsp = gr(m, R_TSP);
    while (tsp > target_tsp) {
        tsp--;
        int64_t v = m[TRAIL_OFF + tsp];
        m[HEAP_OFF + v * 4 + 1] = -1;
    }
    sr(m, R_TSP, target_tsp);
}

static int unify(int64_t *m, int64_t t1, int64_t t2) {
    sr(m, R_UNIF, gr(m, R_UNIF) + 1);
    int64_t usp = 0;
    m[USTK_OFF] = t1;
    m[USTK_OFF + 1] = t2;
    usp = 1;
    while (usp > 0) {
        usp--;
        int64_t a = deref(m, m[USTK_OFF + usp * 2]);
        int64_t b = deref(m, m[USTK_OFF + usp * 2 + 1]);
        if (a == b) {
            continue;
        }
        int64_t ba = HEAP_OFF + a * 4;
        int64_t bb = HEAP_OFF + b * 4;
        int64_t ta = m[ba];
        int64_t tb = m[bb];
        if (ta == TAG_VAR) {
            if (occurs_in(m, a, b)) {
                return 0;
            }
            m[ba + 1] = b;
            int64_t tsp = gr(m, R_TSP);
            m[TRAIL_OFF + tsp] = a;
            sr(m, R_TSP, tsp + 1);
            sr(m, R_BINDS, gr(m, R_BINDS) + 1);
        } else if (tb == TAG_VAR) {
            if (occurs_in(m, b, a)) {
                return 0;
            }
            m[bb + 1] = a;
            int64_t tsp = gr(m, R_TSP);
            m[TRAIL_OFF + tsp] = b;
            sr(m, R_TSP, tsp + 1);
            sr(m, R_BINDS, gr(m, R_BINDS) + 1);
        } else {
            if (ta != tb || m[ba + 1] != m[bb + 1]) {
                return 0;
            }
            if (ta == TAG_UNARY) {
                m[USTK_OFF + usp * 2] = m[ba + 2];
                m[USTK_OFF + usp * 2 + 1] = m[bb + 2];
                usp++;
            } else if (ta == TAG_CONS) {
                m[USTK_OFF + usp * 2] = m[ba + 3];
                m[USTK_OFF + usp * 2 + 1] = m[bb + 3];
                usp++;
                m[USTK_OFF + usp * 2] = m[ba + 2];
                m[USTK_OFF + usp * 2 + 1] = m[bb + 2];
                usp++;
            }
        }
    }
    return 1;
}

static void push_goal(int64_t *m, int64_t pred, int64_t a0, int64_t a1, int64_t a2) {
    int64_t ghp = gr(m, R_GHP);
    int64_t base = GHEAP_OFF + ghp * 5;
    m[base] = pred;
    m[base + 1] = a0;
    m[base + 2] = a1;
    m[base + 3] = a2;
    m[base + 4] = gr(m, R_GOAL);
    sr(m, R_GHP, ghp + 1);
    sr(m, R_GOAL, ghp);
}

static void push_cp(int64_t *m, int64_t pred, int64_t a0, int64_t a1, int64_t a2,
                    int64_t next_cl, int64_t shp, int64_t stsp, int64_t sghp, int64_t sgoal) {
    int64_t csp = gr(m, R_CSP);
    int64_t base = CP_OFF + csp * 8;
    m[base] = pred * 64 + next_cl;
    m[base + 1] = a0;
    m[base + 2] = a1;
    m[base + 3] = a2;
    m[base + 4] = shp;
    m[base + 5] = stsp;
    m[base + 6] = sghp;
    m[base + 7] = sgoal;
    sr(m, R_CSP, csp + 1);
}

static int64_t clause_count(int64_t pred) {
    if (pred == PRED_UNIFY || pred == PRED_NO_ATTACK) return 1;
    if (pred == PRED_COLOR) return 3;
    if (pred == PRED_DIFF) return 6;
    return 2;
}

static int64_t peano_len(const int64_t *m, int64_t idx) {
    int64_t d = 0;
    int64_t cur = deref(m, idx);
    while (m[HEAP_OFF + cur * 4] == TAG_UNARY) {
        d++;
        cur = deref(m, m[HEAP_OFF + cur * 4 + 2]);
    }
    return d;
}

static int try_clause_basic(int64_t *m, int64_t pred, int64_t cl,
                            int64_t a0, int64_t a1, int64_t a2) {
    if (pred == PRED_UNIFY) {
        return unify(m, a0, a1);
    }
    if (pred == PRED_APPEND) {
        if (cl == 0) {
            int64_t nil_n = mk_atom(m, 0);
            return unify(m, a0, nil_n) && unify(m, a1, a2);
        }
        int64_t h = mk_var(m);
        int64_t t = mk_var(m);
        int64_t r = mk_var(m);
        int64_t c1 = mk_bin(m, FUN_CONS, h, t);
        int64_t c2 = mk_bin(m, FUN_CONS, h, r);
        if (!unify(m, a0, c1) || !unify(m, a2, c2)) return 0;
        push_goal(m, PRED_APPEND, t, a1, r);
        return 1;
    }
    if (pred == PRED_NREV) {
        if (cl == 0) {
            int64_t nil_n = mk_atom(m, 0);
            return unify(m, a0, nil_n) && unify(m, a1, nil_n);
        }
        int64_t h = mk_var(m);
        int64_t t = mk_var(m);
        int64_t rt = mk_var(m);
        int64_t nil_n = mk_atom(m, 0);
        int64_t c1 = mk_bin(m, FUN_CONS, h, t);
        int64_t hl = mk_bin(m, FUN_CONS, h, nil_n);
        if (!unify(m, a0, c1)) return 0;
        push_goal(m, PRED_APPEND, rt, hl, a1);
        push_goal(m, PRED_NREV, t, rt, -1);
        return 1;
    }
    if (pred == PRED_REV_ACC) {
        if (cl == 0) {
            int64_t nil_n = mk_atom(m, 0);
            return unify(m, a0, nil_n) && unify(m, a1, a2);
        }
        int64_t h = mk_var(m);
        int64_t t = mk_var(m);
        int64_t c1 = mk_bin(m, FUN_CONS, h, t);
        int64_t acc2 = mk_bin(m, FUN_CONS, h, a1);
        if (!unify(m, a0, c1)) return 0;
        push_goal(m, PRED_REV_ACC, t, acc2, a2);
        return 1;
    }
    if (pred == PRED_COLOR) {
        int64_t col = mk_atom(m, cl + 1);
        return unify(m, a0, col);
    }
    if (pred == PRED_DIFF) {
        int64_t c1 = (cl / 2) + 1;
        int64_t c2 = ((cl % 2) == 0) ? ((c1 == 1) ? 2 : 1) : ((c1 == 3) ? 2 : 3);
        int64_t n1 = mk_atom(m, c1);
        int64_t n2 = mk_atom(m, c2);
        return unify(m, a0, n1) && unify(m, a1, n2);
    }
    return 0;
}

static int try_clause_adv(int64_t *m, int64_t pred, int64_t cl,
                          int64_t a0, int64_t a1, int64_t a2) {
    if (pred == PRED_COLOR_EDGES) {
        if (cl == 0) {
            int64_t nil_n = mk_atom(m, 0);
            return unify(m, a0, nil_n);
        }
        int64_t u = mk_var(m);
        int64_t v = mk_var(m);
        int64_t rest = mk_var(m);
        int64_t e = mk_bin(m, FUN_EDGE, u, v);
        int64_t c1 = mk_bin(m, FUN_CONS, e, rest);
        if (!unify(m, a0, c1)) return 0;
        push_goal(m, PRED_COLOR_EDGES, rest, -1, -1);
        push_goal(m, PRED_DIFF, u, v, -1);
        return 1;
    }
    if (pred == PRED_SELECT) {
        if (cl == 0) {
            int64_t t = mk_var(m);
            int64_t c1 = mk_bin(m, FUN_CONS, a0, t);
            return unify(m, a1, c1) && unify(m, a2, t);
        }
        int64_t h = mk_var(m);
        int64_t t = mk_var(m);
        int64_t r = mk_var(m);
        int64_t c1 = mk_bin(m, FUN_CONS, h, t);
        int64_t c2 = mk_bin(m, FUN_CONS, h, r);
        if (!unify(m, a1, c1) || !unify(m, a2, c2)) return 0;
        push_goal(m, PRED_SELECT, a0, t, r);
        return 1;
    }
    if (pred == PRED_SAFE) {
        if (cl == 0) {
            int64_t nil_n = mk_atom(m, 0);
            return unify(m, a1, nil_n);
        }
        int64_t q1 = mk_var(m);
        int64_t qs = mk_var(m);
        int64_t c1 = mk_bin(m, FUN_CONS, q1, qs);
        int64_t d1 = mk_unary(m, FUN_S, a2);
        if (!unify(m, a1, c1)) return 0;
        push_goal(m, PRED_SAFE, a0, qs, d1);
        push_goal(m, PRED_NO_ATTACK, a0, q1, a2);
        return 1;
    }
    if (pred == PRED_NO_ATTACK) {
        int64_t da = deref(m, a0);
        int64_t db = deref(m, a1);
        int64_t q = m[HEAP_OFF + da * 4 + 1];
        int64_t q1 = m[HEAP_OFF + db * 4 + 1];
        int64_t d = peano_len(m, a2);
        int64_t diff = q - q1;
        return (diff != 0 && diff != d && diff != -d) ? 1 : 0;
    }
    if (pred == PRED_QUEENS) {
        if (cl == 0) {
            int64_t nil_n = mk_atom(m, 0);
            return unify(m, a0, nil_n) && unify(m, a1, a2);
        }
        int64_t q = mk_var(m);
        int64_t rest = mk_var(m);
        int64_t placed2 = mk_bin(m, FUN_CONS, q, a1);
        int64_t nil_n = mk_atom(m, 0);
        int64_t one = mk_unary(m, FUN_S, nil_n);
        push_goal(m, PRED_QUEENS, rest, placed2, a2);
        push_goal(m, PRED_SAFE, q, a1, one);
        push_goal(m, PRED_SELECT, q, a0, rest);
        return 1;
    }
    if (pred == PRED_OCCURS_CYCLE) {
        if (cl == 0) {
            int64_t y = mk_var(m);
            int64_t sy = mk_unary(m, FUN_S, y);
            int64_t sx = mk_unary(m, FUN_S, a0);
            return unify(m, a0, sy) && unify(m, y, sx);
        }
        int64_t ok = mk_atom(m, 42);
        return unify(m, a0, ok);
    }
    return 0;
}

static void hash_term(int64_t *m, int64_t root) {
    int64_t osp = 0;
    m[OSTK_OFF] = root;
    osp = 1;
    while (osp > 0) {
        osp--;
        int64_t cur = deref(m, m[OSTK_OFF + osp]);
        int64_t base = HEAP_OFF + cur * 4;
        int64_t tag = m[base];
        int64_t a0 = m[base + 1];
        fnv64_u32(m, tag * 256 + (a0 & 255));
        if (tag == TAG_UNARY) {
            m[OSTK_OFF + osp] = m[base + 2];
            osp++;
        } else if (tag == TAG_CONS) {
            m[OSTK_OFF + osp] = m[base + 3];
            osp++;
            m[OSTK_OFF + osp] = m[base + 2];
            osp++;
        }
    }
}

static void solve_sld(int64_t *m) {
    int64_t back = 0;
    int64_t cur_pred = 0;
    int64_t cur_a0 = 0;
    int64_t cur_a1 = 0;
    int64_t cur_a2 = 0;
    int64_t cur_cl = 0;
    for (;;) {
        if (back == 0) {
            int64_t gidx = gr(m, R_GOAL);
            if (gidx < 0) {
                int64_t sols = gr(m, R_SOLS) + 1;
                sr(m, R_SOLS, sols);
                hash_term(m, gr(m, R_QVAR));
                if (sols >= gr(m, R_MAX_SOL)) {
                    break;
                }
                back = 1;
                continue;
            }
            int64_t gb = GHEAP_OFF + gidx * 5;
            cur_pred = m[gb];
            cur_a0 = m[gb + 1];
            cur_a1 = m[gb + 2];
            cur_a2 = m[gb + 3];
            sr(m, R_GOAL, m[gb + 4]);
            cur_cl = 0;
        } else {
            int64_t csp = gr(m, R_CSP);
            if (csp == 0) {
                break;
            }
            sr(m, R_BT, gr(m, R_BT) + 1);
            int64_t ncsp = csp - 1;
            sr(m, R_CSP, ncsp);
            int64_t cb = CP_OFF + ncsp * 8;
            int64_t packed = m[cb];
            cur_pred = packed / 64;
            cur_cl = packed % 64;
            cur_a0 = m[cb + 1];
            cur_a1 = m[cb + 2];
            cur_a2 = m[cb + 3];
            sr(m, R_HP, m[cb + 4]);
            unwind_trail(m, m[cb + 5]);
            sr(m, R_GHP, m[cb + 6]);
            sr(m, R_GOAL, m[cb + 7]);
            back = 0;
        }

        int64_t ncl = clause_count(cur_pred);
        int64_t shp = gr(m, R_HP);
        int64_t stsp = gr(m, R_TSP);
        int64_t sghp = gr(m, R_GHP);
        int64_t sgoal = gr(m, R_GOAL);
        if (cur_cl + 1 < ncl) {
            push_cp(m, cur_pred, cur_a0, cur_a1, cur_a2, cur_cl + 1, shp, stsp, sghp, sgoal);
        }
        sr(m, R_RES_STEPS, gr(m, R_RES_STEPS) + 1);
        int ok = (cur_pred <= PRED_DIFF)
            ? try_clause_basic(m, cur_pred, cur_cl, cur_a0, cur_a1, cur_a2)
            : try_clause_adv(m, cur_pred, cur_cl, cur_a0, cur_a1, cur_a2);
        if (!ok) {
            back = 1;
        }
    }
}

static void reset_puzzle(int64_t *m) {
    sr(m, R_HP, 0);
    sr(m, R_TSP, 0);
    sr(m, R_GHP, 0);
    sr(m, R_GOAL, -1);
    sr(m, R_CSP, 0);
    sr(m, R_SOLS, 0);
}

static int64_t mk_edge_cons(int64_t *m, int64_t tail, int64_t u, int64_t v) {
    int64_t e = mk_bin(m, FUN_EDGE, u, v);
    return mk_bin(m, FUN_CONS, e, tail);
}

static void setup_append_puzzle(int64_t *m, int64_t variant, int64_t batch) {
    int64_t len = 8 + (variant % 4);
    int64_t lst = mk_atom(m, 0);
    for (int64_t i = len - 1; i >= 0; i--) {
        int64_t val = ((i + variant + batch) % 7) + 1;
        int64_t a = mk_atom(m, val);
        lst = mk_bin(m, FUN_CONS, a, lst);
    }
    int64_t va = mk_var(m);
    int64_t vb = mk_var(m);
    int64_t vp = mk_var(m);
    int64_t vq = mk_var(m);
    int64_t vc = mk_var(m);
    int64_t ans = mk_bin(m, FUN_CONS, va, mk_bin(m, FUN_CONS, vp, mk_bin(m, FUN_CONS, vq, vc)));
    push_goal(m, PRED_APPEND, vp, vq, vb);
    push_goal(m, PRED_APPEND, va, vb, lst);
    push_goal(m, PRED_OCCURS_CYCLE, vc, -1, -1);
    sr(m, R_QVAR, ans);
    sr(m, R_MAX_SOL, 128);
}

static void setup_reverse_puzzle(int64_t *m, int64_t variant, int64_t batch) {
    int64_t len = 9 + (variant % 4);
    int64_t lst = mk_atom(m, 0);
    for (int64_t i = len - 1; i >= 0; i--) {
        int64_t val = (i < 4)
            ? ((((i < 2) ? i : (3 - i)) + variant + batch) % 3) + 1
            : ((i * 5 + variant + batch) % 3) + 1;
        int64_t a = mk_atom(m, val);
        lst = mk_bin(m, FUN_CONS, a, lst);
    }
    int64_t r1 = mk_var(m);
    int64_t r2 = mk_var(m);
    int64_t va = mk_var(m);
    int64_t vb = mk_var(m);
    int64_t nil_n = mk_atom(m, 0);
    int64_t ans = mk_bin(m, FUN_CONS, r1, mk_bin(m, FUN_CONS, va, vb));
    push_goal(m, PRED_REV_ACC, va, nil_n, va);
    push_goal(m, PRED_APPEND, va, vb, lst);
    push_goal(m, PRED_UNIFY, lst, r2, -1);
    push_goal(m, PRED_REV_ACC, r1, nil_n, r2);
    push_goal(m, PRED_NREV, lst, r1, -1);
    sr(m, R_QVAR, ans);
    sr(m, R_MAX_SOL, 64);
}

static void setup_color_puzzle(int64_t *m, int64_t variant, int64_t batch) {
    int64_t v[8];
    for (int i = 0; i < 8; i++) {
        v[i] = mk_var(m);
    }
    int64_t ans = mk_atom(m, 0);
    for (int i = 7; i >= 0; i--) {
        ans = mk_bin(m, FUN_CONS, v[i], ans);
    }
    int64_t rot = (variant + batch) % 8;
    int64_t edges = mk_atom(m, 0);
    if (variant == 3 || variant == 7) {
        edges = mk_edge_cons(m, edges, v[(0 + rot) % 8], v[(3 + rot) % 8]);
        edges = mk_edge_cons(m, edges, v[(1 + rot) % 8], v[(3 + rot) % 8]);
    } else {
        edges = mk_edge_cons(m, edges, v[(0 + rot) % 8], v[(3 + (variant % 2) + rot) % 8]);
        edges = mk_edge_cons(m, edges, v[(1 + rot) % 8], v[(5 + rot) % 8]);
        edges = mk_edge_cons(m, edges, v[(3 + rot) % 8], v[(6 + rot) % 8]);
    }
    for (int i = 0; i < 4; i++) {
        int64_t a = (i * 2 + rot) % 8;
        int64_t b = ((i * 2 + 2) % 8 + rot) % 8;
        edges = mk_edge_cons(m, edges, v[a], v[b]);
    }
    for (int i = 7; i >= 0; i--) {
        int64_t a = (i + rot) % 8;
        int64_t b = ((i + 1) % 8 + rot) % 8;
        edges = mk_edge_cons(m, edges, v[a], v[b]);
    }
    push_goal(m, PRED_COLOR_EDGES, edges, -1, -1);
    sr(m, R_QVAR, ans);
    sr(m, R_MAX_SOL, 64);
}

static void setup_queens_puzzle(int64_t *m, int64_t variant, int64_t batch) {
    int64_t n = (variant < 4) ? 5 : 6;
    int64_t rot = (variant + batch) % n;
    int64_t avail = mk_atom(m, 0);
    for (int64_t i = n - 1; i >= 0; i--) {
        int64_t row = ((i + rot) % n) + 1;
        int64_t a = mk_atom(m, row);
        avail = mk_bin(m, FUN_CONS, a, avail);
    }
    int64_t nil_n = mk_atom(m, 0);
    int64_t sol = mk_var(m);
    push_goal(m, PRED_QUEENS, avail, nil_n, sol);
    sr(m, R_QVAR, sol);
    sr(m, R_MAX_SOL, 64);
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || !s[0]) return fallback;
    int v = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return fallback;
        v = v * 10 + (s[i] - '0');
    }
    return (v > 0) ? v : fallback;
}

static void format_u32_hex(int64_t x, char out[9]) {
    static const char HEX[] = "0123456789abcdef";
    uint32_t u = (uint32_t)(x & U32_MASK);
    for (int i = 0; i < 8; i++) {
        out[i] = HEX[(u >> ((7 - i) * 4)) & 15u];
    }
    out[8] = '\0';
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_puzzles = scale * 32;
    int64_t *m = (int64_t *)calloc(MEM_SIZE, sizeof(int64_t));
    if (!m) return 1;
    sr(m, R_H_HI, FNV64_OFF_HI);
    sr(m, R_H_LO, FNV64_OFF_LO);

    int64_t total_sols = 0;
    int64_t sat_puzzles = 0;
    for (int p = 0; p < total_puzzles; p++) {
        int64_t batch = p / 32;
        int64_t loc = p % 32;
        int64_t kind = loc % 4;
        int64_t variant = loc / 4;
        reset_puzzle(m);
        if (kind == 0) {
            setup_append_puzzle(m, variant, batch);
        } else if (kind == 1) {
            setup_reverse_puzzle(m, variant, batch);
        } else if (kind == 2) {
            setup_color_puzzle(m, variant, batch);
        } else {
            setup_queens_puzzle(m, variant, batch);
        }
        solve_sld(m);
        int64_t sols = gr(m, R_SOLS);
        total_sols += sols;
        if (sols > 0) sat_puzzles++;
        fnv64_u32(m, sols);
    }

    char hi_hex[9];
    char lo_hex[9];
    format_u32_hex(gr(m, R_H_HI), hi_hex);
    format_u32_hex(gr(m, R_H_LO), lo_hex);

    printf("prolog_unify scale=%d puzzles=%d sat=%lld sols=%lld\n",
           scale, total_puzzles, (long long)sat_puzzles, (long long)total_sols);
    printf("stats unifs=%lld binds=%lld occ_chk=%lld occ_rej=%lld steps=%lld bt=%lld peak_hp=%lld fnv64=%s%s\n",
           (long long)gr(m, R_UNIF),
           (long long)gr(m, R_BINDS),
           (long long)gr(m, R_OCC_CHK),
           (long long)gr(m, R_OCC_REJ),
           (long long)gr(m, R_RES_STEPS),
           (long long)gr(m, R_BT),
           (long long)gr(m, R_PEAK_HP),
           hi_hex, lo_hex);
    free(m);
    return 0;
}
