/*
 * CDCL SAT Solver with 2-Watched Literals Stress Benchmark (C99 Reference).
 *
 * Implements Conflict-Driven Clause Learning (CDCL) with 2-watched literals,
 * 1-UIP conflict analysis, non-chronological backjumping, fixed-point VSIDS
 * activity heuristic with phase saving, and Luby restarts across 16 structured
 * SAT/UNSAT CNF instances (Pigeonhole, Graph 3-Coloring including Grotzsch M4,
 * N-Queens, Tseitin grid parity, Latin squares, planted/over-constrained 3-SAT,
 * and a 4-bit ripple-carry adder commutativity miter).
 *
 * Bit-exact parity with Pure Zed (`search_sat_cdcl_watched_literals.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_INSTANCES 16
#define MAX_VARS 256
#define MAX_LITS (MAX_VARS * 2)
#define MAX_CLAUSES 16384
#define MAX_LIT_POOL 131072
#define MAX_WATCH_NODES (MAX_CLAUSES * 2)
#define RESTART_BASE 64
#define M32 0xffffffffULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t xlo = (uint64_t)h.lo ^ ((uint64_t)v & M32);
    uint64_t xhi = (uint64_t)h.hi ^ (((uint64_t)v >> 32) & M32);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & M32);
    out.lo = (uint32_t)(plo & M32);
    return out;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t luby_seq(int64_t i) {
    int64_t size = 1;
    int64_t seq = 0;
    while (size < i + 1) {
        seq = seq + 1;
        size = 2 * size + 1;
    }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq = seq - 1;
        if (i >= size) {
            i = i - size;
        }
    }
    return 1LL << seq;
}

typedef struct {
    int64_t nvars;
    int64_t orig_clauses;
    int64_t nclauses;
    int64_t pool_len;
    int64_t lit_pool[MAX_LIT_POOL];
    int64_t cl_off[MAX_CLAUSES];
    int64_t cl_len[MAX_CLAUSES];

    /* 2-watched literal linked lists: nodes 2*c and 2*c+1 belong to clause c */
    int64_t w_head[MAX_LITS];
    int64_t w_next[MAX_WATCH_NODES];
    int64_t w_cl[MAX_WATCH_NODES];

    /* Assignment state: -1 = undef, 0 = false, 1 = true */
    int64_t assign[MAX_VARS];
    int64_t phase[MAX_VARS];
    int64_t level[MAX_VARS];
    int64_t reason[MAX_VARS];
    int64_t seen[MAX_VARS];
    int64_t seen_stamp;

    /* Trail and decision levels */
    int64_t trail[MAX_VARS];
    int64_t trail_len;
    int64_t trail_lim[MAX_VARS + 1];
    int64_t dl;
    int64_t qhead;

    /* Fixed-point VSIDS activity */
    int64_t act[MAX_VARS];
    int64_t var_inc;

    /* Conflict analysis scratch */
    int64_t learnt[MAX_VARS + 4];
    int64_t learnt_len;
    int64_t unsat_init;

    /* Stats */
    int64_t decisions;
    int64_t propagations;
    int64_t conflicts;
    int64_t learnt_clauses;
    int64_t backjumps;
    int64_t restarts;
} Solver;

static int64_t lit_pos(int64_t v) { return v * 2; }
static int64_t lit_neg(int64_t v) { return v * 2 + 1; }

/* Literal value: -1 = undef, 0 = false, 1 = true */
static int64_t lit_val(const Solver *s, int64_t lit) {
    int64_t v = lit >> 1;
    int64_t a = s->assign[v];
    if (a < 0) {
        return -1;
    }
    return a ^ (lit & 1);
}

static void solver_init(Solver *s, int64_t nvars) {
    s->nvars = nvars;
    s->orig_clauses = 0;
    s->nclauses = 0;
    s->pool_len = 0;
    s->seen_stamp = 0;
    s->trail_len = 0;
    s->dl = 0;
    s->qhead = 0;
    s->var_inc = 1024;
    s->learnt_len = 0;
    s->unsat_init = 0;
    s->decisions = 0;
    s->propagations = 0;
    s->conflicts = 0;
    s->learnt_clauses = 0;
    s->backjumps = 0;
    s->restarts = 0;
    for (int64_t i = 0; i < nvars; i++) {
        s->assign[i] = -1;
        s->phase[i] = 0;
        s->level[i] = 0;
        s->reason[i] = -1;
        s->seen[i] = 0;
        s->act[i] = 0;
    }
    for (int64_t i = 0; i < nvars * 2; i++) {
        s->w_head[i] = -1;
    }
}

static int64_t enqueue_lit(Solver *s, int64_t lit, int64_t reason_cl) {
    int64_t v = lit >> 1;
    int64_t want = 1 - (lit & 1);
    int64_t cur = s->assign[v];
    if (cur >= 0) {
        return cur == want ? 1 : 0;
    }
    s->assign[v] = want;
    s->level[v] = s->dl;
    s->reason[v] = reason_cl;
    s->trail[s->trail_len] = lit;
    s->trail_len++;
    return 1;
}

static int64_t add_clause_raw(Solver *s, const int64_t *lits, int64_t len, int64_t is_orig) {
    if (len == 0) {
        s->unsat_init = 1;
        return -1;
    }
    if (s->nclauses >= MAX_CLAUSES || s->pool_len + len > MAX_LIT_POOL) {
        return -1;
    }
    int64_t cid = s->nclauses;
    int64_t off = s->pool_len;
    s->cl_off[cid] = off;
    s->cl_len[cid] = len;
    for (int64_t i = 0; i < len; i++) {
        s->lit_pool[off + i] = lits[i];
    }
    s->pool_len += len;
    s->nclauses++;
    if (is_orig) {
        s->orig_clauses++;
    }
    if (len == 1) {
        if (!enqueue_lit(s, lits[0], -1)) {
            s->unsat_init = 1;
        }
        return cid;
    }
    int64_t n0 = cid * 2;
    int64_t n1 = cid * 2 + 1;
    int64_t l0 = lits[0];
    int64_t l1 = lits[1];
    s->w_cl[n0] = cid;
    s->w_next[n0] = s->w_head[l0];
    s->w_head[l0] = n0;
    s->w_cl[n1] = cid;
    s->w_next[n1] = s->w_head[l1];
    s->w_head[l1] = n1;
    return cid;
}

static void add_c1(Solver *s, int64_t a) {
    int64_t buf[1] = { a };
    add_clause_raw(s, buf, 1, 1);
}

static void add_c2(Solver *s, int64_t a, int64_t b) {
    int64_t buf[2] = { a, b };
    add_clause_raw(s, buf, 2, 1);
}

static void add_c3(Solver *s, int64_t a, int64_t b, int64_t c) {
    int64_t buf[3] = { a, b, c };
    add_clause_raw(s, buf, 3, 1);
}

static void bump_var(Solver *s, int64_t v) {
    int64_t nv = s->act[v] + s->var_inc;
    s->act[v] = nv;
    if (nv > 1000000000LL) {
        for (int64_t i = 0; i < s->nvars; i++) {
            s->act[i] = s->act[i] >> 10;
        }
        s->var_inc = s->var_inc >> 10;
        if (s->var_inc < 1) {
            s->var_inc = 1;
        }
    }
}

static void decay_var_inc(Solver *s) {
    s->var_inc = (s->var_inc * 105LL) / 100LL;
    if (s->var_inc > 100000000LL) {
        for (int64_t i = 0; i < s->nvars; i++) {
            s->act[i] = s->act[i] >> 10;
        }
        s->var_inc = s->var_inc >> 10;
        if (s->var_inc < 1) {
            s->var_inc = 1;
        }
    }
}

/* Boolean Constraint Propagation using 2-watched literals. Returns conflict cid or -1. */
static int64_t propagate(Solver *s) {
    while (s->qhead < s->trail_len) {
        int64_t p = s->trail[s->qhead];
        s->qhead++;
        s->propagations++;
        int64_t false_lit = p ^ 1;
        int64_t prev = -1;
        int64_t curr = s->w_head[false_lit];
        while (curr != -1) {
            int64_t nxt = s->w_next[curr];
            int64_t cid = s->w_cl[curr];
            int64_t off = s->cl_off[cid];
            int64_t len = s->cl_len[cid];
            int64_t l0 = s->lit_pool[off];
            int64_t l1 = s->lit_pool[off + 1];
            if (l0 == false_lit) {
                s->lit_pool[off] = l1;
                s->lit_pool[off + 1] = l0;
                l0 = l1;
            }
            if (lit_val(s, l0) == 1) {
                prev = curr;
                curr = nxt;
                continue;
            }
            int64_t found_k = -1;
            for (int64_t k = 2; k < len; k++) {
                if (lit_val(s, s->lit_pool[off + k]) != 0) {
                    found_k = k;
                    break;
                }
            }
            if (found_k != -1) {
                int64_t new_lit = s->lit_pool[off + found_k];
                s->lit_pool[off + found_k] = false_lit;
                s->lit_pool[off + 1] = new_lit;
                if (prev == -1) {
                    s->w_head[false_lit] = nxt;
                } else {
                    s->w_next[prev] = nxt;
                }
                s->w_next[curr] = s->w_head[new_lit];
                s->w_head[new_lit] = curr;
                curr = nxt;
            } else {
                prev = curr;
                curr = nxt;
                if (lit_val(s, l0) == 0) {
                    s->qhead = s->trail_len;
                    return cid;
                }
                enqueue_lit(s, l0, cid);
            }
        }
    }
    return -1;
}

static void backtrack(Solver *s, int64_t target_dl) {
    if (s->dl <= target_dl) {
        return;
    }
    int64_t lim = s->trail_lim[target_dl];
    while (s->trail_len > lim) {
        s->trail_len--;
        int64_t lit = s->trail[s->trail_len];
        int64_t v = lit >> 1;
        s->phase[v] = s->assign[v];
        s->assign[v] = -1;
        s->level[v] = 0;
        s->reason[v] = -1;
    }
    s->qhead = s->trail_len;
    s->dl = target_dl;
}

/* 1-UIP conflict analysis. Populates s->learnt[0..s->learnt_len-1], returns backtrack level. */
static int64_t analyze(Solver *s, int64_t confl) {
    s->seen_stamp++;
    int64_t stamp = s->seen_stamp;
    int64_t path_c = 0;
    int64_t p = -1;
    int64_t idx = s->trail_len - 1;
    int64_t llen = 1;
    int64_t c = confl;

    while (1) {
        int64_t off = s->cl_off[c];
        int64_t len = s->cl_len[c];
        int64_t start = (p == -1) ? 0 : 1;
        for (int64_t i = start; i < len; i++) {
            int64_t q = s->lit_pool[off + i];
            int64_t v = q >> 1;
            if (s->seen[v] != stamp && s->level[v] > 0) {
                s->seen[v] = stamp;
                bump_var(s, v);
                if (s->level[v] == s->dl) {
                    path_c++;
                } else {
                    s->learnt[llen] = q;
                    llen++;
                }
            }
        }
        while (idx >= 0 && s->seen[s->trail[idx] >> 1] != stamp) {
            idx--;
        }
        p = s->trail[idx];
        c = s->reason[p >> 1];
        s->seen[p >> 1] = 0;
        path_c--;
        idx--;
        if (path_c <= 0) {
            break;
        }
    }

    s->learnt[0] = p ^ 1;
    s->learnt_len = llen;

    if (llen == 1) {
        return 0;
    }
    int64_t max_i = 1;
    int64_t max_lvl = s->level[s->learnt[1] >> 1];
    for (int64_t i = 2; i < llen; i++) {
        int64_t lv = s->level[s->learnt[i] >> 1];
        if (lv > max_lvl) {
            max_lvl = lv;
            max_i = i;
        }
    }
    int64_t tmp = s->learnt[1];
    s->learnt[1] = s->learnt[max_i];
    s->learnt[max_i] = tmp;
    return max_lvl;
}

static int64_t pick_branch_var(const Solver *s) {
    int64_t best_v = -1;
    int64_t best_a = -1;
    for (int64_t v = 0; v < s->nvars; v++) {
        if (s->assign[v] < 0) {
            if (best_v == -1 || s->act[v] > best_a) {
                best_v = v;
                best_a = s->act[v];
            }
        }
    }
    return best_v;
}

/* Returns 1 if SAT, 0 if UNSAT */
static int64_t solve_cdcl(Solver *s) {
    if (s->unsat_init) {
        return 0;
    }
    int64_t restart_idx = 0;
    int64_t confl_since_restart = 0;
    int64_t restart_limit = RESTART_BASE * luby_seq(restart_idx);

    while (1) {
        int64_t confl = propagate(s);
        if (confl != -1) {
            s->conflicts++;
            confl_since_restart++;
            if (s->dl == 0) {
                return 0;
            }
            int64_t bt_lvl = analyze(s, confl);
            if (bt_lvl < s->dl - 1) {
                s->backjumps++;
            }
            backtrack(s, bt_lvl);
            if (s->learnt_len == 1) {
                enqueue_lit(s, s->learnt[0], -1);
                s->learnt_clauses++;
            } else {
                int64_t new_cid = add_clause_raw(s, s->learnt, s->learnt_len, 0);
                s->learnt_clauses++;
                enqueue_lit(s, s->learnt[0], new_cid);
            }
            decay_var_inc(s);
        } else {
            if (confl_since_restart >= restart_limit) {
                backtrack(s, 0);
                s->restarts++;
                restart_idx++;
                confl_since_restart = 0;
                restart_limit = RESTART_BASE * luby_seq(restart_idx);
                continue;
            }
            int64_t next_v = pick_branch_var(s);
            if (next_v == -1) {
                return 1;
            }
            s->decisions++;
            s->trail_lim[s->dl] = s->trail_len;
            s->dl++;
            int64_t dec_lit = s->phase[next_v] == 1 ? lit_pos(next_v) : lit_neg(next_v);
            enqueue_lit(s, dec_lit, -1);
        }
    }
}

static int64_t verify_model(const Solver *s) {
    for (int64_t c = 0; c < s->orig_clauses; c++) {
        int64_t off = s->cl_off[c];
        int64_t len = s->cl_len[c];
        int64_t sat = 0;
        for (int64_t i = 0; i < len; i++) {
            if (lit_val(s, s->lit_pool[off + i]) == 1) {
                sat = 1;
                break;
            }
        }
        if (!sat) {
            return 0;
        }
    }
    return 1;
}

/* ==================== 16 Structured CNF Generators ==================== */

static void gen_php(Solver *s, int64_t pigeons, int64_t holes) {
    solver_init(s, pigeons * holes);
    int64_t buf[16];
    for (int64_t p = 0; p < pigeons; p++) {
        for (int64_t h = 0; h < holes; h++) {
            buf[h] = lit_pos(p * holes + h);
        }
        add_clause_raw(s, buf, holes, 1);
    }
    for (int64_t h = 0; h < holes; h++) {
        for (int64_t p1 = 0; p1 < pigeons; p1++) {
            for (int64_t p2 = p1 + 1; p2 < pigeons; p2++) {
                add_c2(s, lit_neg(p1 * holes + h), lit_neg(p2 * holes + h));
            }
        }
    }
}

static void add_3col_vertex(Solver *s, int64_t u) {
    int64_t b = u * 3;
    add_c3(s, lit_pos(b), lit_pos(b + 1), lit_pos(b + 2));
    add_c2(s, lit_neg(b), lit_neg(b + 1));
    add_c2(s, lit_neg(b), lit_neg(b + 2));
    add_c2(s, lit_neg(b + 1), lit_neg(b + 2));
}

static void add_3col_edge(Solver *s, int64_t u, int64_t v) {
    for (int64_t c = 0; c < 3; c++) {
        add_c2(s, lit_neg(u * 3 + c), lit_neg(v * 3 + c));
    }
}

/* Petersen graph (10v, 15e) -> 3-colorable (SAT) */
static void gen_petersen_3col(Solver *s) {
    static const int64_t U[15] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4 };
    static const int64_t V[15] = { 1, 2, 3, 4, 0, 7, 8, 9, 5, 6, 5, 6, 7, 8, 9 };
    solver_init(s, 30);
    for (int64_t u = 0; u < 10; u++) {
        add_3col_vertex(s, u);
    }
    for (int64_t e = 0; e < 15; e++) {
        add_3col_edge(s, U[e], V[e]);
    }
}

/* 12-vertex ring with embedded K4 -> not 3-colorable (UNSAT) */
static void gen_k4_wheel_3col(Solver *s) {
    solver_init(s, 36);
    for (int64_t u = 0; u < 12; u++) {
        add_3col_vertex(s, u);
    }
    for (int64_t u = 0; u < 12; u++) {
        add_3col_edge(s, u, (u + 1) % 12);
    }
    /* K4 on vertices 2, 5, 8, 11 */
    static const int64_t K[4] = { 2, 5, 8, 11 };
    for (int64_t i = 0; i < 4; i++) {
        for (int64_t j = i + 1; j < 4; j++) {
            add_3col_edge(s, K[i], K[j]);
        }
    }
    /* Extra chords */
    for (int64_t u = 0; u < 6; u++) {
        add_3col_edge(s, u, u + 6);
    }
}

/* 24-vertex 3-partite structured graph -> 3-colorable (SAT) */
static void gen_tripartite_24_3col(Solver *s) {
    solver_init(s, 72);
    for (int64_t u = 0; u < 24; u++) {
        add_3col_vertex(s, u);
    }
    int64_t rng = 1337;
    for (int64_t u = 0; u < 24; u++) {
        add_3col_edge(s, u, (u + 1) % 24);
        add_3col_edge(s, u, (u + 2) % 24);
    }
    for (int64_t e = 0; e < 36; e++) {
        rng = lcg_next(rng);
        int64_t u = (rng >> 8) % 24;
        rng = lcg_next(rng);
        int64_t v = (rng >> 8) % 24;
        if ((u % 3) != (v % 3)) {
            add_3col_edge(s, u, v);
        }
    }
}

/* Mycielski M4 (Grotzsch graph, 11v, 20e): triangle-free 4-chromatic -> UNSAT */
static void gen_grotzsch_3col(Solver *s) {
    static const int64_t U[20] = {
        0, 1, 2, 3, 4,
        5, 5, 6, 6, 7, 7, 8, 8, 9, 9,
        10, 10, 10, 10, 10
    };
    static const int64_t V[20] = {
        1, 2, 3, 4, 0,
        1, 4, 0, 2, 1, 3, 2, 4, 3, 0,
        5, 6, 7, 8, 9
    };
    solver_init(s, 33);
    for (int64_t u = 0; u < 11; u++) {
        add_3col_vertex(s, u);
    }
    for (int64_t e = 0; e < 20; e++) {
        add_3col_edge(s, U[e], V[e]);
    }
}

static void gen_nqueens(Solver *s, int64_t n) {
    solver_init(s, n * n);
    int64_t buf[16];
    for (int64_t r = 0; r < n; r++) {
        for (int64_t c = 0; c < n; c++) {
            buf[c] = lit_pos(r * n + c);
        }
        add_clause_raw(s, buf, n, 1);
        for (int64_t c1 = 0; c1 < n; c1++) {
            for (int64_t c2 = c1 + 1; c2 < n; c2++) {
                add_c2(s, lit_neg(r * n + c1), lit_neg(r * n + c2));
            }
        }
    }
    for (int64_t c = 0; c < n; c++) {
        for (int64_t r1 = 0; r1 < n; r1++) {
            for (int64_t r2 = r1 + 1; r2 < n; r2++) {
                add_c2(s, lit_neg(r1 * n + c), lit_neg(r2 * n + c));
            }
        }
    }
    for (int64_t r1 = 0; r1 < n; r1++) {
        for (int64_t c1 = 0; c1 < n; c1++) {
            for (int64_t d = 1; d < n; d++) {
                if (r1 + d < n && c1 + d < n) {
                    add_c2(s, lit_neg(r1 * n + c1), lit_neg((r1 + d) * n + (c1 + d)));
                }
                if (r1 + d < n && c1 - d >= 0) {
                    add_c2(s, lit_neg(r1 * n + c1), lit_neg((r1 + d) * n + (c1 - d)));
                }
            }
        }
    }
}

/* Add XOR parity constraint: sum(vars[0..deg-1]) == parity (mod 2) */
static void add_xor_parity(Solver *s, const int64_t *vars, int64_t deg, int64_t parity) {
    int64_t total = 1LL << deg;
    int64_t buf[8];
    for (int64_t mask = 0; mask < total; mask++) {
        int64_t ones = 0;
        for (int64_t b = 0; b < deg; b++) {
            if ((mask >> b) & 1) {
                ones++;
            }
        }
        /* Forbid assignments whose parity != target parity */
        if ((ones & 1) != parity) {
            for (int64_t b = 0; b < deg; b++) {
                buf[b] = ((mask >> b) & 1) ? lit_neg(vars[b]) : lit_pos(vars[b]);
            }
            add_clause_raw(s, buf, deg, 1);
        }
    }
}

/* Tseitin parity formula on an R x C grid graph */
static void gen_tseitin_grid(Solver *s, int64_t rows, int64_t cols, int64_t odd_charge) {
    int64_t h_edges = rows * (cols - 1);
    int64_t v_edges = (rows - 1) * cols;
    solver_init(s, h_edges + v_edges);
    int64_t inc[4];
    for (int64_t r = 0; r < rows; r++) {
        for (int64_t c = 0; c < cols; c++) {
            int64_t deg = 0;
            if (c > 0) {
                inc[deg++] = r * (cols - 1) + (c - 1);
            }
            if (c + 1 < cols) {
                inc[deg++] = r * (cols - 1) + c;
            }
            if (r > 0) {
                inc[deg++] = h_edges + (r - 1) * cols + c;
            }
            if (r + 1 < rows) {
                inc[deg++] = h_edges + r * cols + c;
            }
            int64_t parity = (r == 0 && c == 0 && odd_charge) ? 1 : 0;
            add_xor_parity(s, inc, deg, parity);
        }
    }
}

/* Latin square of order N with optional conflicting clue */
static void gen_latin_square(Solver *s, int64_t n, int64_t make_unsat) {
    solver_init(s, n * n * n);
    int64_t buf[8];
    for (int64_t r = 0; r < n; r++) {
        for (int64_t c = 0; c < n; c++) {
            for (int64_t v = 0; v < n; v++) {
                buf[v] = lit_pos((r * n + c) * n + v);
            }
            add_clause_raw(s, buf, n, 1);
            for (int64_t v1 = 0; v1 < n; v1++) {
                for (int64_t v2 = v1 + 1; v2 < n; v2++) {
                    add_c2(s, lit_neg((r * n + c) * n + v1), lit_neg((r * n + c) * n + v2));
                }
            }
        }
    }
    for (int64_t r = 0; r < n; r++) {
        for (int64_t v = 0; v < n; v++) {
            for (int64_t c1 = 0; c1 < n; c1++) {
                for (int64_t c2 = c1 + 1; c2 < n; c2++) {
                    add_c2(s, lit_neg((r * n + c1) * n + v), lit_neg((r * n + c2) * n + v));
                }
            }
        }
    }
    for (int64_t c = 0; c < n; c++) {
        for (int64_t v = 0; v < n; v++) {
            for (int64_t r1 = 0; r1 < n; r1++) {
                for (int64_t r2 = r1 + 1; r2 < n; r2++) {
                    add_c2(s, lit_neg((r1 * n + c) * n + v), lit_neg((r2 * n + c) * n + v));
                }
            }
        }
    }
    /* Fix diagonal/first-row clues */
    for (int64_t c = 0; c < n; c++) {
        add_c1(s, lit_pos(c * n + c));
    }
    if (make_unsat) {
        /* Force row 1 col 0..n-2 to take all values except 0, while col 0 already has 0 */
        add_c1(s, lit_pos((1 * n + 1) * n + 0));
        add_c1(s, lit_pos((1 * n + 2) * n + 0));
    } else {
        add_c1(s, lit_pos((1 * n + 0) * n + 1));
    }
}

/* Planted 3-SAT near phase transition (SAT) */
static void gen_planted_3sat(Solver *s, int64_t nvars, int64_t nclauses, int64_t seed) {
    solver_init(s, nvars);
    int64_t sol[MAX_VARS];
    int64_t rng = seed;
    for (int64_t i = 0; i < nvars; i++) {
        rng = lcg_next(rng);
        sol[i] = (rng >> 16) & 1;
    }
    for (int64_t c = 0; c < nclauses; c++) {
        rng = lcg_next(rng);
        int64_t v0 = (rng >> 8) % nvars;
        rng = lcg_next(rng);
        int64_t v1 = (rng >> 8) % nvars;
        if (v1 == v0) {
            v1 = (v0 + 1) % nvars;
        }
        rng = lcg_next(rng);
        int64_t v2 = (rng >> 8) % nvars;
        while (v2 == v0 || v2 == v1) {
            v2 = (v2 + 1) % nvars;
        }
        rng = lcg_next(rng);
        int64_t s0 = (rng >> 12) & 1;
        int64_t s1 = (rng >> 13) & 1;
        int64_t s2 = (rng >> 14) & 1;
        int64_t l0 = s0 ? lit_pos(v0) : lit_neg(v0);
        int64_t l1 = s1 ? lit_pos(v1) : lit_neg(v1);
        int64_t l2 = s2 ? lit_pos(v2) : lit_neg(v2);
        int64_t ok0 = (s0 == sol[v0]);
        int64_t ok1 = (s1 == sol[v1]);
        int64_t ok2 = (s2 == sol[v2]);
        if (!ok0 && !ok1 && !ok2) {
            l0 = l0 ^ 1;
        }
        add_c3(s, l0, l1, l2);
    }
}

/* Over-constrained random 3-SAT (UNSAT) */
static void gen_random_unsat_3sat(Solver *s, int64_t nvars, int64_t nclauses, int64_t seed) {
    solver_init(s, nvars);
    int64_t rng = seed;
    for (int64_t c = 0; c < nclauses; c++) {
        rng = lcg_next(rng);
        int64_t v0 = (rng >> 8) % nvars;
        rng = lcg_next(rng);
        int64_t v1 = (rng >> 8) % nvars;
        if (v1 == v0) {
            v1 = (v0 + 1) % nvars;
        }
        rng = lcg_next(rng);
        int64_t v2 = (rng >> 8) % nvars;
        while (v2 == v0 || v2 == v1) {
            v2 = (v2 + 1) % nvars;
        }
        rng = lcg_next(rng);
        int64_t l0 = ((rng >> 12) & 1) ? lit_pos(v0) : lit_neg(v0);
        int64_t l1 = ((rng >> 13) & 1) ? lit_pos(v1) : lit_neg(v1);
        int64_t l2 = ((rng >> 14) & 1) ? lit_pos(v2) : lit_neg(v2);
        add_c3(s, l0, l1, l2);
    }
}

/* Tseitin gate helpers for 4-bit adder commutativity miter */
static void add_gate_xor2(Solver *s, int64_t y, int64_t a, int64_t b) {
    add_c3(s, lit_neg(y), lit_neg(a), lit_neg(b));
    add_c3(s, lit_neg(y), lit_pos(a), lit_pos(b));
    add_c3(s, lit_pos(y), lit_neg(a), lit_pos(b));
    add_c3(s, lit_pos(y), lit_pos(a), lit_neg(b));
}

static void add_gate_and2(Solver *s, int64_t y, int64_t a, int64_t b) {
    add_c2(s, lit_neg(y), lit_pos(a));
    add_c2(s, lit_neg(y), lit_pos(b));
    add_c3(s, lit_pos(y), lit_neg(a), lit_neg(b));
}

static void add_gate_or2(Solver *s, int64_t y, int64_t a, int64_t b) {
    add_c2(s, lit_pos(y), lit_neg(a));
    add_c2(s, lit_pos(y), lit_neg(b));
    add_c3(s, lit_neg(y), lit_pos(a), lit_pos(b));
}

/* 4-bit ripple-carry adder commutativity miter: add(a, b) != add(b, a) -> UNSAT */
static void gen_adder_miter(Solver *s, int64_t bits) {
    /*
     * Layout:
     * a[0..bits-1]: 0 .. bits-1
     * b[0..bits-1]: bits .. 2*bits-1
     * Adder 1 (a+b): per bit k, 5 vars: p, s_out, g, h, c_out
     * Adder 2 (b+a): per bit k, 5 vars: p, s_out, g, h, c_out
     * Diff bits d[0..bits]: XOR of outputs (bits sums + 1 carry)
     */
    int64_t base1 = 2 * bits;
    int64_t base2 = base1 + 5 * bits;
    int64_t base_d = base2 + 5 * bits;
    int64_t nvars = base_d + bits + 1;
    solver_init(s, nvars);

    for (int64_t k = 0; k < bits; k++) {
        int64_t a = k;
        int64_t b = bits + k;
        int64_t p1 = base1 + 5 * k;
        int64_t s1 = p1 + 1;
        int64_t g1 = p1 + 2;
        int64_t h1 = p1 + 3;
        int64_t c1 = p1 + 4;
        add_gate_xor2(s, p1, a, b);
        add_gate_and2(s, g1, a, b);
        if (k == 0) {
            add_c2(s, lit_neg(s1), lit_pos(p1));
            add_c2(s, lit_pos(s1), lit_neg(p1));
            add_c2(s, lit_neg(c1), lit_pos(g1));
            add_c2(s, lit_pos(c1), lit_neg(g1));
        } else {
            int64_t cin1 = base1 + 5 * (k - 1) + 4;
            add_gate_xor2(s, s1, p1, cin1);
            add_gate_and2(s, h1, p1, cin1);
            add_gate_or2(s, c1, g1, h1);
        }

        int64_t p2 = base2 + 5 * k;
        int64_t s2 = p2 + 1;
        int64_t g2 = p2 + 2;
        int64_t h2 = p2 + 3;
        int64_t c2 = p2 + 4;
        add_gate_xor2(s, p2, b, a);
        add_gate_and2(s, g2, b, a);
        if (k == 0) {
            add_c2(s, lit_neg(s2), lit_pos(p2));
            add_c2(s, lit_pos(s2), lit_neg(p2));
            add_c2(s, lit_neg(c2), lit_pos(g2));
            add_c2(s, lit_pos(c2), lit_neg(g2));
        } else {
            int64_t cin2 = base2 + 5 * (k - 1) + 4;
            add_gate_xor2(s, s2, p2, cin2);
            add_gate_and2(s, h2, p2, cin2);
            add_gate_or2(s, c2, g2, h2);
        }

        add_gate_xor2(s, base_d + k, s1, s2);
    }
    add_gate_xor2(s, base_d + bits, base1 + 5 * (bits - 1) + 4, base2 + 5 * (bits - 1) + 4);

    int64_t miter[16];
    for (int64_t k = 0; k <= bits; k++) {
        miter[k] = lit_pos(base_d + k);
    }
    add_clause_raw(s, miter, bits + 1, 1);
}

/* Returns expected status (1 = SAT, 0 = UNSAT) */
static int64_t build_instance(Solver *s, int64_t idx) {
    if (idx == 0) { gen_php(s, 7, 6); return 0; }
    if (idx == 1) { gen_php(s, 8, 7); return 0; }
    if (idx == 2) { gen_php(s, 7, 7); return 1; }
    if (idx == 3) { gen_petersen_3col(s); return 1; }
    if (idx == 4) { gen_k4_wheel_3col(s); return 0; }
    if (idx == 5) { gen_tripartite_24_3col(s); return 1; }
    if (idx == 6) { gen_grotzsch_3col(s); return 0; }
    if (idx == 7) { gen_nqueens(s, 9); return 1; }
    if (idx == 8) { gen_nqueens(s, 10); return 1; }
    if (idx == 9) { gen_tseitin_grid(s, 5, 5, 0); return 1; }
    if (idx == 10) { gen_tseitin_grid(s, 4, 4, 1); return 0; }
    if (idx == 11) { gen_latin_square(s, 5, 0); return 1; }
    if (idx == 12) { gen_latin_square(s, 5, 1); return 0; }
    if (idx == 13) { gen_planted_3sat(s, 85, 360, 424242); return 1; }
    if (idx == 14) { gen_random_unsat_3sat(s, 55, 275, 987654); return 0; }
    gen_adder_miter(s, 7);
    return 0;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(s[i] - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    Solver *s = (Solver *)calloc(1, sizeof(Solver));
    if (!s) {
        return 1;
    }

    int64_t total_inst = scale * NUM_INSTANCES;
    int64_t sat_cnt = 0;
    int64_t unsat_cnt = 0;
    int64_t tot_decisions = 0;
    int64_t tot_props = 0;
    int64_t tot_conflicts = 0;
    int64_t tot_learnt = 0;
    int64_t tot_backjumps = 0;
    int64_t tot_restarts = 0;
    int64_t tot_ok = 0;
    Hash64 h = { 0xcbf29ce4U, 0x84222325U };

    for (int64_t rep = 0; rep < scale; rep++) {
        for (int64_t idx = 0; idx < NUM_INSTANCES; idx++) {
            int64_t expected = build_instance(s, idx);
            int64_t res = solve_cdcl(s);
            int64_t ok = (res == expected) ? 1 : 0;
            if (ok && res == 1) {
                ok = verify_model(s);
            }
            if (res == 1) {
                sat_cnt++;
            } else {
                unsat_cnt++;
            }
            tot_ok += ok;
            tot_decisions += s->decisions;
            tot_props += s->propagations;
            tot_conflicts += s->conflicts;
            tot_learnt += s->learnt_clauses;
            tot_backjumps += s->backjumps;
            tot_restarts += s->restarts;

            h = fnv_step(h, res);
            h = fnv_step(h, s->decisions);
            h = fnv_step(h, s->propagations);
            h = fnv_step(h, s->conflicts);
            h = fnv_step(h, s->learnt_clauses);
            h = fnv_step(h, s->backjumps);
            h = fnv_step(h, s->restarts);
            if (res == 1) {
                int64_t mhash = 0;
                for (int64_t v = 0; v < s->nvars; v++) {
                    mhash = (mhash * 31 + s->assign[v] + 1) & 2147483647LL;
                }
                h = fnv_step(h, mhash);
            }
        }
    }

    printf(
        "search_sat_cdcl_watched_literals scale=%" PRId64 " instances=%" PRId64
        " sat=%" PRId64 " unsat=%" PRId64 " decisions=%" PRId64
        " propagations=%" PRId64 " conflicts=%" PRId64 " learnt=%" PRId64
        " backjumps=%" PRId64 " restarts=%" PRId64
        " verify_ok=%" PRId64 "/%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_inst,
        sat_cnt,
        unsat_cnt,
        tot_decisions,
        tot_props,
        tot_conflicts,
        tot_learnt,
        tot_backjumps,
        tot_restarts,
        tot_ok,
        total_inst,
        h.hi,
        h.lo
    );

    free(s);
    return tot_ok == total_inst ? 0 : 1;
}
