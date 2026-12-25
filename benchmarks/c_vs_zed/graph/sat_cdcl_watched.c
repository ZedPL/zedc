/*
 * Deterministic CDCL SAT Solver Benchmark with 2-Watched Literals & VSIDS (C99).
 *
 * Implements Conflict-Driven Clause Learning (CDCL) with intrusive 2-watched literals,
 * 1-UIP conflict analysis, non-chronological backjumping, integer EVSIDS binary max-heap,
 * phase-saving, and Luby restarts over a deterministic suite of:
 *   1. Permuted Pigeonhole Principle PHP(p, p-1) instances (UNSAT),
 *   2. Graph k-coloring instances (Mycielski/random graphs, SAT & UNSAT),
 *   3. Critical-ratio random 3-SAT instances (alpha ~ 4.26, SAT & UNSAT).
 *
 * Prints exact SAT/UNSAT verdicts, conflict/decision counts, SAT model verification,
 * assignment hash, and overall 64-bit FNV-1a checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_VARS 256
#define MAX_LITS_CAP 524288
#define MAX_CL_CAP 65536
#define VSIDS_INIT 65536LL
#define VSIDS_LIM 70368744177664LL
#define RESTART_BASE 64LL
#define SCALE_MASK 1048575LL
#define M32 4294967295ULL
#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t sat;
    int64_t ok;
    int64_t conflicts;
    int64_t decisions;
    int64_t propagations;
    int64_t learnt_cl;
    int64_t backjumps;
    uint64_t assign_hash;
} SolveRes;

typedef struct {
    int64_t n_vars;
    int64_t n_cl;
    int64_t orig_cl;
    int64_t lits_len;
    int64_t dl;
    int64_t trail_len;
    int64_t qhead;
    int64_t heap_sz;
    int64_t var_inc;
    int64_t conflicts;
    int64_t decisions;
    int64_t propagations;
    int64_t learnt_cl;
    int64_t backjumps;
    int64_t restart_idx;
    int64_t next_restart;
    int64_t unsat_init;

    int64_t *lits;
    int64_t *cl_off;
    int64_t *cl_len;
    int64_t *w_head;
    int64_t *w_next;

    int64_t val[MAX_VARS];
    int64_t phase[MAX_VARS];
    int64_t level[MAX_VARS];
    int64_t reason[MAX_VARS];
    int64_t trail[MAX_VARS];
    int64_t tlim[MAX_VARS + 1];
    int64_t seen[MAX_VARS];
    int64_t act[MAX_VARS];
    int64_t heap[MAX_VARS];
    int64_t hpos[MAX_VARS];
    int64_t learnt[MAX_VARS + 1];
} Solver;

static int64_t xs32(int64_t s) {
    uint64_t x = (uint64_t)s & M32;
    x = (x ^ (x << 13)) & M32;
    x = x ^ (x >> 17);
    x = (x ^ (x << 5)) & M32;
    return (int64_t)x;
}

static uint64_t fnv_u32(uint64_t h, int64_t v) {
    uint64_t x = (uint64_t)v;
    for (int k = 0; k < 4; k++) {
        h ^= (x >> (k * 8)) & 255ULL;
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    h = fnv_u32(h, (int64_t)((uint64_t)v & M32));
    h = fnv_u32(h, (int64_t)(((uint64_t)v >> 32) & M32));
    return h;
}

static uint64_t fnv_u64(uint64_t h, uint64_t v) {
    h = fnv_u32(h, (int64_t)(v & M32));
    h = fnv_u32(h, (int64_t)((v >> 32) & M32));
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    int saw = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= '0' && b <= '9') {
            acc = acc * 10 + (int64_t)(b - '0');
            saw = 1;
        } else {
            break;
        }
    }
    return (saw && acc > 0) ? acc : def_val;
}

static int64_t luby(int64_t i) {
    int64_t size = 1;
    int64_t seq = 0;
    while (size < i + 1) {
        seq++;
        size = 2 * size + 1;
    }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i = i % size;
    }
    return 1LL << seq;
}

static int64_t lit_eval(const Solver *s, int64_t lit) {
    int64_t v = lit >> 1;
    return (lit & 1) == 0 ? s->val[v] : -s->val[v];
}

static int heap_better(const Solver *s, int64_t a, int64_t b) {
    if (s->act[a] != s->act[b]) {
        return s->act[a] > s->act[b];
    }
    return a < b;
}

static void heap_sift_up(Solver *s, int64_t v) {
    int64_t pos = s->hpos[v];
    while (pos > 0) {
        int64_t parent = (pos - 1) >> 1;
        int64_t pv = s->heap[parent];
        if (!heap_better(s, v, pv)) {
            break;
        }
        s->heap[pos] = pv;
        s->hpos[pv] = pos;
        pos = parent;
    }
    s->heap[pos] = v;
    s->hpos[v] = pos;
}

static void heap_sift_down(Solver *s, int64_t pos) {
    int64_t v = s->heap[pos];
    int64_t sz = s->heap_sz;
    while (1) {
        int64_t left = pos * 2 + 1;
        if (left >= sz) {
            break;
        }
        int64_t right = left + 1;
        int64_t best = left;
        if (right < sz && heap_better(s, s->heap[right], s->heap[left])) {
            best = right;
        }
        int64_t bv = s->heap[best];
        if (!heap_better(s, bv, v)) {
            break;
        }
        s->heap[pos] = bv;
        s->hpos[bv] = pos;
        pos = best;
    }
    s->heap[pos] = v;
    s->hpos[v] = pos;
}

static void heap_insert(Solver *s, int64_t v) {
    if (s->hpos[v] >= 0) {
        return;
    }
    int64_t pos = s->heap_sz;
    s->heap[pos] = v;
    s->hpos[v] = pos;
    s->heap_sz = pos + 1;
    heap_sift_up(s, v);
}

static int64_t heap_pop(Solver *s) {
    int64_t top = s->heap[0];
    s->hpos[top] = -1;
    s->heap_sz--;
    if (s->heap_sz > 0) {
        int64_t last = s->heap[s->heap_sz];
        s->heap[0] = last;
        s->hpos[last] = 0;
        heap_sift_down(s, 0);
    }
    return top;
}

static void var_bump(Solver *s, int64_t v) {
    s->act[v] += s->var_inc;
    if (s->act[v] >= VSIDS_LIM) {
        for (int64_t i = 0; i < s->n_vars; i++) {
            s->act[i] >>= 16;
        }
        s->var_inc >>= 16;
        if (s->var_inc < 1) {
            s->var_inc = 1;
        }
    }
    if (s->hpos[v] >= 0) {
        heap_sift_up(s, v);
    }
}

static void solver_init(Solver *s, int64_t n_vars) {
    s->n_vars = n_vars;
    s->n_cl = 0;
    s->orig_cl = 0;
    s->lits_len = 0;
    s->dl = 0;
    s->trail_len = 0;
    s->qhead = 0;
    s->heap_sz = n_vars;
    s->var_inc = VSIDS_INIT;
    s->conflicts = 0;
    s->decisions = 0;
    s->propagations = 0;
    s->learnt_cl = 0;
    s->backjumps = 0;
    s->restart_idx = 0;
    s->next_restart = RESTART_BASE;
    s->unsat_init = 0;

    for (int64_t i = 0; i < 2 * n_vars; i++) {
        s->w_head[i] = -1;
    }
    for (int64_t v = 0; v < n_vars; v++) {
        s->val[v] = 0;
        s->phase[v] = 1;
        s->level[v] = 0;
        s->reason[v] = -1;
        s->trail[v] = 0;
        s->tlim[v] = 0;
        s->seen[v] = 0;
        s->act[v] = 0;
        s->heap[v] = v;
        s->hpos[v] = v;
    }
    s->tlim[n_vars] = 0;
}

static int64_t enqueue(Solver *s, int64_t lit, int64_t rsn) {
    int64_t ev = lit_eval(s, lit);
    if (ev != 0) {
        return (ev == 1) ? 1 : 0;
    }
    int64_t v = lit >> 1;
    s->val[v] = (lit & 1) == 0 ? 1 : -1;
    s->level[v] = s->dl;
    s->reason[v] = rsn;
    s->trail[s->trail_len] = lit;
    s->trail_len++;
    return 1;
}

static int64_t add_clause(Solver *s, const int64_t *cl, int64_t len) {
    if (len <= 0) {
        s->unsat_init = 1;
        return -1;
    }
    if (len == 1) {
        if (!enqueue(s, cl[0], -1)) {
            s->unsat_init = 1;
        }
        return -1;
    }
    if (s->n_cl >= MAX_CL_CAP || s->lits_len + len > MAX_LITS_CAP) {
        return -1;
    }
    int64_t cid = s->n_cl;
    int64_t off = s->lits_len;
    s->cl_off[cid] = off;
    s->cl_len[cid] = len;
    for (int64_t i = 0; i < len; i++) {
        s->lits[off + i] = cl[i];
    }
    s->n_cl = cid + 1;
    s->lits_len = off + len;

    int64_t l0 = cl[0];
    int64_t l1 = cl[1];
    int64_t s0 = cid * 2;
    int64_t s1 = cid * 2 + 1;
    s->w_next[s0] = s->w_head[l0];
    s->w_head[l0] = s0;
    s->w_next[s1] = s->w_head[l1];
    s->w_head[l1] = s1;
    return cid;
}

static int64_t propagate(Solver *s) {
    while (s->qhead < s->trail_len) {
        int64_t p = s->trail[s->qhead];
        s->qhead++;
        s->propagations++;
        int64_t false_lit = p ^ 1;
        int64_t prev = -1;
        int64_t slot = s->w_head[false_lit];

        while (slot != -1) {
            int64_t nxt = s->w_next[slot];
            int64_t cid = slot >> 1;
            int64_t off = s->cl_off[cid];
            int64_t len = s->cl_len[cid];

            if (s->lits[off] == false_lit) {
                int64_t tmp = s->lits[off];
                s->lits[off] = s->lits[off + 1];
                s->lits[off + 1] = tmp;
            }
            int64_t first = s->lits[off];
            int64_t fval = lit_eval(s, first);
            if (fval == 1) {
                prev = slot;
                slot = nxt;
                continue;
            }

            int64_t found = -1;
            for (int64_t k = 2; k < len; k++) {
                if (lit_eval(s, s->lits[off + k]) != -1) {
                    found = k;
                    break;
                }
            }

            if (found >= 2) {
                int64_t new_lit = s->lits[off + found];
                s->lits[off + found] = s->lits[off + 1];
                s->lits[off + 1] = new_lit;

                if (prev == -1) {
                    s->w_head[false_lit] = nxt;
                } else {
                    s->w_next[prev] = nxt;
                }
                s->w_next[slot] = s->w_head[new_lit];
                s->w_head[new_lit] = slot;
                slot = nxt;
            } else {
                prev = slot;
                slot = nxt;
                if (fval == -1) {
                    s->qhead = s->trail_len;
                    return cid;
                }
                enqueue(s, first, cid);
            }
        }
    }
    return -1;
}

static void cancel_until(Solver *s, int64_t target_dl) {
    if (s->dl <= target_dl) {
        return;
    }
    int64_t lim = s->tlim[target_dl];
    for (int64_t i = s->trail_len - 1; i >= lim; i--) {
        int64_t lit = s->trail[i];
        int64_t v = lit >> 1;
        s->phase[v] = (lit & 1) == 0 ? 1 : -1;
        s->val[v] = 0;
        s->reason[v] = -1;
        heap_insert(s, v);
    }
    s->trail_len = lim;
    s->qhead = lim;
    s->dl = target_dl;
}

static void analyze_and_learn(Solver *s, int64_t confl) {
    int64_t learnt_len = 1;
    int64_t path_c = 0;
    int64_t idx = s->trail_len - 1;
    int64_t p = -1;
    int64_t c = confl;

    while (1) {
        if (c >= 0) {
            int64_t off = s->cl_off[c];
            int64_t len = s->cl_len[c];
            int64_t start = (p == -1) ? 0 : 1;
            for (int64_t k = start; k < len; k++) {
                int64_t q = s->lits[off + k];
                int64_t v = q >> 1;
                if (s->seen[v] == 0 && s->level[v] > 0) {
                    s->seen[v] = 1;
                    var_bump(s, v);
                    if (s->level[v] >= s->dl) {
                        path_c++;
                    } else {
                        s->learnt[learnt_len] = q;
                        learnt_len++;
                    }
                }
            }
        }
        while (idx >= 0 && s->seen[s->trail[idx] >> 1] == 0) {
            idx--;
        }
        p = s->trail[idx];
        int64_t pv = p >> 1;
        c = s->reason[pv];
        s->seen[pv] = 0;
        path_c--;
        idx--;
        if (path_c <= 0) {
            break;
        }
    }

    s->learnt[0] = p ^ 1;
    for (int64_t i = 1; i < learnt_len; i++) {
        s->seen[s->learnt[i] >> 1] = 0;
    }

    int64_t bt_level = 0;
    if (learnt_len > 1) {
        int64_t best_i = 1;
        int64_t best_lv = s->level[s->learnt[1] >> 1];
        for (int64_t i = 2; i < learnt_len; i++) {
            int64_t lv = s->level[s->learnt[i] >> 1];
            if (lv > best_lv) {
                best_lv = lv;
                best_i = i;
            }
        }
        int64_t tmp = s->learnt[1];
        s->learnt[1] = s->learnt[best_i];
        s->learnt[best_i] = tmp;
        bt_level = best_lv;
    }

    if (bt_level + 1 < s->dl) {
        s->backjumps++;
    }
    cancel_until(s, bt_level);

    if (learnt_len == 1) {
        enqueue(s, s->learnt[0], -1);
    } else {
        int64_t cid = add_clause(s, s->learnt, learnt_len);
        s->learnt_cl++;
        enqueue(s, s->learnt[0], cid);
    }

    s->var_inc = s->var_inc + (s->var_inc >> 4) + 1;
    if (s->var_inc >= VSIDS_LIM) {
        for (int64_t i = 0; i < s->n_vars; i++) {
            s->act[i] >>= 16;
        }
        s->var_inc >>= 16;
        if (s->var_inc < 1) {
            s->var_inc = 1;
        }
    }
}

static int64_t verify_model(const Solver *s) {
    for (int64_t cid = 0; cid < s->orig_cl; cid++) {
        int64_t off = s->cl_off[cid];
        int64_t len = s->cl_len[cid];
        int sat_cl = 0;
        for (int64_t k = 0; k < len; k++) {
            if (lit_eval(s, s->lits[off + k]) == 1) {
                sat_cl = 1;
                break;
            }
        }
        if (!sat_cl) {
            return 0;
        }
    }
    return 1;
}

static SolveRes solve_instance(Solver *s) {
    SolveRes res = {0, 1, 0, 0, 0, 0, 0, FNV_OFFSET};
    s->orig_cl = s->n_cl;
    if (s->unsat_init) {
        return res;
    }

    while (1) {
        int64_t confl = propagate(s);
        if (confl != -1) {
            s->conflicts++;
            if (s->dl == 0) {
                res.sat = 0;
                res.ok = 1;
                res.conflicts = s->conflicts;
                res.decisions = s->decisions;
                res.propagations = s->propagations;
                res.learnt_cl = s->learnt_cl;
                res.backjumps = s->backjumps;
                return res;
            }
            analyze_and_learn(s, confl);
            if (s->conflicts >= s->next_restart) {
                cancel_until(s, 0);
                s->restart_idx++;
                s->next_restart = s->conflicts + luby(s->restart_idx) * RESTART_BASE;
            }
        } else {
            int64_t next_v = -1;
            while (s->heap_sz > 0) {
                int64_t cand = heap_pop(s);
                if (s->val[cand] == 0) {
                    next_v = cand;
                    break;
                }
            }
            if (next_v == -1) {
                res.sat = 1;
                res.ok = verify_model(s);
                res.conflicts = s->conflicts;
                res.decisions = s->decisions;
                res.propagations = s->propagations;
                res.learnt_cl = s->learnt_cl;
                res.backjumps = s->backjumps;
                uint64_t ah = FNV_OFFSET;
                for (int64_t v = 0; v < s->n_vars; v++) {
                    ah = fnv_i64(ah, s->val[v] + 2);
                }
                res.assign_hash = ah;
                return res;
            }
            s->decisions++;
            s->tlim[s->dl] = s->trail_len;
            s->dl++;
            int64_t lit = (next_v << 1) | ((s->phase[next_v] == 1) ? 0 : 1);
            enqueue(s, lit, -1);
        }
    }
}

static void build_php(Solver *s, int64_t holes, int64_t seed) {
    int64_t pigeons = holes + 1;
    int64_t n_vars = pigeons * holes;
    solver_init(s, n_vars);

    int64_t perm[MAX_VARS];
    for (int64_t i = 0; i < n_vars; i++) {
        perm[i] = i;
    }
    int64_t rng = seed;
    for (int64_t i = n_vars - 1; i > 0; i--) {
        rng = xs32(rng);
        int64_t j = rng % (i + 1);
        int64_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

    int64_t cl[MAX_VARS];
    for (int64_t p = 0; p < pigeons; p++) {
        for (int64_t h = 0; h < holes; h++) {
            cl[h] = perm[p * holes + h] << 1;
        }
        add_clause(s, cl, holes);
    }
    for (int64_t h = 0; h < holes; h++) {
        for (int64_t p1 = 0; p1 < pigeons; p1++) {
            for (int64_t p2 = p1 + 1; p2 < pigeons; p2++) {
                cl[0] = (perm[p1 * holes + h] << 1) | 1;
                cl[1] = (perm[p2 * holes + h] << 1) | 1;
                add_clause(s, cl, 2);
            }
        }
    }
}

static void build_graph_color(Solver *s, int64_t n_nodes, int64_t k_colors, int64_t edge_pct,
                              int64_t force_clique, int64_t seed) {
    int64_t n_vars = n_nodes * k_colors;
    solver_init(s, n_vars);

    int64_t cl[8];
    for (int64_t u = 0; u < n_nodes; u++) {
        for (int64_t c = 0; c < k_colors; c++) {
            cl[c] = (u * k_colors + c) << 1;
        }
        add_clause(s, cl, k_colors);
        for (int64_t c1 = 0; c1 < k_colors; c1++) {
            for (int64_t c2 = c1 + 1; c2 < k_colors; c2++) {
                cl[0] = ((u * k_colors + c1) << 1) | 1;
                cl[1] = ((u * k_colors + c2) << 1) | 1;
                add_clause(s, cl, 2);
            }
        }
    }

    int64_t rng = seed;
    for (int64_t u = 0; u < n_nodes; u++) {
        for (int64_t v = u + 1; v < n_nodes; v++) {
            rng = xs32(rng);
            int is_clique_edge = (force_clique && u >= n_nodes - (k_colors + 1) &&
                                  v >= n_nodes - (k_colors + 1));
            if (is_clique_edge || (rng % 100) < edge_pct) {
                for (int64_t c = 0; c < k_colors; c++) {
                    cl[0] = ((u * k_colors + c) << 1) | 1;
                    cl[1] = ((v * k_colors + c) << 1) | 1;
                    add_clause(s, cl, 2);
                }
            }
        }
    }
}

static void build_rand_3sat(Solver *s, int64_t n_vars, int64_t n_clauses, int64_t seed) {
    solver_init(s, n_vars);
    int64_t rng = seed;
    int64_t cl[3];
    for (int64_t c = 0; c < n_clauses; c++) {
        rng = xs32(rng);
        int64_t v0 = rng % n_vars;
        rng = xs32(rng);
        int64_t v1 = rng % (n_vars - 1);
        if (v1 >= v0) {
            v1++;
        }
        rng = xs32(rng);
        int64_t v2 = rng % (n_vars - 2);
        int64_t lo = (v0 < v1) ? v0 : v1;
        int64_t hi = (v0 < v1) ? v1 : v0;
        if (v2 >= lo) {
            v2++;
        }
        if (v2 >= hi) {
            v2++;
        }
        rng = xs32(rng);
        int64_t signs = rng;
        cl[0] = (v0 << 1) | (signs & 1);
        cl[1] = (v1 << 1) | ((signs >> 1) & 1);
        cl[2] = (v2 << 1) | ((signs >> 2) & 1);
        add_clause(s, cl, 3);
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    scale &= SCALE_MASK;

    Solver s;
    s.lits = (int64_t *)malloc((size_t)MAX_LITS_CAP * sizeof(int64_t));
    s.cl_off = (int64_t *)malloc((size_t)MAX_CL_CAP * sizeof(int64_t));
    s.cl_len = (int64_t *)malloc((size_t)MAX_CL_CAP * sizeof(int64_t));
    s.w_head = (int64_t *)malloc((size_t)(2 * MAX_VARS) * sizeof(int64_t));
    s.w_next = (int64_t *)malloc((size_t)(2 * MAX_CL_CAP) * sizeof(int64_t));
    if (!s.lits || !s.cl_off || !s.cl_len || !s.w_head || !s.w_next) {
        return 1;
    }

    int64_t n_php = 4 * scale;
    int64_t n_col = 16 * scale;
    int64_t n_3sat = 32 * scale;
    int64_t total_inst = n_php + n_col + n_3sat;

    int64_t sat_cnt = 0;
    int64_t unsat_cnt = 0;
    int64_t verify_ok = 0;
    int64_t tot_confl = 0;
    int64_t tot_dec = 0;
    int64_t tot_prop = 0;
    int64_t tot_learnt = 0;
    int64_t tot_bj = 0;
    uint64_t assign_h = FNV_OFFSET;
    uint64_t total_h = FNV_OFFSET;

    for (int64_t i = 0; i < n_php; i++) {
        int64_t holes = (i % 4 == 0) ? 7 : 6;
        int64_t seed = (int64_t)((2463534242ULL + (uint64_t)i * 2654435761ULL) & M32);
        if (seed == 0) {
            seed = 1;
        }
        build_php(&s, holes, seed);
        SolveRes r = solve_instance(&s);
        if (r.sat) {
            sat_cnt++;
            assign_h = fnv_u64(assign_h, r.assign_hash);
        } else {
            unsat_cnt++;
        }
        verify_ok += r.ok;
        tot_confl += r.conflicts;
        tot_dec += r.decisions;
        tot_prop += r.propagations;
        tot_learnt += r.learnt_cl;
        tot_bj += r.backjumps;
        total_h = fnv_i64(total_h, r.sat);
        total_h = fnv_i64(total_h, r.conflicts);
        total_h = fnv_i64(total_h, r.decisions);
        total_h = fnv_i64(total_h, r.propagations);
        total_h = fnv_u64(total_h, r.assign_hash);
    }

    for (int64_t i = 0; i < n_col; i++) {
        int64_t force_clique = (i & 1);
        int64_t n_nodes = force_clique ? 28 : 34;
        int64_t k_colors = 3;
        int64_t edge_pct = force_clique ? 18 : 14;
        int64_t seed = (int64_t)((1357924681ULL + (uint64_t)i * 2246822519ULL) & M32);
        if (seed == 0) {
            seed = 1;
        }
        build_graph_color(&s, n_nodes, k_colors, edge_pct, force_clique, seed);
        SolveRes r = solve_instance(&s);
        if (r.sat) {
            sat_cnt++;
            assign_h = fnv_u64(assign_h, r.assign_hash);
        } else {
            unsat_cnt++;
        }
        verify_ok += r.ok;
        tot_confl += r.conflicts;
        tot_dec += r.decisions;
        tot_prop += r.propagations;
        tot_learnt += r.learnt_cl;
        tot_bj += r.backjumps;
        total_h = fnv_i64(total_h, r.sat);
        total_h = fnv_i64(total_h, r.conflicts);
        total_h = fnv_i64(total_h, r.decisions);
        total_h = fnv_i64(total_h, r.propagations);
        total_h = fnv_u64(total_h, r.assign_hash);
    }

    for (int64_t i = 0; i < n_3sat; i++) {
        int64_t n_vars = 90;
        int64_t n_clauses = 383;
        int64_t seed = (int64_t)((3141592653ULL + (uint64_t)i * 3266489917ULL) & M32);
        if (seed == 0) {
            seed = 1;
        }
        build_rand_3sat(&s, n_vars, n_clauses, seed);
        SolveRes r = solve_instance(&s);
        if (r.sat) {
            sat_cnt++;
            assign_h = fnv_u64(assign_h, r.assign_hash);
        } else {
            unsat_cnt++;
        }
        verify_ok += r.ok;
        tot_confl += r.conflicts;
        tot_dec += r.decisions;
        tot_prop += r.propagations;
        tot_learnt += r.learnt_cl;
        tot_bj += r.backjumps;
        total_h = fnv_i64(total_h, r.sat);
        total_h = fnv_i64(total_h, r.conflicts);
        total_h = fnv_i64(total_h, r.decisions);
        total_h = fnv_i64(total_h, r.propagations);
        total_h = fnv_u64(total_h, r.assign_hash);
    }

    printf("sat_cdcl_watched scale=%" PRId64 " instances=%" PRId64 " sat=%" PRId64
           " unsat=%" PRId64 " verify=%" PRId64 "/%" PRId64 " conflicts=%" PRId64
           " decisions=%" PRId64 " propagations=%" PRId64 " learnt=%" PRId64
           " backjumps=%" PRId64 " assign_hash=%016" PRIx64 " fnv64=%016" PRIx64 "\n",
           scale, total_inst, sat_cnt, unsat_cnt, verify_ok, total_inst, tot_confl, tot_dec,
           tot_prop, tot_learnt, tot_bj, assign_h, total_h);

    free(s.lits);
    free(s.cl_off);
    free(s.cl_len);
    free(s.w_head);
    free(s.w_next);
    return 0;
}
