/*
 * Deterministic CDCL SAT Solver Benchmark (C99).
 *
 * Features:
 *   - 2-Watched Literals (2WL) with intrusive singly-linked watch lists
 *   - 1-UIP conflict analysis and non-chronological backjumping
 *   - Integer EVSIDS activity scoring with binary max-heap branching
 *   - Phase-saving and Knuth/Luby geometric restarts
 *   - Multi-family deterministic CNF suite:
 *       1. Permuted Pigeonhole Principle PHP(7, 6) (UNSAT)
 *       2. Critical-ratio random 3-SAT (n=96, m=408, ratio=4.25)
 *       3. Graph 3-coloring on random dense graphs (n=32 vertices -> 96 vars)
 *       4. Tseitin XOR-parity formula on 4x4 torus (UNSAT)
 *   - Exact SAT model verification and 64-bit FNV-1a checksum
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_VARS 160
#define MAX_LITS_SPACE (2 * MAX_VARS)
#define MAX_CL 65536
#define MAX_LITS 524288
#define VSIDS_RESCALE (1LL << 50)
#define LUBY_BASE 32

/* Flat per-variable workspace offsets inside va[11 * MAX_VARS]. */
#define OFF_VAL       (0 * MAX_VARS)
#define OFF_LEVEL     (1 * MAX_VARS)
#define OFF_REASON    (2 * MAX_VARS)
#define OFF_PHASE     (3 * MAX_VARS)
#define OFF_SEEN      (4 * MAX_VARS)
#define OFF_ACT       (5 * MAX_VARS)
#define OFF_HEAP      (6 * MAX_VARS)
#define OFF_HPOS      (7 * MAX_VARS)
#define OFF_TRAIL     (8 * MAX_VARS)
#define OFF_TRAIL_LIM (9 * MAX_VARS)
#define OFF_LEARNT    (10 * MAX_VARS)

typedef struct {
    int64_t ls[MAX_LITS];
    int64_t cl[2 * MAX_CL]; /* cl[2*c] = off, cl[2*c+1] = len */
    int64_t wh[MAX_LITS_SPACE];
    int64_t wn[2 * MAX_CL];
    int64_t va[11 * MAX_VARS];
    int64_t n_vars;
    int64_t n_cl;
    int64_t lits_used;
    int64_t orig_cl;
    int64_t qhead;
    int64_t trail_len;
    int64_t dec_level;
    int64_t hsize;
    int64_t var_inc;
    int64_t conflicts;
    int64_t propagations;
    int64_t decisions;
    int64_t learned;
    int64_t restarts;
    int64_t luby_idx;
    int64_t next_restart;
    int64_t confl_since;
    int64_t unsat_init;
} Solver;

static uint32_t xs32(uint32_t x) {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t luby(int64_t i) {
    int64_t x = i;
    for (;;) {
        int64_t seq = 1;
        int64_t k = 1;
        while (seq < x) {
            k++;
            seq = (seq << 1) + 1;
        }
        if (seq == x) {
            return 1LL << (k - 1);
        }
        x -= (seq - 1) >> 1;
    }
}

static int64_t lit_val(const Solver *s, int64_t lit) {
    int64_t v = s->va[OFF_VAL + (lit >> 1)];
    if (v < 0) return -1;
    return v ^ (lit & 1);
}

static int heap_gt(const Solver *s, int64_t a, int64_t b) {
    int64_t aa = s->va[OFF_ACT + a];
    int64_t ab = s->va[OFF_ACT + b];
    return (aa > ab) || (aa == ab && a < b);
}

static void heap_sift_up(Solver *s, int64_t i) {
    int64_t *heap = s->va + OFF_HEAP;
    int64_t *hpos = s->va + OFF_HPOS;
    while (i > 0) {
        int64_t p = (i - 1) >> 1;
        int64_t vi = heap[i];
        int64_t vp = heap[p];
        if (!heap_gt(s, vi, vp)) break;
        heap[i] = vp;
        heap[p] = vi;
        hpos[vp] = i;
        hpos[vi] = p;
        i = p;
    }
}

static void heap_sift_down(Solver *s, int64_t i) {
    int64_t *heap = s->va + OFF_HEAP;
    int64_t *hpos = s->va + OFF_HPOS;
    int64_t n = s->hsize;
    for (;;) {
        int64_t l = (i << 1) + 1;
        int64_t r = l + 1;
        int64_t best = i;
        if (l < n && heap_gt(s, heap[l], heap[best])) best = l;
        if (r < n && heap_gt(s, heap[r], heap[best])) best = r;
        if (best == i) break;
        int64_t vi = heap[i];
        int64_t vb = heap[best];
        heap[i] = vb;
        heap[best] = vi;
        hpos[vb] = i;
        hpos[vi] = best;
        i = best;
    }
}

static void heap_insert(Solver *s, int64_t v) {
    if (s->va[OFF_HPOS + v] != -1) return;
    int64_t pos = s->hsize;
    s->va[OFF_HEAP + pos] = v;
    s->va[OFF_HPOS + v] = pos;
    s->hsize = pos + 1;
    heap_sift_up(s, pos);
}

static int64_t heap_pop(Solver *s) {
    int64_t top = s->va[OFF_HEAP];
    s->va[OFF_HPOS + top] = -1;
    s->hsize--;
    if (s->hsize > 0) {
        int64_t last = s->va[OFF_HEAP + s->hsize];
        s->va[OFF_HEAP] = last;
        s->va[OFF_HPOS + last] = 0;
        heap_sift_down(s, 0);
    }
    return top;
}

static void bump_var(Solver *s, int64_t v) {
    int64_t nv = s->va[OFF_ACT + v] + s->var_inc;
    s->va[OFF_ACT + v] = nv;
    if (nv > VSIDS_RESCALE) {
        for (int64_t i = 0; i < s->n_vars; i++) {
            s->va[OFF_ACT + i] >>= 20;
        }
        s->var_inc >>= 20;
        if (s->var_inc < 1) s->var_inc = 1;
    }
    int64_t pos = s->va[OFF_HPOS + v];
    if (pos != -1) heap_sift_up(s, pos);
}

static void solver_init(Solver *s, int64_t n_vars) {
    s->n_vars = n_vars;
    s->n_cl = 0;
    s->lits_used = 0;
    s->orig_cl = 0;
    s->qhead = 0;
    s->trail_len = 0;
    s->dec_level = 0;
    s->hsize = 0;
    s->var_inc = 1024;
    s->conflicts = 0;
    s->propagations = 0;
    s->decisions = 0;
    s->learned = 0;
    s->restarts = 0;
    s->luby_idx = 1;
    s->next_restart = LUBY_BASE;
    s->confl_since = 0;
    s->unsat_init = 0;
    for (int64_t l = 0; l < 2 * n_vars; l++) {
        s->wh[l] = -1;
    }
    for (int64_t v = 0; v < n_vars; v++) {
        s->va[OFF_VAL + v] = -1;
        s->va[OFF_LEVEL + v] = 0;
        s->va[OFF_REASON + v] = -1;
        s->va[OFF_PHASE + v] = 0;
        s->va[OFF_SEEN + v] = 0;
        s->va[OFF_ACT + v] = 0;
        s->va[OFF_HPOS + v] = -1;
        s->va[OFF_TRAIL_LIM + v] = 0;
    }
    for (int64_t v = 0; v < n_vars; v++) {
        heap_insert(s, v);
    }
}

static void add_watch(Solver *s, int64_t lit, int64_t slot) {
    s->wn[slot] = s->wh[lit];
    s->wh[lit] = slot;
}

static void enqueue_lit(Solver *s, int64_t lit, int64_t reason) {
    int64_t v = lit >> 1;
    s->va[OFF_VAL + v] = 1 - (lit & 1);
    s->va[OFF_LEVEL + v] = s->dec_level;
    s->va[OFF_REASON + v] = reason;
    s->va[OFF_TRAIL + s->trail_len] = lit;
    s->trail_len++;
}

static void add_clause(Solver *s, const int64_t *buf, int64_t len) {
    if (s->unsat_init) return;
    if (len == 0) {
        s->unsat_init = 1;
        return;
    }
    if (len == 1) {
        int64_t lv = lit_val(s, buf[0]);
        if (lv == 0) {
            s->unsat_init = 1;
        } else if (lv < 0) {
            enqueue_lit(s, buf[0], -1);
        }
        return;
    }
    if (s->n_cl >= MAX_CL || s->lits_used + len > MAX_LITS) return;
    int64_t c = s->n_cl;
    int64_t off = s->lits_used;
    for (int64_t i = 0; i < len; i++) {
        s->ls[off + i] = buf[i];
    }
    s->cl[2 * c] = off;
    s->cl[2 * c + 1] = len;
    add_watch(s, buf[0], 2 * c);
    add_watch(s, buf[1], 2 * c + 1);
    s->n_cl = c + 1;
    s->lits_used = off + len;
}

static int64_t propagate(Solver *s) {
    while (s->qhead < s->trail_len) {
        int64_t p = s->va[OFF_TRAIL + s->qhead];
        s->qhead++;
        s->propagations++;
        int64_t fl = p ^ 1;
        int64_t prev = -1;
        int64_t curr = s->wh[fl];
        while (curr != -1) {
            int64_t nxt = s->wn[curr];
            int64_t c = curr >> 1;
            int64_t off = s->cl[2 * c];
            int64_t len = s->cl[2 * c + 1];
            if (s->ls[off] == fl) {
                int64_t tmp = s->ls[off];
                s->ls[off] = s->ls[off + 1];
                s->ls[off + 1] = tmp;
            }
            int64_t first = s->ls[off];
            if (lit_val(s, first) == 1) {
                prev = curr;
                curr = nxt;
                continue;
            }
            int64_t found = -1;
            for (int64_t k = 2; k < len; k++) {
                if (lit_val(s, s->ls[off + k]) != 0) {
                    found = k;
                    break;
                }
            }
            if (found != -1) {
                int64_t cand = s->ls[off + found];
                s->ls[off + found] = s->ls[off + 1];
                s->ls[off + 1] = cand;
                if (prev == -1) {
                    s->wh[fl] = nxt;
                } else {
                    s->wn[prev] = nxt;
                }
                add_watch(s, cand, curr);
                curr = nxt;
            } else {
                prev = curr;
                curr = nxt;
                if (lit_val(s, first) == 0) {
                    s->qhead = s->trail_len;
                    return c;
                }
                enqueue_lit(s, first, c);
            }
        }
    }
    return -1;
}

static void backjump(Solver *s, int64_t bt_level) {
    int64_t lim = s->va[OFF_TRAIL_LIM + bt_level];
    while (s->trail_len > lim) {
        s->trail_len--;
        int64_t lit = s->va[OFF_TRAIL + s->trail_len];
        int64_t v = lit >> 1;
        s->va[OFF_PHASE + v] = s->va[OFF_VAL + v];
        s->va[OFF_VAL + v] = -1;
        s->va[OFF_REASON + v] = -1;
        s->va[OFF_LEVEL + v] = 0;
        heap_insert(s, v);
    }
    s->qhead = s->trail_len;
    s->dec_level = bt_level;
}

static void analyze_and_learn(Solver *s, int64_t confl) {
    int64_t path_c = 0;
    int64_t p = -1;
    int64_t idx = s->trail_len - 1;
    int64_t learnt_len = 1;
    int64_t cur_c = confl;
    for (;;) {
        if (cur_c != -1) {
            int64_t off = s->cl[2 * cur_c];
            int64_t len = s->cl[2 * cur_c + 1];
            int64_t start = (p == -1) ? 0 : 1;
            for (int64_t k = start; k < len; k++) {
                int64_t q = s->ls[off + k];
                int64_t v = q >> 1;
                if (s->va[OFF_SEEN + v] == 0 && s->va[OFF_LEVEL + v] > 0) {
                    s->va[OFF_SEEN + v] = 1;
                    bump_var(s, v);
                    if (s->va[OFF_LEVEL + v] == s->dec_level) {
                        path_c++;
                    } else {
                        s->va[OFF_LEARNT + learnt_len] = q;
                        learnt_len++;
                    }
                }
            }
        }
        while (s->va[OFF_SEEN + (s->va[OFF_TRAIL + idx] >> 1)] == 0) {
            idx--;
        }
        p = s->va[OFF_TRAIL + idx];
        idx--;
        int64_t pv = p >> 1;
        s->va[OFF_SEEN + pv] = 0;
        path_c--;
        if (path_c == 0) break;
        cur_c = s->va[OFF_REASON + pv];
    }
    s->va[OFF_LEARNT] = p ^ 1;
    for (int64_t k = 1; k < learnt_len; k++) {
        s->va[OFF_SEEN + (s->va[OFF_LEARNT + k] >> 1)] = 0;
    }
    int64_t bt_level = 0;
    if (learnt_len > 1) {
        int64_t max_i = 1;
        int64_t max_lvl = s->va[OFF_LEVEL + (s->va[OFF_LEARNT + 1] >> 1)];
        for (int64_t k = 2; k < learnt_len; k++) {
            int64_t lvl = s->va[OFF_LEVEL + (s->va[OFF_LEARNT + k] >> 1)];
            if (lvl > max_lvl) {
                max_lvl = lvl;
                max_i = k;
            }
        }
        int64_t tmp = s->va[OFF_LEARNT + 1];
        s->va[OFF_LEARNT + 1] = s->va[OFF_LEARNT + max_i];
        s->va[OFF_LEARNT + max_i] = tmp;
        bt_level = max_lvl;
    }
    backjump(s, bt_level);
    if (learnt_len == 1) {
        enqueue_lit(s, s->va[OFF_LEARNT], -1);
    } else if (s->n_cl < MAX_CL && s->lits_used + learnt_len <= MAX_LITS) {
        int64_t c = s->n_cl;
        int64_t off = s->lits_used;
        for (int64_t k = 0; k < learnt_len; k++) {
            s->ls[off + k] = s->va[OFF_LEARNT + k];
        }
        s->cl[2 * c] = off;
        s->cl[2 * c + 1] = learnt_len;
        add_watch(s, s->ls[off], 2 * c);
        add_watch(s, s->ls[off + 1], 2 * c + 1);
        enqueue_lit(s, s->ls[off], c);
        s->n_cl = c + 1;
        s->lits_used = off + learnt_len;
        s->learned++;
    } else {
        enqueue_lit(s, s->va[OFF_LEARNT], -1);
    }
    s->var_inc += s->var_inc >> 4;
}

static int64_t solve_cdcl(Solver *s) {
    if (s->unsat_init) return 0;
    for (;;) {
        int64_t confl = propagate(s);
        if (confl != -1) {
            s->conflicts++;
            s->confl_since++;
            if (s->dec_level == 0) return 0;
            analyze_and_learn(s, confl);
            if (s->confl_since >= s->next_restart) {
                s->restarts++;
                s->luby_idx++;
                s->confl_since = 0;
                s->next_restart = LUBY_BASE * luby(s->luby_idx);
                if (s->dec_level > 0) backjump(s, 0);
            }
        } else {
            int64_t next_v = -1;
            while (s->hsize > 0) {
                int64_t cand = heap_pop(s);
                if (s->va[OFF_VAL + cand] < 0) {
                    next_v = cand;
                    break;
                }
            }
            if (next_v == -1) return 1;
            s->va[OFF_TRAIL_LIM + s->dec_level] = s->trail_len;
            s->dec_level++;
            s->decisions++;
            int64_t pol = s->va[OFF_PHASE + next_v];
            int64_t dlit = (next_v << 1) | (1 - pol);
            enqueue_lit(s, dlit, -1);
        }
    }
}

static int64_t verify_model(const Solver *s) {
    for (int64_t c = 0; c < s->orig_cl; c++) {
        int64_t off = s->cl[2 * c];
        int64_t len = s->cl[2 * c + 1];
        int64_t sat = 0;
        for (int64_t k = 0; k < len; k++) {
            if (lit_val(s, s->ls[off + k]) == 1) {
                sat = 1;
                break;
            }
        }
        if (!sat) return 0;
    }
    return 1;
}

static void build_php(Solver *s, int64_t pigeons, int64_t holes, uint32_t seed) {
    int64_t n = pigeons * holes;
    solver_init(s, n);
    int64_t perm[MAX_VARS];
    for (int64_t i = 0; i < n; i++) perm[i] = i;
    uint32_t st = seed;
    for (int64_t i = n - 1; i > 0; i--) {
        st = xs32(st);
        int64_t j = (int64_t)(st % (uint32_t)(i + 1));
        int64_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }
    int64_t buf[16];
    for (int64_t p = 0; p < pigeons; p++) {
        for (int64_t h = 0; h < holes; h++) {
            buf[h] = perm[p * holes + h] << 1;
        }
        add_clause(s, buf, holes);
    }
    for (int64_t h = 0; h < holes; h++) {
        for (int64_t p1 = 0; p1 < pigeons; p1++) {
            for (int64_t p2 = p1 + 1; p2 < pigeons; p2++) {
                buf[0] = (perm[p1 * holes + h] << 1) | 1;
                buf[1] = (perm[p2 * holes + h] << 1) | 1;
                add_clause(s, buf, 2);
            }
        }
    }
    s->orig_cl = s->n_cl;
}

static void build_rand3sat(Solver *s, int64_t n_vars, int64_t n_clauses, uint32_t seed) {
    solver_init(s, n_vars);
    uint32_t st = seed;
    int64_t buf[3];
    for (int64_t c = 0; c < n_clauses; c++) {
        st = xs32(st);
        int64_t v0 = (int64_t)(st % (uint32_t)n_vars);
        st = xs32(st);
        int64_t v1 = (int64_t)(st % (uint32_t)(n_vars - 1));
        if (v1 >= v0) v1++;
        st = xs32(st);
        int64_t v2 = (int64_t)(st % (uint32_t)(n_vars - 2));
        int64_t lo = v0 < v1 ? v0 : v1;
        int64_t hi = v0 < v1 ? v1 : v0;
        if (v2 >= lo) v2++;
        if (v2 >= hi) v2++;
        st = xs32(st);
        buf[0] = (v0 << 1) | (int64_t)(st & 1U);
        buf[1] = (v1 << 1) | (int64_t)((st >> 1) & 1U);
        buf[2] = (v2 << 1) | (int64_t)((st >> 2) & 1U);
        add_clause(s, buf, 3);
    }
    s->orig_cl = s->n_cl;
}

static void build_graph3col(Solver *s, int64_t nv, int64_t ne, uint32_t seed) {
    solver_init(s, nv * 3);
    int64_t buf[3];
    for (int64_t u = 0; u < nv; u++) {
        buf[0] = (3 * u + 0) << 1;
        buf[1] = (3 * u + 1) << 1;
        buf[2] = (3 * u + 2) << 1;
        add_clause(s, buf, 3);
        for (int64_t c1 = 0; c1 < 3; c1++) {
            for (int64_t c2 = c1 + 1; c2 < 3; c2++) {
                buf[0] = ((3 * u + c1) << 1) | 1;
                buf[1] = ((3 * u + c2) << 1) | 1;
                add_clause(s, buf, 2);
            }
        }
    }
    uint32_t st = seed;
    for (int64_t e = 0; e < ne; e++) {
        st = xs32(st);
        int64_t u = (int64_t)(st % (uint32_t)nv);
        st = xs32(st);
        int64_t v = (int64_t)(st % (uint32_t)(nv - 1));
        if (v >= u) v++;
        for (int64_t col = 0; col < 3; col++) {
            buf[0] = ((3 * u + col) << 1) | 1;
            buf[1] = ((3 * v + col) << 1) | 1;
            add_clause(s, buf, 2);
        }
    }
    s->orig_cl = s->n_cl;
}

static void build_tseitin_torus(Solver *s, int64_t g, uint32_t seed) {
    /* g x g torus: 2*g*g edges (variables), g*g vertices of degree 4. */
    int64_t nv = g * g;
    int64_t ne = 2 * nv;
    solver_init(s, ne);
    uint32_t st = seed;
    int64_t par[64];
    int64_t sum_p = 0;
    for (int64_t i = 0; i < nv - 1; i++) {
        st = xs32(st);
        par[i] = (int64_t)(st & 1U);
        sum_p ^= par[i];
    }
    par[nv - 1] = sum_p ^ 1; /* Odd total charge -> guaranteed UNSAT. */
    int64_t buf[4];
    for (int64_t r = 0; r < g; r++) {
        for (int64_t c = 0; c < g; c++) {
            int64_t v = r * g + c;
            int64_t e0 = v;                                     /* right */
            int64_t e1 = r * g + ((c + g - 1) % g);             /* left */
            int64_t e2 = nv + v;                                /* down */
            int64_t e3 = nv + ((r + g - 1) % g) * g + c;        /* up */
            int64_t es[4] = {e0, e1, e2, e3};
            for (int64_t mask = 0; mask < 16; mask++) {
                int64_t bits = (mask & 1) + ((mask >> 1) & 1) +
                               ((mask >> 2) & 1) + ((mask >> 3) & 1);
                if ((bits & 1) != par[v]) {
                    for (int64_t b = 0; b < 4; b++) {
                        int64_t sgn = (mask >> b) & 1;
                        buf[b] = (es[b] << 1) | sgn;
                    }
                    add_clause(s, buf, 4);
                }
            }
        }
    }
    s->orig_cl = s->n_cl;
}

static uint64_t fold_result(uint64_t h, const Solver *s, int64_t sat, int64_t ok) {
    h = fnv64_i64(h, sat);
    h = fnv64_i64(h, ok);
    h = fnv64_i64(h, s->conflicts);
    h = fnv64_i64(h, s->propagations);
    h = fnv64_i64(h, s->decisions);
    h = fnv64_i64(h, s->learned);
    h = fnv64_i64(h, s->restarts);
    if (sat) {
        for (int64_t v = 0; v < s->n_vars; v++) {
            h = fnv64_i64(h, s->va[OFF_VAL + v]);
        }
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000) scale = (int64_t)v;
    }
    Solver *s = (Solver *)calloc(1, sizeof(Solver));
    if (!s) return 1;

    uint64_t checksum = 14695981039346656037ULL;
    int64_t total_inst = 0;
    int64_t total_sat = 0;
    int64_t total_unsat = 0;
    int64_t total_verified = 0;
    int64_t total_confl = 0;
    int64_t total_props = 0;
    int64_t total_decs = 0;
    int64_t total_learnt = 0;
    int64_t total_restarts = 0;

    for (int64_t r = 0; r < scale; r++) {
        uint32_t base = (uint32_t)(0x9E3779B9U + (uint32_t)r * 0x7F4A7C15U);

        /* 1. Two permuted PHP(7, 6) UNSAT instances */
        for (int64_t i = 0; i < 2; i++) {
            build_php(s, 7, 6, base ^ (uint32_t)(0x11111111U * (uint32_t)(i + 1)));
            int64_t sat = solve_cdcl(s);
            int64_t ok = sat ? verify_model(s) : 1;
            checksum = fold_result(checksum, s, sat, ok);
            total_inst++;
            total_sat += sat;
            total_unsat += 1 - sat;
            total_verified += ok;
            total_confl += s->conflicts;
            total_props += s->propagations;
            total_decs += s->decisions;
            total_learnt += s->learned;
            total_restarts += s->restarts;
        }

        /* 2. Ten critical-ratio random 3-SAT instances (n=96, m=408) */
        for (int64_t i = 0; i < 10; i++) {
            build_rand3sat(s, 96, 408, base ^ (uint32_t)(0x22222222U + (uint32_t)i * 0x01010101U));
            int64_t sat = solve_cdcl(s);
            int64_t ok = sat ? verify_model(s) : 1;
            checksum = fold_result(checksum, s, sat, ok);
            total_inst++;
            total_sat += sat;
            total_unsat += 1 - sat;
            total_verified += ok;
            total_confl += s->conflicts;
            total_props += s->propagations;
            total_decs += s->decisions;
            total_learnt += s->learned;
            total_restarts += s->restarts;
        }

        /* 3. Six graph 3-coloring instances (nv=32 -> 96 vars, ne=78) */
        for (int64_t i = 0; i < 6; i++) {
            build_graph3col(s, 32, 78, base ^ (uint32_t)(0x33333333U + (uint32_t)i * 0x0305070BU));
            int64_t sat = solve_cdcl(s);
            int64_t ok = sat ? verify_model(s) : 1;
            checksum = fold_result(checksum, s, sat, ok);
            total_inst++;
            total_sat += sat;
            total_unsat += 1 - sat;
            total_verified += ok;
            total_confl += s->conflicts;
            total_props += s->propagations;
            total_decs += s->decisions;
            total_learnt += s->learned;
            total_restarts += s->restarts;
        }

        /* 4. Two Tseitin XOR-parity 4x4 torus UNSAT instances */
        for (int64_t i = 0; i < 2; i++) {
            build_tseitin_torus(s, 4, base ^ (uint32_t)(0x44444444U + (uint32_t)i * 0x13579BDFU));
            int64_t sat = solve_cdcl(s);
            int64_t ok = sat ? verify_model(s) : 1;
            checksum = fold_result(checksum, s, sat, ok);
            total_inst++;
            total_sat += sat;
            total_unsat += 1 - sat;
            total_verified += ok;
            total_confl += s->conflicts;
            total_props += s->propagations;
            total_decs += s->decisions;
            total_learnt += s->learned;
            total_restarts += s->restarts;
        }
    }

    printf("sat_cdcl_watched_vsids scale=%lld instances=%lld sat=%lld unsat=%lld verified=%lld\n",
           (long long)scale, (long long)total_inst, (long long)total_sat,
           (long long)total_unsat, (long long)total_verified);
    printf("stats conflicts=%lld propagations=%lld decisions=%lld learned=%lld restarts=%lld\n",
           (long long)total_confl, (long long)total_props, (long long)total_decs,
           (long long)total_learnt, (long long)total_restarts);
    printf("result fnv64=%016llx\n", (unsigned long long)checksum);

    free(s);
    return 0;
}
