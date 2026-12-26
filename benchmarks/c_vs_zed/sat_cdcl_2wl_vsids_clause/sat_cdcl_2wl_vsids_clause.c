/*
 * Deterministic CDCL SAT Solver Benchmark (C99, bit-exact parity with Pure Zed).
 *
 * Features: 2-watched literals (2WL) with intrusive watch lists, integer EVSIDS
 * binary max-heap variable ordering, 1-UIP conflict analysis with clause learning,
 * non-chronological backjumping, phase saving, and Luby restarts across four
 * deterministic CNF families:
 *   1. Pigeonhole Principle PHP(n+1, n) (UNSAT)
 *   2. Critical-ratio Random 3-SAT (m/n ~ 4.26, SAT & UNSAT)
 *   3. Graph 3-Coloring on deterministic graphs (SAT & UNSAT)
 *   4. Tseitin XOR-Parity Grid instances (UNSAT & SAT)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_VARS 256
#define MAX_CL 65536
#define MAX_LITS 524288
#define VSIDS_INIT (1LL << 20)
#define VSIDS_LIMIT (1LL << 50)
#define LUBY_BASE 32

typedef struct {
    int n_vars;
    int orig_cl;
    int cl_count;
    int lit_count;
    int dl;
    int trail_len;
    int qhead;
    int heap_sz;
    int seen_stamp;
    int unsat;
    int64_t var_inc;
    int64_t decisions;
    int64_t propagations;
    int64_t conflicts;
    int64_t learned;
    int64_t restarts;
    int64_t backjumps;

    int cl_lits[MAX_LITS];
    int cl_off[MAX_CL];
    int cl_len[MAX_CL];
    int w_head[MAX_VARS * 2];
    int w_next[MAX_CL * 2];

    int val[MAX_VARS];
    int level[MAX_VARS];
    int reason[MAX_VARS];
    int phase[MAX_VARS];
    int seen[MAX_VARS];
    int64_t act[MAX_VARS];
    int heap[MAX_VARS];
    int hpos[MAX_VARS];
    int trail[MAX_VARS];
    int trail_lim[MAX_VARS];
    int learnt[MAX_VARS];
} Solver;

typedef struct {
    uint64_t h;
    int64_t inst;
    int64_t sat;
    int64_t unsat;
    int64_t verified;
    int64_t decisions;
    int64_t propagations;
    int64_t conflicts;
    int64_t learned;
    int64_t restarts;
    int64_t backjumps;
} BenchAcc;

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint32_t rng_next(uint32_t *st) {
    uint32_t x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = x;
    return x;
}

static inline int luby(int i) {
    int size = 1;
    int seq = 0;
    while (size < i + 1) {
        seq++;
        size = 2 * size + 1;
    }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i = i % size;
    }
    return 1 << seq;
}

static inline int lit_val(const Solver *s, int lit) {
    int v = s->val[lit >> 1];
    if (v < 0) return -1;
    return v ^ (lit & 1);
}

static inline int heap_better(const Solver *s, int a, int b) {
    if (s->act[a] != s->act[b]) return s->act[a] > s->act[b];
    return a < b;
}

static void heap_sift_up(Solver *s, int v) {
    int pos = s->hpos[v];
    while (pos > 0) {
        int par = (pos - 1) >> 1;
        int pv = s->heap[par];
        if (!heap_better(s, v, pv)) break;
        s->heap[pos] = pv;
        s->hpos[pv] = pos;
        pos = par;
    }
    s->heap[pos] = v;
    s->hpos[v] = pos;
}

static void heap_sift_down(Solver *s, int pos) {
    int v = s->heap[pos];
    int sz = s->heap_sz;
    for (;;) {
        int l = pos * 2 + 1;
        if (l >= sz) break;
        int r = l + 1;
        int best = l;
        if (r < sz && heap_better(s, s->heap[r], s->heap[l])) {
            best = r;
        }
        int bv = s->heap[best];
        if (!heap_better(s, bv, v)) break;
        s->heap[pos] = bv;
        s->hpos[bv] = pos;
        pos = best;
    }
    s->heap[pos] = v;
    s->hpos[v] = pos;
}

static void heap_push(Solver *s, int v) {
    if (s->hpos[v] >= 0) return;
    int pos = s->heap_sz;
    s->heap_sz = pos + 1;
    s->heap[pos] = v;
    s->hpos[v] = pos;
    heap_sift_up(s, v);
}

static int heap_pop(Solver *s) {
    if (s->heap_sz <= 0) return -1;
    int top = s->heap[0];
    s->hpos[top] = -1;
    int last_idx = s->heap_sz - 1;
    s->heap_sz = last_idx;
    if (last_idx > 0) {
        int lv = s->heap[last_idx];
        s->heap[0] = lv;
        s->hpos[lv] = 0;
        heap_sift_down(s, 0);
    }
    return top;
}

static void rescale_activities(Solver *s) {
    for (int v = 0; v < s->n_vars; v++) {
        s->act[v] >>= 25;
    }
    s->var_inc >>= 25;
    if (s->var_inc < 1) s->var_inc = 1;
}

static void bump_var(Solver *s, int v) {
    s->act[v] += s->var_inc;
    if (s->act[v] > VSIDS_LIMIT) {
        rescale_activities(s);
    }
    if (s->hpos[v] >= 0) {
        heap_sift_up(s, v);
    }
}

static void solver_init(Solver *s, int n_vars) {
    s->n_vars = n_vars;
    s->orig_cl = 0;
    s->cl_count = 0;
    s->lit_count = 0;
    s->dl = 0;
    s->trail_len = 0;
    s->qhead = 0;
    s->heap_sz = 0;
    s->seen_stamp = 0;
    s->unsat = 0;
    s->var_inc = VSIDS_INIT;
    s->decisions = 0;
    s->propagations = 0;
    s->conflicts = 0;
    s->learned = 0;
    s->restarts = 0;
    s->backjumps = 0;

    for (int i = 0; i < n_vars * 2; i++) {
        s->w_head[i] = -1;
    }
    for (int v = 0; v < n_vars; v++) {
        s->val[v] = -1;
        s->level[v] = 0;
        s->reason[v] = -1;
        s->phase[v] = 0;
        s->seen[v] = 0;
        s->act[v] = 0;
        s->hpos[v] = -1;
        heap_push(s, v);
    }
}

static inline void enqueue_lit(Solver *s, int lit, int reason_cid) {
    int v = lit >> 1;
    s->val[v] = (lit & 1) ^ 1;
    s->level[v] = s->dl;
    s->reason[v] = reason_cid;
    s->trail[s->trail_len++] = lit;
}

static int add_clause(Solver *s, const int *lits, int len, int is_orig) {
    if (len == 0) {
        s->unsat = 1;
        return -1;
    }
    if (len == 1) {
        int lv = lit_val(s, lits[0]);
        if (lv == 0) {
            s->unsat = 1;
        } else if (lv < 0) {
            enqueue_lit(s, lits[0], -1);
        }
        return -1;
    }
    if (s->cl_count >= MAX_CL || s->lit_count + len > MAX_LITS) {
        return -1;
    }
    int cid = s->cl_count++;
    int off = s->lit_count;
    s->cl_off[cid] = off;
    s->cl_len[cid] = len;
    for (int i = 0; i < len; i++) {
        s->cl_lits[off + i] = lits[i];
    }
    s->lit_count = off + len;
    if (is_orig) s->orig_cl = s->cl_count;

    int l0 = lits[0];
    int l1 = lits[1];
    int wn0 = cid * 2;
    int wn1 = wn0 + 1;
    s->w_next[wn0] = s->w_head[l0];
    s->w_head[l0] = wn0;
    s->w_next[wn1] = s->w_head[l1];
    s->w_head[l1] = wn1;
    return cid;
}

static int propagate(Solver *s) {
    while (s->qhead < s->trail_len) {
        int p = s->trail[s->qhead++];
        s->propagations++;
        int flit = p ^ 1;
        int prev = -1;
        int cur = s->w_head[flit];
        while (cur >= 0) {
            int nxt = s->w_next[cur];
            int cid = cur >> 1;
            int slot = cur & 1;
            int oslot = slot ^ 1;
            int off = s->cl_off[cid];
            int len = s->cl_len[cid];
            int other = s->cl_lits[off + oslot];
            if (lit_val(s, other) == 1) {
                prev = cur;
                cur = nxt;
                continue;
            }
            int moved = 0;
            for (int k = 2; k < len; k++) {
                int cand = s->cl_lits[off + k];
                if (lit_val(s, cand) != 0) {
                    s->cl_lits[off + slot] = cand;
                    s->cl_lits[off + k] = flit;
                    if (prev < 0) {
                        s->w_head[flit] = nxt;
                    } else {
                        s->w_next[prev] = nxt;
                    }
                    s->w_next[cur] = s->w_head[cand];
                    s->w_head[cand] = cur;
                    moved = 1;
                    break;
                }
            }
            if (moved) {
                cur = nxt;
                continue;
            }
            prev = cur;
            cur = nxt;
            int ov = lit_val(s, other);
            if (ov == 0) {
                return cid;
            }
            if (ov < 0) {
                enqueue_lit(s, other, cid);
            }
        }
    }
    return -1;
}

static void backtrack(Solver *s, int target_dl) {
    int lim = s->trail_lim[target_dl];
    while (s->trail_len > lim) {
        s->trail_len--;
        int v = s->trail[s->trail_len] >> 1;
        s->phase[v] = s->val[v];
        s->val[v] = -1;
        s->reason[v] = -1;
        if (s->hpos[v] < 0) {
            heap_push(s, v);
        }
    }
    s->dl = target_dl;
    s->qhead = s->trail_len;
}

static int analyze(Solver *s, int confl, int *out_len) {
    s->seen_stamp++;
    int stamp = s->seen_stamp;
    int llen = 1;
    s->learnt[0] = 0;
    int path_c = 0;
    int t_idx = s->trail_len - 1;
    int cid = confl;
    int p_var = -1;

    for (;;) {
        int off = s->cl_off[cid];
        int len = s->cl_len[cid];
        for (int i = 0; i < len; i++) {
            int q = s->cl_lits[off + i];
            int v = q >> 1;
            if (v == p_var) continue;
            if (s->seen[v] != stamp && s->level[v] > 0) {
                s->seen[v] = stamp;
                bump_var(s, v);
                if (s->level[v] == s->dl) {
                    path_c++;
                } else {
                    s->learnt[llen++] = q;
                }
            }
        }
        while (s->seen[s->trail[t_idx] >> 1] != stamp) {
            t_idx--;
        }
        int p_lit = s->trail[t_idx];
        p_var = p_lit >> 1;
        t_idx--;
        s->seen[p_var] = 0;
        path_c--;
        if (path_c == 0) {
            s->learnt[0] = p_lit ^ 1;
            break;
        }
        cid = s->reason[p_var];
    }

    int bt_level = 0;
    if (llen > 1) {
        int best_i = 1;
        int max_lv = s->level[s->learnt[1] >> 1];
        for (int i = 2; i < llen; i++) {
            int lv = s->level[s->learnt[i] >> 1];
            if (lv > max_lv) {
                max_lv = lv;
                best_i = i;
            }
        }
        int tmp = s->learnt[1];
        s->learnt[1] = s->learnt[best_i];
        s->learnt[best_i] = tmp;
        bt_level = max_lv;
    }

    s->var_inc += (s->var_inc >> 4);
    if (s->var_inc > VSIDS_LIMIT) {
        rescale_activities(s);
    }

    *out_len = llen;
    return bt_level;
}

static int pick_branch_var(Solver *s) {
    while (s->heap_sz > 0) {
        int v = heap_pop(s);
        if (s->val[v] < 0) return v;
    }
    return -1;
}

static int solve(Solver *s) {
    if (s->unsat) return 0;
    if (propagate(s) >= 0) return 0;

    int rest_idx = 0;
    int rest_lim = LUBY_BASE * luby(0);
    int confl_since = 0;

    for (;;) {
        int confl = propagate(s);
        if (confl >= 0) {
            s->conflicts++;
            confl_since++;
            if (s->dl == 0) return 0;
            int llen = 0;
            int bt = analyze(s, confl, &llen);
            if (bt < s->dl - 1) s->backjumps++;
            backtrack(s, bt);
            if (llen == 1) {
                enqueue_lit(s, s->learnt[0], -1);
            } else {
                int lcid = add_clause(s, s->learnt, llen, 0);
                enqueue_lit(s, s->learnt[0], lcid);
            }
            s->learned++;
        } else {
            if (confl_since >= rest_lim) {
                if (s->dl > 0) backtrack(s, 0);
                s->restarts++;
                rest_idx++;
                rest_lim = LUBY_BASE * luby(rest_idx);
                confl_since = 0;
            }
            int v = pick_branch_var(s);
            if (v < 0) return 1;
            s->trail_lim[s->dl] = s->trail_len;
            s->dl++;
            int sign = (s->phase[v] == 1) ? 0 : 1;
            enqueue_lit(s, v * 2 + sign, -1);
            s->decisions++;
        }
    }
}

static int verify_model(const Solver *s) {
    for (int v = 0; v < s->n_vars; v++) {
        if (s->val[v] != 0 && s->val[v] != 1) return 0;
    }
    for (int c = 0; c < s->orig_cl; c++) {
        int off = s->cl_off[c];
        int len = s->cl_len[c];
        int sat = 0;
        for (int i = 0; i < len; i++) {
            if (lit_val(s, s->cl_lits[off + i]) == 1) {
                sat = 1;
                break;
            }
        }
        if (!sat) return 0;
    }
    return 1;
}

static void record_result(BenchAcc *acc, const Solver *s, int is_sat) {
    acc->inst++;
    if (is_sat) {
        acc->sat++;
        int ok = verify_model(s);
        acc->verified += ok;
        acc->h = fnv64_step(acc->h, (int64_t)(1000 + ok));
        for (int v = 0; v < s->n_vars; v++) {
            acc->h = fnv64_step(acc->h, (int64_t)s->val[v]);
        }
    } else {
        acc->unsat++;
        acc->h = fnv64_step(acc->h, 2000LL);
    }
    acc->h = fnv64_step(acc->h, s->decisions);
    acc->h = fnv64_step(acc->h, s->propagations);
    acc->h = fnv64_step(acc->h, s->conflicts);
    acc->h = fnv64_step(acc->h, s->learned);
    acc->h = fnv64_step(acc->h, s->restarts);
    acc->h = fnv64_step(acc->h, s->backjumps);

    acc->decisions += s->decisions;
    acc->propagations += s->propagations;
    acc->conflicts += s->conflicts;
    acc->learned += s->learned;
    acc->restarts += s->restarts;
    acc->backjumps += s->backjumps;
}

static void build_php(Solver *s, int holes) {
    int pigeons = holes + 1;
    solver_init(s, pigeons * holes);
    int buf[32];
    for (int p = 0; p < pigeons; p++) {
        for (int h = 0; h < holes; h++) {
            buf[h] = (p * holes + h) * 2;
        }
        add_clause(s, buf, holes, 1);
    }
    for (int h = 0; h < holes; h++) {
        for (int p1 = 0; p1 < pigeons; p1++) {
            for (int p2 = p1 + 1; p2 < pigeons; p2++) {
                buf[0] = (p1 * holes + h) * 2 + 1;
                buf[1] = (p2 * holes + h) * 2 + 1;
                add_clause(s, buf, 2, 1);
            }
        }
    }
}

static void build_rand_3sat(Solver *s, int n_vars, int n_clauses, uint32_t seed) {
    solver_init(s, n_vars);
    uint32_t st = seed;
    int buf[3];
    for (int c = 0; c < n_clauses; c++) {
        int v0 = (int)(rng_next(&st) % (uint32_t)n_vars);
        int v1 = (int)(rng_next(&st) % (uint32_t)(n_vars - 1));
        if (v1 >= v0) v1++;
        int v2 = (int)(rng_next(&st) % (uint32_t)(n_vars - 2));
        int lo = v0 < v1 ? v0 : v1;
        int hi = v0 < v1 ? v1 : v0;
        if (v2 >= lo) v2++;
        if (v2 >= hi) v2++;
        int s0 = (int)(rng_next(&st) & 1U);
        int s1 = (int)(rng_next(&st) & 1U);
        int s2 = (int)(rng_next(&st) & 1U);
        buf[0] = v0 * 2 + s0;
        buf[1] = v1 * 2 + s1;
        buf[2] = v2 * 2 + s2;
        add_clause(s, buf, 3, 1);
    }
}

static void build_graph_3col(Solver *s, int n_nodes, int edge_pct, uint32_t seed) {
    solver_init(s, n_nodes * 3);
    uint32_t st = seed;
    int buf[3];
    for (int u = 0; u < n_nodes; u++) {
        buf[0] = (u * 3 + 0) * 2;
        buf[1] = (u * 3 + 1) * 2;
        buf[2] = (u * 3 + 2) * 2;
        add_clause(s, buf, 3, 1);
        for (int c1 = 0; c1 < 3; c1++) {
            for (int c2 = c1 + 1; c2 < 3; c2++) {
                buf[0] = (u * 3 + c1) * 2 + 1;
                buf[1] = (u * 3 + c2) * 2 + 1;
                add_clause(s, buf, 2, 1);
            }
        }
    }
    for (int u = 0; u < n_nodes; u++) {
        for (int v = u + 1; v < n_nodes; v++) {
            if ((int)(rng_next(&st) % 100U) < edge_pct) {
                for (int col = 0; col < 3; col++) {
                    buf[0] = (u * 3 + col) * 2 + 1;
                    buf[1] = (v * 3 + col) * 2 + 1;
                    add_clause(s, buf, 2, 1);
                }
            }
        }
    }
}

static void build_tseitin_torus(Solver *s, int rows, int cols, int odd_parity) {
    int n_nodes = rows * cols;
    int n_edges = n_nodes * 2;
    solver_init(s, n_edges);
    int buf[4];
    for (int r = 0; r < rows; r++) {
        for (int c = 0; c < cols; c++) {
            int u = r * cols + c;
            int e_right = u;
            int e_left = r * cols + ((c + cols - 1) % cols);
            int e_down = n_nodes + u;
            int e_up = n_nodes + (((r + rows - 1) % rows) * cols + c);
            int e[4] = {e_right, e_left, e_down, e_up};
            int target = (u == 0 && odd_parity) ? 1 : 0;
            for (int mask = 0; mask < 16; mask++) {
                int pop = ((mask >> 0) & 1) + ((mask >> 1) & 1) +
                          ((mask >> 2) & 1) + ((mask >> 3) & 1);
                if ((pop & 1) != target) {
                    for (int b = 0; b < 4; b++) {
                        int is_one = (mask >> b) & 1;
                        buf[b] = e[b] * 2 + is_one;
                    }
                    add_clause(s, buf, 4, 1);
                }
            }
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000) scale = (int)v;
    }

    Solver *s = (Solver *)calloc(1, sizeof(Solver));
    BenchAcc acc = {0};
    acc.h = 14695981039346656037ULL;

    for (int rep = 0; rep < scale; rep++) {
        uint32_t base_seed = 0x9E3779B9U ^ (uint32_t)(rep * 2654435761U);

        /* Family 1: Pigeonhole Principle PHP(6,5) and PHP(7,6) (UNSAT) */
        build_php(s, 5);
        record_result(&acc, s, solve(s));
        build_php(s, 6);
        record_result(&acc, s, solve(s));

        /* Family 2: Critical-Ratio Random 3-SAT (n=96, m=409, 12 instances) */
        for (int k = 0; k < 12; k++) {
            uint32_t sd = base_seed ^ (uint32_t)((k + 1) * 1664525U + 1013904223U);
            if (sd == 0) sd = 1;
            build_rand_3sat(s, 96, 409, sd);
            record_result(&acc, s, solve(s));
        }

        /* Family 3: Graph 3-Coloring (n=28, dense random graphs, 4 instances) */
        for (int k = 0; k < 4; k++) {
            uint32_t sd = base_seed ^ (uint32_t)((k + 17) * 22695477U + 1U);
            if (sd == 0) sd = 1;
            int pct = 20 + (k % 2) * 8;
            build_graph_3col(s, 28, pct, sd);
            record_result(&acc, s, solve(s));
        }

        /* Family 4: Tseitin 4x4 Torus Parity (UNSAT odd + SAT even) */
        build_tseitin_torus(s, 4, 4, 1);
        record_result(&acc, s, solve(s));
        build_tseitin_torus(s, 4, 4, 0);
        record_result(&acc, s, solve(s));
    }

    printf("sat_cdcl_2wl_vsids_clause scale=%d instances=%lld sat=%lld unsat=%lld verified=%lld\n",
           scale, (long long)acc.inst, (long long)acc.sat, (long long)acc.unsat,
           (long long)acc.verified);
    printf("stats decisions=%lld propagations=%lld conflicts=%lld learned=%lld restarts=%lld backjumps=%lld\n",
           (long long)acc.decisions, (long long)acc.propagations, (long long)acc.conflicts,
           (long long)acc.learned, (long long)acc.restarts, (long long)acc.backjumps);
    printf("result fnv64=%016llx\n", (unsigned long long)acc.h);

    free(s);
    return 0;
}
