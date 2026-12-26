/*
 * Iterative Tarjan Strongly Connected Components (SCC) + Implication-Graph 2-SAT
 * Solver & Dual Certificate Verifier on Random k-Implication Instances (C99).
 *
 * Bit-exact C99 counterpart to `graph_tarjan_scc_2sat_solver.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_INSTANCES = 48,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 135792468,
    SEED_STRIDE = 26544357
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n_vars;
    int64_t n_clauses;
    int64_t *cl_a;
    int64_t *cl_b;
} SatInstance;

typedef struct {
    int64_t n_lits;
    int64_t n_edges;
    int64_t *row_ptr;
    int64_t *col_idx;
} ImplGraph;

typedef struct {
    int64_t *comp;
    int64_t *comp_size;
    int64_t num_scc;
    int64_t max_scc;
    int64_t nontrivial;
} TarjanResult;

typedef struct {
    int64_t total_vars;
    int64_t total_clauses;
    int64_t total_edges;
    int64_t total_sccs;
    int64_t total_nontrivial;
    int64_t max_scc;
    int64_t sat_count;
    int64_t unsat_count;
    int64_t sat_verified;
    int64_t unsat_verified;
    int64_t cert_hops;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t eval_lit(const int64_t *assign, int64_t lit) {
    return assign[lit >> 1] ^ (lit & 1);
}

static int64_t rand_lit(int64_t *state, int64_t n_vars) {
    int64_t s = lcg_next(*state);
    *state = s;
    int64_t v = (s >> 8) % n_vars;
    int64_t pol = (s >> 23) & 1;
    return v * 2 + pol;
}

static SatInstance gen_instance(int64_t inst_idx) {
    int64_t n_vars = 256 + (inst_idx % 4) * 128;
    int64_t k_imp = 3 + (inst_idx % 4);
    int64_t kind = inst_idx % 3;
    int64_t s = lcg_next((SEED_BASE + inst_idx * SEED_STRIDE) & M31);

    int64_t n_chains = 0;
    int64_t extra = 0;
    if (kind == 0) {
        n_chains = (n_vars * 3) / (2 * k_imp);
        extra = n_vars;
    } else if (kind == 1) {
        n_chains = (n_vars * 11) / (10 * k_imp);
    } else {
        n_chains = (n_vars * 9) / (5 * k_imp);
    }
    int64_t n_clauses = n_chains * k_imp + extra;

    int64_t *cl_a = (int64_t *)malloc((size_t)n_clauses * sizeof(int64_t));
    int64_t *cl_b = (int64_t *)malloc((size_t)n_clauses * sizeof(int64_t));
    if (!cl_a || !cl_b) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t *planted = NULL;
    if (kind == 0) {
        planted = (int64_t *)malloc((size_t)n_vars * sizeof(int64_t));
        if (!planted) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
        for (int64_t v = 0; v < n_vars; ++v) {
            s = lcg_next(s);
            planted[v] = (s >> 15) & 1;
        }
    }

    int64_t ci = 0;
    for (int64_t c = 0; c < n_chains; ++c) {
        int64_t cur = rand_lit(&s, n_vars);
        for (int64_t step = 0; step < k_imp; ++step) {
            int64_t nxt = rand_lit(&s, n_vars);
            if (nxt == cur) {
                nxt ^= 1;
            }
            int64_t a = cur ^ 1;
            int64_t b = nxt;
            if (kind == 0) {
                if (eval_lit(planted, a) == 0 && eval_lit(planted, b) == 0) {
                    b ^= 1;
                    nxt = b;
                }
            }
            cl_a[ci] = a;
            cl_b[ci] = b;
            ci += 1;
            cur = nxt;
        }
    }

    for (int64_t e = 0; e < extra; ++e) {
        int64_t a = rand_lit(&s, n_vars);
        int64_t b = rand_lit(&s, n_vars);
        if (eval_lit(planted, a) == 0 && eval_lit(planted, b) == 0) {
            b ^= 1;
        }
        cl_a[ci] = a;
        cl_b[ci] = b;
        ci += 1;
    }

    free(planted);

    SatInstance inst;
    inst.n_vars = n_vars;
    inst.n_clauses = n_clauses;
    inst.cl_a = cl_a;
    inst.cl_b = cl_b;
    return inst;
}

static ImplGraph build_implication_csr(const SatInstance *inst) {
    int64_t n_lits = inst->n_vars * 2;
    int64_t n_edges = inst->n_clauses * 2;
    int64_t *deg = (int64_t *)calloc((size_t)n_lits, sizeof(int64_t));
    int64_t *row_ptr = (int64_t *)malloc((size_t)(n_lits + 1) * sizeof(int64_t));
    int64_t *cursor = (int64_t *)malloc((size_t)n_lits * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)n_edges * sizeof(int64_t));
    if (!deg || !row_ptr || !cursor || !col_idx) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    for (int64_t i = 0; i < inst->n_clauses; ++i) {
        deg[inst->cl_a[i] ^ 1] += 1;
        deg[inst->cl_b[i] ^ 1] += 1;
    }

    row_ptr[0] = 0;
    for (int64_t u = 0; u < n_lits; ++u) {
        cursor[u] = row_ptr[u];
        row_ptr[u + 1] = row_ptr[u] + deg[u];
    }

    for (int64_t i = 0; i < inst->n_clauses; ++i) {
        int64_t u1 = inst->cl_a[i] ^ 1;
        int64_t p1 = cursor[u1];
        col_idx[p1] = inst->cl_b[i];
        cursor[u1] = p1 + 1;

        int64_t u2 = inst->cl_b[i] ^ 1;
        int64_t p2 = cursor[u2];
        col_idx[p2] = inst->cl_a[i];
        cursor[u2] = p2 + 1;
    }

    free(deg);
    free(cursor);

    ImplGraph g;
    g.n_lits = n_lits;
    g.n_edges = n_edges;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    return g;
}

static TarjanResult run_tarjan_scc(const ImplGraph *g) {
    int64_t n = g->n_lits;
    int64_t *disc = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *low = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *on_stk = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *t_stk = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *stk_u = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *stk_ei = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *comp = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *comp_size = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!disc || !low || !on_stk || !t_stk || !stk_u || !stk_ei || !comp || !comp_size) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    for (int64_t i = 0; i < n; ++i) {
        disc[i] = -1;
        comp[i] = -1;
    }

    int64_t timer = 0;
    int64_t tsp = 0;
    int64_t num_scc = 0;
    int64_t max_scc = 0;
    int64_t nontrivial = 0;

    for (int64_t root = 0; root < n; ++root) {
        if (disc[root] != -1) {
            continue;
        }
        int64_t dsp = 1;
        stk_u[0] = root;
        stk_ei[0] = g->row_ptr[root];
        disc[root] = timer;
        low[root] = timer;
        timer += 1;
        t_stk[tsp] = root;
        tsp += 1;
        on_stk[root] = 1;

        while (dsp > 0) {
            int64_t top = dsp - 1;
            int64_t u = stk_u[top];
            int64_t ei = stk_ei[top];
            int64_t end_e = g->row_ptr[u + 1];
            if (ei < end_e) {
                stk_ei[top] = ei + 1;
                int64_t w = g->col_idx[ei];
                if (disc[w] == -1) {
                    disc[w] = timer;
                    low[w] = timer;
                    timer += 1;
                    t_stk[tsp] = w;
                    tsp += 1;
                    on_stk[w] = 1;
                    stk_u[dsp] = w;
                    stk_ei[dsp] = g->row_ptr[w];
                    dsp += 1;
                } else if (on_stk[w] == 1) {
                    if (disc[w] < low[u]) {
                        low[u] = disc[w];
                    }
                }
            } else {
                dsp -= 1;
                if (low[u] == disc[u]) {
                    int64_t sz = 0;
                    int done = 0;
                    while (!done) {
                        tsp -= 1;
                        int64_t x = t_stk[tsp];
                        on_stk[x] = 0;
                        comp[x] = num_scc;
                        sz += 1;
                        if (x == u) {
                            done = 1;
                        }
                    }
                    comp_size[num_scc] = sz;
                    num_scc += 1;
                    if (sz > max_scc) {
                        max_scc = sz;
                    }
                    if (sz >= 2) {
                        nontrivial += 1;
                    }
                }
                if (dsp > 0) {
                    int64_t p = stk_u[dsp - 1];
                    if (low[u] < low[p]) {
                        low[p] = low[u];
                    }
                }
            }
        }
    }

    free(disc);
    free(low);
    free(on_stk);
    free(t_stk);
    free(stk_u);
    free(stk_ei);

    TarjanResult tr;
    tr.comp = comp;
    tr.comp_size = comp_size;
    tr.num_scc = num_scc;
    tr.max_scc = max_scc;
    tr.nontrivial = nontrivial;
    return tr;
}

static int64_t verify_tarjan_invariants(const ImplGraph *g, const TarjanResult *tr) {
    int64_t err = 0;
    int64_t sum_sz = 0;
    for (int64_t c = 0; c < tr->num_scc; ++c) {
        sum_sz += tr->comp_size[c];
    }
    if (sum_sz != g->n_lits) {
        err += 1;
    }
    for (int64_t u = 0; u < g->n_lits; ++u) {
        int64_t cu = tr->comp[u];
        if (cu < 0 || cu >= tr->num_scc) {
            err += 1;
        }
        for (int64_t ei = g->row_ptr[u]; ei < g->row_ptr[u + 1]; ++ei) {
            int64_t w = g->col_idx[ei];
            if (cu < tr->comp[w]) {
                err += 1;
            }
        }
    }
    return err;
}

static int has_directed_edge(const ImplGraph *g, int64_t u, int64_t w) {
    for (int64_t ei = g->row_ptr[u]; ei < g->row_ptr[u + 1]; ++ei) {
        if (g->col_idx[ei] == w) {
            return 1;
        }
    }
    return 0;
}

static int64_t bfs_verify_path(const ImplGraph *g, int64_t src, int64_t dst) {
    int64_t n = g->n_lits;
    int64_t *parent = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *queue = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!parent || !queue) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    for (int64_t i = 0; i < n; ++i) {
        parent[i] = -1;
    }

    int64_t head = 0;
    int64_t tail = 1;
    queue[0] = src;
    parent[src] = src;
    int found = 0;

    while (head < tail && !found) {
        int64_t u = queue[head];
        head += 1;
        for (int64_t ei = g->row_ptr[u]; ei < g->row_ptr[u + 1]; ++ei) {
            int64_t w = g->col_idx[ei];
            if (parent[w] == -1) {
                parent[w] = u;
                if (w == dst) {
                    found = 1;
                    break;
                }
                queue[tail] = w;
                tail += 1;
            }
        }
    }

    int64_t hops = -1;
    if (found) {
        int64_t cur = dst;
        int64_t steps = 0;
        int ok = 1;
        while (cur != src && steps <= n && ok) {
            int64_t p = parent[cur];
            if (p < 0 || !has_directed_edge(g, p, cur)) {
                ok = 0;
            } else {
                cur = p;
                steps += 1;
            }
        }
        if (ok && cur == src && steps > 0) {
            hops = steps;
        }
    }

    free(parent);
    free(queue);
    return hops;
}

static void solve_and_verify_instance(int64_t inst_idx, BenchSummary *sum) {
    SatInstance inst = gen_instance(inst_idx);
    ImplGraph g = build_implication_csr(&inst);
    TarjanResult tr = run_tarjan_scc(&g);

    sum->total_vars += inst.n_vars;
    sum->total_clauses += inst.n_clauses;
    sum->total_edges += g.n_edges;
    sum->total_sccs += tr.num_scc;
    sum->total_nontrivial += tr.nontrivial;
    if (tr.max_scc > sum->max_scc) {
        sum->max_scc = tr.max_scc;
    }

    int64_t inv_err = verify_tarjan_invariants(&g, &tr);
    sum->verify_err += inv_err;

    int64_t conflict_var = -1;
    for (int64_t v = 0; v < inst.n_vars; ++v) {
        if (tr.comp[v * 2] == tr.comp[v * 2 + 1]) {
            conflict_var = v;
            break;
        }
    }

    U64 h = sum->h;
    h = fnv_i64(h, inst.n_vars);
    h = fnv_i64(h, inst.n_clauses);
    h = fnv_i64(h, tr.num_scc);
    h = fnv_i64(h, tr.max_scc);
    h = fnv_i64(h, tr.nontrivial);

    if (conflict_var < 0) {
        sum->sat_count += 1;
        int64_t *assign = (int64_t *)malloc((size_t)inst.n_vars * sizeof(int64_t));
        if (!assign) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
        for (int64_t v = 0; v < inst.n_vars; ++v) {
            assign[v] = (tr.comp[v * 2] < tr.comp[v * 2 + 1]) ? 1 : 0;
            h = fnv_i64(h, assign[v]);
        }

        int64_t bad = 0;
        for (int64_t i = 0; i < inst.n_clauses; ++i) {
            if (eval_lit(assign, inst.cl_a[i]) == 0 && eval_lit(assign, inst.cl_b[i]) == 0) {
                bad += 1;
            }
        }
        for (int64_t u = 0; u < g.n_lits; ++u) {
            int64_t eu = eval_lit(assign, u);
            if (eu == 1) {
                for (int64_t ei = g.row_ptr[u]; ei < g.row_ptr[u + 1]; ++ei) {
                    if (eval_lit(assign, g.col_idx[ei]) == 0) {
                        bad += 1;
                    }
                }
            }
        }
        if (bad == 0) {
            sum->sat_verified += 1;
        } else {
            sum->verify_err += bad;
        }
        free(assign);
    } else {
        sum->unsat_count += 1;
        int64_t pos = conflict_var * 2;
        int64_t neg = pos + 1;
        int64_t h1 = bfs_verify_path(&g, pos, neg);
        int64_t h2 = bfs_verify_path(&g, neg, pos);
        if (h1 > 0 && h2 > 0) {
            sum->unsat_verified += 1;
            sum->cert_hops += h1 + h2;
            h = fnv_i64(h, conflict_var + 1);
            h = fnv_i64(h, h1);
            h = fnv_i64(h, h2);
        } else {
            sum->verify_err += 1;
        }
    }

    sum->h = h;

    free(inst.cl_a);
    free(inst.cl_b);
    free(g.row_ptr);
    free(g.col_idx);
    free(tr.comp);
    free(tr.comp_size);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_instances = (int64_t)BASE_INSTANCES * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_instances; ++i) {
        solve_and_verify_instance(i, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_instances);
    hf = fnv_i64(hf, sum.total_vars);
    hf = fnv_i64(hf, sum.total_clauses);
    hf = fnv_i64(hf, sum.total_sccs);
    hf = fnv_i64(hf, sum.sat_count);
    hf = fnv_i64(hf, sum.unsat_count);
    hf = fnv_i64(hf, sum.cert_hops);

    int64_t ok = (sum.verify_err == 0 && sum.sat_count > 0 && sum.unsat_count > 0 &&
                  sum.sat_count + sum.unsat_count == total_instances &&
                  sum.sat_verified == sum.sat_count && sum.unsat_verified == sum.unsat_count)
                     ? 1
                     : 0;

    printf(
        "graph_tarjan_scc_2sat_solver scale=%" PRId64 " instances=%" PRId64
        " vars=%" PRId64 " clauses=%" PRId64 " edges=%" PRId64
        " sccs=%" PRId64 " nontrivial=%" PRId64 " max_scc=%" PRId64
        " sat=%" PRId64 " unsat=%" PRId64 " cert_hops=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_instances,
        sum.total_vars,
        sum.total_clauses,
        sum.total_edges,
        sum.total_sccs,
        sum.total_nontrivial,
        sum.max_scc,
        sum.sat_count,
        sum.unsat_count,
        sum.cert_hops,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
