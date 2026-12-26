/*
 * Kahn + Deterministic Min-Heap Topological Sort (`tsort`) with Cycle Detection
 * & Dual Certificate Verifier over Sparse/Dense Directed Graphs (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_tsort_kahn_dag.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_INSTANCES = 96,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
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
    int64_t n_nodes;
    int64_t n_edges;
    int64_t expect_dag;
    int64_t *edge_u;
    int64_t *edge_v;
} EdgeList;

typedef struct {
    int64_t n_nodes;
    int64_t n_edges;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *in_deg;
} CsrGraph;

typedef struct {
    int64_t *order;
    int64_t *pos;
    int64_t *rem_indeg;
    int64_t emitted;
    int64_t heap_ops;
} KahnResult;

typedef struct {
    int64_t total_nodes;
    int64_t total_edges;
    int64_t dag_count;
    int64_t cyclic_count;
    int64_t dag_verified;
    int64_t cyclic_verified;
    int64_t total_emitted;
    int64_t total_remaining;
    int64_t total_heap_ops;
    int64_t cycle_hops;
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

static EdgeList gen_graph(int64_t inst_idx) {
    int64_t kind = inst_idx % 4;
    int64_t is_dense = (kind == 1 || kind == 3) ? 1 : 0;
    int64_t is_cyclic = (kind == 2 || kind == 3) ? 1 : 0;
    int64_t n = is_dense ? (192 + (inst_idx % 4) * 32) : (512 + (inst_idx % 4) * 128);
    int64_t fwd_edges = is_dense ? (n * (n / 8)) : (n * 3);
    int64_t cyc_len = is_cyclic ? (4 + (inst_idx % 5)) : 0;
    int64_t n_edges = fwd_edges + cyc_len;

    int64_t *perm = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *edge_u = (int64_t *)malloc((size_t)n_edges * sizeof(int64_t));
    int64_t *edge_v = (int64_t *)malloc((size_t)n_edges * sizeof(int64_t));
    if (!perm || !edge_u || !edge_v) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    for (int64_t i = 0; i < n; ++i) {
        perm[i] = i;
    }

    int64_t s = lcg_next((SEED_BASE + inst_idx * SEED_STRIDE) & M31);
    for (int64_t i = n - 1; i > 0; --i) {
        s = lcg_next(s);
        int64_t j = (s >> 8) % (i + 1);
        int64_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

    int64_t ei = 0;
    for (int64_t e = 0; e < fwd_edges; ++e) {
        s = lcg_next(s);
        int64_t a = (s >> 8) % (n - 1);
        s = lcg_next(s);
        int64_t span = n - 1 - a;
        int64_t step = is_dense ? (1 + ((s >> 8) % span))
                                : (1 + ((s >> 8) % (span < 24 ? span : 24)));
        int64_t b = a + step;
        edge_u[ei] = perm[a];
        edge_v[ei] = perm[b];
        ei += 1;
    }

    if (is_cyclic) {
        int64_t base = (n / 3) + (inst_idx % 17);
        if (base + cyc_len >= n) {
            base = n - cyc_len - 1;
        }
        for (int64_t k = 0; k < cyc_len; ++k) {
            int64_t u_idx = base + k;
            int64_t v_idx = base + ((k + 1) % cyc_len);
            edge_u[ei] = perm[u_idx];
            edge_v[ei] = perm[v_idx];
            ei += 1;
        }
    }

    free(perm);

    EdgeList el;
    el.n_nodes = n;
    el.n_edges = n_edges;
    el.expect_dag = is_cyclic ? 0 : 1;
    el.edge_u = edge_u;
    el.edge_v = edge_v;
    return el;
}

static CsrGraph build_csr(const EdgeList *el) {
    int64_t n = el->n_nodes;
    int64_t m = el->n_edges;
    int64_t *out_deg = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *in_deg = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *cursor = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    if (!out_deg || !in_deg || !row_ptr || !cursor || !col_idx) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    for (int64_t i = 0; i < m; ++i) {
        out_deg[el->edge_u[i]] += 1;
        in_deg[el->edge_v[i]] += 1;
    }

    row_ptr[0] = 0;
    for (int64_t u = 0; u < n; ++u) {
        cursor[u] = row_ptr[u];
        row_ptr[u + 1] = row_ptr[u] + out_deg[u];
    }

    for (int64_t i = 0; i < m; ++i) {
        int64_t u = el->edge_u[i];
        int64_t p = cursor[u];
        col_idx[p] = el->edge_v[i];
        cursor[u] = p + 1;
    }

    free(out_deg);
    free(cursor);

    CsrGraph g;
    g.n_nodes = n;
    g.n_edges = m;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    g.in_deg = in_deg;
    return g;
}

static int64_t heap_push(int64_t *heap, int64_t hsize, int64_t val) {
    int64_t idx = hsize;
    heap[idx] = val;
    hsize += 1;
    while (idx > 0) {
        int64_t parent = (idx - 1) >> 1;
        if (heap[parent] > heap[idx]) {
            int64_t tmp = heap[parent];
            heap[parent] = heap[idx];
            heap[idx] = tmp;
            idx = parent;
        } else {
            break;
        }
    }
    return hsize;
}

static int64_t heap_pop(int64_t *heap, int64_t hsize, int64_t *out_min) {
    *out_min = heap[0];
    hsize -= 1;
    if (hsize > 0) {
        heap[0] = heap[hsize];
        int64_t idx = 0;
        for (;;) {
            int64_t left = idx * 2 + 1;
            int64_t right = left + 1;
            int64_t smallest = idx;
            if (left < hsize && heap[left] < heap[smallest]) {
                smallest = left;
            }
            if (right < hsize && heap[right] < heap[smallest]) {
                smallest = right;
            }
            if (smallest != idx) {
                int64_t tmp = heap[idx];
                heap[idx] = heap[smallest];
                heap[smallest] = tmp;
                idx = smallest;
            } else {
                break;
            }
        }
    }
    return hsize;
}

static KahnResult run_kahn_tsort(const CsrGraph *g) {
    int64_t n = g->n_nodes;
    int64_t *indeg = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *heap = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *order = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *pos = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!indeg || !heap || !order || !pos) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t hsize = 0;
    int64_t heap_ops = 0;
    for (int64_t u = 0; u < n; ++u) {
        indeg[u] = g->in_deg[u];
        pos[u] = -1;
        if (indeg[u] == 0) {
            hsize = heap_push(heap, hsize, u);
            heap_ops += 1;
        }
    }

    int64_t emitted = 0;
    while (hsize > 0) {
        int64_t u = 0;
        hsize = heap_pop(heap, hsize, &u);
        heap_ops += 1;
        order[emitted] = u;
        pos[u] = emitted;
        emitted += 1;

        for (int64_t ei = g->row_ptr[u]; ei < g->row_ptr[u + 1]; ++ei) {
            int64_t v = g->col_idx[ei];
            int64_t nd = indeg[v] - 1;
            indeg[v] = nd;
            if (nd == 0) {
                hsize = heap_push(heap, hsize, v);
                heap_ops += 1;
            }
        }
    }

    free(heap);

    KahnResult kr;
    kr.order = order;
    kr.pos = pos;
    kr.rem_indeg = indeg;
    kr.emitted = emitted;
    kr.heap_ops = heap_ops;
    return kr;
}

static int64_t verify_dag_order(const CsrGraph *g, const KahnResult *kr) {
    int64_t n = g->n_nodes;
    int64_t err = 0;
    if (kr->emitted != n) {
        return 1;
    }
    for (int64_t i = 0; i < n; ++i) {
        int64_t u = kr->order[i];
        if (u < 0 || u >= n || kr->pos[u] != i || kr->rem_indeg[u] != 0) {
            err += 1;
        }
    }
    for (int64_t u = 0; u < n; ++u) {
        int64_t pu = kr->pos[u];
        for (int64_t ei = g->row_ptr[u]; ei < g->row_ptr[u + 1]; ++ei) {
            int64_t v = g->col_idx[ei];
            if (pu >= kr->pos[v]) {
                err += 1;
            }
        }
    }
    return err;
}

static int has_directed_edge(const CsrGraph *g, int64_t u, int64_t v) {
    for (int64_t ei = g->row_ptr[u]; ei < g->row_ptr[u + 1]; ++ei) {
        if (g->col_idx[ei] == v) {
            return 1;
        }
    }
    return 0;
}

static int64_t find_and_verify_cycle(const CsrGraph *g, const KahnResult *kr, int64_t *out_anchor) {
    int64_t n = g->n_nodes;
    int64_t *color = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *parent = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *stk_u = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *stk_ei = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!color || !parent || !stk_u || !stk_ei) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    for (int64_t i = 0; i < n; ++i) {
        parent[i] = -1;
    }

    int64_t cyc_start = -1;
    int64_t cyc_end = -1;

    for (int64_t root = 0; root < n && cyc_start < 0; ++root) {
        if (kr->pos[root] != -1 || color[root] != 0) {
            continue;
        }
        int64_t sp = 1;
        stk_u[0] = root;
        stk_ei[0] = g->row_ptr[root];
        color[root] = 1;

        while (sp > 0 && cyc_start < 0) {
            int64_t top = sp - 1;
            int64_t u = stk_u[top];
            int64_t ei = stk_ei[top];
            int64_t end_e = g->row_ptr[u + 1];
            if (ei < end_e) {
                stk_ei[top] = ei + 1;
                int64_t w = g->col_idx[ei];
                if (kr->pos[w] != -1) {
                    continue;
                }
                if (color[w] == 1) {
                    cyc_start = w;
                    cyc_end = u;
                } else if (color[w] == 0) {
                    color[w] = 1;
                    parent[w] = u;
                    stk_u[sp] = w;
                    stk_ei[sp] = g->row_ptr[w];
                    sp += 1;
                }
            } else {
                color[u] = 2;
                sp -= 1;
            }
        }
    }

    int64_t hops = -1;
    if (cyc_start >= 0 && has_directed_edge(g, cyc_end, cyc_start)) {
        int64_t cur = cyc_end;
        int64_t steps = 1;
        int ok = 1;
        while (cur != cyc_start && steps <= n && ok) {
            int64_t p = parent[cur];
            if (p < 0 || kr->pos[p] != -1 || !has_directed_edge(g, p, cur)) {
                ok = 0;
            } else {
                cur = p;
                steps += 1;
            }
        }
        if (ok && cur == cyc_start && steps >= 2) {
            hops = steps;
            *out_anchor = cyc_start;
        }
    }

    free(color);
    free(parent);
    free(stk_u);
    free(stk_ei);
    return hops;
}

static void solve_and_verify_instance(int64_t inst_idx, BenchSummary *sum) {
    EdgeList el = gen_graph(inst_idx);
    CsrGraph g = build_csr(&el);
    KahnResult kr = run_kahn_tsort(&g);

    int64_t rem = g.n_nodes - kr.emitted;
    sum->total_nodes += g.n_nodes;
    sum->total_edges += g.n_edges;
    sum->total_emitted += kr.emitted;
    sum->total_remaining += rem;
    sum->total_heap_ops += kr.heap_ops;

    U64 h = sum->h;
    h = fnv_i64(h, g.n_nodes);
    h = fnv_i64(h, g.n_edges);
    h = fnv_i64(h, kr.emitted);
    h = fnv_i64(h, rem);
    h = fnv_i64(h, kr.heap_ops);

    if (kr.emitted == g.n_nodes) {
        sum->dag_count += 1;
        int64_t err = verify_dag_order(&g, &kr);
        if (el.expect_dag != 1) {
            err += 1;
        }
        for (int64_t i = 0; i < kr.emitted; ++i) {
            h = fnv_i64(h, kr.order[i]);
        }
        if (err == 0) {
            sum->dag_verified += 1;
        } else {
            sum->verify_err += err;
        }
    } else {
        sum->cyclic_count += 1;
        int64_t err = (el.expect_dag != 0) ? 1 : 0;
        for (int64_t u = 0; u < g.n_nodes; ++u) {
            if (kr.pos[u] == -1 && kr.rem_indeg[u] <= 0) {
                err += 1;
            }
        }
        for (int64_t i = 0; i < kr.emitted; ++i) {
            h = fnv_i64(h, kr.order[i]);
        }
        int64_t anchor = -1;
        int64_t hops = find_and_verify_cycle(&g, &kr, &anchor);
        if (hops >= 2 && err == 0) {
            sum->cyclic_verified += 1;
            sum->cycle_hops += hops;
            h = fnv_i64(h, anchor + 1);
            h = fnv_i64(h, hops);
        } else {
            sum->verify_err += err + 1;
        }
    }

    sum->h = h;

    free(el.edge_u);
    free(el.edge_v);
    free(g.row_ptr);
    free(g.col_idx);
    free(g.in_deg);
    free(kr.order);
    free(kr.pos);
    free(kr.rem_indeg);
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
    hf = fnv_i64(hf, sum.total_nodes);
    hf = fnv_i64(hf, sum.total_edges);
    hf = fnv_i64(hf, sum.dag_count);
    hf = fnv_i64(hf, sum.cyclic_count);
    hf = fnv_i64(hf, sum.total_emitted);
    hf = fnv_i64(hf, sum.total_remaining);
    hf = fnv_i64(hf, sum.total_heap_ops);
    hf = fnv_i64(hf, sum.cycle_hops);

    int64_t ok = (sum.verify_err == 0 && sum.dag_count > 0 && sum.cyclic_count > 0 &&
                  sum.dag_count + sum.cyclic_count == total_instances &&
                  sum.dag_verified == sum.dag_count && sum.cyclic_verified == sum.cyclic_count)
                     ? 1
                     : 0;

    printf(
        "coreutils_tsort_kahn_dag scale=%" PRId64 " instances=%" PRId64
        " nodes=%" PRId64 " edges=%" PRId64 " dags=%" PRId64 " cyclic=%" PRId64
        " emitted=%" PRId64 " remaining=%" PRId64 " heap_ops=%" PRId64
        " cycle_hops=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_instances,
        sum.total_nodes,
        sum.total_edges,
        sum.dag_count,
        sum.cyclic_count,
        sum.total_emitted,
        sum.total_remaining,
        sum.total_heap_ops,
        sum.cycle_hops,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
