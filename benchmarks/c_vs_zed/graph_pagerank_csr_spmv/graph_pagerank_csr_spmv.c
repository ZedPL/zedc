/*
 * Iterative Power-Method PageRank via Sparse CSR SpMV over Deterministic Scale-Free Graphs (C99).
 *
 * Generates a deterministic Barabasi-Albert preferential-attachment directed scale-free graph with
 * a 16-node hub core and ~5.9% dangling nodes, assembles a pull-based transpose CSR transition
 * matrix (row_ptr, col_idx, vals = 1/out_deg[src]), runs power-method PageRank (d = 0.85,
 * dangling mass redistribution, L1 convergence tolerance 1e-10), and prints a single-line
 * deterministic summary with a full-vector 64-bit FNV-1a checksum.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`graph_pagerank_csr_spmv.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE_NODES 16384
#define SEED_CORE 16
#define PR_DAMPING 0.85
#define MAX_PR_ITERS 150
#define PR_TOL 1.0e-10

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t n_nodes;
    int64_t n_edges;
    int64_t n_dangling;
    int64_t max_in_deg;
    int64_t max_out_deg;
    int64_t *row_ptr;
    int64_t *col_idx;
    double *vals;
    int64_t *dangling;
} CsrPullGraph;

typedef struct {
    double *pr;
    int64_t iters;
    double l1_res;
    double pr_sum;
    int64_t top_node;
    double top_score;
    double top5_sum;
    double min_score;
} PageRankResult;

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double abs_f64(double x) {
    return x >= 0.0 ? x : (0.0 - x);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int col_exists(const int64_t *dst_arr, int64_t start, int64_t end, int64_t target) {
    for (int64_t k = start; k < end; ++k) {
        if (dst_arr[k] == target) {
            return 1;
        }
    }
    return 0;
}

static int64_t pick_unique_target(
    const int64_t *dst_arr,
    int64_t row_start,
    int64_t pos,
    int64_t u,
    int64_t v0,
    int64_t n
) {
    int64_t v = (v0 == u) ? ((v0 + 1) % n) : v0;
    while (v == u || col_exists(dst_arr, row_start, pos, v)) {
        v = (v + 1) % n;
    }
    return v;
}

static CsrPullGraph build_scale_free_pull_csr(int64_t n_nodes) {
    int64_t cap = n_nodes * 9 + 64;
    int64_t *src_arr = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t *dst_arr = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t *out_deg = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    int64_t *in_deg = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    int64_t *dangling = (int64_t *)malloc((size_t)n_nodes * sizeof(int64_t));
    if (!src_arr || !dst_arr || !out_deg || !in_deg || !dangling) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t n_edges = 0;
    int64_t n_dangling = 0;
    int64_t rng = (2654435761LL + n_nodes * 31LL) & 2147483647LL;

    for (int64_t u = 0; u < n_nodes; ++u) {
        if (u < SEED_CORE) {
            int64_t t0 = (u + 1) % SEED_CORE;
            int64_t t1 = (u + 3) % SEED_CORE;
            int64_t t2 = (u + 7) % SEED_CORE;
            src_arr[n_edges] = u;
            dst_arr[n_edges] = t0;
            n_edges++;
            in_deg[t0]++;
            src_arr[n_edges] = u;
            dst_arr[n_edges] = t1;
            n_edges++;
            in_deg[t1]++;
            src_arr[n_edges] = u;
            dst_arr[n_edges] = t2;
            n_edges++;
            in_deg[t2]++;
            out_deg[u] = 3;
        } else if (u % 17 == 16) {
            dangling[n_dangling++] = u;
            out_deg[u] = 0;
        } else {
            int64_t r1 = lcg_next(rng);
            int64_t deg = 4 + (r1 % 5);
            int64_t row_start = n_edges;
            int64_t rr = r1;
            for (int64_t j = 0; j < deg; ++j) {
                int64_t r2 = lcg_next(rr);
                int64_t r3 = lcg_next(r2);
                int64_t v0;
                if (n_edges > 0 && (r2 & 3LL) != 0) {
                    v0 = dst_arr[r3 % n_edges];
                } else {
                    v0 = r3 % n_nodes;
                }
                int64_t v = pick_unique_target(dst_arr, row_start, n_edges, u, v0, n_nodes);
                src_arr[n_edges] = u;
                dst_arr[n_edges] = v;
                n_edges++;
                in_deg[v]++;
                rr = r3;
            }
            out_deg[u] = deg;
            rng = rr;
        }
    }

    int64_t *row_ptr = (int64_t *)malloc((size_t)(n_nodes + 1) * sizeof(int64_t));
    int64_t *cursor = (int64_t *)malloc((size_t)n_nodes * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)n_edges * sizeof(int64_t));
    double *vals = (double *)malloc((size_t)n_edges * sizeof(double));
    if (!row_ptr || !cursor || !col_idx || !vals) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t max_in_deg = 0;
    int64_t max_out_deg = 0;
    int64_t acc = 0;
    for (int64_t i = 0; i < n_nodes; ++i) {
        row_ptr[i] = acc;
        cursor[i] = acc;
        if (in_deg[i] > max_in_deg) {
            max_in_deg = in_deg[i];
        }
        if (out_deg[i] > max_out_deg) {
            max_out_deg = out_deg[i];
        }
        acc += in_deg[i];
    }
    row_ptr[n_nodes] = acc;

    for (int64_t e = 0; e < n_edges; ++e) {
        int64_t u = src_arr[e];
        int64_t v = dst_arr[e];
        int64_t pos = cursor[v];
        col_idx[pos] = u;
        vals[pos] = 1.0 / (double)out_deg[u];
        cursor[v] = pos + 1;
    }

    free(src_arr);
    free(dst_arr);
    free(out_deg);
    free(in_deg);
    free(cursor);

    CsrPullGraph g;
    g.n_nodes = n_nodes;
    g.n_edges = n_edges;
    g.n_dangling = n_dangling;
    g.max_in_deg = max_in_deg;
    g.max_out_deg = max_out_deg;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    g.vals = vals;
    g.dangling = dangling;
    return g;
}

static void free_csr_graph(CsrPullGraph *g) {
    free(g->row_ptr);
    free(g->col_idx);
    free(g->vals);
    free(g->dangling);
}

static PageRankResult run_pagerank_spmv(const CsrPullGraph *g) {
    int64_t n = g->n_nodes;
    double inv_n = 1.0 / (double)n;
    double base_tp = (1.0 - PR_DAMPING) * inv_n;

    double *pr = (double *)malloc((size_t)n * sizeof(double));
    double *nxt = (double *)malloc((size_t)n * sizeof(double));
    if (!pr || !nxt) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t i = 0; i < n; ++i) {
        pr[i] = inv_n;
        nxt[i] = 0.0;
    }

    int64_t iters = 0;
    double l1_res = 1.0;

    for (int64_t it = 0; it < MAX_PR_ITERS; ++it) {
        double d_sum = 0.0;
        for (int64_t k = 0; k < g->n_dangling; ++k) {
            d_sum = d_sum + pr[g->dangling[k]];
        }
        double offset = base_tp + PR_DAMPING * d_sum * inv_n;

        double l1 = 0.0;
        for (int64_t v = 0; v < n; ++v) {
            int64_t s = g->row_ptr[v];
            int64_t e = g->row_ptr[v + 1];
            double acc = 0.0;
            for (int64_t p = s; p < e; ++p) {
                acc = acc + g->vals[p] * pr[g->col_idx[p]];
            }
            double nv = offset + PR_DAMPING * acc;
            l1 = l1 + abs_f64(nv - pr[v]);
            nxt[v] = nv;
        }

        double *tmp = pr;
        pr = nxt;
        nxt = tmp;
        iters = it + 1;
        l1_res = l1;
        if (l1 < PR_TOL) {
            break;
        }
    }

    free(nxt);

    double pr_sum = 0.0;
    int64_t top_node = 0;
    double top0 = -1.0;
    double top1 = -1.0;
    double top2 = -1.0;
    double top3 = -1.0;
    double top4 = -1.0;
    double min_score = 1.0e9;

    for (int64_t i = 0; i < n; ++i) {
        double r = pr[i];
        pr_sum = pr_sum + r;
        if (r < min_score) {
            min_score = r;
        }
        if (r > top0) {
            top4 = top3;
            top3 = top2;
            top2 = top1;
            top1 = top0;
            top0 = r;
            top_node = i;
        } else if (r > top1) {
            top4 = top3;
            top3 = top2;
            top2 = top1;
            top1 = r;
        } else if (r > top2) {
            top4 = top3;
            top3 = top2;
            top2 = r;
        } else if (r > top3) {
            top4 = top3;
            top3 = r;
        } else if (r > top4) {
            top4 = r;
        }
    }

    PageRankResult res;
    res.pr = pr;
    res.iters = iters;
    res.l1_res = l1_res;
    res.pr_sum = pr_sum;
    res.top_node = top_node;
    res.top_score = top0;
    res.top5_sum = top0 + top1 + top2 + top3 + top4;
    res.min_score = min_score;
    return res;
}

static Hash64 compute_checksum(const CsrPullGraph *g, const PageRankResult *res) {
    Hash64 h = fnv_init();
    h = fnv_step(h, g->n_nodes);
    h = fnv_step(h, g->n_edges);
    h = fnv_step(h, g->n_dangling);
    h = fnv_step(h, g->max_in_deg);
    h = fnv_step(h, g->max_out_deg);
    h = fnv_step(h, res->iters);
    h = fnv_step(h, round_i64(res->l1_res * 1.0e12));
    h = fnv_step(h, round_i64(res->pr_sum * 1.0e9));
    h = fnv_step(h, res->top_node);
    h = fnv_step(h, round_i64(res->top_score * 1.0e9));
    h = fnv_step(h, round_i64(res->top5_sum * 1.0e9));
    h = fnv_step(h, round_i64(res->min_score * 1.0e12));
    for (int64_t i = 0; i < g->n_nodes; ++i) {
        h = fnv_step(h, round_i64(res->pr[i] * 1.0e12));
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > 8) {
        scale = 8;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    CsrPullGraph g = build_scale_free_pull_csr(BASE_NODES * scale);
    PageRankResult res = run_pagerank_spmv(&g);
    Hash64 h = compute_checksum(&g, &res);

    printf(
        "graph_pagerank_csr_spmv scale=%" PRId64 " nodes=%" PRId64 " edges=%" PRId64
        " dangling=%" PRId64 " max_in=%" PRId64 " iters=%" PRId64 " l1_e12=%" PRId64
        " sum_e9=%" PRId64 " top_node=%" PRId64 " top_e9=%" PRId64 " top5_e9=%" PRId64
        " min_e12=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        g.n_nodes,
        g.n_edges,
        g.n_dangling,
        g.max_in_deg,
        res.iters,
        round_i64(res.l1_res * 1.0e12),
        round_i64(res.pr_sum * 1.0e9),
        res.top_node,
        round_i64(res.top_score * 1.0e9),
        round_i64(res.top5_sum * 1.0e9),
        round_i64(res.min_score * 1.0e12),
        h.hi,
        h.lo
    );

    free(res.pr);
    free_csr_graph(&g);
    return 0;
}
