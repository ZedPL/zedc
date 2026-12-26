/*
 * Iterative Tarjan Strongly Connected Components (SCC) + Condensation DAG Construction +
 * Longest-Weighted-Path DP over Large Deterministic Directed Graphs (C99).
 *
 * Builds a deterministic layered community directed graph in CSR format with local cluster
 * rings, intra-layer chords, forward inter-layer DAG edges, and sparse cross-layer back-edges;
 * computes all SCCs via an explicit-stack iterative Tarjan DFS; constructs the deduplicated
 * max-weight condensation DAG using a generation-stamped sparse accumulator while verifying
 * Tarjan's reverse-topological SCC ordering; runs both backward-pull and forward-push
 * longest-weighted-path DP passes over the condensation DAG to cross-verify optimality; and
 * emits a single-line summary with a full-state 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`graph_scc_tarjan_condense.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_NODES 65536
#define LAYER_SIZE 128
#define M31 2147483647LL
#define LCG_A 1103515245LL
#define LCG_C 12345LL
#define FNV_OFFSET 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t n;
    int64_t m;
    int64_t cap;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *edge_w;
    int64_t *v_wt;
} CsrGraph;

typedef struct {
    int64_t num_scc;
    int64_t max_scc;
    int64_t nontrivial_scc;
    int64_t *comp;
    int64_t *comp_size;
    int64_t *comp_vwt;
} TarjanResult;

typedef struct {
    int64_t num_scc;
    int64_t dag_edges;
    int64_t internal_edges;
    int64_t topo_bad;
    int64_t *dag_ptr;
    int64_t *dag_col;
    int64_t *dag_w;
    int64_t *node_score;
} CondDag;

typedef struct {
    int64_t best_wt;
    int64_t best_hops;
    int64_t best_src;
    int64_t dp_mismatch;
    int64_t *dp_wt;
    int64_t *dp_hops;
    int64_t *dp_in;
} DagDpResult;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_A + LCG_C) & M31;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= FNV_PRIME;
    }
    return h;
}

static int64_t *xmalloc_i64(int64_t count) {
    size_t sz = (size_t)(count > 0 ? count : 1) * sizeof(int64_t);
    int64_t *p = (int64_t *)malloc(sz);
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static void graph_push(CsrGraph *g, int64_t dst, int64_t w) {
    if (g->m >= g->cap) {
        int64_t ncap = g->cap * 2;
        int64_t *nc = (int64_t *)realloc(g->col_idx, (size_t)ncap * sizeof(int64_t));
        int64_t *nw = (int64_t *)realloc(g->edge_w, (size_t)ncap * sizeof(int64_t));
        if (!nc || !nw) {
            fprintf(stderr, "oom\n");
            exit(1);
        }
        g->col_idx = nc;
        g->edge_w = nw;
        g->cap = ncap;
    }
    g->col_idx[g->m] = dst;
    g->edge_w[g->m] = w;
    g->m++;
}

static void cluster_bounds(int64_t loc, int64_t *c_lo, int64_t *c_hi) {
    if (loc < 16) {
        *c_lo = 0;
        *c_hi = 15;
    } else if (loc < 40) {
        *c_lo = 16;
        *c_hi = 39;
    } else if (loc < 72) {
        *c_lo = 40;
        *c_hi = 71;
    } else if (loc < 80) {
        *c_lo = 72;
        *c_hi = 79;
    } else if (loc < 120) {
        *c_lo = 80;
        *c_hi = 119;
    } else {
        *c_lo = -1;
        *c_hi = -1;
    }
}

static CsrGraph build_directed_graph(int64_t n) {
    CsrGraph g;
    g.n = n;
    g.m = 0;
    g.cap = n * 6 + 64;
    g.row_ptr = xmalloc_i64(n + 1);
    g.col_idx = xmalloc_i64(g.cap);
    g.edge_w = xmalloc_i64(g.cap);
    g.v_wt = xmalloc_i64(n);
    g.row_ptr[0] = 0;

    int64_t num_layers = n / LAYER_SIZE;
    int64_t s = (2654435761LL + n * 131LL) & M31;

    for (int64_t u = 0; u < n; u++) {
        int64_t layer = u / LAYER_SIZE;
        int64_t loc = u % LAYER_SIZE;
        int64_t c_lo = -1;
        int64_t c_hi = -1;
        cluster_bounds(loc, &c_lo, &c_hi);

        int64_t s1 = lcg_next(s);
        g.v_wt[u] = 1 + ((s1 >> 8) % 97);

        int64_t s2 = s1;
        if (c_lo >= 0) {
            s2 = lcg_next(s1);
            if (((s2 >> 10) % 100) < 88) {
                int64_t nxt_loc = (loc == c_hi) ? c_lo : (loc + 1);
                int64_t dst = layer * LAYER_SIZE + nxt_loc;
                int64_t w = 1 + ((s2 >> 14) % 64);
                graph_push(&g, dst, w);
            }
        }

        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        int64_t tgt_loc = (c_lo >= 0) ? (c_lo + ((s3 >> 9) % (c_hi - c_lo + 1)))
                                      : ((s3 >> 9) % LAYER_SIZE);
        int64_t dst_c = layer * LAYER_SIZE + tgt_loc;
        if (dst_c != u) {
            graph_push(&g, dst_c, 1 + ((s4 >> 12) % 128));
        }

        int64_t s8 = s4;
        if (layer + 1 < num_layers) {
            int64_t rem = num_layers - 1 - layer;
            int64_t s5 = lcg_next(s4);
            int64_t s6 = lcg_next(s5);
            int64_t dl1 = 1 + ((s5 >> 10) % 4);
            if (dl1 > rem) {
                dl1 = rem;
            }
            int64_t dst1 = (layer + dl1) * LAYER_SIZE + ((s5 >> 15) % LAYER_SIZE);
            graph_push(&g, dst1, 1 + ((s6 >> 11) % 250));

            int64_t s7 = lcg_next(s6);
            s8 = lcg_next(s7);
            int64_t dl2 = 1 + ((s7 >> 10) % 6);
            if (dl2 > rem) {
                dl2 = rem;
            }
            int64_t dst2 = (layer + dl2) * LAYER_SIZE + ((s7 >> 15) % LAYER_SIZE);
            graph_push(&g, dst2, 1 + ((s8 >> 11) % 250));
        }

        int64_t s10 = s8;
        if (layer >= 1) {
            int64_t s9 = lcg_next(s8);
            s10 = s9;
            if (((s9 >> 13) % 48) == 0) {
                s10 = lcg_next(s9);
                int64_t dlb = 1 + ((s10 >> 10) % 2);
                if (dlb > layer) {
                    dlb = layer;
                }
                int64_t dstb = (layer - dlb) * LAYER_SIZE + ((s10 >> 14) % LAYER_SIZE);
                graph_push(&g, dstb, 1 + ((s10 >> 7) % 180));
            }
        }

        g.row_ptr[u + 1] = g.m;
        s = s10;
    }

    return g;
}

static TarjanResult run_tarjan_scc(const CsrGraph *g) {
    int64_t n = g->n;
    int64_t *disc = xmalloc_i64(n);
    int64_t *low = xmalloc_i64(n);
    int64_t *on_stk = xmalloc_i64(n);
    int64_t *t_stk = xmalloc_i64(n);
    int64_t *stk_u = xmalloc_i64(n);
    int64_t *stk_ei = xmalloc_i64(n);
    int64_t *comp = xmalloc_i64(n);
    int64_t *comp_size = xmalloc_i64(n);
    int64_t *comp_vwt = xmalloc_i64(n);

    for (int64_t i = 0; i < n; i++) {
        disc[i] = -1;
        low[i] = 0;
        on_stk[i] = 0;
        comp[i] = -1;
        comp_size[i] = 0;
        comp_vwt[i] = 0;
    }

    int64_t timer = 0;
    int64_t tsp = 0;
    int64_t num_scc = 0;
    int64_t max_scc = 0;
    int64_t nontrivial_scc = 0;

    for (int64_t start = 0; start < n; start++) {
        if (disc[start] != -1) {
            continue;
        }
        disc[start] = timer;
        low[start] = timer;
        timer++;
        t_stk[tsp++] = start;
        on_stk[start] = 1;
        stk_u[0] = start;
        stk_ei[0] = g->row_ptr[start];
        int64_t sp = 1;

        while (sp > 0) {
            int64_t top = sp - 1;
            int64_t u = stk_u[top];
            int64_t ei = stk_ei[top];
            int64_t end_e = g->row_ptr[u + 1];

            if (ei < end_e) {
                stk_ei[top] = ei + 1;
                int64_t v = g->col_idx[ei];
                if (disc[v] == -1) {
                    disc[v] = timer;
                    low[v] = timer;
                    timer++;
                    t_stk[tsp++] = v;
                    on_stk[v] = 1;
                    stk_u[sp] = v;
                    stk_ei[sp] = g->row_ptr[v];
                    sp++;
                } else if (on_stk[v] == 1) {
                    if (disc[v] < low[u]) {
                        low[u] = disc[v];
                    }
                }
            } else {
                sp--;
                if (sp > 0) {
                    int64_t p = stk_u[sp - 1];
                    if (low[u] < low[p]) {
                        low[p] = low[u];
                    }
                }
                if (low[u] == disc[u]) {
                    int64_t sz = 0;
                    int64_t vwt = 0;
                    for (;;) {
                        tsp--;
                        int64_t w = t_stk[tsp];
                        on_stk[w] = 0;
                        comp[w] = num_scc;
                        sz++;
                        vwt += g->v_wt[w];
                        if (w == u) {
                            break;
                        }
                    }
                    comp_size[num_scc] = sz;
                    comp_vwt[num_scc] = vwt;
                    if (sz > max_scc) {
                        max_scc = sz;
                    }
                    if (sz > 1) {
                        nontrivial_scc++;
                    }
                    num_scc++;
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

    TarjanResult res;
    res.num_scc = num_scc;
    res.max_scc = max_scc;
    res.nontrivial_scc = nontrivial_scc;
    res.comp = comp;
    res.comp_size = comp_size;
    res.comp_vwt = comp_vwt;
    return res;
}

static CondDag build_condensation_dag(const CsrGraph *g, const TarjanResult *tr) {
    int64_t n = g->n;
    int64_t ns = tr->num_scc;

    int64_t *scc_ptr = xmalloc_i64(ns + 1);
    int64_t *cursor = xmalloc_i64(ns);
    int64_t acc = 0;
    for (int64_t c = 0; c < ns; c++) {
        scc_ptr[c] = acc;
        cursor[c] = acc;
        acc += tr->comp_size[c];
    }
    scc_ptr[ns] = acc;

    int64_t *scc_nodes = xmalloc_i64(n);
    for (int64_t u = 0; u < n; u++) {
        int64_t c = tr->comp[u];
        scc_nodes[cursor[c]++] = u;
    }
    free(cursor);

    int64_t *mark = xmalloc_i64(ns);
    int64_t *best_w = xmalloc_i64(ns);
    int64_t *node_score = xmalloc_i64(ns);
    for (int64_t c = 0; c < ns; c++) {
        mark[c] = 0;
        best_w[c] = 0;
        node_score[c] = 0;
    }

    int64_t *dag_ptr = xmalloc_i64(ns + 1);
    int64_t cap = g->m + 16;
    int64_t *dag_col = xmalloc_i64(cap);
    int64_t *dag_w = xmalloc_i64(cap);
    int64_t dag_m = 0;
    int64_t internal_edges = 0;
    int64_t topo_bad = 0;
    dag_ptr[0] = 0;

    for (int64_t c = 0; c < ns; c++) {
        int64_t gen = c + 1;
        int64_t row_start = dag_m;
        int64_t iwt = 0;
        int64_t n0 = scc_ptr[c];
        int64_t n1 = scc_ptr[c + 1];

        for (int64_t idx = n0; idx < n1; idx++) {
            int64_t u = scc_nodes[idx];
            int64_t e0 = g->row_ptr[u];
            int64_t e1 = g->row_ptr[u + 1];
            for (int64_t e = e0; e < e1; e++) {
                int64_t v = g->col_idx[e];
                int64_t w = g->edge_w[e];
                int64_t cv = tr->comp[v];
                if (cv == c) {
                    iwt += w;
                    internal_edges++;
                } else {
                    if (cv >= c) {
                        topo_bad++;
                    }
                    if (mark[cv] != gen) {
                        mark[cv] = gen;
                        best_w[cv] = w;
                        dag_col[dag_m++] = cv;
                    } else if (w > best_w[cv]) {
                        best_w[cv] = w;
                    }
                }
            }
        }

        for (int64_t k = row_start; k < dag_m; k++) {
            dag_w[k] = best_w[dag_col[k]];
        }
        dag_ptr[c + 1] = dag_m;
        node_score[c] = tr->comp_vwt[c] + (iwt / 4);
    }

    free(scc_ptr);
    free(scc_nodes);
    free(mark);
    free(best_w);

    CondDag dag;
    dag.num_scc = ns;
    dag.dag_edges = dag_m;
    dag.internal_edges = internal_edges;
    dag.topo_bad = topo_bad;
    dag.dag_ptr = dag_ptr;
    dag.dag_col = dag_col;
    dag.dag_w = dag_w;
    dag.node_score = node_score;
    return dag;
}

static DagDpResult run_dag_longest_path(const CondDag *dag) {
    int64_t ns = dag->num_scc;
    int64_t *dp_wt = xmalloc_i64(ns);
    int64_t *dp_hops = xmalloc_i64(ns);
    int64_t *dp_in = xmalloc_i64(ns);

    int64_t best_wt = 0;
    int64_t best_hops = 0;
    int64_t best_src = 0;

    for (int64_t c = 0; c < ns; c++) {
        int64_t b_child = 0;
        int64_t b_len = 0;
        int64_t e0 = dag->dag_ptr[c];
        int64_t e1 = dag->dag_ptr[c + 1];
        for (int64_t e = e0; e < e1; e++) {
            int64_t cv = dag->dag_col[e];
            int64_t cand_wt = dag->dag_w[e] + dp_wt[cv];
            int64_t cand_hops = 1 + dp_hops[cv];
            if (cand_wt > b_child || (cand_wt == b_child && cand_hops > b_len)) {
                b_child = cand_wt;
                b_len = cand_hops;
            }
        }
        int64_t w_c = dag->node_score[c] + b_child;
        dp_wt[c] = w_c;
        dp_hops[c] = b_len;
        dp_in[c] = dag->node_score[c];
        if (w_c > best_wt || (w_c == best_wt && b_len > best_hops)) {
            best_wt = w_c;
            best_hops = b_len;
            best_src = c;
        }
    }

    int64_t max_in = 0;
    for (int64_t c = ns - 1; c >= 0; c--) {
        int64_t cur = dp_in[c];
        if (cur > max_in) {
            max_in = cur;
        }
        int64_t e0 = dag->dag_ptr[c];
        int64_t e1 = dag->dag_ptr[c + 1];
        for (int64_t e = e0; e < e1; e++) {
            int64_t cv = dag->dag_col[e];
            int64_t cand = cur + dag->dag_w[e] + dag->node_score[cv];
            if (cand > dp_in[cv]) {
                dp_in[cv] = cand;
            }
        }
    }

    DagDpResult res;
    res.best_wt = best_wt;
    res.best_hops = best_hops;
    res.best_src = best_src;
    res.dp_mismatch = (best_wt == max_in) ? 0 : 1;
    res.dp_wt = dp_wt;
    res.dp_hops = dp_hops;
    res.dp_in = dp_in;
    return res;
}

static uint64_t compute_checksum(
    const CsrGraph *g,
    const TarjanResult *tr,
    const CondDag *dag,
    const DagDpResult *dp
) {
    uint64_t h = FNV_OFFSET;
    h = fnv_i64(h, g->n);
    h = fnv_i64(h, g->m);
    h = fnv_i64(h, tr->num_scc);
    h = fnv_i64(h, tr->max_scc);
    h = fnv_i64(h, tr->nontrivial_scc);
    h = fnv_i64(h, dag->dag_edges);
    h = fnv_i64(h, dag->internal_edges);
    h = fnv_i64(h, dag->topo_bad);
    h = fnv_i64(h, dp->best_wt);
    h = fnv_i64(h, dp->best_hops);
    h = fnv_i64(h, dp->best_src);
    h = fnv_i64(h, dp->dp_mismatch);

    for (int64_t u = 0; u < g->n; u++) {
        h = fnv_i64(h, tr->comp[u]);
    }
    for (int64_t c = 0; c < tr->num_scc; c++) {
        h = fnv_i64(h, dp->dp_wt[c]);
        h = fnv_i64(h, dp->dp_hops[c]);
        h = fnv_i64(h, dp->dp_in[c]);
    }
    return h;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return 0;
        }
        int64_t nxt = acc * 10 + (int64_t)(c - '0');
        if (nxt > 1000000) {
            return 0;
        }
        acc = nxt;
    }
    return acc > 0 ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c' && a[4] == 'a'
            && a[5] == 'l' && a[6] == 'e' && a[7] == '\0') {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        return v > 0 ? v : 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    CsrGraph g = build_directed_graph(BASE_NODES * scale);
    TarjanResult tr = run_tarjan_scc(&g);
    CondDag dag = build_condensation_dag(&g, &tr);
    DagDpResult dp = run_dag_longest_path(&dag);
    uint64_t h = compute_checksum(&g, &tr, &dag, &dp);

    printf(
        "graph_scc_tarjan_condense scale=%" PRId64 " nodes=%" PRId64 " edges=%" PRId64
        " sccs=%" PRId64 " nontrivial=%" PRId64 " max_scc=%" PRId64 " dag_edges=%" PRId64
        " internal=%" PRId64 " topo_bad=%" PRId64 " best_wt=%" PRId64 " best_hops=%" PRId64
        " best_src=%" PRId64 " dp_bad=%" PRId64 " fnv64=%016llx\n",
        scale,
        g.n,
        g.m,
        tr.num_scc,
        tr.nontrivial_scc,
        tr.max_scc,
        dag.dag_edges,
        dag.internal_edges,
        dag.topo_bad,
        dp.best_wt,
        dp.best_hops,
        dp.best_src,
        dp.dp_mismatch,
        (unsigned long long)h
    );

    free(dp.dp_wt);
    free(dp.dp_hops);
    free(dp.dp_in);
    free(dag.dag_ptr);
    free(dag.dag_col);
    free(dag.dag_w);
    free(dag.node_score);
    free(tr.comp);
    free(tr.comp_size);
    free(tr.comp_vwt);
    free(g.row_ptr);
    free(g.col_idx);
    free(g.edge_w);
    free(g.v_wt);
    return 0;
}
