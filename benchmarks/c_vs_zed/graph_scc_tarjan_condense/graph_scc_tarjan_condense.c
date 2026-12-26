/*
 * Iterative Tarjan Strongly Connected Components + Condensation DAG Topo-Sort (Strict C99).
 *
 * Builds deterministic 16,384-node, 98,304-edge directed graphs in contiguous CSR format
 * (multi-tier 512x32 block-clustered topology grouped into 32 macro-tiers with intra-cluster
 * cycles, sub-cycles, sparse bridges, forward DAG arcs, and intra-macro feedback arcs), runs
 * non-recursive iterative Tarjan SCC, constructs the deduplicated condensation DAG in O(N + M)
 * via timestamped component buckets, runs Kahn's topological sort + longest weighted path DP,
 * verifies exact DAG acyclicity and component partition invariants, and emits a 64-bit FNV-1a
 * checksum.
 *
 * Bit-exact parity with Pure Zed (`graph_scc_tarjan_condense.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRAPH_NODES = 16384,
    GRAPH_EDGES = 98304,
    CLUSTER_SIZE = 32,
    CLUSTER_COUNT = 512,
    INSTS_PER_SCALE = 16
};

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t *row_ptr;
    int64_t *col_idx;
} CsrGraph;

typedef struct {
    int64_t num_scc;
    int64_t max_scc;
    int64_t singletons;
    int64_t *comp_id;
    int64_t *comp_size;
} TarjanRes;

typedef struct {
    int64_t dag_edges;
    int64_t max_depth;
    int64_t max_path_nodes;
    int64_t dag_ok;
    int64_t *topo_order;
} CondenseRes;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    int64_t xlo = h.lo ^ (v & 4294967295LL);
    int64_t xhi = h.hi ^ ((v >> 32) & 4294967295LL);
    int64_t plo = xlo * 435LL;
    Hash64 out;
    out.hi = (xhi * 435LL + xlo * 256LL + (plo >> 32)) & 4294967295LL;
    out.lo = plo & 4294967295LL;
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < 48 || b > 57) {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(b - 48);
        if (nxt > 1000000) {
            return def_val;
        }
        acc = nxt;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t val = 1;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c' && a[4] == 'a' &&
            a[5] == 'l' && a[6] == 'e' && a[7] == '\0' && i + 1 < argc) {
            val = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (a[0] != '-') {
            val = parse_pos_int(a, 1);
            break;
        }
    }
    return val < 1 ? 1 : val;
}

static int64_t node_out_deg(int64_t u) {
    int64_t rem = u & 3;
    if (rem == 0) {
        return 8;
    }
    if (rem == 3) {
        return 4;
    }
    return 6;
}

static int64_t pick_target(int64_t u, int64_t b, int64_t pos, int64_t k, int64_t r) {
    int64_t btype = b & 3;
    if (btype == 0) {
        if (k == 0) {
            return b * CLUSTER_SIZE + ((pos + 1) & 31);
        }
        if (k < 3) {
            return b * CLUSTER_SIZE + (r & 31);
        }
    } else if (btype == 1) {
        if (k == 0) {
            int64_t half = pos & 16;
            return b * CLUSTER_SIZE + half + ((pos + 1) & 15);
        }
        if (k == 1) {
            int64_t half = pos & 16;
            return b * CLUSTER_SIZE + half + (r & 15);
        }
    } else if (btype == 2) {
        if (k < 2) {
            return b * CLUSTER_SIZE + (r & 31);
        }
    } else {
        if (k == 0 && (r & 3) == 0) {
            return b * CLUSTER_SIZE + ((pos + 1 + ((r >> 2) & 7)) & 31);
        }
    }
    int64_t in_macro = b & 15;
    if (in_macro > 0 && k == 3 && (r & 31) == 0) {
        int64_t back = 1 + ((r >> 5) & 3);
        int64_t macro_base = b - in_macro;
        int64_t nb = b - back;
        if (nb < macro_base) {
            nb = macro_base;
        }
        return nb * CLUSTER_SIZE + ((r >> 7) & 31);
    }
    int64_t rem_b = CLUSTER_COUNT - 1 - b;
    if (rem_b > 0) {
        int64_t span = rem_b < 24 ? rem_b : 24;
        int64_t nb = b + 1 + ((r >> 5) % span);
        return nb * CLUSTER_SIZE + (r & 31);
    }
    int64_t tgt = b * CLUSTER_SIZE + ((pos + 1 + (r & 15)) & 31);
    return tgt == u ? b * CLUSTER_SIZE + ((pos + 1) & 31) : tgt;
}

static CsrGraph build_graph(int64_t seed0) {
    CsrGraph g;
    g.n = GRAPH_NODES;
    g.m = GRAPH_EDGES;
    g.row_ptr = (int64_t *)malloc((size_t)(GRAPH_NODES + 1) * sizeof(int64_t));
    g.col_idx = (int64_t *)malloc((size_t)GRAPH_EDGES * sizeof(int64_t));
    if (!g.row_ptr || !g.col_idx) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    int64_t rng = seed0;
    int64_t pos_e = 0;
    for (int64_t u = 0; u < GRAPH_NODES; u++) {
        g.row_ptr[u] = pos_e;
        int64_t deg = node_out_deg(u);
        int64_t b = u >> 5;
        int64_t pos = u & 31;
        for (int64_t k = 0; k < deg; k++) {
            rng = lcg_next(rng);
            g.col_idx[pos_e] = pick_target(u, b, pos, k, rng);
            pos_e++;
        }
    }
    g.row_ptr[GRAPH_NODES] = pos_e;
    return g;
}

static TarjanRes run_tarjan_iterative(const CsrGraph *g) {
    int64_t n = g->n;
    int64_t *disc = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *low = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *on_stack = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *tstack = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *dfs_node = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *dfs_edge = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *comp_id = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *comp_size = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!disc || !low || !on_stack || !tstack || !dfs_node || !dfs_edge || !comp_id || !comp_size) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    for (int64_t i = 0; i < n; i++) {
        disc[i] = -1;
        low[i] = -1;
        comp_id[i] = -1;
    }

    int64_t timer = 0;
    int64_t ttop = 0;
    int64_t dtop = 0;
    int64_t num_scc = 0;
    int64_t max_scc = 0;
    int64_t singletons = 0;

    for (int64_t start = 0; start < n; start++) {
        if (disc[start] != -1) {
            continue;
        }
        disc[start] = timer;
        low[start] = timer;
        timer++;
        tstack[ttop++] = start;
        on_stack[start] = 1;
        dfs_node[dtop] = start;
        dfs_edge[dtop] = g->row_ptr[start];
        dtop++;

        while (dtop > 0) {
            int64_t u = dfs_node[dtop - 1];
            int64_t e = dfs_edge[dtop - 1];
            int64_t end_e = g->row_ptr[u + 1];
            if (e < end_e) {
                dfs_edge[dtop - 1] = e + 1;
                int64_t v = g->col_idx[e];
                if (disc[v] == -1) {
                    disc[v] = timer;
                    low[v] = timer;
                    timer++;
                    tstack[ttop++] = v;
                    on_stack[v] = 1;
                    dfs_node[dtop] = v;
                    dfs_edge[dtop] = g->row_ptr[v];
                    dtop++;
                } else if (on_stack[v] == 1) {
                    if (disc[v] < low[u]) {
                        low[u] = disc[v];
                    }
                }
            } else {
                dtop--;
                if (low[u] == disc[u]) {
                    int64_t sz = 0;
                    int64_t done = 0;
                    while (!done) {
                        ttop--;
                        int64_t w = tstack[ttop];
                        on_stack[w] = 0;
                        comp_id[w] = num_scc;
                        sz++;
                        if (w == u) {
                            done = 1;
                        }
                    }
                    comp_size[num_scc] = sz;
                    if (sz > max_scc) {
                        max_scc = sz;
                    }
                    if (sz == 1) {
                        singletons++;
                    }
                    num_scc++;
                }
                if (dtop > 0) {
                    int64_t p = dfs_node[dtop - 1];
                    if (low[u] < low[p]) {
                        low[p] = low[u];
                    }
                }
            }
        }
    }

    free(disc);
    free(low);
    free(on_stack);
    free(tstack);
    free(dfs_node);
    free(dfs_edge);

    TarjanRes res;
    res.num_scc = num_scc;
    res.max_scc = max_scc;
    res.singletons = singletons;
    res.comp_id = comp_id;
    res.comp_size = comp_size;
    return res;
}

static CondenseRes build_condense_and_topo(const CsrGraph *g, const TarjanRes *tr) {
    int64_t n = g->n;
    int64_t m = g->m;
    int64_t c = tr->num_scc;

    int64_t *comp_ptr = (int64_t *)malloc((size_t)(c + 1) * sizeof(int64_t));
    int64_t *comp_cur = (int64_t *)malloc((size_t)c * sizeof(int64_t));
    int64_t *comp_nodes = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *seen = (int64_t *)malloc((size_t)c * sizeof(int64_t));
    int64_t *dag_row = (int64_t *)malloc((size_t)(c + 1) * sizeof(int64_t));
    int64_t *dag_col = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    int64_t *in_deg = (int64_t *)calloc((size_t)c, sizeof(int64_t));
    int64_t *queue = (int64_t *)malloc((size_t)c * sizeof(int64_t));
    int64_t *topo_order = (int64_t *)malloc((size_t)c * sizeof(int64_t));
    int64_t *topo_pos = (int64_t *)malloc((size_t)c * sizeof(int64_t));
    int64_t *dp_depth = (int64_t *)calloc((size_t)c, sizeof(int64_t));
    int64_t *dp_nodes = (int64_t *)malloc((size_t)c * sizeof(int64_t));

    if (!comp_ptr || !comp_cur || !comp_nodes || !seen || !dag_row || !dag_col ||
        !in_deg || !queue || !topo_order || !topo_pos || !dp_depth || !dp_nodes) {
        fprintf(stderr, "oom\n");
        exit(1);
    }

    int64_t acc = 0;
    for (int64_t ci = 0; ci < c; ci++) {
        comp_ptr[ci] = acc;
        comp_cur[ci] = acc;
        seen[ci] = -1;
        topo_pos[ci] = -1;
        dp_nodes[ci] = tr->comp_size[ci];
        acc += tr->comp_size[ci];
    }
    comp_ptr[c] = acc;

    for (int64_t u = 0; u < n; u++) {
        int64_t ci = tr->comp_id[u];
        int64_t dst = comp_cur[ci];
        comp_nodes[dst] = u;
        comp_cur[ci] = dst + 1;
    }

    int64_t dag_m = 0;
    for (int64_t ci = 0; ci < c; ci++) {
        dag_row[ci] = dag_m;
        int64_t s_idx = comp_ptr[ci];
        int64_t e_idx = comp_ptr[ci + 1];
        for (int64_t k = s_idx; k < e_idx; k++) {
            int64_t u = comp_nodes[k];
            int64_t rs = g->row_ptr[u];
            int64_t re = g->row_ptr[u + 1];
            for (int64_t e = rs; e < re; e++) {
                int64_t c2 = tr->comp_id[g->col_idx[e]];
                if (c2 != ci && seen[c2] != ci) {
                    seen[c2] = ci;
                    dag_col[dag_m] = c2;
                    in_deg[c2] += 1;
                    dag_m++;
                }
            }
        }
    }
    dag_row[c] = dag_m;

    int64_t qh = 0;
    int64_t qt = 0;
    for (int64_t ci = 0; ci < c; ci++) {
        if (in_deg[ci] == 0) {
            queue[qt++] = ci;
        }
    }

    int64_t topo_cnt = 0;
    int64_t max_depth = 0;
    int64_t max_path_nodes = 0;
    while (qh < qt) {
        int64_t ci = queue[qh++];
        topo_order[topo_cnt] = ci;
        topo_pos[ci] = topo_cnt;
        topo_cnt++;
        if (dp_depth[ci] > max_depth) {
            max_depth = dp_depth[ci];
        }
        if (dp_nodes[ci] > max_path_nodes) {
            max_path_nodes = dp_nodes[ci];
        }
        int64_t ds = dag_row[ci];
        int64_t de = dag_row[ci + 1];
        for (int64_t e = ds; e < de; e++) {
            int64_t c2 = dag_col[e];
            int64_t cand_d = dp_depth[ci] + 1;
            if (cand_d > dp_depth[c2]) {
                dp_depth[c2] = cand_d;
            }
            int64_t cand_n = dp_nodes[ci] + tr->comp_size[c2];
            if (cand_n > dp_nodes[c2]) {
                dp_nodes[c2] = cand_n;
            }
            in_deg[c2] -= 1;
            if (in_deg[c2] == 0) {
                queue[qt++] = c2;
            }
        }
    }

    int64_t dag_ok = (topo_cnt == c && acc == n) ? 1 : 0;
    for (int64_t ci = 0; ci < c && dag_ok; ci++) {
        int64_t pu = topo_pos[ci];
        int64_t ds = dag_row[ci];
        int64_t de = dag_row[ci + 1];
        for (int64_t e = ds; e < de; e++) {
            if (pu >= topo_pos[dag_col[e]]) {
                dag_ok = 0;
                break;
            }
        }
    }

    free(comp_ptr);
    free(comp_cur);
    free(comp_nodes);
    free(seen);
    free(dag_row);
    free(dag_col);
    free(in_deg);
    free(queue);
    free(topo_pos);
    free(dp_depth);
    free(dp_nodes);

    CondenseRes res;
    res.dag_edges = dag_m;
    res.max_depth = max_depth;
    res.max_path_nodes = max_path_nodes;
    res.dag_ok = dag_ok;
    res.topo_order = topo_order;
    return res;
}

static Hash64 hash_instance(Hash64 h0, const TarjanRes *tr, const CondenseRes *cr, int64_t n) {
    Hash64 h = fnv_step(h0, tr->num_scc);
    h = fnv_step(h, tr->max_scc);
    h = fnv_step(h, tr->singletons);
    h = fnv_step(h, cr->dag_edges);
    h = fnv_step(h, cr->max_depth);
    h = fnv_step(h, cr->max_path_nodes);
    h = fnv_step(h, cr->dag_ok);
    for (int64_t i = 0; i < n; i += 16) {
        h = fnv_step(h, tr->comp_id[i]);
    }
    for (int64_t ci = 0; ci < tr->num_scc; ci += 8) {
        h = fnv_step(h, tr->comp_size[ci]);
        h = fnv_step(h, cr->topo_order[ci]);
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_inst = scale * INSTS_PER_SCALE;
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_sccs = 0;
    int64_t tot_dag_edges = 0;
    int64_t tot_singletons = 0;
    int64_t max_scc_all = 0;
    int64_t sum_max_depth = 0;
    int64_t sum_max_path = 0;
    int64_t tot_ok = 0;
    Hash64 h = {3421674724LL, 2216829733LL};

    for (int64_t idx = 0; idx < n_inst; idx++) {
        int64_t seed0 = (135792468LL + idx * 2654435761LL) & 2147483647LL;
        CsrGraph g = build_graph(seed0);
        TarjanRes tr = run_tarjan_iterative(&g);
        CondenseRes cr = build_condense_and_topo(&g, &tr);

        tot_nodes += g.n;
        tot_edges += g.m;
        tot_sccs += tr.num_scc;
        tot_dag_edges += cr.dag_edges;
        tot_singletons += tr.singletons;
        if (tr.max_scc > max_scc_all) {
            max_scc_all = tr.max_scc;
        }
        sum_max_depth += cr.max_depth;
        sum_max_path += cr.max_path_nodes;
        tot_ok += cr.dag_ok;
        h = hash_instance(h, &tr, &cr, g.n);

        free(g.row_ptr);
        free(g.col_idx);
        free(tr.comp_id);
        free(tr.comp_size);
        free(cr.topo_order);
    }

    printf("graph_scc_tarjan_condense scale=%lld instances=%lld nodes=%lld edges=%lld "
           "sccs=%lld max_scc=%lld singletons=%lld dag_edges=%lld "
           "sum_dag_depth=%lld sum_path_nodes=%lld dag_check=%lld/%lld "
           "fnv64=%08llx%08llx\n",
           (long long)scale,
           (long long)n_inst,
           (long long)tot_nodes,
           (long long)tot_edges,
           (long long)tot_sccs,
           (long long)max_scc_all,
           (long long)tot_singletons,
           (long long)tot_dag_edges,
           (long long)sum_max_depth,
           (long long)sum_max_path,
           (long long)tot_ok,
           (long long)n_inst,
           (unsigned long long)(h.hi & 4294967295LL),
           (unsigned long long)(h.lo & 4294967295LL));
    return 0;
}
