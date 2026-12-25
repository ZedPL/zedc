/*
 * Deterministic Tarjan SCC + Condensation DAG Topological DP Longest Path Benchmark.
 *
 * Generates 16 sparse directed graphs (8192 nodes, 49152 edges each). For each graph,
 * runs 6 passes of iterative Tarjan's strongly connected components algorithm under
 * distinct DFS traversal root permutations (verifying SCC-count, max-SCC-size, and
 * condensation-edge invariance), builds the CSR condensation DAG, verifies acyclicity
 * via Kahn's topological sort, computes weighted and unweighted longest paths via
 * topological DP, and prints one deterministic summary line with a 64-bit FNV-1a hash.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NUM_GRAPHS = 16,
    NUM_PASSES = 6,
    NUM_NODES = 8192,
    NODE_MASK = NUM_NODES - 1,
    EDGES_PER_NODE = 6,
    NUM_EDGES = NUM_NODES * EDGES_PER_NODE, /* 49152 */
    NUM_GROUPS = 256,
    GROUP_SIZE = 32,
    PASS_STRIDE = 1361,
    LCG_MASK = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 161803399
};

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * (int64_t)LCG_MUL + (int64_t)LCG_INC) &
           (int64_t)LCG_MASK;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint64_t byte = (uint64_t)((v >> (k * 8)) & 0xffU);
        h ^= byte;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    h = fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
    return h;
}

typedef struct {
    int64_t *row_ptr;
    int64_t *edge_to;
    int64_t *edge_w;
    int64_t *node_w;
} SparseGraph;

typedef struct {
    int64_t scc_cnt;
    int64_t max_scc_size;
    int64_t dag_edges;
    int64_t max_path;
    int64_t max_hops;
    int64_t ok;
    uint64_t pass_hash;
} PassResult;

typedef struct {
    int64_t scc_cnt;
    int64_t max_scc_size;
    int64_t dag_edges;
    int64_t max_path;
    int64_t max_hops;
    int64_t ok;
    uint64_t graph_hash;
} GraphResult;

static SparseGraph build_graph(int64_t inst) {
    SparseGraph g;
    g.row_ptr = (int64_t *)malloc((size_t)(NUM_NODES + 1) * sizeof(int64_t));
    g.edge_to = (int64_t *)malloc((size_t)NUM_EDGES * sizeof(int64_t));
    g.edge_w = (int64_t *)malloc((size_t)NUM_EDGES * sizeof(int64_t));
    g.node_w = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    if (!g.row_ptr || !g.edge_to || !g.edge_w || !g.node_w) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t s = (SEED_BASE + inst * SEED_STRIDE) & (int64_t)LCG_MASK;
    int64_t back_mod = 19 + (inst & 7);
    int64_t span_max = 12 + (inst & 15);

    for (int64_t u = 0; u < NUM_NODES; ++u) {
        g.row_ptr[u] = u * EDGES_PER_NODE;
        s = lcg_next(s);
        g.node_w[u] = 1 + (s & 63);

        int64_t grp = u / GROUP_SIZE;
        int64_t off = u - grp * GROUP_SIZE;

        for (int64_t k = 0; k < EDGES_PER_NODE; ++k) {
            s = lcg_next(s);
            int64_t r1 = s;
            s = lcg_next(s);
            int64_t r2 = s;
            int64_t v = 0;

            if (k == 0) {
                int64_t step = 1 + (r1 & 3);
                if ((r1 & 31) < 25) {
                    v = grp * GROUP_SIZE + ((off + step) & (GROUP_SIZE - 1));
                } else {
                    int64_t g2 = grp + 1;
                    if (g2 >= NUM_GROUPS) {
                        g2 = NUM_GROUPS - 1;
                    }
                    v = g2 * GROUP_SIZE + (r2 & (GROUP_SIZE - 1));
                }
            } else if (k == 1) {
                if (grp > 0 && (r1 % back_mod) == 0 && (grp & 3) != 0) {
                    v = (grp - 1) * GROUP_SIZE + (r2 & (GROUP_SIZE - 1));
                } else {
                    v = grp * GROUP_SIZE + (r2 & (GROUP_SIZE - 1));
                }
            } else if (k == 2 || k == 3) {
                int64_t delta = 1 + (r1 % span_max);
                int64_t g2 = grp + delta;
                if (g2 >= NUM_GROUPS) {
                    g2 = NUM_GROUPS - 1;
                }
                v = g2 * GROUP_SIZE + (r2 & (GROUP_SIZE - 1));
            } else if (k == 4) {
                int64_t g2 = grp + 1 + (r1 & 1);
                if (g2 >= NUM_GROUPS) {
                    g2 = NUM_GROUPS - 1;
                }
                v = g2 * GROUP_SIZE + (r2 & (GROUP_SIZE - 1));
            } else {
                if ((r1 & 7) == 0) {
                    v = grp * GROUP_SIZE + ((off + 7) & (GROUP_SIZE - 1));
                } else {
                    int64_t delta = 2 + (r1 & 31);
                    int64_t g2 = grp + delta;
                    if (g2 >= NUM_GROUPS) {
                        g2 = NUM_GROUPS - 1;
                    }
                    v = g2 * GROUP_SIZE + (r2 & (GROUP_SIZE - 1));
                }
            }

            int64_t eidx = u * EDGES_PER_NODE + k;
            g.edge_to[eidx] = v;
            g.edge_w[eidx] = 1 + ((r2 >> 5) & 31);
        }
    }
    g.row_ptr[NUM_NODES] = NUM_EDGES;
    return g;
}

static void free_graph(SparseGraph *g) {
    free(g->row_ptr);
    free(g->edge_to);
    free(g->edge_w);
    free(g->node_w);
}

static PassResult solve_pass(const SparseGraph *g, int64_t pass_idx) {
    int64_t *disc = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    int64_t *low = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    int64_t *comp = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    int64_t *on_stack = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    int64_t *tarjan_stk = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    int64_t *dfs_v = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    int64_t *dfs_ei = (int64_t *)malloc((size_t)NUM_NODES * sizeof(int64_t));
    if (!disc || !low || !comp || !on_stack || !tarjan_stk || !dfs_v || !dfs_ei) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t i = 0; i < NUM_NODES; ++i) {
        disc[i] = -1;
        low[i] = 0;
        comp[i] = -1;
        on_stack[i] = 0;
    }

    int64_t timer = 0;
    int64_t scc_cnt = 0;
    int64_t ts_top = 0;
    int64_t start_shift = (pass_idx * PASS_STRIDE) & NODE_MASK;

    /* 1. Iterative Tarjan's SCC under shifted DFS root permutation. */
    for (int64_t step = 0; step < NUM_NODES; ++step) {
        int64_t start = (step + start_shift) & NODE_MASK;
        if (disc[start] != -1) {
            continue;
        }
        disc[start] = timer;
        low[start] = timer;
        timer += 1;
        tarjan_stk[ts_top] = start;
        ts_top += 1;
        on_stack[start] = 1;

        dfs_v[0] = start;
        dfs_ei[0] = g->row_ptr[start];
        int64_t dfs_top = 1;

        while (dfs_top > 0) {
            int64_t top = dfs_top - 1;
            int64_t v = dfs_v[top];
            int64_t ei = dfs_ei[top];
            int64_t end_e = g->row_ptr[v + 1];

            if (ei < end_e) {
                dfs_ei[top] = ei + 1;
                int64_t w = g->edge_to[ei];
                if (disc[w] == -1) {
                    disc[w] = timer;
                    low[w] = timer;
                    timer += 1;
                    tarjan_stk[ts_top] = w;
                    ts_top += 1;
                    on_stack[w] = 1;
                    dfs_v[dfs_top] = w;
                    dfs_ei[dfs_top] = g->row_ptr[w];
                    dfs_top += 1;
                } else if (on_stack[w] != 0) {
                    if (disc[w] < low[v]) {
                        low[v] = disc[w];
                    }
                }
            } else {
                dfs_top -= 1;
                if (low[v] == disc[v]) {
                    for (;;) {
                        ts_top -= 1;
                        int64_t x = tarjan_stk[ts_top];
                        on_stack[x] = 0;
                        comp[x] = scc_cnt;
                        if (x == v) {
                            break;
                        }
                    }
                    scc_cnt += 1;
                }
                if (dfs_top > 0) {
                    int64_t p = dfs_v[dfs_top - 1];
                    if (low[v] < low[p]) {
                        low[p] = low[v];
                    }
                }
            }
        }
    }

    /* 2. Aggregate SCC sizes, SCC node weights, and condensation out-degrees. */
    int64_t *scc_size = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *scc_w = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *dag_out = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *dag_in = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    if (!scc_size || !scc_w || !dag_out || !dag_in) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t c = 0; c < scc_cnt; ++c) {
        scc_size[c] = 0;
        scc_w[c] = 0;
        dag_out[c] = 0;
        dag_in[c] = 0;
    }

    int64_t dag_edges = 0;
    for (int64_t u = 0; u < NUM_NODES; ++u) {
        int64_t cu = comp[u];
        scc_size[cu] += 1;
        scc_w[cu] += g->node_w[u];
        int64_t start_e = g->row_ptr[u];
        int64_t end_e = g->row_ptr[u + 1];
        for (int64_t ei = start_e; ei < end_e; ++ei) {
            int64_t cv = comp[g->edge_to[ei]];
            if (cu != cv) {
                dag_out[cu] += 1;
                dag_in[cv] += 1;
                dag_edges += 1;
            }
        }
    }

    int64_t max_scc_size = 0;
    for (int64_t c = 0; c < scc_cnt; ++c) {
        if (scc_size[c] > max_scc_size) {
            max_scc_size = scc_size[c];
        }
    }

    /* 3. Build CSR condensation DAG. */
    int64_t *dag_ptr = (int64_t *)malloc((size_t)(scc_cnt + 1) * sizeof(int64_t));
    int64_t *dag_cur = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *dag_to = (int64_t *)malloc((size_t)(dag_edges > 0 ? dag_edges : 1) * sizeof(int64_t));
    int64_t *dag_w = (int64_t *)malloc((size_t)(dag_edges > 0 ? dag_edges : 1) * sizeof(int64_t));
    if (!dag_ptr || !dag_cur || !dag_to || !dag_w) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t acc = 0;
    for (int64_t c = 0; c < scc_cnt; ++c) {
        dag_ptr[c] = acc;
        dag_cur[c] = acc;
        acc += dag_out[c];
    }
    dag_ptr[scc_cnt] = acc;

    for (int64_t u = 0; u < NUM_NODES; ++u) {
        int64_t cu = comp[u];
        int64_t start_e = g->row_ptr[u];
        int64_t end_e = g->row_ptr[u + 1];
        for (int64_t ei = start_e; ei < end_e; ++ei) {
            int64_t cv = comp[g->edge_to[ei]];
            if (cu != cv) {
                int64_t pos = dag_cur[cu];
                dag_cur[cu] = pos + 1;
                dag_to[pos] = cv;
                dag_w[pos] = g->edge_w[ei];
            }
        }
    }

    /* 4. Kahn's topological sort + DP longest weighted/unweighted path. */
    int64_t *q = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *topo_pos = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *dp = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    int64_t *hops = (int64_t *)malloc((size_t)scc_cnt * sizeof(int64_t));
    if (!q || !topo_pos || !dp || !hops) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t q_head = 0;
    int64_t q_tail = 0;
    for (int64_t c = 0; c < scc_cnt; ++c) {
        topo_pos[c] = -1;
        dp[c] = scc_w[c];
        hops[c] = 0;
        if (dag_in[c] == 0) {
            q[q_tail] = c;
            q_tail += 1;
        }
    }

    while (q_head < q_tail) {
        int64_t cu = q[q_head];
        topo_pos[cu] = q_head;
        q_head += 1;

        int64_t base_dp = dp[cu];
        int64_t base_hops = hops[cu] + 1;
        int64_t start_e = dag_ptr[cu];
        int64_t end_e = dag_ptr[cu + 1];
        for (int64_t ei = start_e; ei < end_e; ++ei) {
            int64_t cv = dag_to[ei];
            int64_t cand = base_dp + dag_w[ei] + scc_w[cv];
            if (cand > dp[cv]) {
                dp[cv] = cand;
            }
            if (base_hops > hops[cv]) {
                hops[cv] = base_hops;
            }
            dag_in[cv] -= 1;
            if (dag_in[cv] == 0) {
                q[q_tail] = cv;
                q_tail += 1;
            }
        }
    }

    /* 5. Verify topological order and hash outputs. */
    int64_t ok = (q_tail == scc_cnt) ? 1 : 0;
    for (int64_t cu = 0; cu < scc_cnt; ++cu) {
        int64_t pu = topo_pos[cu];
        int64_t start_e = dag_ptr[cu];
        int64_t end_e = dag_ptr[cu + 1];
        for (int64_t ei = start_e; ei < end_e; ++ei) {
            int64_t cv = dag_to[ei];
            if (pu < 0 || topo_pos[cv] <= pu) {
                ok = 0;
            }
        }
    }

    int64_t max_path = 0;
    int64_t max_hops = 0;
    uint64_t ph = 14695981039346656037ULL;
    for (int64_t u = 0; u < NUM_NODES; ++u) {
        ph = fnv_i64(ph, comp[u]);
    }
    for (int64_t c = 0; c < scc_cnt; ++c) {
        if (dp[c] > max_path) {
            max_path = dp[c];
        }
        if (hops[c] > max_hops) {
            max_hops = hops[c];
        }
        ph = fnv_i64(ph, dp[c]);
        ph = fnv_i64(ph, hops[c]);
    }

    free(disc);
    free(low);
    free(comp);
    free(on_stack);
    free(tarjan_stk);
    free(dfs_v);
    free(dfs_ei);
    free(scc_size);
    free(scc_w);
    free(dag_out);
    free(dag_in);
    free(dag_ptr);
    free(dag_cur);
    free(dag_to);
    free(dag_w);
    free(q);
    free(topo_pos);
    free(dp);
    free(hops);

    PassResult res;
    res.scc_cnt = scc_cnt;
    res.max_scc_size = max_scc_size;
    res.dag_edges = dag_edges;
    res.max_path = max_path;
    res.max_hops = max_hops;
    res.ok = ok;
    res.pass_hash = ph;
    return res;
}

static GraphResult solve_graph(const SparseGraph *g) {
    PassResult p0 = solve_pass(g, 0);
    int64_t all_ok = p0.ok;
    uint64_t gh = 14695981039346656037ULL;
    gh = fnv_u32(gh, (uint32_t)(p0.pass_hash & 0xffffffffULL));
    gh = fnv_u32(gh, (uint32_t)((p0.pass_hash >> 32) & 0xffffffffULL));

    for (int64_t pass = 1; pass < NUM_PASSES; ++pass) {
        PassResult pr = solve_pass(g, pass);
        int64_t inv = (pr.ok == 1 && pr.scc_cnt == p0.scc_cnt &&
                       pr.max_scc_size == p0.max_scc_size &&
                       pr.dag_edges == p0.dag_edges &&
                       pr.max_path == p0.max_path &&
                       pr.max_hops == p0.max_hops)
                          ? 1
                          : 0;
        if (inv == 0) {
            all_ok = 0;
        }
        gh = fnv_u32(gh, (uint32_t)(pr.pass_hash & 0xffffffffULL));
        gh = fnv_u32(gh, (uint32_t)((pr.pass_hash >> 32) & 0xffffffffULL));
    }

    GraphResult res;
    res.scc_cnt = p0.scc_cnt;
    res.max_scc_size = p0.max_scc_size;
    res.dag_edges = p0.dag_edges;
    res.max_path = p0.max_path;
    res.max_hops = p0.max_hops;
    res.ok = all_ok;
    res.graph_hash = gh;
    return res;
}

int main(void) {
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_sccs = 0;
    int64_t global_max_scc = 0;
    int64_t tot_dag_edges = 0;
    int64_t tot_max_path = 0;
    int64_t global_max_path = 0;
    int64_t tot_max_hops = 0;
    int64_t tot_ok = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int64_t inst = 0; inst < NUM_GRAPHS; ++inst) {
        SparseGraph g = build_graph(inst);
        GraphResult r = solve_graph(&g);
        free_graph(&g);

        tot_nodes += NUM_NODES;
        tot_edges += NUM_EDGES;
        tot_sccs += r.scc_cnt;
        if (r.max_scc_size > global_max_scc) {
            global_max_scc = r.max_scc_size;
        }
        tot_dag_edges += r.dag_edges;
        tot_max_path += r.max_path;
        if (r.max_path > global_max_path) {
            global_max_path = r.max_path;
        }
        tot_max_hops += r.max_hops;
        tot_ok += r.ok;

        h = fnv_i64(h, inst);
        h = fnv_i64(h, r.scc_cnt);
        h = fnv_i64(h, r.max_scc_size);
        h = fnv_i64(h, r.dag_edges);
        h = fnv_i64(h, r.max_path);
        h = fnv_i64(h, r.max_hops);
        h = fnv_u32(h, (uint32_t)(r.graph_hash & 0xffffffffULL));
        h = fnv_u32(h, (uint32_t)((r.graph_hash >> 32) & 0xffffffffULL));
    }

    printf(
        "tarjan_scc_condensation graphs=%" PRId64 " passes=%" PRId64
        " nodes=%" PRId64 " edges=%" PRId64 " scc_count=%" PRId64
        " max_scc=%" PRId64 " dag_edges=%" PRId64 " max_path=%" PRId64
        " sum_max_path=%" PRId64 " sum_max_hops=%" PRId64
        " verify=%" PRId64 "/%" PRId64 " fnv64=%016" PRIx64 "\n",
        (int64_t)NUM_GRAPHS,
        (int64_t)NUM_PASSES,
        tot_nodes,
        tot_edges,
        tot_sccs,
        global_max_scc,
        tot_dag_edges,
        global_max_path,
        tot_max_path,
        tot_max_hops,
        tot_ok,
        (int64_t)NUM_GRAPHS,
        h
    );
    return 0;
}
