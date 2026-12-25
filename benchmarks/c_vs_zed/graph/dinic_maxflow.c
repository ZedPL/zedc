/*
 * Deterministic Dinic's Maximum Flow + Min-Cut Benchmark (C99).
 *
 * Solves 16 dense layered 256-node residual flow networks using Dinic's algorithm
 * (level-graph BFS + iterative current-arc blocking-flow DFS with dead-end pruning),
 * verifies strict flow conservation and max-flow == min-cut equality on every network,
 * and prints a single deterministic summary line with a 64-bit FNV-1a checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NUM_INSTANCES 16
#define NUM_LAYERS 32
#define LAYER_WIDTH 8
#define NUM_NODES 256
#define SOURCE_NODE 0
#define SINK_NODE 255
#define FLOW_INF 1000000000000LL

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define SEED_BASE 193847561LL
#define SEED_STRIDE 2654435761LL

#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t n;
    int64_t m;
    int64_t cap_alloc;
    int64_t s;
    int64_t t;
    int64_t *head;
    int64_t *to;
    int64_t *nxt;
    int64_t *cap;
    int64_t *orig_cap;
} Graph;

typedef struct {
    int64_t flow;
    int64_t phases;
    int64_t paths;
} DinicRes;

typedef struct {
    int64_t ok;
    int64_t cut_cap;
    int64_t cut_edges;
    int64_t s_nodes;
    uint64_t mincut_hash;
} CutRes;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(uv & 0xffffffffULL));
    h = fnv_u32(h, (uint32_t)((uv >> 32) & 0xffffffffULL));
    return h;
}

static void graph_init(Graph *g, int64_t n, int64_t s, int64_t t, int64_t max_half_edges) {
    g->n = n;
    g->m = 0;
    g->cap_alloc = max_half_edges;
    g->s = s;
    g->t = t;
    g->head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    g->to = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    g->nxt = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    g->cap = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    g->orig_cap = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    for (int64_t i = 0; i < n; ++i) {
        g->head[i] = -1;
    }
}

static void graph_free(Graph *g) {
    free(g->head);
    free(g->to);
    free(g->nxt);
    free(g->cap);
    free(g->orig_cap);
}

static void add_edge(Graph *g, int64_t u, int64_t v, int64_t c) {
    int64_t idx = g->m;
    g->to[idx] = v;
    g->nxt[idx] = g->head[u];
    g->cap[idx] = c;
    g->orig_cap[idx] = c;
    g->head[u] = idx;

    g->to[idx + 1] = u;
    g->nxt[idx + 1] = g->head[v];
    g->cap[idx + 1] = 0;
    g->orig_cap[idx + 1] = 0;
    g->head[v] = idx + 1;

    g->m = idx + 2;
}

static int64_t edge_cap(int64_t r, int64_t layer, int64_t bn1, int64_t bn2, int64_t base_c, int64_t span_c) {
    int64_t d1 = layer >= bn1 ? layer - bn1 : bn1 - layer;
    int64_t d2 = layer >= bn2 ? layer - bn2 : bn2 - layer;
    int64_t dist = d1 < d2 ? d1 : d2;
    int64_t raw = base_c + (r % span_c);
    if (dist == 0) {
        return 1 + (raw / 3);
    }
    if (dist == 1) {
        return 2 + (raw / 2);
    }
    return raw;
}

static void build_dense_layered_network(Graph *g, int64_t inst_idx, int64_t seed0) {
    int64_t r = lcg_next(seed0);
    int64_t bn1 = 6 + (inst_idx % 9);
    int64_t bn2 = 17 + ((inst_idx * 3) % 9);
    graph_init(g, NUM_NODES, SOURCE_NODE, SINK_NODE, 65536);

    /* High-capacity source fan-out into layers 0, 1, and 2 */
    for (int64_t v = 1; v < 3 * LAYER_WIDTH; ++v) {
        r = lcg_next(r);
        add_edge(g, SOURCE_NODE, v, 320 + (r % 240));
    }

    /* High-capacity sink fan-in from layers 29, 30, and 31 */
    for (int64_t u = (NUM_LAYERS - 3) * LAYER_WIDTH; u < SINK_NODE; ++u) {
        r = lcg_next(r);
        add_edge(g, u, SINK_NODE, 320 + (r % 240));
    }

    /* Dense forward edges across 4-layer window: l -> l+1, l+2, l+3, l+4 */
    for (int64_t l = 0; l + 1 < NUM_LAYERS; ++l) {
        int64_t u_base = l * LAYER_WIDTH;
        for (int64_t hop = 1; hop <= 4 && l + hop < NUM_LAYERS; ++hop) {
            int64_t v_base = (l + hop) * LAYER_WIDTH;
            int64_t base_c = hop == 1 ? 12 : (hop == 2 ? 8 : (hop == 3 ? 5 : 3));
            int64_t span_c = hop == 1 ? 53 : (hop == 2 ? 37 : (hop == 3 ? 23 : 17));
            for (int64_t i = 0; i < LAYER_WIDTH; ++i) {
                int64_t u = u_base + i;
                for (int64_t j = 0; j < LAYER_WIDTH; ++j) {
                    int64_t v = v_base + j;
                    r = lcg_next(r);
                    int64_t c = edge_cap(r, l, bn1, bn2, base_c, span_c);
                    add_edge(g, u, v, c);
                }
            }
        }
    }

    /* Complete intra-layer cross-connections within each layer */
    for (int64_t l = 0; l < NUM_LAYERS; ++l) {
        int64_t base = l * LAYER_WIDTH;
        for (int64_t i = 0; i < LAYER_WIDTH; ++i) {
            int64_t u = base + i;
            if (u == SOURCE_NODE || u == SINK_NODE) {
                continue;
            }
            for (int64_t j = 0; j < LAYER_WIDTH; ++j) {
                int64_t v = base + j;
                if (v == u || v == SOURCE_NODE || v == SINK_NODE) {
                    continue;
                }
                r = lcg_next(r);
                int64_t c = edge_cap(r, l, bn1, bn2, 5, 29);
                add_edge(g, u, v, c);
            }
        }
    }

    /* Dense backward feedback edges l -> l-1 and l -> l-2 */
    for (int64_t l = 1; l < NUM_LAYERS; ++l) {
        int64_t u_base = l * LAYER_WIDTH;
        for (int64_t hop = 1; hop <= 2 && l >= hop; ++hop) {
            int64_t v_base = (l - hop) * LAYER_WIDTH;
            for (int64_t i = 0; i < LAYER_WIDTH; ++i) {
                int64_t u = u_base + i;
                if (u == SINK_NODE) {
                    continue;
                }
                for (int64_t j = 0; j < LAYER_WIDTH; ++j) {
                    int64_t v = v_base + j;
                    if (v == SOURCE_NODE) {
                        continue;
                    }
                    r = lcg_next(r);
                    int64_t c = 2 + (r % (hop == 1 ? 19 : 11));
                    add_edge(g, u, v, c);
                }
            }
        }
    }

    /* Long-range dense random-like cross-layer chords */
    for (int64_t e_idx = 0; e_idx < 4096; ++e_idx) {
        r = lcg_next(r);
        int64_t u = 1 + (r % (NUM_NODES - 2));
        r = lcg_next(r);
        int64_t v = 1 + (r % (NUM_NODES - 2));
        if (u == v) {
            continue;
        }
        r = lcg_next(r);
        int64_t c = 1 + (r % 13);
        add_edge(g, u, v, c);
    }
}

static int64_t bfs_level_graph(const Graph *g, int64_t *level, int64_t *queue) {
    for (int64_t i = 0; i < g->n; ++i) {
        level[i] = -1;
    }
    level[g->s] = 0;
    queue[0] = g->s;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = queue[qh];
        qh += 1;
        int64_t next_lvl = level[u] + 1;
        int64_t e = g->head[u];
        while (e >= 0) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && level[v] < 0) {
                level[v] = next_lvl;
                queue[qt] = v;
                qt += 1;
            }
            e = g->nxt[e];
        }
    }
    return level[g->t] >= 0 ? 1 : 0;
}

static void dfs_blocking_flow(
    Graph *g,
    int64_t *level,
    int64_t *cur,
    int64_t *st_u,
    int64_t *st_e,
    int64_t *st_lim,
    int64_t *out_flow,
    int64_t *out_paths
) {
    int64_t flow = 0;
    int64_t paths = 0;
    for (int64_t i = 0; i < g->n; ++i) {
        cur[i] = g->head[i];
    }

    int64_t top = 0;
    st_u[0] = g->s;
    st_lim[0] = FLOW_INF;

    while (top >= 0) {
        int64_t u = st_u[top];
        if (u == g->t) {
            int64_t pushed = st_lim[top];
            int64_t sat_k = top;
            for (int64_t k = 0; k < top; ++k) {
                int64_t e = st_e[k];
                int64_t nc = g->cap[e] - pushed;
                g->cap[e] = nc;
                g->cap[e ^ 1] += pushed;
                if (nc == 0 && sat_k == top) {
                    sat_k = k;
                }
            }
            flow += pushed;
            paths += 1;
            top = sat_k;
            for (int64_t k = 0; k < top; ++k) {
                int64_t ec = g->cap[st_e[k]];
                st_lim[k + 1] = st_lim[k] < ec ? st_lim[k] : ec;
            }
        } else {
            int64_t e = cur[u];
            int64_t want_lvl = level[u] + 1;
            int64_t found = -1;
            while (e >= 0) {
                int64_t v = g->to[e];
                if (g->cap[e] > 0 && level[v] == want_lvl) {
                    found = e;
                    break;
                }
                e = g->nxt[e];
            }
            cur[u] = e;
            if (found >= 0) {
                int64_t ec = g->cap[found];
                int64_t nlim = st_lim[top] < ec ? st_lim[top] : ec;
                st_e[top] = found;
                top += 1;
                st_u[top] = g->to[found];
                st_lim[top] = nlim;
            } else {
                level[u] = -1;
                top -= 1;
                if (top >= 0) {
                    int64_t pu = st_u[top];
                    cur[pu] = g->nxt[st_e[top]];
                }
            }
        }
    }

    *out_flow = flow;
    *out_paths = paths;
}

static DinicRes dinic_solve(Graph *g) {
    int64_t level[NUM_NODES];
    int64_t queue[NUM_NODES];
    int64_t cur[NUM_NODES];
    int64_t st_u[NUM_NODES];
    int64_t st_e[NUM_NODES];
    int64_t st_lim[NUM_NODES];

    DinicRes res = {0, 0, 0};
    while (bfs_level_graph(g, level, queue) != 0) {
        int64_t phase_flow = 0;
        int64_t phase_paths = 0;
        dfs_blocking_flow(g, level, cur, st_u, st_e, st_lim, &phase_flow, &phase_paths);
        res.phases += 1;
        res.flow += phase_flow;
        res.paths += phase_paths;
    }
    return res;
}

static CutRes verify_flow_and_min_cut(const Graph *g, int64_t max_flow) {
    int64_t reach[NUM_NODES];
    int64_t queue[NUM_NODES];
    int64_t net_bal[NUM_NODES];
    for (int64_t i = 0; i < g->n; ++i) {
        reach[i] = 0;
        net_bal[i] = 0;
    }

    reach[g->s] = 1;
    queue[0] = g->s;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = queue[qh];
        qh += 1;
        int64_t e = g->head[u];
        while (e >= 0) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && reach[v] == 0) {
                reach[v] = 1;
                queue[qt] = v;
                qt += 1;
            }
            e = g->nxt[e];
        }
    }

    int64_t cut_cap = 0;
    int64_t cut_edges = 0;
    int64_t cap_ok = 1;
    uint64_t mh = FNV_OFFSET;

    for (int64_t e = 0; e < g->m; e += 2) {
        int64_t v = g->to[e];
        int64_t u = g->to[e + 1];
        int64_t f = g->cap[e + 1];
        int64_t oc = g->orig_cap[e];
        if (f < 0 || f > oc || g->cap[e] + f != oc) {
            cap_ok = 0;
        }
        net_bal[u] += f;
        net_bal[v] -= f;
        if (reach[u] == 1 && reach[v] == 0) {
            cut_cap += oc;
            cut_edges += 1;
            mh = fnv_i64(mh, (u << 16) + v);
            mh = fnv_i64(mh, oc);
        }
    }

    int64_t s_nodes = 0;
    int64_t bal_ok = (reach[g->t] == 0) ? 1 : 0;
    for (int64_t i = 0; i < g->n; ++i) {
        s_nodes += reach[i];
        mh = fnv_i64(mh, reach[i]);
        if (i == g->s) {
            if (net_bal[i] != max_flow) {
                bal_ok = 0;
            }
        } else if (i == g->t) {
            if (net_bal[i] != -max_flow) {
                bal_ok = 0;
            }
        } else {
            if (net_bal[i] != 0) {
                bal_ok = 0;
            }
        }
    }

    CutRes cr;
    cr.ok = (cap_ok == 1 && bal_ok == 1 && cut_cap == max_flow) ? 1 : 0;
    cr.cut_cap = cut_cap;
    cr.cut_edges = cut_edges;
    cr.s_nodes = s_nodes;
    cr.mincut_hash = mh;
    return cr;
}

int main(void) {
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_flow = 0;
    int64_t tot_cut = 0;
    int64_t tot_s_nodes = 0;
    int64_t tot_cut_edges = 0;
    int64_t tot_ok = 0;
    int64_t tot_phases = 0;
    int64_t tot_paths = 0;
    uint64_t h = FNV_OFFSET;

    for (int64_t idx = 0; idx < NUM_INSTANCES; ++idx) {
        int64_t seed0 = (SEED_BASE + idx * SEED_STRIDE) & LCG_MASK;
        Graph g;
        build_dense_layered_network(&g, idx, seed0);
        DinicRes dr = dinic_solve(&g);
        CutRes cr = verify_flow_and_min_cut(&g, dr.flow);

        tot_nodes += g.n;
        tot_edges += g.m / 2;
        tot_flow += dr.flow;
        tot_cut += cr.cut_cap;
        tot_s_nodes += cr.s_nodes;
        tot_cut_edges += cr.cut_edges;
        tot_ok += cr.ok;
        tot_phases += dr.phases;
        tot_paths += dr.paths;

        h = fnv_i64(h, idx);
        h = fnv_i64(h, g.m / 2);
        h = fnv_i64(h, dr.flow);
        h = fnv_i64(h, cr.cut_cap);
        h = fnv_i64(h, cr.s_nodes);
        h = fnv_i64(h, cr.cut_edges);
        h = fnv_i64(h, dr.phases);
        h = fnv_i64(h, dr.paths);
        h = fnv_u32(h, (uint32_t)(cr.mincut_hash & 0xffffffffULL));
        h = fnv_u32(h, (uint32_t)((cr.mincut_hash >> 32) & 0xffffffffULL));

        graph_free(&g);
    }

    printf(
        "dinic_maxflow instances=%" PRId64 " nodes=%" PRId64 " edges=%" PRId64
        " total_max_flow=%" PRId64 " total_cut_cap=%" PRId64
        " min_cut_s_nodes=%" PRId64 " cut_edges=%" PRId64
        " verify=%" PRId64 "/%" PRId64 " bfs_phases=%" PRId64
        " aug_paths=%" PRId64 " fnv64=%016" PRIx64 "\n",
        (int64_t)NUM_INSTANCES,
        tot_nodes,
        tot_edges,
        tot_flow,
        tot_cut,
        tot_s_nodes,
        tot_cut_edges,
        tot_ok,
        (int64_t)NUM_INSTANCES,
        tot_phases,
        tot_paths,
        h
    );
    return 0;
}
