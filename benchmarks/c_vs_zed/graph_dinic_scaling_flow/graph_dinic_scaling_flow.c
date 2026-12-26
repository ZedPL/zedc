/*
 * Capacity-Scaling Dinic Maximum-Flow Solver with BFS Level Graphs & Current-Arc DFS (C99).
 *
 * Builds deterministic multi-scale layered flow networks with wide dynamic-range capacities
 * (express highways, regional feeders, local/choke bottlenecks, skip-layer arcs, lateral
 * redistribution arcs, and sparse back-pressure arcs) in a contiguous CSR residual graph
 * (row_ptr, to, rev, cap, orig_cap). Runs capacity-scaling Dinic's algorithm over powers of two
 * (delta = 2^k down to 1), constructing BFS level graphs filtered by cap >= delta and pushing
 * blocking flows via iterative current-arc DFS with dead-end pruning and saturated-arc retreat.
 * Verifies exact max-flow / min-cut strong duality and flow conservation on every instance, and
 * prints a deterministic summary with a 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (graph_dinic_scaling_flow.zed).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    INSTS_PER_SCALE = 8,
    LAYER_COUNT = 12,
    LAYER_WIDTH = 28,
    MAX_SCALE = 1000000
};

static const int64_t FLOW_INF = 1000000000000000LL;

typedef struct {
    int n;
    int m_dir;
    int m_arcs;
    int64_t max_cap;
    int *row_ptr;
    int *to;
    int *rev;
    int64_t *cap;
    int64_t *orig_cap;
} CsrGraph;

typedef struct {
    int64_t flow;
    int64_t scale_steps;
    int64_t bfs_phases;
    int64_t aug_paths;
    int64_t pushed_arcs;
    int64_t dead_ends;
} DinicResult;

typedef struct {
    int64_t cut_cap;
    int64_t s_nodes;
    int64_t cut_edges;
    int ok;
} CutResult;

static inline uint32_t rng_next(uint32_t *st) {
    uint32_t x = *st;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    *st = x;
    return x;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int64_t sample_capacity(uint32_t *rng, int layer, int kind) {
    uint32_t r1 = rng_next(rng);
    uint32_t r2 = rng_next(rng);
    int64_t c;
    if (kind == 0) {
        /* Multi-scale forward arc: express / regional / local. */
        uint32_t bucket = r1 % 20U;
        if (bucket < 3U) {
            c = ((int64_t)(r2 & 0x07ffffffU) + (1LL << 22));
        } else if (bucket < 10U) {
            c = ((int64_t)(r2 & 0x0007ffffU) + (1LL << 12));
        } else {
            c = ((int64_t)(r2 & 0x000003ffU) + 1LL);
        }
    } else if (kind == 1) {
        /* Skip-layer express arc. */
        c = ((int64_t)(r2 & 0x00ffffffU) + (1LL << 18));
    } else if (kind == 2) {
        /* Intra-layer lateral redistribution arc. */
        c = ((int64_t)(r2 & 0x0003ffffU) + (1LL << 10));
    } else {
        /* Back-pressure arc. */
        c = ((int64_t)(r2 & 0x00003fffU) + 64LL);
    }
    /* Apply choke-layer attenuation at layers 3 and 7 to form nontrivial min-cuts. */
    if (layer == 3 || layer == 7) {
        c = (c >> 3) + 1LL;
    }
    return c;
}

typedef struct {
    int *u;
    int *v;
    int64_t *c;
    int len;
    int cap;
} EdgeList;

static void el_push(EdgeList *el, int u, int v, int64_t c) {
    if (el->len == el->cap) {
        int ncap = el->cap == 0 ? 1024 : el->cap * 2;
        el->u = (int *)realloc(el->u, (size_t)ncap * sizeof(int));
        el->v = (int *)realloc(el->v, (size_t)ncap * sizeof(int));
        el->c = (int64_t *)realloc(el->c, (size_t)ncap * sizeof(int64_t));
        el->cap = ncap;
    }
    el->u[el->len] = u;
    el->v[el->len] = v;
    el->c[el->len] = c;
    el->len++;
}

static CsrGraph build_multiscale_network(int layers, int width, uint32_t seed) {
    int n = 2 + layers * width;
    int s = 0;
    int t = n - 1;
    uint32_t rng = seed == 0U ? 0x9e3779b9U : seed;

    EdgeList el = {NULL, NULL, NULL, 0, 0};

    /* Source to layer 0. */
    for (int j = 0; j < width; j++) {
        int v = 1 + j;
        int64_t c = sample_capacity(&rng, 0, 0) * 3LL;
        el_push(&el, s, v, c);
    }

    /* Layer-to-layer, skip-layer, lateral, and back-pressure arcs. */
    for (int l = 0; l < layers; l++) {
        int base = 1 + l * width;
        for (int j = 0; j < width; j++) {
            int u = base + j;

            /* Forward arcs to layer l + 1. */
            if (l + 1 < layers) {
                int nbase = 1 + (l + 1) * width;
                for (int k = 0; k < 6; k++) {
                    int tj;
                    if (k == 0) {
                        tj = j;
                    } else if (k == 1) {
                        tj = (j + 1) % width;
                    } else if (k == 2) {
                        tj = (j + width - 1) % width;
                    } else {
                        tj = (int)(rng_next(&rng) % (uint32_t)width);
                    }
                    int64_t c = sample_capacity(&rng, l, 0);
                    el_push(&el, u, nbase + tj, c);
                }
            }

            /* Skip-layer express arcs to l + 2 or l + 3. */
            if (l + 2 < layers) {
                int hop = (l + 3 < layers && (rng_next(&rng) & 1U) != 0U) ? 3 : 2;
                int sbase = 1 + (l + hop) * width;
                for (int k = 0; k < 2; k++) {
                    int tj = (int)(rng_next(&rng) % (uint32_t)width);
                    int64_t c = sample_capacity(&rng, l, 1);
                    el_push(&el, u, sbase + tj, c);
                }
            }

            /* Intra-layer lateral redistribution arcs. */
            int lat1 = base + ((j + 1) % width);
            int lat2 = base + ((j + 5) % width);
            el_push(&el, u, lat1, sample_capacity(&rng, l, 2));
            el_push(&el, u, lat2, sample_capacity(&rng, l, 2));

            /* Back-pressure arc to l - 1. */
            if (l > 0) {
                int pbase = 1 + (l - 1) * width;
                int pj = (int)(rng_next(&rng) % (uint32_t)width);
                el_push(&el, u, pbase + pj, sample_capacity(&rng, l, 3));
            }
        }
    }

    /* Last layer to sink. */
    int last_base = 1 + (layers - 1) * width;
    for (int j = 0; j < width; j++) {
        int u = last_base + j;
        int64_t c = sample_capacity(&rng, layers - 1, 0) * 3LL;
        el_push(&el, u, t, c);
    }

    int m_dir = el.len;
    int m_arcs = m_dir * 2;
    int *deg = (int *)calloc((size_t)n, sizeof(int));
    int64_t max_cap = 0;
    for (int i = 0; i < m_dir; i++) {
        deg[el.u[i]]++;
        deg[el.v[i]]++;
        if (el.c[i] > max_cap) {
            max_cap = el.c[i];
        }
    }

    int *row_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *write_pos = (int *)malloc((size_t)n * sizeof(int));
    row_ptr[0] = 0;
    for (int v = 0; v < n; v++) {
        write_pos[v] = row_ptr[v];
        row_ptr[v + 1] = row_ptr[v] + deg[v];
    }

    int *to = (int *)malloc((size_t)m_arcs * sizeof(int));
    int *rev = (int *)malloc((size_t)m_arcs * sizeof(int));
    int64_t *cap = (int64_t *)malloc((size_t)m_arcs * sizeof(int64_t));
    int64_t *orig_cap = (int64_t *)malloc((size_t)m_arcs * sizeof(int64_t));

    for (int i = 0; i < m_dir; i++) {
        int u = el.u[i];
        int v = el.v[i];
        int64_t c = el.c[i];
        int pf = write_pos[u]++;
        int pr = write_pos[v]++;
        to[pf] = v;
        rev[pf] = pr;
        cap[pf] = c;
        orig_cap[pf] = c;
        to[pr] = u;
        rev[pr] = pf;
        cap[pr] = 0;
        orig_cap[pr] = 0;
    }

    free(deg);
    free(write_pos);
    free(el.u);
    free(el.v);
    free(el.c);

    CsrGraph g;
    g.n = n;
    g.m_dir = m_dir;
    g.m_arcs = m_arcs;
    g.max_cap = max_cap;
    g.row_ptr = row_ptr;
    g.to = to;
    g.rev = rev;
    g.cap = cap;
    g.orig_cap = orig_cap;
    return g;
}

static void free_graph(CsrGraph *g) {
    free(g->row_ptr);
    free(g->to);
    free(g->rev);
    free(g->cap);
    free(g->orig_cap);
}

static int bfs_level_graph(const CsrGraph *g, int s, int t, int64_t delta, int *level, int *queue) {
    for (int v = 0; v < g->n; v++) {
        level[v] = -1;
    }
    level[s] = 0;
    int qh = 0;
    int qt = 0;
    queue[qt++] = s;
    while (qh < qt) {
        int u = queue[qh++];
        int lu = level[u] + 1;
        int e_start = g->row_ptr[u];
        int e_end = g->row_ptr[u + 1];
        for (int e = e_start; e < e_end; e++) {
            int v = g->to[e];
            if (level[v] < 0 && g->cap[e] >= delta) {
                level[v] = lu;
                queue[qt++] = v;
            }
        }
    }
    return level[t] >= 0;
}

static DinicResult dinic_capacity_scaling(CsrGraph *g) {
    int n = g->n;
    int s = 0;
    int t = n - 1;

    int *level = (int *)malloc((size_t)n * sizeof(int));
    int *queue = (int *)malloc((size_t)n * sizeof(int));
    int *cur = (int *)malloc((size_t)n * sizeof(int));
    int *stk_v = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *stk_e = (int *)malloc((size_t)(n + 1) * sizeof(int));

    int64_t delta = 1;
    while (delta * 2LL <= g->max_cap) {
        delta *= 2LL;
    }

    DinicResult res = {0, 0, 0, 0, 0, 0};

    while (delta >= 1LL) {
        res.scale_steps++;
        while (bfs_level_graph(g, s, t, delta, level, queue)) {
            res.bfs_phases++;
            for (int v = 0; v < n; v++) {
                cur[v] = g->row_ptr[v];
            }

            int top = 0;
            stk_v[0] = s;
            stk_e[0] = -1;

            while (top >= 0) {
                int u = stk_v[top];
                if (u == t) {
                    int64_t bn = FLOW_INF;
                    for (int k = 1; k <= top; k++) {
                        int64_t c = g->cap[stk_e[k]];
                        if (c < bn) {
                            bn = c;
                        }
                    }
                    int sat_k = top;
                    int found_sat = 0;
                    for (int k = 1; k <= top; k++) {
                        int e = stk_e[k];
                        int re = g->rev[e];
                        g->cap[e] -= bn;
                        g->cap[re] += bn;
                        if (!found_sat && g->cap[e] < delta) {
                            sat_k = k;
                            found_sat = 1;
                        }
                    }
                    res.flow += bn;
                    res.aug_paths++;
                    res.pushed_arcs += (int64_t)top;
                    top = sat_k - 1;
                } else {
                    int e = cur[u];
                    int e_end = g->row_ptr[u + 1];
                    int next_lv = level[u] + 1;
                    while (e < e_end) {
                        int v = g->to[e];
                        if (g->cap[e] >= delta && level[v] == next_lv) {
                            break;
                        }
                        e++;
                    }
                    cur[u] = e;
                    if (e < e_end) {
                        top++;
                        stk_v[top] = g->to[e];
                        stk_e[top] = e;
                    } else {
                        level[u] = -1;
                        res.dead_ends++;
                        top--;
                        if (top >= 0) {
                            cur[stk_v[top]]++;
                        }
                    }
                }
            }
        }
        delta /= 2LL;
    }

    free(level);
    free(queue);
    free(cur);
    free(stk_v);
    free(stk_e);
    return res;
}

static CutResult verify_min_cut_and_conservation(const CsrGraph *g, int64_t max_flow) {
    int n = g->n;
    int s = 0;
    int t = n - 1;

    int *vis = (int *)calloc((size_t)n, sizeof(int));
    int *queue = (int *)malloc((size_t)n * sizeof(int));
    vis[s] = 1;
    int qh = 0;
    int qt = 0;
    queue[qt++] = s;
    while (qh < qt) {
        int u = queue[qh++];
        int e_start = g->row_ptr[u];
        int e_end = g->row_ptr[u + 1];
        for (int e = e_start; e < e_end; e++) {
            int v = g->to[e];
            if (vis[v] == 0 && g->cap[e] > 0) {
                vis[v] = 1;
                queue[qt++] = v;
            }
        }
    }

    int64_t cut_cap = 0;
    int64_t cut_edges = 0;
    int64_t *net_out = (int64_t *)calloc((size_t)n, sizeof(int64_t));

    for (int u = 0; u < n; u++) {
        int e_start = g->row_ptr[u];
        int e_end = g->row_ptr[u + 1];
        for (int e = e_start; e < e_end; e++) {
            int64_t oc = g->orig_cap[e];
            if (oc > 0) {
                int v = g->to[e];
                int64_t used = oc - g->cap[e];
                net_out[u] += used;
                net_out[v] -= used;
                if (vis[u] == 1 && vis[v] == 0) {
                    cut_cap += oc;
                    cut_edges++;
                }
            }
        }
    }

    int cons_ok = (vis[t] == 0) && (cut_cap == max_flow) &&
                  (net_out[s] == max_flow) && (net_out[t] == -max_flow);
    for (int v = 1; v < t && cons_ok; v++) {
        if (net_out[v] != 0) {
            cons_ok = 0;
        }
    }

    free(vis);
    free(queue);
    free(net_out);

    CutResult cr;
    cr.cut_cap = cut_cap;
    cr.s_nodes = (int64_t)qt;
    cr.cut_edges = cut_edges;
    cr.ok = cons_ok ? 1 : 0;
    return cr;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= MAX_SCALE) {
            scale = (int)v;
        }
    }

    int n_inst = INSTS_PER_SCALE * scale;
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_flow = 0;
    int64_t tot_cut = 0;
    int64_t tot_ok = 0;
    int64_t tot_scale_steps = 0;
    int64_t tot_phases = 0;
    int64_t tot_paths = 0;
    int64_t tot_pushed = 0;
    int64_t tot_dead_ends = 0;
    int64_t tot_s_nodes = 0;
    int64_t tot_cut_edges = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int idx = 0; idx < n_inst; idx++) {
        uint32_t seed = (uint32_t)((193847561ULL + (uint64_t)idx * 2654435761ULL) & 0x7fffffffULL);
        CsrGraph g = build_multiscale_network(LAYER_COUNT, LAYER_WIDTH, seed);
        DinicResult dr = dinic_capacity_scaling(&g);
        CutResult cr = verify_min_cut_and_conservation(&g, dr.flow);

        tot_nodes += g.n;
        tot_edges += g.m_dir;
        tot_flow += dr.flow;
        tot_cut += cr.cut_cap;
        tot_ok += cr.ok;
        tot_scale_steps += dr.scale_steps;
        tot_phases += dr.bfs_phases;
        tot_paths += dr.aug_paths;
        tot_pushed += dr.pushed_arcs;
        tot_dead_ends += dr.dead_ends;
        tot_s_nodes += cr.s_nodes;
        tot_cut_edges += cr.cut_edges;

        h = fnv64_step(h, dr.flow);
        h = fnv64_step(h, cr.cut_cap);
        h = fnv64_step(h, dr.scale_steps);
        h = fnv64_step(h, dr.bfs_phases);
        h = fnv64_step(h, dr.aug_paths);
        h = fnv64_step(h, dr.pushed_arcs);
        h = fnv64_step(h, dr.dead_ends);
        h = fnv64_step(h, cr.s_nodes);
        h = fnv64_step(h, cr.cut_edges);
        for (int e = 0; e < g.m_arcs; e += 17) {
            h = fnv64_step(h, g.cap[e]);
        }

        free_graph(&g);
    }

    printf("graph_dinic_scaling_flow scale=%d instances=%d nodes=%lld edges=%lld"
           " total_max_flow=%lld total_cut_cap=%lld min_cut_s_nodes=%lld"
           " cut_edges=%lld cut_check=%lld/%d scale_steps=%lld bfs_phases=%lld"
           " aug_paths=%lld pushed_arcs=%lld dead_ends=%lld fnv64=%016llx\n",
           scale, n_inst, (long long)tot_nodes, (long long)tot_edges,
           (long long)tot_flow, (long long)tot_cut, (long long)tot_s_nodes,
           (long long)tot_cut_edges, (long long)tot_ok, n_inst,
           (long long)tot_scale_steps, (long long)tot_phases,
           (long long)tot_paths, (long long)tot_pushed,
           (long long)tot_dead_ends, (unsigned long long)h);

    return 0;
}
