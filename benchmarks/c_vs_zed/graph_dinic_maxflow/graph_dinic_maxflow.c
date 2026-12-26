/*
 * Deterministic Dinic's Maximum Flow + Min-Cut Residual Verification Benchmark (C99).
 *
 * Runs Dinic's blocking-flow algorithm (BFS level graph + iterative DFS blocking flow
 * with current-arc pointer and dead-end pruning) over deterministic 512-node, 8,192-edge
 * layered residual networks (16,384 paired residual half-edges), followed by residual
 * S-T min-cut and flow-conservation verification and 64-bit FNV-1a checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FLOW_INF 1000000000000LL
#define INSTS_PER_SCALE 16
#define LAYER_COUNT 15
#define LAYER_WIDTH 34
#define NET_NODES (2 + LAYER_COUNT * LAYER_WIDTH)
#define NET_EDGES 8192
#define LONG_SKIP_EDGES 100

typedef struct {
    int64_t n;
    int64_t m;
    int64_t s;
    int64_t t;
    int64_t *head;
    int64_t *to;
    int64_t *nxt;
    int64_t *cap;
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
} CutRes;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t min_i64(int64_t a, int64_t b) {
    return (a < b) ? a : b;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(uv & 0xFFFFFFFFULL));
    h = fnv_u32(h, (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        if (acc > 1000000) return def_val;
        acc = acc * 10 + (int64_t)(*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void graph_init(Graph *g, int64_t n, int64_t s, int64_t t, int64_t max_half_edges) {
    g->n = n;
    g->m = 0;
    g->s = s;
    g->t = t;
    g->head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    g->to = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    g->nxt = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    g->cap = (int64_t *)malloc((size_t)max_half_edges * sizeof(int64_t));
    for (int64_t i = 0; i < n; i++) g->head[i] = -1;
}

static void graph_free(Graph *g) {
    free(g->head);
    free(g->to);
    free(g->nxt);
    free(g->cap);
}

static void add_edge(Graph *g, int64_t u, int64_t v, int64_t c) {
    int64_t idx = g->m;
    g->to[idx] = v;
    g->nxt[idx] = g->head[u];
    g->cap[idx] = c;
    g->head[u] = idx;
    g->to[idx + 1] = u;
    g->nxt[idx + 1] = g->head[v];
    g->cap[idx + 1] = 0;
    g->head[v] = idx + 1;
    g->m = idx + 2;
}

/*
 * Builds a deterministic 512-node, 8,192-edge layered capacitated residual network:
 *   - Source s = 0, sink t = 511, 15 layers x 34 nodes = 510 interior nodes (N = 512)
 *   - Source fan-out (34) + sink fan-in (34)
 *   - Intra-layer ring arcs (15 * 34 = 510)
 *   - Forward adjacent-layer arcs: 2 structured + 10 pseudorandom per node (14 * 34 * 12 = 5,712)
 *   - Skip-layer (L -> L+2) arcs: 3 per node (13 * 34 * 3 = 1,326)
 *   - Backward feedback (L -> L-1) arcs: 1 per node (14 * 34 = 476)
 *   - Long-range skip (L -> L+3) arcs: 100
 *   Total directed edges = 34 + 34 + 510 + 5712 + 1326 + 476 + 100 = 8,192 (16,384 half-edges).
 */
static void build_layered_512_8192(Graph *g, int64_t seed0) {
    graph_init(g, NET_NODES, 0, NET_NODES - 1, NET_EDGES * 2);
    int64_t rng = seed0;

    for (int64_t i = 0; i < LAYER_WIDTH; i++) {
        rng = lcg_next(rng);
        add_edge(g, 0, 1 + i, 40 + (rng % 121));
        rng = lcg_next(rng);
        add_edge(g, 1 + (LAYER_COUNT - 1) * LAYER_WIDTH + i, NET_NODES - 1, 40 + (rng % 121));
    }

    for (int64_t l = 0; l < LAYER_COUNT; l++) {
        int64_t base = 1 + l * LAYER_WIDTH;
        for (int64_t i = 0; i < LAYER_WIDTH; i++) {
            int64_t u = base + i;
            rng = lcg_next(rng);
            add_edge(g, u, base + ((i + 1) % LAYER_WIDTH), 4 + (rng % 19));

            if (l + 1 < LAYER_COUNT) {
                int64_t nb = 1 + (l + 1) * LAYER_WIDTH;
                rng = lcg_next(rng);
                add_edge(g, u, nb + i, 8 + (rng % 45));
                rng = lcg_next(rng);
                add_edge(g, u, nb + ((i + 1) % LAYER_WIDTH), 6 + (rng % 39));
                for (int64_t k = 0; k < 10; k++) {
                    rng = lcg_next(rng);
                    int64_t dst = rng % LAYER_WIDTH;
                    rng = lcg_next(rng);
                    add_edge(g, u, nb + dst, 3 + (rng % 33));
                }
            }

            if (l + 2 < LAYER_COUNT) {
                int64_t sb = 1 + (l + 2) * LAYER_WIDTH;
                for (int64_t k = 0; k < 3; k++) {
                    rng = lcg_next(rng);
                    int64_t dst = rng % LAYER_WIDTH;
                    rng = lcg_next(rng);
                    add_edge(g, u, sb + dst, 4 + (rng % 27));
                }
            }

            if (l > 0) {
                int64_t pb = 1 + (l - 1) * LAYER_WIDTH;
                rng = lcg_next(rng);
                int64_t dst = rng % LAYER_WIDTH;
                rng = lcg_next(rng);
                add_edge(g, u, pb + dst, 2 + (rng % 15));
            }
        }
    }

    for (int64_t k = 0; k < LONG_SKIP_EDGES; k++) {
        rng = lcg_next(rng);
        int64_t l1 = rng % (LAYER_COUNT - 3);
        rng = lcg_next(rng);
        int64_t u = 1 + l1 * LAYER_WIDTH + (rng % LAYER_WIDTH);
        rng = lcg_next(rng);
        int64_t v = 1 + (l1 + 3) * LAYER_WIDTH + (rng % LAYER_WIDTH);
        rng = lcg_next(rng);
        add_edge(g, u, v, 5 + (rng % 31));
    }
}

static int64_t dinic_bfs(const Graph *g, int64_t *lvl, int64_t *q) {
    for (int64_t i = 0; i < g->n; i++) lvl[i] = -1;
    lvl[g->s] = 0;
    q[0] = g->s;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = q[qh++];
        int64_t lu = lvl[u] + 1;
        for (int64_t e = g->head[u]; e != -1; e = g->nxt[e]) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && lvl[v] < 0) {
                lvl[v] = lu;
                q[qt++] = v;
            }
        }
    }
    return lvl[g->t];
}

static DinicRes dinic_solve(Graph *g, int64_t *lvl, int64_t *q, int64_t *ptr,
                            int64_t *stk_u, int64_t *stk_e, int64_t *stk_b) {
    int64_t total_flow = 0;
    int64_t phases = 0;
    int64_t paths = 0;

    while (dinic_bfs(g, lvl, q) >= 0) {
        phases++;
        for (int64_t i = 0; i < g->n; i++) ptr[i] = g->head[i];
        int64_t top = 0;
        stk_u[0] = g->s;
        stk_e[0] = -1;
        stk_b[0] = FLOW_INF;

        while (top >= 0) {
            int64_t u = stk_u[top];
            if (u == g->t) {
                int64_t bn = stk_b[top];
                int64_t ret_top = top;
                for (int64_t k = top; k >= 1; k--) {
                    int64_t e = stk_e[k];
                    int64_t nc = g->cap[e] - bn;
                    g->cap[e] = nc;
                    g->cap[e ^ 1] += bn;
                    stk_b[k] -= bn;
                    if (nc == 0) ret_top = k - 1;
                }
                total_flow += bn;
                paths++;
                top = ret_top;
            } else {
                int64_t e = ptr[u];
                int64_t lvl_next = lvl[u] + 1;
                while (e != -1 && (g->cap[e] <= 0 || lvl[g->to[e]] != lvl_next)) {
                    e = g->nxt[e];
                }
                ptr[u] = e;
                if (e != -1) {
                    int64_t v = g->to[e];
                    int64_t nb = min_i64(stk_b[top], g->cap[e]);
                    top++;
                    stk_u[top] = v;
                    stk_e[top] = e;
                    stk_b[top] = nb;
                } else {
                    lvl[u] = -1;
                    top--;
                    if (top >= 0) {
                        int64_t pu = stk_u[top];
                        int64_t pe = ptr[pu];
                        if (pe != -1) ptr[pu] = g->nxt[pe];
                    }
                }
            }
        }
    }

    DinicRes r = {total_flow, phases, paths};
    return r;
}

static CutRes verify_min_cut(const Graph *g, int64_t max_flow, int64_t *lvl, int64_t *q,
                             int64_t *bal) {
    int64_t t_lvl = dinic_bfs(g, lvl, q);
    int64_t s_nodes = 0;
    for (int64_t i = 0; i < g->n; i++) {
        bal[i] = 0;
        if (lvl[i] >= 0) s_nodes++;
    }
    int64_t cut_cap = 0;
    int64_t cut_edges = 0;
    int64_t cap_err = 0;
    int64_t cut_err = 0;
    for (int64_t e = 0; e < g->m; e += 2) {
        int64_t u = g->to[e + 1];
        int64_t v = g->to[e];
        int64_t rc_fwd = g->cap[e];
        int64_t rc_rev = g->cap[e + 1];
        int ru = (lvl[u] >= 0);
        int rv = (lvl[v] >= 0);
        bal[u] += rc_rev;
        bal[v] -= rc_rev;
        if (rc_fwd < 0 || rc_rev < 0) cap_err++;
        if (ru && !rv) {
            cut_cap += rc_fwd + rc_rev;
            cut_edges++;
            if (rc_fwd != 0) cut_err++;
        } else if (!ru && rv) {
            if (rc_rev != 0) cut_err++;
        }
    }
    int64_t cons_err = 0;
    for (int64_t i = 0; i < g->n; i++) {
        int64_t exp_b = (i == g->s) ? max_flow : ((i == g->t) ? -max_flow : 0);
        if (bal[i] != exp_b) cons_err++;
    }
    int64_t ok = (lvl[g->s] == 0 && t_lvl < 0 && cut_cap == max_flow && cap_err == 0 &&
                  cut_err == 0 && cons_err == 0)
                     ? 1
                     : 0;
    CutRes r = {ok, cut_cap, cut_edges, s_nodes};
    return r;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    int64_t *lvl = (int64_t *)malloc((size_t)NET_NODES * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)NET_NODES * sizeof(int64_t));
    int64_t *ptr = (int64_t *)malloc((size_t)NET_NODES * sizeof(int64_t));
    int64_t *stk_u = (int64_t *)malloc((size_t)(NET_NODES + 1) * sizeof(int64_t));
    int64_t *stk_e = (int64_t *)malloc((size_t)(NET_NODES + 1) * sizeof(int64_t));
    int64_t *stk_b = (int64_t *)malloc((size_t)(NET_NODES + 1) * sizeof(int64_t));
    int64_t *bal = (int64_t *)malloc((size_t)NET_NODES * sizeof(int64_t));

    int64_t tot_flow = 0;
    int64_t tot_cut = 0;
    int64_t tot_ok = 0;
    int64_t tot_phases = 0;
    int64_t tot_paths = 0;
    int64_t tot_cut_edges = 0;
    int64_t tot_s_nodes = 0;
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    uint64_t h = 0xcbf29ce484222325ULL;

    for (int64_t idx = 0; idx < n_inst; idx++) {
        int64_t seed0 = (135792468LL + idx * 2654435761LL) & 2147483647LL;
        Graph g;
        build_layered_512_8192(&g, seed0);
        DinicRes dr = dinic_solve(&g, lvl, q, ptr, stk_u, stk_e, stk_b);
        CutRes cr = verify_min_cut(&g, dr.flow, lvl, q, bal);
        tot_flow += dr.flow;
        tot_cut += cr.cut_cap;
        tot_ok += cr.ok;
        tot_phases += dr.phases;
        tot_paths += dr.paths;
        tot_cut_edges += cr.cut_edges;
        tot_s_nodes += cr.s_nodes;
        tot_nodes += g.n;
        tot_edges += g.m / 2;
        h = fnv_i64(h, dr.flow);
        h = fnv_i64(h, cr.cut_cap);
        h = fnv_i64(h, dr.phases);
        h = fnv_i64(h, dr.paths);
        h = fnv_i64(h, cr.cut_edges);
        h = fnv_i64(h, cr.s_nodes);
        h = fnv_i64(h, cr.ok);
        for (int64_t e = 0; e < g.m; e += 8) {
            h = fnv_i64(h, g.cap[e]);
        }
        graph_free(&g);
    }

    printf("graph_dinic_maxflow scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
           " edges=%" PRId64 " total_max_flow=%" PRId64 " total_cut_cap=%" PRId64
           " min_cut_s_nodes=%" PRId64 " cut_edges=%" PRId64 " cut_check=%" PRId64
           "/%" PRId64 " bfs_phases=%" PRId64 " aug_paths=%" PRId64 " fnv64=%016" PRIx64 "\n",
           scale, n_inst, tot_nodes, tot_edges, tot_flow, tot_cut, tot_s_nodes, tot_cut_edges,
           tot_ok, n_inst, tot_phases, tot_paths, h);

    free(lvl);
    free(q);
    free(ptr);
    free(stk_u);
    free(stk_e);
    free(stk_b);
    free(bal);
    return 0;
}
