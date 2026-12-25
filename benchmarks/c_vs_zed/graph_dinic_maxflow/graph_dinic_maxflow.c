/*
 * Deterministic Dinic's Maximum Flow + Min-Cut Residual Verification Benchmark (C99).
 *
 * Runs Dinic's algorithm (BFS level graphs + iterative DFS blocking flows with
 * current-arc pointer and dead-end pruning) on deterministic layered and random
 * capacitated networks, followed by residual S-T min-cut and flow-conservation
 * verification and 64-bit FNV-1a checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FLOW_INF 1000000000000LL
#define INSTS_PER_SCALE 4
#define LAYER_COUNT 14
#define LAYER_WIDTH 24
#define RAND_NODES 384
#define RAND_EDGES 3072

typedef struct {
    int64_t n;
    int64_t m;
    int64_t s;
    int64_t t;
    int64_t cap_alloc;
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
    g->cap_alloc = max_half_edges;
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

static void build_layered_net(Graph *g, int64_t layers, int64_t width, int64_t seed0) {
    int64_t n = 2 + layers * width;
    int64_t max_edges = 2 * width + layers * width * 6 + 64;
    graph_init(g, n, 0, n - 1, max_edges * 2);
    int64_t rng = seed0;
    for (int64_t i = 0; i < width; i++) {
        rng = lcg_next(rng);
        int64_t c_in = 25 + (rng % 76);
        add_edge(g, 0, 1 + i, c_in);
        rng = lcg_next(rng);
        int64_t c_out = 25 + (rng % 76);
        add_edge(g, 1 + (layers - 1) * width + i, n - 1, c_out);
    }
    for (int64_t l = 0; l < layers; l++) {
        int64_t base = 1 + l * width;
        for (int64_t i = 0; i < width; i++) {
            int64_t u = base + i;
            rng = lcg_next(rng);
            add_edge(g, u, base + ((i + 1) % width), 4 + (rng % 19));
            if (l + 1 < layers) {
                int64_t nb = 1 + (l + 1) * width;
                rng = lcg_next(rng);
                add_edge(g, u, nb + i, 8 + (rng % 45));
                rng = lcg_next(rng);
                add_edge(g, u, nb + ((i + 1) % width), 6 + (rng % 39));
                rng = lcg_next(rng);
                int64_t r_dst = rng % width;
                rng = lcg_next(rng);
                add_edge(g, u, nb + r_dst, 5 + (rng % 35));
            }
            if (l + 2 < layers && ((i + l) % 3) == 0) {
                int64_t sb = 1 + (l + 2) * width;
                rng = lcg_next(rng);
                int64_t s_dst = rng % width;
                rng = lcg_next(rng);
                add_edge(g, u, sb + s_dst, 4 + (rng % 27));
            }
            if (l > 0 && ((i * 7 + l) % 11) == 0) {
                int64_t pb = 1 + (l - 1) * width;
                rng = lcg_next(rng);
                add_edge(g, u, pb + ((i + 3) % width), 2 + (rng % 13));
            }
        }
    }
}

static void build_random_net(Graph *g, int64_t n, int64_t n_edges, int64_t seed0) {
    int64_t inner = n - 2;
    graph_init(g, n, 0, n - 1, (n_edges + inner + 128) * 2);
    int64_t rng = seed0;
    for (int64_t i = 0; i < 32; i++) {
        rng = lcg_next(rng);
        int64_t v = 1 + (rng % inner);
        rng = lcg_next(rng);
        add_edge(g, 0, v, 40 + (rng % 121));
        rng = lcg_next(rng);
        int64_t u = 1 + (rng % inner);
        rng = lcg_next(rng);
        add_edge(g, u, n - 1, 40 + (rng % 121));
    }
    for (int64_t i = 0; i < inner - 1; i++) {
        rng = lcg_next(rng);
        add_edge(g, 1 + i, 2 + i, 6 + (rng % 25));
    }
    for (int64_t e = 0; e < n_edges; e++) {
        rng = lcg_next(rng);
        int64_t u = 1 + (rng % inner);
        rng = lcg_next(rng);
        int64_t v = 1 + (rng % inner);
        if (v == u) v = 1 + ((u) % inner);
        rng = lcg_next(rng);
        int64_t c = ((e & 7) == 0) ? (45 + (rng % 110)) : (2 + (rng % 53));
        add_edge(g, u, v, c);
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
            if (g->cap[e] > 0) {
                int64_t v = g->to[e];
                if (lvl[v] < 0) {
                    lvl[v] = lu;
                    q[qt++] = v;
                }
            }
        }
    }
    return lvl[g->t];
}

static int64_t dinic_push_path(Graph *g, const int64_t *stk_e, int64_t *stk_b, int64_t top,
                               int64_t bn) {
    int64_t ret_top = top;
    for (int64_t k = top; k >= 1; k--) {
        int64_t e = stk_e[k];
        int64_t nc = g->cap[e] - bn;
        g->cap[e] = nc;
        g->cap[e ^ 1] += bn;
        stk_b[k] -= bn;
        if (nc == 0) ret_top = k - 1;
    }
    return ret_top;
}

static int64_t dinic_scan_arc(const Graph *g, const int64_t *lvl, int64_t e, int64_t lvl_next) {
    while (e != -1 && (g->cap[e] <= 0 || lvl[g->to[e]] != lvl_next)) {
        e = g->nxt[e];
    }
    return e;
}

static void dinic_dfs_phase(Graph *g, int64_t *lvl, int64_t *ptr, int64_t *stk_u, int64_t *stk_e,
                            int64_t *stk_b, int64_t *out_flow, int64_t *out_paths) {
    for (int64_t i = 0; i < g->n; i++) ptr[i] = g->head[i];
    int64_t top = 0;
    stk_u[0] = g->s;
    stk_e[0] = -1;
    stk_b[0] = FLOW_INF;
    int64_t flow = 0;
    int64_t paths = 0;
    while (top >= 0) {
        int64_t u = stk_u[top];
        if (u == g->t) {
            int64_t bn = stk_b[top];
            top = dinic_push_path(g, stk_e, stk_b, top, bn);
            flow += bn;
            paths += 1;
        } else {
            int64_t e = dinic_scan_arc(g, lvl, ptr[u], lvl[u] + 1);
            ptr[u] = e;
            if (e != -1) {
                int64_t v = g->to[e];
                int64_t nb = min_i64(stk_b[top], g->cap[e]);
                top += 1;
                stk_u[top] = v;
                stk_e[top] = e;
                stk_b[top] = nb;
            } else {
                lvl[u] = -1;
                top -= 1;
                if (top >= 0) {
                    int64_t pu = stk_u[top];
                    int64_t pe = ptr[pu];
                    if (pe != -1) ptr[pu] = g->nxt[pe];
                }
            }
        }
    }
    *out_flow = flow;
    *out_paths = paths;
}

static DinicRes dinic_solve(Graph *g, int64_t *lvl, int64_t *q, int64_t *ptr, int64_t *stk_u,
                            int64_t *stk_e, int64_t *stk_b) {
    DinicRes res = {0, 0, 0};
    while (dinic_bfs(g, lvl, q) >= 0) {
        int64_t pf = 0;
        int64_t pp = 0;
        dinic_dfs_phase(g, lvl, ptr, stk_u, stk_e, stk_b, &pf, &pp);
        res.flow += pf;
        res.phases += 1;
        res.paths += pp;
    }
    return res;
}

static CutRes verify_min_cut(const Graph *g, int64_t max_flow, int64_t *lvl, int64_t *q,
                             int64_t *bal) {
    int64_t t_lvl = dinic_bfs(g, lvl, q);
    int64_t s_nodes = 0;
    for (int64_t i = 0; i < g->n; i++) {
        bal[i] = 0;
        if (lvl[i] >= 0) s_nodes += 1;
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
        if (rc_fwd < 0 || rc_rev < 0) cap_err += 1;
        bal[u] += rc_rev;
        bal[v] -= rc_rev;
        int64_t ru = (lvl[u] >= 0) ? 1 : 0;
        int64_t rv = (lvl[v] >= 0) ? 1 : 0;
        if (ru == 1 && rv == 0) {
            cut_cap += rc_fwd + rc_rev;
            cut_edges += 1;
            if (rc_fwd != 0) cut_err += 1;
        } else if (ru == 0 && rv == 1) {
            if (rc_rev != 0) cut_err += 1;
        }
    }
    int64_t cons_err = 0;
    for (int64_t i = 0; i < g->n; i++) {
        int64_t exp_b = (i == g->s) ? max_flow : ((i == g->t) ? -max_flow : 0);
        if (bal[i] != exp_b) cons_err += 1;
    }
    int64_t ok = (lvl[g->s] == 0 && t_lvl < 0 && cut_cap == max_flow && cap_err == 0
                  && cut_err == 0 && cons_err == 0)
                     ? 1
                     : 0;
    CutRes r = {ok, cut_cap, cut_edges, s_nodes};
    return r;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    int64_t max_n = (2 + LAYER_COUNT * LAYER_WIDTH > RAND_NODES)
                        ? (2 + LAYER_COUNT * LAYER_WIDTH)
                        : RAND_NODES;
    int64_t *lvl = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *ptr = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *stk_u = (int64_t *)malloc((size_t)(max_n + 1) * sizeof(int64_t));
    int64_t *stk_e = (int64_t *)malloc((size_t)(max_n + 1) * sizeof(int64_t));
    int64_t *stk_b = (int64_t *)malloc((size_t)(max_n + 1) * sizeof(int64_t));
    int64_t *bal = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));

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
        if ((idx & 1) == 0) {
            build_layered_net(&g, LAYER_COUNT, LAYER_WIDTH, seed0);
        } else {
            build_random_net(&g, RAND_NODES, RAND_EDGES, seed0);
        }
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
           " edges=%" PRId64 "\n",
           scale, n_inst, tot_nodes, tot_edges);
    printf("flow total_max_flow=%" PRId64 " total_cut_cap=%" PRId64 " bfs_phases=%" PRId64
           " aug_paths=%" PRId64 "\n",
           tot_flow, tot_cut, tot_phases, tot_paths);
    printf("verify cut_check=%" PRId64 "/%" PRId64 " cut_edges=%" PRId64 " s_nodes=%" PRId64
           " fnv64=%016" PRIx64 "\n",
           tot_ok, n_inst, tot_cut_edges, tot_s_nodes, h);

    free(lvl);
    free(q);
    free(ptr);
    free(stk_u);
    free(stk_e);
    free(stk_b);
    free(bal);
    return 0;
}
