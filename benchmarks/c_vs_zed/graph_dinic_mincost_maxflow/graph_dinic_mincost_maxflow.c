/*
 * Deterministic Directed Network Flow Benchmark:
 * Dinic Max-Flow (Level-Graph BFS + Current-Arc Iterative DFS) +
 * Successive Shortest Augmenting Path Min-Cost Max-Flow
 * (Johnson Vertex Potentials + Binary Min-Heap Dijkstra).
 *
 * Bit-exact C99 reference paired with graph_dinic_mincost_maxflow.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    INSTS_PER_SCALE = 32,
    N_NODES = 160,
    NODE_BITS = 8,
    NODE_MASK = 255,
    MAX_HALVES = 2600,
    HEAP_CAP = 16384
};

static const int64_t FLOW_INF = 1000000000000LL;

typedef struct {
    int64_t n, m, s, t;
    int64_t head[N_NODES];
    int64_t to[MAX_HALVES];
    int64_t nxt[MAX_HALVES];
    int64_t orig_cap[MAX_HALVES];
    int64_t cost[MAX_HALVES];
} Graph;

typedef struct {
    int64_t cap[MAX_HALVES];
    int64_t level[N_NODES], cur[N_NODES], q[N_NODES];
    int64_t st_u[N_NODES], st_pe[N_NODES];
    int64_t dist[N_NODES], gen[N_NODES], pv[N_NODES], pe[N_NODES];
    int64_t pot[N_NODES], net[N_NODES];
    int64_t heap[HEAP_CAP];
    int64_t gen_cur;
} Scratch;

typedef struct {
    int64_t flow, phases, paths, cut_cap, ok;
} DinicRes;

typedef struct {
    int64_t flow, cost, paths, settled, pushes, ok;
} McmfRes;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t rng_range(int64_t s, int64_t lo, int64_t span) {
    return lo + ((s >> 8) % span);
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffu);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)(u >> 32));
}

static void graph_init(Graph *g) {
    g->n = N_NODES;
    g->m = 0;
    g->s = 0;
    g->t = N_NODES - 1;
    for (int64_t i = 0; i < N_NODES; ++i) g->head[i] = -1;
}

static void add_edge(Graph *g, int64_t u, int64_t v, int64_t cap, int64_t cost) {
    int64_t e0 = g->m, e1 = e0 + 1;
    g->to[e0] = v;
    g->nxt[e0] = g->head[u];
    g->orig_cap[e0] = cap;
    g->cost[e0] = cost;
    g->head[u] = e0;
    g->to[e1] = u;
    g->nxt[e1] = g->head[v];
    g->orig_cap[e1] = 0;
    g->cost[e1] = -cost;
    g->head[v] = e1;
    g->m = e1 + 1;
}

static int64_t add_rng_edge(Graph *g, int64_t rng, int64_t u, int64_t v,
                            int64_t clo, int64_t cspan, int64_t wlo, int64_t wspan) {
    rng = lcg_next(rng);
    int64_t c = rng_range(rng, clo, cspan);
    rng = lcg_next(rng);
    int64_t w = rng_range(rng, wlo, wspan);
    add_edge(g, u, v, c, w);
    return rng;
}

static void build_layered_net(Graph *g, int64_t seed) {
    const int64_t layers = 10, width = 14, depot_base = 1 + layers * width, n_depots = 18;
    int64_t rng = seed;
    graph_init(g);
    for (int64_t j = 0; j < width; ++j) rng = add_rng_edge(g, rng, 0, 1 + j, 12, 31, 2, 17);
    for (int64_t l = 0; l < layers - 1; ++l) {
        int64_t b0 = 1 + l * width, b1 = b0 + width;
        for (int64_t j = 0; j < width; ++j) {
            int64_t u = b0 + j;
            for (int64_t d = 0; d < 3; ++d) {
                rng = add_rng_edge(g, rng, u, b1 + ((j + d) % width), 4, 21, 5, 61);
            }
            rng = lcg_next(rng);
            int64_t rj = rng_range(rng, 0, width);
            rng = add_rng_edge(g, rng, u, b1 + rj, 3, 13, 10, 81);
            if (l + 2 < layers) {
                rng = lcg_next(rng);
                int64_t sj = (j + rng_range(rng, 0, 5)) % width;
                rng = add_rng_edge(g, rng, u, b1 + width + sj, 2, 11, 18, 93);
            }
            if ((j & 1) == 0) {
                rng = add_rng_edge(g, rng, u, b0 + ((j + 1) % width), 2, 9, 4, 27);
            }
        }
    }
    int64_t last_b = 1 + (layers - 1) * width;
    for (int64_t j = 0; j < width; ++j) {
        int64_t u = last_b + j;
        for (int64_t k = 0; k < 2; ++k) {
            int64_t dep = depot_base + ((j * 3 + k * 7) % n_depots);
            rng = add_rng_edge(g, rng, u, dep, 6, 21, 6, 40);
        }
        rng = add_rng_edge(g, rng, u, g->t, 4, 15, 25, 65);
    }
    for (int64_t d = 0; d < n_depots; ++d) rng = add_rng_edge(g, rng, depot_base + d, g->t, 18, 35, 1, 15);
}

static void build_mesh_net(Graph *g, int64_t seed) {
    const int64_t rows = 12, cols = 13, gw_in = 157, gw_out = 158;
    int64_t rng = seed;
    graph_init(g);
    rng = add_rng_edge(g, rng, 0, gw_in, 60, 51, 4, 13);
    for (int64_t r = 0; r < rows; ++r) {
        int64_t u = 1 + r * cols;
        rng = add_rng_edge(g, rng, 0, u, 14, 31, 3, 18);
        if ((r & 1) == 0) rng = add_rng_edge(g, rng, gw_in, u, 8, 17, 5, 20);
    }
    for (int64_t r = 0; r < rows; ++r) {
        for (int64_t c = 0; c < cols; ++c) {
            int64_t u = 1 + r * cols + c, nr = (r + 1) % rows;
            if (c + 1 < cols) {
                rng = add_rng_edge(g, rng, u, u + 1, 6, 23, 4, 47);
                rng = add_rng_edge(g, rng, u, 1 + nr * cols + (c + 1), 4, 15, 8, 63);
            }
            if ((c & 1) == 0) rng = add_rng_edge(g, rng, u, 1 + nr * cols + c, 3, 12, 3, 23);
            if (c + 2 < cols && ((r + c) % 3) == 0) {
                rng = lcg_next(rng);
                int64_t nc = c + rng_range(rng, 2, 3);
                if (nc >= cols) nc = cols - 1;
                rng = lcg_next(rng);
                int64_t tr = rng_range(rng, 0, rows);
                rng = add_rng_edge(g, rng, u, 1 + tr * cols + nc, 3, 14, 12, 84);
            }
        }
    }
    for (int64_t r = 0; r < rows; ++r) {
        int64_t u = 1 + r * cols + (cols - 1);
        rng = add_rng_edge(g, rng, u, g->t, 14, 31, 2, 17);
        if ((r & 1) == 1) rng = add_rng_edge(g, rng, u, gw_out, 8, 17, 4, 19);
    }
    (void)add_rng_edge(g, rng, gw_out, g->t, 60, 51, 3, 12);
}

static int dinic_bfs(const Graph *g, Scratch *sc) {
    for (int64_t i = 0; i < g->n; ++i) sc->level[i] = -1;
    sc->level[g->s] = 0;
    sc->q[0] = g->s;
    int64_t qh = 0, qt = 1;
    while (qh < qt) {
        int64_t u = sc->q[qh++], lu = sc->level[u] + 1;
        for (int64_t e = g->head[u]; e >= 0; e = g->nxt[e]) {
            if (sc->cap[e] > 0) {
                int64_t v = g->to[e];
                if (sc->level[v] < 0) {
                    sc->level[v] = lu;
                    sc->q[qt++] = v;
                }
            }
        }
    }
    return sc->level[g->t] >= 0;
}

static DinicRes dinic_solve(const Graph *g, Scratch *sc) {
    for (int64_t e = 0; e < g->m; ++e) sc->cap[e] = g->orig_cap[e];
    int64_t flow = 0, phases = 0, paths = 0;
    while (dinic_bfs(g, sc)) {
        phases += 1;
        for (int64_t i = 0; i < g->n; ++i) sc->cur[i] = g->head[i];
        sc->st_u[0] = g->s;
        sc->st_pe[0] = -1;
        int64_t top = 0;
        while (top >= 0) {
            int64_t u = sc->st_u[top];
            if (u == g->t) {
                int64_t bn = FLOW_INF, ret_top = 1;
                for (int64_t k = 1; k <= top; ++k) {
                    int64_t c = sc->cap[sc->st_pe[k]];
                    if (c < bn) {
                        bn = c;
                        ret_top = k;
                    }
                }
                for (int64_t k = 1; k <= top; ++k) {
                    int64_t pe = sc->st_pe[k];
                    sc->cap[pe] -= bn;
                    sc->cap[pe ^ 1] += bn;
                }
                flow += bn;
                paths += 1;
                top = ret_top - 1;
            } else {
                int64_t e = sc->cur[u], lu = sc->level[u] + 1;
                while (e >= 0 && !(sc->cap[e] > 0 && sc->level[g->to[e]] == lu)) e = g->nxt[e];
                sc->cur[u] = e;
                if (e >= 0) {
                    top += 1;
                    sc->st_u[top] = g->to[e];
                    sc->st_pe[top] = e;
                } else {
                    sc->level[u] = -1;
                    top -= 1;
                }
            }
        }
    }
    int64_t ok = dinic_bfs(g, sc) ? 0 : 1, cut_cap = 0;
    for (int64_t i = 0; i < g->n; ++i) sc->net[i] = 0;
    for (int64_t e = 0; e < g->m; e += 2) {
        int64_t u = g->to[e + 1], v = g->to[e], used = g->orig_cap[e] - sc->cap[e];
        if (used < 0 || used > g->orig_cap[e]) ok = 0;
        sc->net[u] -= used;
        sc->net[v] += used;
        if (sc->level[u] >= 0 && sc->level[v] < 0) cut_cap += g->orig_cap[e];
    }
    if (cut_cap != flow) ok = 0;
    for (int64_t i = 0; i < g->n; ++i) {
        int64_t exp = (i == g->s) ? -flow : (i == g->t ? flow : 0);
        if (sc->net[i] != exp) ok = 0;
    }
    DinicRes res = {flow, phases, paths, cut_cap, ok};
    return res;
}

static int64_t heap_push(int64_t *heap, int64_t hsz, int64_t val) {
    int64_t i = hsz;
    while (i > 0) {
        int64_t p = (i - 1) >> 1;
        if (heap[p] <= val) break;
        heap[i] = heap[p];
        i = p;
    }
    heap[i] = val;
    return hsz + 1;
}

static int64_t heap_pop(int64_t *heap, int64_t hsz, int64_t *out_min) {
    *out_min = heap[0];
    int64_t nsz = hsz - 1;
    if (nsz > 0) {
        int64_t last = heap[nsz], i = 0;
        for (;;) {
            int64_t l = (i << 1) + 1;
            if (l >= nsz) break;
            int64_t r = l + 1;
            int64_t best = (r < nsz && heap[r] < heap[l]) ? r : l;
            if (last <= heap[best]) break;
            heap[i] = heap[best];
            i = best;
        }
        heap[i] = last;
    }
    return nsz;
}

static McmfRes mcmf_solve(const Graph *g, Scratch *sc, int64_t expected_flow) {
    for (int64_t e = 0; e < g->m; ++e) sc->cap[e] = g->orig_cap[e];
    for (int64_t i = 0; i < g->n; ++i) sc->pot[i] = 0;
    int64_t flow = 0, cost = 0, paths = 0, settled = 0, pushes = 0;
    for (;;) {
        sc->gen_cur += 1;
        int64_t gc = sc->gen_cur;
        sc->gen[g->s] = gc;
        sc->dist[g->s] = 0;
        sc->pv[g->s] = -1;
        sc->pe[g->s] = -1;
        int64_t hsz = heap_push(sc->heap, 0, g->s);
        pushes += 1;
        while (hsz > 0) {
            int64_t item = 0;
            hsz = heap_pop(sc->heap, hsz, &item);
            int64_t d = item >> NODE_BITS, u = item & NODE_MASK;
            if (d != sc->dist[u]) continue;
            settled += 1;
            int64_t pu = sc->pot[u];
            for (int64_t e = g->head[u]; e >= 0; e = g->nxt[e]) {
                if (sc->cap[e] > 0) {
                    int64_t v = g->to[e], nd = d + g->cost[e] + pu - sc->pot[v];
                    if (sc->gen[v] != gc || nd < sc->dist[v]) {
                        sc->gen[v] = gc;
                        sc->dist[v] = nd;
                        sc->pv[v] = u;
                        sc->pe[v] = e;
                        hsz = heap_push(sc->heap, hsz, (nd << NODE_BITS) | v);
                        pushes += 1;
                    }
                }
            }
        }
        if (sc->gen[g->t] != gc) break;
        for (int64_t i = 0; i < g->n; ++i) {
            if (sc->gen[i] == gc) sc->pot[i] += sc->dist[i];
        }
        int64_t bn = FLOW_INF;
        for (int64_t v = g->t; v != g->s; v = sc->pv[v]) {
            int64_t c = sc->cap[sc->pe[v]];
            if (c < bn) bn = c;
        }
        for (int64_t v = g->t; v != g->s; v = sc->pv[v]) {
            int64_t pe = sc->pe[v];
            sc->cap[pe] -= bn;
            sc->cap[pe ^ 1] += bn;
        }
        flow += bn;
        cost += bn * sc->pot[g->t];
        paths += 1;
    }
    int64_t ok = (flow == expected_flow && !dinic_bfs(g, sc)) ? 1 : 0, recomp_cost = 0;
    for (int64_t i = 0; i < g->n; ++i) sc->net[i] = 0;
    for (int64_t e = 0; e < g->m; e += 2) {
        int64_t u = g->to[e + 1], v = g->to[e], used = g->orig_cap[e] - sc->cap[e];
        if (used < 0 || used > g->orig_cap[e]) ok = 0;
        sc->net[u] -= used;
        sc->net[v] += used;
        recomp_cost += used * g->cost[e];
    }
    if (recomp_cost != cost) ok = 0;
    for (int64_t i = 0; i < g->n; ++i) {
        int64_t exp = (i == g->s) ? -flow : (i == g->t ? flow : 0);
        if (sc->net[i] != exp) ok = 0;
    }
    for (int64_t e = 0; e < g->m; ++e) {
        if (sc->cap[e] > 0) {
            int64_t u = g->to[e ^ 1], v = g->to[e];
            if (sc->level[u] >= 0 && sc->level[v] >= 0 && g->cost[e] + sc->pot[u] - sc->pot[v] < 0) {
                ok = 0;
            }
        }
    }
    McmfRes res = {flow, cost, paths, settled, pushes, ok};
    return res;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1 ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    Graph g;
    Scratch sc;
    memset(&sc, 0, sizeof(sc));
    int64_t tot_edges = 0, tot_flow = 0, tot_cost = 0, tot_d_phases = 0, tot_d_paths = 0;
    int64_t tot_m_paths = 0, tot_settled = 0, tot_pushes = 0, tot_ok = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int64_t idx = 0; idx < n_inst; ++idx) {
        int64_t seed = 1357924681LL + idx * 104729LL;
        if ((idx & 1) == 0) build_layered_net(&g, seed);
        else build_mesh_net(&g, seed);
        DinicRes dr = dinic_solve(&g, &sc);
        McmfRes mr = mcmf_solve(&g, &sc, dr.flow);
        int64_t ok = (dr.ok == 1 && mr.ok == 1) ? 1 : 0;
        tot_edges += g.m / 2;
        tot_flow += dr.flow;
        tot_cost += mr.cost;
        tot_d_phases += dr.phases;
        tot_d_paths += dr.paths;
        tot_m_paths += mr.paths;
        tot_settled += mr.settled;
        tot_pushes += mr.pushes;
        tot_ok += ok;
        h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, dr.flow), dr.phases), dr.paths), dr.cut_cap);
        h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, mr.flow), mr.cost), mr.paths), mr.settled);
        h = fnv_i64(fnv_i64(h, mr.pushes), ok);
        for (int64_t v = 0; v < g.n; v += 4) h = fnv_i64(h, sc.pot[v]);
    }
    printf("graph_dinic_mincost_maxflow scale=%lld instances=%lld nodes=%lld edges=%lld "
           "total_flow=%lld total_cost=%lld dinic_phases=%lld dinic_paths=%lld "
           "mcmf_paths=%lld dijkstra_settled=%lld heap_pushes=%lld verify_ok=%lld/%lld "
           "fnv64=%016llx\n",
           (long long)scale, (long long)n_inst, (long long)(n_inst * N_NODES), (long long)tot_edges,
           (long long)tot_flow, (long long)tot_cost, (long long)tot_d_phases, (long long)tot_d_paths,
           (long long)tot_m_paths, (long long)tot_settled, (long long)tot_pushes, (long long)tot_ok,
           (long long)n_inst, (unsigned long long)h);
    return 0;
}
