/*
 * Deterministic Min-Cost Max-Flow Benchmark (C99 Reference).
 *
 * Runs Successive Shortest Augmenting Path Min-Cost Max-Flow using Johnson
 * vertex potentials and binary-heap Dijkstra on deterministic layered
 * capacitated supply networks, followed by flow conservation, capacity,
 * cost recomputation, and reduced-cost optimality verification with 64-bit
 * FNV-1a checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FLOW_INF 1000000000000LL
#define INSTS_PER_SCALE 8
#define LAYER_COUNT 8
#define LAYER_WIDTH 12
#define N_NODES (2 + LAYER_COUNT * LAYER_WIDTH)
#define NODE_BITS 8
#define NODE_MASK 255
#define HEAP_CAP 8192

typedef struct {
    int64_t n;
    int64_t m;
    int64_t s;
    int64_t t;
    int64_t *head;
    int64_t *to;
    int64_t *nxt;
    int64_t *cap;
    int64_t *orig_cap;
    int64_t *cost;
} Graph;

typedef struct {
    int64_t *dist;
    int64_t *gen;
    int64_t *pv;
    int64_t *pe;
    int64_t *pot;
    int64_t *heap;
    int64_t *bal;
    int64_t gen_cur;
} Scratch;

typedef struct {
    int64_t flow;
    int64_t cost;
    int64_t paths;
    int64_t settled;
    int64_t pushes;
} McmfRes;

static uint64_t xorshift64_next(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static int64_t rng_range(uint64_t x, int64_t lo, int64_t span) {
    return lo + (int64_t)(((x >> 16) & 2147483647ULL) % (uint64_t)span);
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

static void graph_init(Graph *g, int64_t n, int64_t s, int64_t t, int64_t max_half) {
    g->n = n;
    g->m = 0;
    g->s = s;
    g->t = t;
    g->head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    g->to = (int64_t *)malloc((size_t)max_half * sizeof(int64_t));
    g->nxt = (int64_t *)malloc((size_t)max_half * sizeof(int64_t));
    g->cap = (int64_t *)malloc((size_t)max_half * sizeof(int64_t));
    g->orig_cap = (int64_t *)malloc((size_t)max_half * sizeof(int64_t));
    g->cost = (int64_t *)malloc((size_t)max_half * sizeof(int64_t));
    for (int64_t i = 0; i < n; i++) g->head[i] = -1;
}

static void graph_free(Graph *g) {
    free(g->head);
    free(g->to);
    free(g->nxt);
    free(g->cap);
    free(g->orig_cap);
    free(g->cost);
}

static void add_edge(Graph *g, int64_t u, int64_t v, int64_t c, int64_t w) {
    int64_t idx = g->m;
    g->to[idx] = v;
    g->nxt[idx] = g->head[u];
    g->cap[idx] = c;
    g->orig_cap[idx] = c;
    g->cost[idx] = w;
    g->head[u] = idx;

    g->to[idx + 1] = u;
    g->nxt[idx + 1] = g->head[v];
    g->cap[idx + 1] = 0;
    g->orig_cap[idx + 1] = 0;
    g->cost[idx + 1] = -w;
    g->head[v] = idx + 1;
    g->m = idx + 2;
}

static void build_supply_net(Graph *g, int64_t inst_idx) {
    int64_t max_edges = 2 * LAYER_WIDTH + LAYER_COUNT * LAYER_WIDTH * 7 + 64;
    graph_init(g, N_NODES, 0, N_NODES - 1, max_edges * 2);

    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(inst_idx + 1) * 0xbf58476d1ce4e5b9ULL;
    rng = xorshift64_next(rng);

    for (int64_t i = 0; i < LAYER_WIDTH; i++) {
        rng = xorshift64_next(rng);
        int64_t cap = rng_range(rng, 22, 39);
        rng = xorshift64_next(rng);
        int64_t w = rng_range(rng, 1, 25);
        add_edge(g, 0, 1 + i, cap, w);
    }

    for (int64_t l = 0; l < LAYER_COUNT; l++) {
        int64_t base = 1 + l * LAYER_WIDTH;
        for (int64_t i = 0; i < LAYER_WIDTH; i++) {
            int64_t u = base + i;
            if (l + 1 < LAYER_COUNT) {
                int64_t nbase = 1 + (l + 1) * LAYER_WIDTH;
                int64_t t0 = nbase + i;
                int64_t t1 = nbase + ((i + 1) % LAYER_WIDTH);
                int64_t t2 = nbase + ((i + LAYER_WIDTH - 1) % LAYER_WIDTH);

                rng = xorshift64_next(rng);
                int64_t c0 = rng_range(rng, 6, 20);
                rng = xorshift64_next(rng);
                int64_t w0 = rng_range(rng, 3, 75);
                add_edge(g, u, t0, c0, w0);

                rng = xorshift64_next(rng);
                int64_t c1 = rng_range(rng, 5, 18);
                rng = xorshift64_next(rng);
                int64_t w1 = rng_range(rng, 4, 80);
                add_edge(g, u, t1, c1, w1);

                rng = xorshift64_next(rng);
                int64_t c2 = rng_range(rng, 4, 16);
                rng = xorshift64_next(rng);
                int64_t w2 = rng_range(rng, 4, 80);
                add_edge(g, u, t2, c2, w2);

                rng = xorshift64_next(rng);
                int64_t off = rng_range(rng, 2, LAYER_WIDTH - 3);
                int64_t t3 = nbase + ((i + off) % LAYER_WIDTH);
                rng = xorshift64_next(rng);
                int64_t c3 = rng_range(rng, 3, 15);
                rng = xorshift64_next(rng);
                int64_t w3 = rng_range(rng, 5, 85);
                add_edge(g, u, t3, c3, w3);
            }
            if (l + 2 < LAYER_COUNT && ((i + l) & 1) == 0) {
                int64_t sbase = 1 + (l + 2) * LAYER_WIDTH;
                rng = xorshift64_next(rng);
                int64_t soff = rng_range(rng, 0, LAYER_WIDTH);
                int64_t ts = sbase + soff;
                rng = xorshift64_next(rng);
                int64_t cs = rng_range(rng, 3, 12);
                rng = xorshift64_next(rng);
                int64_t ws = rng_range(rng, 18, 95);
                add_edge(g, u, ts, cs, ws);
            }
            int64_t lat = base + ((i + 1) % LAYER_WIDTH);
            rng = xorshift64_next(rng);
            int64_t cl = rng_range(rng, 3, 10);
            rng = xorshift64_next(rng);
            int64_t wl = rng_range(rng, 1, 30);
            add_edge(g, u, lat, cl, wl);
        }
    }

    int64_t last_base = 1 + (LAYER_COUNT - 1) * LAYER_WIDTH;
    for (int64_t i = 0; i < LAYER_WIDTH; i++) {
        rng = xorshift64_next(rng);
        int64_t cap = rng_range(rng, 22, 39);
        rng = xorshift64_next(rng);
        int64_t w = rng_range(rng, 1, 25);
        add_edge(g, last_base + i, N_NODES - 1, cap, w);
    }
}

static void heap_push(int64_t *heap, int64_t hlen, int64_t key) {
    int64_t i = hlen;
    while (i > 0) {
        int64_t p = (i - 1) >> 1;
        int64_t pk = heap[p];
        if (pk <= key) break;
        heap[i] = pk;
        i = p;
    }
    heap[i] = key;
}

static void heap_pop(int64_t *heap, int64_t nlen) {
    int64_t last = heap[nlen];
    int64_t i = 0;
    for (;;) {
        int64_t l = i * 2 + 1;
        if (l >= nlen) break;
        int64_t best = (l + 1 < nlen && heap[l + 1] < heap[l]) ? (l + 1) : l;
        int64_t bk = heap[best];
        if (last <= bk) break;
        heap[i] = bk;
        i = best;
    }
    heap[i] = last;
}

static void dijkstra_step(const Graph *g, Scratch *sc, int64_t *out_settled, int64_t *out_pushes) {
    int64_t gn = sc->gen_cur + 1;
    sc->gen_cur = gn;

    int64_t s = g->s;
    sc->dist[s] = 0;
    sc->gen[s] = gn;
    sc->pv[s] = -1;
    sc->pe[s] = -1;
    sc->heap[0] = s;
    int64_t hl = 1;
    int64_t settled = 0;
    int64_t pushes = 1;

    while (hl > 0) {
        int64_t key = sc->heap[0];
        int64_t nhl = hl - 1;
        if (nhl > 0) heap_pop(sc->heap, nhl);
        hl = nhl;

        int64_t d = key >> NODE_BITS;
        int64_t u = key & NODE_MASK;
        if (sc->gen[u] == gn && d > sc->dist[u]) continue;
        settled += 1;

        int64_t pu = sc->pot[u];
        for (int64_t e = g->head[u]; e >= 0; e = g->nxt[e]) {
            if (g->cap[e] <= 0) continue;
            int64_t v = g->to[e];
            int64_t nd = d + g->cost[e] + pu - sc->pot[v];
            if (sc->gen[v] != gn || nd < sc->dist[v]) {
                sc->dist[v] = nd;
                sc->gen[v] = gn;
                sc->pv[v] = u;
                sc->pe[v] = e;
                if (hl < HEAP_CAP) {
                    heap_push(sc->heap, hl, (nd << NODE_BITS) + v);
                    hl += 1;
                    pushes += 1;
                }
            }
        }
    }

    *out_settled = settled;
    *out_pushes = pushes;
}

static McmfRes mcmf_solve(Graph *g, Scratch *sc) {
    for (int64_t i = 0; i < g->n; i++) sc->pot[i] = 0;

    int64_t total_flow = 0;
    int64_t total_cost = 0;
    int64_t paths = 0;
    int64_t tot_settled = 0;
    int64_t tot_pushes = 0;

    for (;;) {
        int64_t st = 0;
        int64_t pu = 0;
        dijkstra_step(g, sc, &st, &pu);
        tot_settled += st;
        tot_pushes += pu;

        int64_t gn = sc->gen_cur;
        if (sc->gen[g->t] != gn) break;

        for (int64_t i = 0; i < g->n; i++) {
            if (sc->gen[i] == gn) sc->pot[i] += sc->dist[i];
        }

        int64_t aug = FLOW_INF;
        for (int64_t v = g->t; v != g->s; v = sc->pv[v]) {
            int64_t e = sc->pe[v];
            if (g->cap[e] < aug) aug = g->cap[e];
        }

        for (int64_t v = g->t; v != g->s; v = sc->pv[v]) {
            int64_t e = sc->pe[v];
            g->cap[e] -= aug;
            g->cap[e ^ 1] += aug;
        }

        total_flow += aug;
        total_cost += aug * sc->pot[g->t];
        paths += 1;
    }

    McmfRes res = {total_flow, total_cost, paths, tot_settled, tot_pushes};
    return res;
}

static int64_t verify_solution(const Graph *g, const Scratch *sc, const McmfRes *res) {
    int64_t gn = sc->gen_cur;
    for (int64_t i = 0; i < g->n; i++) sc->bal[i] = 0;

    int64_t cap_err = 0;
    int64_t rc_err = 0;
    int64_t recomputed_cost = 0;

    for (int64_t e = 0; e < g->m; e += 2) {
        int64_t u = g->to[e + 1];
        int64_t v = g->to[e];
        int64_t cf = g->cap[e];
        int64_t cr = g->cap[e + 1];
        if (cf < 0 || cr < 0 || cf + cr != g->orig_cap[e]) cap_err += 1;
        sc->bal[u] += cr;
        sc->bal[v] -= cr;
        recomputed_cost += cr * g->cost[e];

        if (cf > 0 && sc->gen[u] == gn) {
            if (sc->gen[v] != gn || g->cost[e] + sc->pot[u] - sc->pot[v] < 0) rc_err += 1;
        }
        if (cr > 0 && sc->gen[v] == gn) {
            if (sc->gen[u] != gn || g->cost[e + 1] + sc->pot[v] - sc->pot[u] < 0) rc_err += 1;
        }
    }

    int64_t cons_err = 0;
    for (int64_t i = 0; i < g->n; i++) {
        int64_t exp_b = (i == g->s) ? res->flow : ((i == g->t) ? -res->flow : 0);
        if (sc->bal[i] != exp_b) cons_err += 1;
    }

    return (sc->gen[g->s] == gn && sc->gen[g->t] != gn && cap_err == 0 && cons_err == 0
            && rc_err == 0 && recomputed_cost == res->cost)
               ? 1
               : 0;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_inst = scale * INSTS_PER_SCALE;

    Scratch sc;
    sc.dist = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    sc.gen = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    sc.pv = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    sc.pe = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    sc.pot = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    sc.heap = (int64_t *)calloc((size_t)HEAP_CAP, sizeof(int64_t));
    sc.bal = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    sc.gen_cur = 0;

    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_flow = 0;
    int64_t tot_cost = 0;
    int64_t tot_paths = 0;
    int64_t tot_settled = 0;
    int64_t tot_pushes = 0;
    int64_t tot_ok = 0;
    uint64_t h = 0xcbf29ce484222325ULL;

    for (int64_t idx = 0; idx < n_inst; idx++) {
        Graph g;
        build_supply_net(&g, idx);
        McmfRes res = mcmf_solve(&g, &sc);
        int64_t ok = verify_solution(&g, &sc, &res);

        tot_nodes += g.n;
        tot_edges += g.m / 2;
        tot_flow += res.flow;
        tot_cost += res.cost;
        tot_paths += res.paths;
        tot_settled += res.settled;
        tot_pushes += res.pushes;
        tot_ok += ok;

        h = fnv_i64(h, res.flow);
        h = fnv_i64(h, res.cost);
        h = fnv_i64(h, res.paths);
        h = fnv_i64(h, res.settled);
        h = fnv_i64(h, res.pushes);
        h = fnv_i64(h, ok);
        for (int64_t e = 0; e < g.m; e += 8) {
            h = fnv_i64(h, g.cap[e]);
        }
        for (int64_t v = 0; v < g.n; v += 4) {
            h = fnv_i64(h, sc.pot[v]);
        }
        graph_free(&g);
    }

    printf("graph_mincost_maxflow scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
           " edges=%" PRId64 " total_flow=%" PRId64 " total_cost=%" PRId64
           " aug_paths=%" PRId64 " dijkstra_settled=%" PRId64 " heap_pushes=%" PRId64
           " verify_ok=%" PRId64 "/%" PRId64 " fnv64=%016" PRIx64 "\n",
           scale, n_inst, tot_nodes, tot_edges, tot_flow, tot_cost, tot_paths, tot_settled,
           tot_pushes, tot_ok, n_inst, h);

    free(sc.dist);
    free(sc.gen);
    free(sc.pv);
    free(sc.pe);
    free(sc.pot);
    free(sc.heap);
    free(sc.bal);
    return 0;
}
