#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_NODES = 128,
    NODE_BITS = 8,
    NODE_MASK = 255,
    HEAP_CAP = 8192,
    INSTS_PER_SCALE = 5
};

static const int64_t INF_DIST = 1000000000000LL;
static const int64_t M32 = 4294967295LL;
static const int64_t FNV_HI0 = 3421674724LL;
static const int64_t FNV_LO0 = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t m;
    int64_t neg_edges;
    int64_t cap;
    int64_t head[N_NODES];
    int64_t *from;
    int64_t *to;
    int64_t *nxt;
    int64_t *wt;
} Graph;

typedef struct {
    int64_t dist[N_NODES];
    int64_t gen[N_NODES];
    int64_t heap[HEAP_CAP];
    int64_t gen_cur;
} Scratch;

typedef struct {
    int64_t instances;
    int64_t neg_cycles;
    int64_t edges;
    int64_t neg_edges;
    int64_t bf_iters;
    int64_t bf_relax;
    int64_t reachable;
    int64_t neg_paths;
    int64_t min_dist;
    int64_t max_dist;
    int64_t sum_dist;
    int64_t settled;
    int64_t pushes;
    int64_t tri_bad;
    U64 fnv;
} Stats;

static void *xmalloc(size_t sz) {
    void *p = malloc(sz ? sz : 1);
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static void *xrealloc(void *p, size_t sz) {
    void *np = realloc(p, sz ? sz : 1);
    if (!np) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return np;
}

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        int64_t b = (int64_t)((uv >> (k * 8)) & 255ULL);
        int64_t x = h.lo ^ b;
        int64_t p = x * 435LL;
        h.hi = (h.hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        h.lo = p & M32;
    }
    return h;
}

static void heap_push(int64_t *h, int64_t hlen, int64_t key) {
    int64_t i = hlen;
    while (i > 0) {
        int64_t p = (i - 1) >> 1;
        if (h[p] <= key) break;
        h[i] = h[p];
        i = p;
    }
    h[i] = key;
}

static void heap_pop(int64_t *h, int64_t nlen) {
    int64_t last = h[nlen];
    int64_t i = 0;
    for (;;) {
        int64_t l = i * 2 + 1;
        if (l >= nlen) break;
        int64_t best = (l + 1 < nlen && h[l + 1] < h[l]) ? (l + 1) : l;
        if (last <= h[best]) break;
        h[i] = h[best];
        i = best;
    }
    h[i] = last;
}

static void graph_init(Graph *g, int64_t cap) {
    g->m = 0;
    g->neg_edges = 0;
    g->cap = cap;
    for (int64_t i = 0; i < N_NODES; i++) g->head[i] = -1;
    g->from = (int64_t *)xmalloc((size_t)cap * sizeof(int64_t));
    g->to = (int64_t *)xmalloc((size_t)cap * sizeof(int64_t));
    g->nxt = (int64_t *)xmalloc((size_t)cap * sizeof(int64_t));
    g->wt = (int64_t *)xmalloc((size_t)cap * sizeof(int64_t));
}

static void graph_free(Graph *g) {
    free(g->from);
    free(g->to);
    free(g->nxt);
    free(g->wt);
}

static void graph_add_edge(Graph *g, int64_t u, int64_t v, int64_t w) {
    if (g->m >= g->cap) {
        int64_t ncap = g->cap * 2;
        g->from = (int64_t *)xrealloc(g->from, (size_t)ncap * sizeof(int64_t));
        g->to = (int64_t *)xrealloc(g->to, (size_t)ncap * sizeof(int64_t));
        g->nxt = (int64_t *)xrealloc(g->nxt, (size_t)ncap * sizeof(int64_t));
        g->wt = (int64_t *)xrealloc(g->wt, (size_t)ncap * sizeof(int64_t));
        g->cap = ncap;
    }
    int64_t idx = g->m++;
    if (w < 0) g->neg_edges++;
    g->from[idx] = u;
    g->to[idx] = v;
    g->nxt[idx] = g->head[u];
    g->head[u] = idx;
    g->wt[idx] = w;
}

static void build_graph(Graph *g, int64_t inst_idx, int inject_neg) {
    graph_init(g, 1024);
    int64_t phi[N_NODES];
    int64_t s = (135792468LL + inst_idx * 1000003LL) & 2147483647LL;
    for (int64_t u = 0; u < N_NODES; u++) {
        s = lcg(s);
        phi[u] = ((s >> 12) % 401LL) - 200LL;
    }
    int64_t sink_node = (inst_idx * 13LL + 5LL) % N_NODES;
    for (int64_t u = 0; u < N_NODES; u++) {
        if (u == sink_node) continue;
        s = lcg(s);
        int64_t w0 = 1LL + ((s >> 12) % 120LL);
        int64_t v0 = (u + 1LL) % N_NODES;
        graph_add_edge(g, u, v0, w0 + phi[u] - phi[v0]);

        s = lcg(s);
        int64_t s1 = lcg(s);
        int64_t v1 = (u + 2LL + ((s >> 12) % 7LL)) % N_NODES;
        int64_t w1 = 1LL + ((s1 >> 12) % 120LL);
        graph_add_edge(g, u, v1, w1 + phi[u] - phi[v1]);
        s = s1;

        s = lcg(s);
        int64_t s2 = lcg(s);
        int64_t v2 = (u + 9LL + ((s >> 12) % 23LL)) % N_NODES;
        int64_t w2 = 1LL + ((s2 >> 12) % 120LL);
        graph_add_edge(g, u, v2, w2 + phi[u] - phi[v2]);
        s = s2;

        for (int64_t k = 0; k < 4; k++) {
            s = lcg(s);
            int64_t sw = lcg(s);
            int64_t vk = (s >> 12) % N_NODES;
            if (vk == u) vk = (u + 3LL + k) % N_NODES;
            int64_t wk = 1LL + ((sw >> 12) % 120LL);
            graph_add_edge(g, u, vk, wk + phi[u] - phi[vk]);
            s = sw;
        }
    }
    if (inject_neg) {
        int64_t a = (inst_idx * 7LL + 3LL) % N_NODES;
        int64_t b = (a + 19LL) % N_NODES;
        int64_t c = (a + 47LL) % N_NODES;
        graph_add_edge(g, a, b, -50LL);
        graph_add_edge(g, b, c, -60LL);
        graph_add_edge(g, c, a, -70LL);
    }
}

static int bellman_ford(
    const Graph *g,
    int64_t *h,
    int64_t *out_iters,
    int64_t *out_relax
) {
    for (int64_t i = 0; i < N_NODES; i++) h[i] = 0;
    int64_t iters = 0;
    int64_t relax = 0;
    for (int64_t it = 0; it < N_NODES - 1; it++) {
        int changed = 0;
        for (int64_t e = 0; e < g->m; e++) {
            int64_t u = g->from[e];
            int64_t v = g->to[e];
            int64_t nd = h[u] + g->wt[e];
            if (nd < h[v]) {
                h[v] = nd;
                changed = 1;
                relax++;
            }
        }
        iters++;
        if (!changed) break;
    }
    int neg_cyc = 0;
    for (int64_t e = 0; e < g->m; e++) {
        if (h[g->from[e]] + g->wt[e] < h[g->to[e]]) {
            neg_cyc = 1;
            break;
        }
    }
    *out_iters = iters;
    *out_relax = relax;
    return neg_cyc;
}

static void dijkstra_from(
    const Graph *g,
    const int64_t *rw,
    const int64_t *h,
    int64_t src,
    Scratch *sc,
    Stats *st
) {
    int64_t gn = ++sc->gen_cur;
    sc->dist[src] = 0;
    sc->gen[src] = gn;
    sc->heap[0] = src;
    int64_t hlen = 1;
    st->pushes++;

    while (hlen > 0) {
        int64_t key = sc->heap[0];
        hlen--;
        if (hlen > 0) heap_pop(sc->heap, hlen);
        int64_t d = key >> NODE_BITS;
        int64_t u = key & NODE_MASK;
        if (sc->gen[u] == gn && d > sc->dist[u]) continue;
        st->settled++;
        for (int64_t e = g->head[u]; e >= 0; e = g->nxt[e]) {
            int64_t v = g->to[e];
            int64_t nd = d + rw[e];
            if (sc->gen[v] != gn || nd < sc->dist[v]) {
                sc->dist[v] = nd;
                sc->gen[v] = gn;
                if (hlen < HEAP_CAP) {
                    heap_push(sc->heap, hlen, (nd << NODE_BITS) | v);
                    hlen++;
                    st->pushes++;
                }
            }
        }
    }

    int64_t hs = h[src];
    for (int64_t t = 0; t < N_NODES; t++) {
        if (sc->gen[t] == gn) {
            int64_t td = sc->dist[t] - hs + h[t];
            st->reachable++;
            st->sum_dist += td;
            if (td < 0) st->neg_paths++;
            if (td < st->min_dist) st->min_dist = td;
            if (td > st->max_dist) st->max_dist = td;
            st->fnv = fnv_i64(st->fnv, td);
        } else {
            st->fnv = fnv_i64(st->fnv, INF_DIST);
        }
    }

    for (int64_t e = 0; e < g->m; e++) {
        int64_t u = g->from[e];
        int64_t v = g->to[e];
        if (sc->gen[u] == gn) {
            if (sc->gen[v] != gn) {
                st->tri_bad++;
            } else {
                int64_t du = sc->dist[u] - hs + h[u];
                int64_t dv = sc->dist[v] - hs + h[v];
                if (du + g->wt[e] < dv) st->tri_bad++;
            }
        }
    }
}

static void run_instance(int64_t inst_idx, Scratch *sc, Stats *st) {
    int inject_neg = ((inst_idx % INSTS_PER_SCALE) == (INSTS_PER_SCALE - 1));
    Graph g;
    build_graph(&g, inst_idx, inject_neg);
    st->instances++;
    st->edges += g.m;
    st->neg_edges += g.neg_edges;

    int64_t h[N_NODES];
    int64_t iters = 0;
    int64_t relax = 0;
    int neg_cyc = bellman_ford(&g, h, &iters, &relax);
    st->bf_iters += iters;
    st->bf_relax += relax;
    st->fnv = fnv_i64(st->fnv, g.m);
    st->fnv = fnv_i64(st->fnv, neg_cyc ? 1LL : 0LL);

    if (neg_cyc) {
        st->neg_cycles++;
    } else {
        int64_t *rw = (int64_t *)xmalloc((size_t)g.m * sizeof(int64_t));
        for (int64_t i = 0; i < N_NODES; i++) st->fnv = fnv_i64(st->fnv, h[i]);
        for (int64_t e = 0; e < g.m; e++) {
            int64_t w2 = g.wt[e] + h[g.from[e]] - h[g.to[e]];
            if (w2 < 0) st->tri_bad++;
            rw[e] = w2;
        }
        for (int64_t src = 0; src < N_NODES; src++) {
            dijkstra_from(&g, rw, h, src, sc, st);
        }
        free(rw);
    }
    graph_free(&g);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 1000000LL) return def_val;
        acc = acc * 10LL + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    Scratch *sc = (Scratch *)xmalloc(sizeof(Scratch));
    for (int64_t i = 0; i < N_NODES; i++) {
        sc->dist[i] = 0;
        sc->gen[i] = 0;
    }
    for (int64_t i = 0; i < HEAP_CAP; i++) sc->heap[i] = 0;
    sc->gen_cur = 0;

    Stats st = {0};
    st.min_dist = INF_DIST;
    st.max_dist = -INF_DIST;
    st.fnv.hi = FNV_HI0;
    st.fnv.lo = FNV_LO0;

    for (int64_t i = 0; i < n_inst; i++) {
        run_instance(i, sc, &st);
    }

    st.fnv = fnv_i64(st.fnv, st.reachable);
    st.fnv = fnv_i64(st.fnv, st.sum_dist);
    st.fnv = fnv_i64(st.fnv, st.settled);
    st.fnv = fnv_i64(st.fnv, st.pushes);

    printf(
        "graph_johnson_apsp scale=%lld instances=%lld neg_cycles=%lld nodes=%d "
        "edges=%lld neg_edges=%lld\n",
        (long long)scale,
        (long long)st.instances,
        (long long)st.neg_cycles,
        N_NODES,
        (long long)st.edges,
        (long long)st.neg_edges
    );
    printf(
        "bf_iters=%lld bf_relax=%lld reachable=%lld neg_paths=%lld min_dist=%lld "
        "max_dist=%lld sum_dist=%lld settled=%lld pushes=%lld tri_bad=%lld "
        "fnv64=%08llx%08llx\n",
        (long long)st.bf_iters,
        (long long)st.bf_relax,
        (long long)st.reachable,
        (long long)st.neg_paths,
        (long long)st.min_dist,
        (long long)st.max_dist,
        (long long)st.sum_dist,
        (long long)st.settled,
        (long long)st.pushes,
        (long long)st.tri_bad,
        (unsigned long long)st.fnv.hi,
        (unsigned long long)st.fnv.lo
    );
    free(sc);
    return 0;
}
