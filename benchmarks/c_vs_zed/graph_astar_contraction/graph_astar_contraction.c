#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_W = 16,
    GRID_H = 16,
    N_NODES = 256,
    NODE_BITS = 10,
    NODE_MASK = 1023,
    HEAP_CAP = 4096,
    WITNESS_LIMIT = 24,
    INSTS_PER_SCALE = 2,
    QUERIES_PER_INST = 32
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
    int64_t head[N_NODES];
    int64_t *to;
    int64_t *nxt;
} Adj;

typedef struct {
    int64_t m;
    int64_t orig_m;
    int64_t shortcuts;
    int64_t cap;
    int64_t xy[N_NODES * 2];
    Adj fwd;
    Adj bwd;
    int64_t *wt;
    int64_t rank[N_NODES];
    int64_t c_nbrs[N_NODES];
} Graph;

typedef struct {
    int64_t dist[N_NODES];
    int64_t gen[N_NODES];
    int64_t heap[HEAP_CAP];
} Side;

typedef struct {
    Side f;
    Side b;
    int64_t gen;
} Scratch;

typedef struct {
    int64_t dist;
    int64_t settled;
} QRes;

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

static int64_t heur(const int64_t *xy, int64_t u, int64_t v) {
    int64_t dx = xy[u * 2] - xy[v * 2];
    int64_t dy = xy[u * 2 + 1] - xy[v * 2 + 1];
    if (dx < 0) dx = -dx;
    if (dy < 0) dy = -dy;
    return (dx >= dy) ? dx : dy;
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

static void graph_grow(Graph *g) {
    int64_t ncap = g->cap * 2;
    g->fwd.to = (int64_t *)xrealloc(g->fwd.to, (size_t)ncap * sizeof(int64_t));
    g->fwd.nxt = (int64_t *)xrealloc(g->fwd.nxt, (size_t)ncap * sizeof(int64_t));
    g->bwd.to = (int64_t *)xrealloc(g->bwd.to, (size_t)ncap * sizeof(int64_t));
    g->bwd.nxt = (int64_t *)xrealloc(g->bwd.nxt, (size_t)ncap * sizeof(int64_t));
    g->wt = (int64_t *)xrealloc(g->wt, (size_t)ncap * sizeof(int64_t));
    g->cap = ncap;
}

static void add_edge(Graph *g, int64_t u, int64_t v, int64_t w, int is_sc) {
    if (g->m >= g->cap) graph_grow(g);
    int64_t idx = g->m++;
    if (is_sc) g->shortcuts++;
    g->fwd.to[idx] = v;
    g->fwd.nxt[idx] = g->fwd.head[u];
    g->fwd.head[u] = idx;
    g->bwd.to[idx] = u;
    g->bwd.nxt[idx] = g->bwd.head[v];
    g->bwd.head[v] = idx;
    g->wt[idx] = w;
}

static void add_or_relax_sc(Graph *g, int64_t u, int64_t v, int64_t w) {
    for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
        if (g->fwd.to[e] == v) {
            if (w < g->wt[e]) {
                g->wt[e] = w;
                g->shortcuts++;
            }
            return;
        }
    }
    add_edge(g, u, v, w, 1);
}

static int64_t add_bidir(Graph *g, int64_t u, int64_t v, int64_t mult, int64_t s0) {
    int64_t d = heur(g->xy, u, v);
    int64_t s1 = lcg(s0);
    int64_t s2 = lcg(s1);
    int64_t w1 = d * mult + 1 + ((s1 >> 12) % 25);
    int64_t w2 = d * mult + 1 + ((s2 >> 12) % 25);
    add_edge(g, u, v, w1, 0);
    add_edge(g, v, u, w2, 0);
    return s2;
}

static void build_road_graph(Graph *g, int64_t inst_idx) {
    g->m = 0;
    g->orig_m = 0;
    g->shortcuts = 0;
    g->cap = 4096;
    g->fwd.to = (int64_t *)xmalloc((size_t)g->cap * sizeof(int64_t));
    g->fwd.nxt = (int64_t *)xmalloc((size_t)g->cap * sizeof(int64_t));
    g->bwd.to = (int64_t *)xmalloc((size_t)g->cap * sizeof(int64_t));
    g->bwd.nxt = (int64_t *)xmalloc((size_t)g->cap * sizeof(int64_t));
    g->wt = (int64_t *)xmalloc((size_t)g->cap * sizeof(int64_t));
    for (int64_t i = 0; i < N_NODES; i++) {
        g->fwd.head[i] = -1;
        g->bwd.head[i] = -1;
        g->rank[i] = -1;
        g->c_nbrs[i] = 0;
    }
    int64_t s = (135792468LL + inst_idx * 1000003LL) & 2147483647LL;
    for (int64_t u = 0; u < N_NODES; u++) {
        int64_t r = u / GRID_W;
        int64_t c = u % GRID_W;
        int64_t s1 = lcg(s);
        int64_t s2 = lcg(s1);
        g->xy[u * 2] = c * 100 + ((s1 >> 16) % 31) - 15;
        g->xy[u * 2 + 1] = r * 100 + ((s2 >> 16) % 31) - 15;
        s = s2;
    }
    for (int64_t u = 0; u < N_NODES; u++) {
        int64_t r = u / GRID_W;
        int64_t c = u % GRID_W;
        if (c + 1 < GRID_W) {
            int64_t hm = (r % 4 == 0) ? 1 : ((r % 2 == 0) ? 2 : 3);
            s = add_bidir(g, u, u + 1, hm, s);
        }
        if (r + 1 < GRID_H) {
            int64_t vm = (c % 4 == 0) ? 1 : ((c % 2 == 0) ? 2 : 3);
            s = add_bidir(g, u, u + GRID_W, vm, s);
        }
        if (r + 1 < GRID_H && c + 1 < GRID_W && (r * 5 + c * 3 + inst_idx) % 7 == 0) {
            s = add_bidir(g, u, u + GRID_W + 1, 1, s);
        }
    }
    g->orig_m = g->m;
}

static void free_graph(Graph *g) {
    free(g->fwd.to);
    free(g->fwd.nxt);
    free(g->bwd.to);
    free(g->bwd.nxt);
    free(g->wt);
}

static QRes dijkstra_run(
    const Graph *g, Scratch *sc, int64_t src, int64_t tgt,
    int64_t max_d, int64_t avoid, int64_t lim
) {
    QRes qr = {0, 1};
    if (src == tgt) return qr;
    int64_t gn = ++sc->gen;
    sc->f.dist[src] = 0;
    sc->f.gen[src] = gn;
    sc->f.heap[0] = src;
    int64_t hl = 1;
    int64_t sn = 0;
    int64_t ans = -1;
    while (hl > 0 && sn < lim && ans < 0) {
        int64_t key = sc->f.heap[0];
        hl--;
        if (hl > 0) heap_pop(sc->f.heap, hl);
        int64_t d = key >> NODE_BITS;
        int64_t u = key & NODE_MASK;
        if (d > max_d) break;
        if (sc->f.gen[u] == gn && d > sc->f.dist[u]) continue;
        if (u == tgt) {
            ans = d;
            sn++;
            break;
        }
        for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
            int64_t v = g->fwd.to[e];
            if (v != avoid && g->rank[v] < 0) {
                int64_t nd = d + g->wt[e];
                if (nd <= max_d && (sc->f.gen[v] != gn || nd < sc->f.dist[v])) {
                    sc->f.dist[v] = nd;
                    sc->f.gen[v] = gn;
                    if (hl < HEAP_CAP) {
                        heap_push(sc->f.heap, hl, (nd << NODE_BITS) + v);
                        hl++;
                    }
                }
            }
        }
        sn++;
    }
    qr.dist = ans;
    qr.settled = sn;
    return qr;
}

static int64_t contract_node(Graph *g, Scratch *sc, int64_t v, int64_t rnk, int dry) {
    int64_t od = 0;
    int64_t mw = 0;
    for (int64_t e = g->fwd.head[v]; e >= 0; e = g->fwd.nxt[e]) {
        if (g->rank[g->fwd.to[e]] < 0) {
            od++;
            if (g->wt[e] > mw) mw = g->wt[e];
        }
    }
    int64_t id = 0;
    int64_t scc = 0;
    for (int64_t e = g->bwd.head[v]; e >= 0; e = g->bwd.nxt[e]) {
        int64_t u = g->bwd.to[e];
        if (g->rank[u] < 0) {
            id++;
            if (od > 0) {
                int64_t w1 = g->wt[e];
                dijkstra_run(g, sc, u, -1, w1 + mw, v, WITNESS_LIMIT);
                for (int64_t eo = g->fwd.head[v]; eo >= 0; eo = g->fwd.nxt[eo]) {
                    int64_t w = g->fwd.to[eo];
                    if (w != u && g->rank[w] < 0) {
                        int64_t tw = w1 + g->wt[eo];
                        if (!(sc->f.gen[w] == sc->gen && sc->f.dist[w] <= tw)) {
                            scc++;
                            if (!dry) add_or_relax_sc(g, u, w, tw);
                        }
                    }
                }
            }
        }
    }
    int64_t ediff = scc - id - od;
    if (!dry) {
        for (int64_t e = g->bwd.head[v]; e >= 0; e = g->bwd.nxt[e]) {
            int64_t u = g->bwd.to[e];
            if (g->rank[u] < 0) g->c_nbrs[u]++;
        }
        for (int64_t e = g->fwd.head[v]; e >= 0; e = g->fwd.nxt[e]) {
            int64_t w = g->fwd.to[e];
            if (g->rank[w] < 0) g->c_nbrs[w]++;
        }
        g->rank[v] = rnk;
    }
    return ediff;
}

static int64_t deg_count(const Adj *a, int64_t u) {
    int64_t c = 0;
    for (int64_t e = a->head[u]; e >= 0; e = a->nxt[e]) c++;
    return c;
}

static void contract_graph(Graph *g, Scratch *sc) {
    int64_t pq[N_NODES + 8];
    int64_t pql = 0;
    for (int64_t v = 0; v < N_NODES; v++) {
        int64_t id = deg_count(&g->bwd, v);
        int64_t od = deg_count(&g->fwd, v);
        int64_t pr = id * od - id - od + 1000;
        if (pr < 0) pr = 0;
        heap_push(pq, pql++, (pr << NODE_BITS) + v);
    }
    int64_t rnk = 0;
    int64_t ret = 0;
    while (pql > 0) {
        int64_t top = pq[0];
        pql--;
        if (pql > 0) heap_pop(pq, pql);
        int64_t v = top & NODE_MASK;
        int64_t ed = contract_node(g, sc, v, rnk, 1);
        int64_t pr = ed + 2 * g->c_nbrs[v] + 1000;
        if (pr < 0) pr = 0;
        if (pql > 0 && pr > (pq[0] >> NODE_BITS) && ret < 2) {
            heap_push(pq, pql++, (pr << NODE_BITS) + v);
            ret++;
        } else {
            contract_node(g, sc, v, rnk, 0);
            rnk++;
            ret = 0;
        }
    }
}

static void ch_expand(
    const Graph *g, const Adj *adj, Side *my, const Side *oth,
    int64_t gn, int64_t *hl, int64_t *best, int64_t *sn, int64_t goal
) {
    int64_t key = my->heap[0];
    (*hl)--;
    if (*hl > 0) heap_pop(my->heap, *hl);
    int64_t u = key & NODE_MASK;
    int64_t du = my->dist[u];
    if ((key >> NODE_BITS) != du + heur(g->xy, u, goal)) return;
    if (oth->gen[u] == gn && du + oth->dist[u] < *best) {
        *best = du + oth->dist[u];
    }
    int64_t ru = g->rank[u];
    for (int64_t e = adj->head[u]; e >= 0; e = adj->nxt[e]) {
        int64_t v = adj->to[e];
        if (g->rank[v] > ru) {
            int64_t nd = du + g->wt[e];
            if (nd < *best && (my->gen[v] != gn || nd < my->dist[v])) {
                my->dist[v] = nd;
                my->gen[v] = gn;
                if (oth->gen[v] == gn && nd + oth->dist[v] < *best) {
                    *best = nd + oth->dist[v];
                }
                int64_t fk = nd + heur(g->xy, v, goal);
                if (fk < *best && *hl < HEAP_CAP) {
                    heap_push(my->heap, (*hl)++, (fk << NODE_BITS) + v);
                }
            }
        }
    }
    (*sn)++;
}

static QRes query_ch_astar(const Graph *g, Scratch *sc, int64_t s, int64_t t) {
    QRes qr = {0, 1};
    if (s == t) return qr;
    int64_t gn = ++sc->gen;
    int64_t h0 = heur(g->xy, s, t);
    sc->f.dist[s] = 0;
    sc->f.gen[s] = gn;
    sc->f.heap[0] = (h0 << NODE_BITS) + s;
    sc->b.dist[t] = 0;
    sc->b.gen[t] = gn;
    sc->b.heap[0] = (h0 << NODE_BITS) + t;
    int64_t hlf = 1;
    int64_t hlb = 1;
    int64_t bst = INF_DIST;
    int64_t sn = 0;
    int64_t turn = 0;
    while ((hlf > 0 && (sc->f.heap[0] >> NODE_BITS) < bst) ||
           (hlb > 0 && (sc->b.heap[0] >> NODE_BITS) < bst)) {
        int fa = (hlf > 0 && (sc->f.heap[0] >> NODE_BITS) < bst);
        int ba = (hlb > 0 && (sc->b.heap[0] >> NODE_BITS) < bst);
        if ((fa && ba) ? ((turn & 1) == 0) : fa) {
            ch_expand(g, &g->fwd, &sc->f, &sc->b, gn, &hlf, &bst, &sn, t);
        } else {
            ch_expand(g, &g->bwd, &sc->b, &sc->f, gn, &hlb, &bst, &sn, s);
        }
        turn++;
    }
    qr.dist = (bst < INF_DIST) ? bst : -1;
    qr.settled = sn;
    return qr;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000LL) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    Scratch *sc = (Scratch *)calloc(1, sizeof(Scratch));
    if (!sc) {
        fprintf(stderr, "oom\n");
        return 1;
    }
    int64_t orig_edges = 0, shortcuts = 0, queries = 0, agree = 0;
    int64_t sum_dist = 0, dijk_settled = 0, ch_settled = 0;
    U64 h = {FNV_HI0, FNV_LO0};

    for (int64_t inst = 0; inst < n_inst; inst++) {
        Graph g;
        build_road_graph(&g, inst);
        int64_t srcs[QUERIES_PER_INST], dsts[QUERIES_PER_INST], bdists[QUERIES_PER_INST];
        int64_t rng = (246813579LL + inst * 9176LL) & 2147483647LL;
        for (int64_t q = 0; q < QUERIES_PER_INST; q++) {
            int64_t r1 = lcg(rng);
            int64_t r2 = lcg(r1);
            int64_t s = (r1 >> 12) % N_NODES;
            int64_t t0 = (r2 >> 12) % N_NODES;
            srcs[q] = s;
            dsts[q] = (t0 == s) ? ((t0 + 37) % N_NODES) : t0;
            rng = r2;
        }
        for (int64_t q = 0; q < QUERIES_PER_INST; q++) {
            QRes r = dijkstra_run(&g, sc, srcs[q], dsts[q], INF_DIST, -1, INF_DIST);
            bdists[q] = r.dist;
            dijk_settled += r.settled;
        }
        contract_graph(&g, sc);
        h = fnv_i64(fnv_i64(h, g.orig_m), g.shortcuts);
        for (int64_t q = 0; q < QUERIES_PER_INST; q++) {
            QRes r = query_ch_astar(&g, sc, srcs[q], dsts[q]);
            if (r.dist == bdists[q]) agree++;
            sum_dist += r.dist;
            ch_settled += r.settled;
            h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, srcs[q]), dsts[q]), bdists[q]), r.dist);
        }
        orig_edges += g.orig_m;
        shortcuts += g.shortcuts;
        queries += QUERIES_PER_INST;
        free_graph(&g);
    }
    h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, agree), sum_dist), dijk_settled), ch_settled);
    printf("graph_astar_contraction scale=%lld instances=%lld nodes=%d orig_edges=%lld shortcuts=%lld\n",
           (long long)scale, (long long)n_inst, N_NODES, (long long)orig_edges, (long long)shortcuts);
    printf("queries=%lld agree=%lld sum_dist=%lld dijk_settled=%lld ch_settled=%lld fnv64=%08llx%08llx\n",
           (long long)queries, (long long)agree, (long long)sum_dist,
           (long long)dijk_settled, (long long)ch_settled,
           (unsigned long long)h.hi, (unsigned long long)h.lo);
    free(sc);
    return 0;
}
