/*
 * Road-Network Contraction Hierarchies Preprocessing & Bidirectional Dijkstra/A* Benchmark (C99).
 *
 * Generates a deterministic 100x100 (10,000-node) directed multi-tier planar grid road network
 * with river/canal bridge corridors and asymmetric travel times (>= 100 per Manhattan step),
 * executes full Contraction Hierarchies (CH) preprocessing (lazy edge-difference priority queue,
 * target-counted bounded witness Dijkstra, shortcut insertion/relaxation with mid-vertex tracking),
 * and evaluates:
 *   1. CH Bidirectional Dijkstra with stall-on-demand,
 *   2. CH Bidirectional A* with admissible consistent Manhattan heuristic,
 *   3. Ground-truth Unidirectional A* on original edges + iterative CH shortcut path unpacking
 *      on a deterministic verification subset,
 * producing an exact 64-bit FNV-1a digest and aggregate metrics.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_W = 100,
    GRID_H = 100,
    N_NODES = 10000,
    MAX_EDGES = 262144,
    HEAP_CAP = 65536,
    UNPACK_CAP = 8192,
    QUERIES_PER_SCALE = 256,
    VERIFY_STRIDE = 8,
    WITNESS_LIMIT = 24,
    LAZY_REQUEUE_CAP = 8,
    MIN_STEP_COST = 100,
    PRIO_BIAS = 1000000,
    NODE_SHIFT = 16384,
    NODE_MASK = 16383
};

static const int64_t INF_DIST = 1000000000000LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MASK = 2147483647LL;
static const uint64_t FNV64_OFF = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t head[N_NODES];
    int64_t to[MAX_EDGES];
    int64_t nxt[MAX_EDGES];
} Adj;

typedef struct {
    int64_t m;
    int64_t orig_m;
    int64_t shortcuts;
    int64_t xy[N_NODES * 2];
    Adj fwd;
    Adj bwd;
    int64_t wt[MAX_EDGES];
    int64_t mid[MAX_EDGES];
    int64_t rank[N_NODES];
    int64_t c_nbrs[N_NODES];
    int64_t level[N_NODES];
} Graph;

typedef struct {
    int64_t dist[N_NODES];
    int64_t gen[N_NODES];
    int64_t par_node[N_NODES];
    int64_t par_edge[N_NODES];
    int64_t heap[HEAP_CAP];
    int64_t hlen;
} Side;

typedef struct {
    Side f;
    Side b;
    int64_t gen;
    int64_t tgen;
    int64_t target_gen[N_NODES];
    int64_t unpack_u[UNPACK_CAP];
    int64_t unpack_v[UNPACK_CAP];
    int64_t unpack_e[UNPACK_CAP];
} Scratch;

typedef struct {
    int64_t dist;
    int64_t settled;
    int64_t stalled;
    int64_t meet;
} QRes;

typedef struct {
    int64_t hops;
    int64_t weight_sum;
} UnpackRes;

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline int64_t abs_i64(int64_t x) {
    return x < 0 ? -x : x;
}

static inline int64_t manhattan_h(const Graph *g, int64_t u, int64_t v) {
    int64_t dx = abs_i64(g->xy[u * 2] - g->xy[v * 2]);
    int64_t dy = abs_i64(g->xy[u * 2 + 1] - g->xy[v * 2 + 1]);
    return (dx + dy) * MIN_STEP_COST;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= FNV64_PRIME;
    }
    return h;
}

static inline void heap_push(int64_t *heap, int64_t *hlen, int64_t key) {
    int64_t n = *hlen;
    if (n >= HEAP_CAP) {
        return;
    }
    int64_t i = n;
    heap[i] = key;
    while (i > 0) {
        int64_t p = (i - 1) >> 1;
        if (heap[p] <= heap[i]) {
            break;
        }
        int64_t tmp = heap[p];
        heap[p] = heap[i];
        heap[i] = tmp;
        i = p;
    }
    *hlen = n + 1;
}

static inline int64_t heap_pop(int64_t *heap, int64_t *hlen) {
    int64_t top = heap[0];
    int64_t n = *hlen - 1;
    *hlen = n;
    if (n > 0) {
        heap[0] = heap[n];
        int64_t i = 0;
        for (;;) {
            int64_t l = (i << 1) + 1;
            if (l >= n) {
                break;
            }
            int64_t r = l + 1;
            int64_t best = (r < n && heap[r] < heap[l]) ? r : l;
            if (heap[i] <= heap[best]) {
                break;
            }
            int64_t tmp = heap[i];
            heap[i] = heap[best];
            heap[best] = tmp;
            i = best;
        }
    }
    return top;
}

static inline int64_t find_fwd_edge(const Graph *g, int64_t u, int64_t v) {
    for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
        if (g->fwd.to[e] == v) {
            return e;
        }
    }
    return -1;
}

static void add_edge(Graph *g, int64_t u, int64_t v, int64_t w, int64_t mid, int is_shortcut) {
    if (g->m >= MAX_EDGES) {
        return;
    }
    int64_t e = g->m;
    g->m = e + 1;
    g->fwd.to[e] = v;
    g->fwd.nxt[e] = g->fwd.head[u];
    g->fwd.head[u] = e;
    g->bwd.to[e] = u;
    g->bwd.nxt[e] = g->bwd.head[v];
    g->bwd.head[v] = e;
    g->wt[e] = w;
    g->mid[e] = mid;
    if (is_shortcut) {
        g->shortcuts += 1;
    } else {
        g->orig_m += 1;
    }
}

static inline int64_t tier_cost(int64_t coord, int64_t rng) {
    if ((coord % 20) == 8) {
        return 100 + (rng & 15);
    }
    if ((coord % 10) == 0) {
        return 135 + (rng % 24);
    }
    if ((coord % 5) == 0) {
        return 180 + (rng & 31);
    }
    return 250 + (rng & 63);
}

static void build_road_grid(Graph *g, int64_t seed) {
    g->m = 0;
    g->orig_m = 0;
    g->shortcuts = 0;
    for (int64_t i = 0; i < N_NODES; ++i) {
        g->fwd.head[i] = -1;
        g->bwd.head[i] = -1;
        g->rank[i] = 0;
        g->c_nbrs[i] = 0;
        g->level[i] = 0;
    }
    for (int64_t y = 0; y < GRID_H; ++y) {
        for (int64_t x = 0; x < GRID_W; ++x) {
            int64_t id = y * GRID_W + x;
            g->xy[id * 2] = x;
            g->xy[id * 2 + 1] = y;
        }
    }

    int64_t rng = seed;
    for (int64_t y = 0; y < GRID_H; ++y) {
        for (int64_t x = 0; x < GRID_W; ++x) {
            int64_t u = y * GRID_W + x;
            if (x + 1 < GRID_W) {
                int cross_river = (x == 49);
                int is_bridge = ((y % 16) == 8);
                if (!cross_river || is_bridge) {
                    int64_t v = u + 1;
                    rng = lcg_next(rng);
                    int64_t wf = tier_cost(y, rng);
                    rng = lcg_next(rng);
                    int64_t wb = tier_cost(y, rng);
                    add_edge(g, u, v, wf, -1, 0);
                    add_edge(g, v, u, wb, -1, 0);
                }
            }
            if (y + 1 < GRID_H) {
                int cross_canal = (y == 49);
                int is_overpass = ((x % 16) == 8);
                if (!cross_canal || is_overpass) {
                    int64_t v = u + GRID_W;
                    rng = lcg_next(rng);
                    int64_t wf = tier_cost(x, rng);
                    rng = lcg_next(rng);
                    int64_t wb = tier_cost(x, rng);
                    add_edge(g, u, v, wf, -1, 0);
                    add_edge(g, v, u, wb, -1, 0);
                }
            }
        }
    }
}

static void witness_search(
    const Graph *g,
    Scratch *sc,
    int64_t src,
    int64_t skip_v,
    int64_t max_d,
    int64_t settle_limit,
    int64_t tgen,
    int64_t rem_targets
) {
    sc->gen += 1;
    int64_t gen = sc->gen;
    Side *f = &sc->f;
    f->hlen = 0;
    f->gen[src] = gen;
    f->dist[src] = 0;
    heap_push(f->heap, &f->hlen, src);
    int64_t settled = 0;
    while (f->hlen > 0 && settled < settle_limit && rem_targets > 0) {
        int64_t key = heap_pop(f->heap, &f->hlen);
        int64_t d = key / NODE_SHIFT;
        int64_t u = key & NODE_MASK;
        if (d > max_d) {
            break;
        }
        if (f->gen[u] != gen || d != f->dist[u]) {
            continue;
        }
        settled += 1;
        if (u != src && sc->target_gen[u] == tgen) {
            rem_targets -= 1;
            if (rem_targets == 0) {
                break;
            }
        }
        for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
            int64_t nxt_v = g->fwd.to[e];
            if (nxt_v == skip_v || g->rank[nxt_v] != 0) {
                continue;
            }
            int64_t nd = d + g->wt[e];
            if (nd > max_d) {
                continue;
            }
            if (f->gen[nxt_v] != gen || nd < f->dist[nxt_v]) {
                f->gen[nxt_v] = gen;
                f->dist[nxt_v] = nd;
                heap_push(f->heap, &f->hlen, nd * NODE_SHIFT + nxt_v);
            }
        }
    }
}

static int64_t node_priority(const Graph *g, int64_t v) {
    int64_t in_deg = 0;
    int64_t out_deg = 0;
    for (int64_t eo = g->fwd.head[v]; eo >= 0; eo = g->fwd.nxt[eo]) {
        int64_t w = g->fwd.to[eo];
        if (g->rank[w] == 0 && w != v) {
            out_deg += 1;
        }
    }
    for (int64_t ei = g->bwd.head[v]; ei >= 0; ei = g->bwd.nxt[ei]) {
        int64_t u = g->bwd.to[ei];
        if (g->rank[u] == 0 && u != v) {
            in_deg += 1;
        }
    }
    int64_t x = g->xy[v * 2];
    int64_t y = g->xy[v * 2 + 1];
    int64_t tier_bias = 0;
    if ((x % 20) == 8 && (y % 20) == 8) {
        tier_bias = 120;
    } else if ((x % 20) == 8 || (y % 20) == 8) {
        tier_bias = 64;
    } else if ((x % 10) == 0 || (y % 10) == 0) {
        tier_bias = 28;
    } else if ((x % 5) == 0 || (y % 5) == 0) {
        tier_bias = 10;
    }
    int64_t deg_prod = in_deg * out_deg;
    int64_t deg_sum = in_deg + out_deg;
    return (deg_prod - deg_sum) + g->c_nbrs[v] * 2 + g->level[v] * 4 + tier_bias;
}

static void contract_node(Graph *g, Scratch *sc, int64_t v) {
    int64_t max_out = 0;
    int64_t n_targets = 0;
    sc->tgen += 1;
    int64_t tgen = sc->tgen;
    for (int64_t eo = g->fwd.head[v]; eo >= 0; eo = g->fwd.nxt[eo]) {
        int64_t w = g->fwd.to[eo];
        if (g->rank[w] == 0 && w != v) {
            if (g->wt[eo] > max_out) {
                max_out = g->wt[eo];
            }
            if (sc->target_gen[w] != tgen) {
                sc->target_gen[w] = tgen;
                n_targets += 1;
            }
        }
    }
    if (n_targets == 0) {
        return;
    }

    for (int64_t ei = g->bwd.head[v]; ei >= 0; ei = g->bwd.nxt[ei]) {
        int64_t u = g->bwd.to[ei];
        if (g->rank[u] != 0 || u == v) {
            continue;
        }
        int64_t w_uv = g->wt[ei];
        int64_t rem = (sc->target_gen[u] == tgen) ? (n_targets - 1) : n_targets;
        if (rem <= 0) {
            continue;
        }
        witness_search(g, sc, u, v, w_uv + max_out, WITNESS_LIMIT, tgen, rem);
        int64_t gen = sc->gen;
        for (int64_t eo = g->fwd.head[v]; eo >= 0; eo = g->fwd.nxt[eo]) {
            int64_t w = g->fwd.to[eo];
            if (g->rank[w] != 0 || w == v || w == u) {
                continue;
            }
            int64_t cand = w_uv + g->wt[eo];
            if (sc->f.gen[w] == gen && sc->f.dist[w] <= cand) {
                continue;
            }
            int64_t ex = find_fwd_edge(g, u, w);
            if (ex >= 0) {
                if (cand < g->wt[ex]) {
                    g->wt[ex] = cand;
                    g->mid[ex] = v;
                }
            } else {
                add_edge(g, u, w, cand, v, 1);
            }
        }
    }
}

static void ch_preprocess(Graph *g, Scratch *sc) {
    int64_t *pq = sc->b.heap;
    int64_t pq_len = 0;
    for (int64_t v = 0; v < N_NODES; ++v) {
        int64_t p = node_priority(g, v);
        heap_push(pq, &pq_len, (p + PRIO_BIAS) * NODE_SHIFT + v);
    }

    int64_t step = 0;
    int64_t lazy_skips = 0;
    while (pq_len > 0 && step < N_NODES) {
        int64_t key = heap_pop(pq, &pq_len);
        int64_t v = key & NODE_MASK;
        if (g->rank[v] != 0) {
            continue;
        }
        int64_t new_p = node_priority(g, v);
        if (pq_len > 0 && lazy_skips < LAZY_REQUEUE_CAP) {
            int64_t top_p = (pq[0] / NODE_SHIFT) - PRIO_BIAS;
            if (new_p > top_p) {
                heap_push(pq, &pq_len, (new_p + PRIO_BIAS) * NODE_SHIFT + v);
                lazy_skips += 1;
                continue;
            }
        }
        lazy_skips = 0;
        step += 1;
        g->rank[v] = step;
        contract_node(g, sc, v);

        int64_t next_lvl = g->level[v] + 1;
        for (int64_t e = g->fwd.head[v]; e >= 0; e = g->fwd.nxt[e]) {
            int64_t u = g->fwd.to[e];
            if (g->rank[u] == 0) {
                g->c_nbrs[u] += 1;
                if (next_lvl > g->level[u]) {
                    g->level[u] = next_lvl;
                }
            }
        }
        for (int64_t e = g->bwd.head[v]; e >= 0; e = g->bwd.nxt[e]) {
            int64_t u = g->bwd.to[e];
            if (g->rank[u] == 0) {
                g->c_nbrs[u] += 1;
                if (next_lvl > g->level[u]) {
                    g->level[u] = next_lvl;
                }
            }
        }
    }
}

static int is_stalled_fwd(const Graph *g, const Side *f, int64_t gen, int64_t u, int64_t du) {
    int64_t ru = g->rank[u];
    for (int64_t e = g->bwd.head[u]; e >= 0; e = g->bwd.nxt[e]) {
        int64_t p = g->bwd.to[e];
        if (g->rank[p] > ru && f->gen[p] == gen) {
            if (f->dist[p] + g->wt[e] < du) {
                return 1;
            }
        }
    }
    return 0;
}

static int is_stalled_bwd(const Graph *g, const Side *b, int64_t gen, int64_t u, int64_t du) {
    int64_t ru = g->rank[u];
    for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
        int64_t p = g->fwd.to[e];
        if (g->rank[p] > ru && b->gen[p] == gen) {
            if (b->dist[p] + g->wt[e] < du) {
                return 1;
            }
        }
    }
    return 0;
}

static QRes query_ch_bidir_dijkstra(const Graph *g, Scratch *sc, int64_t s, int64_t t) {
    sc->gen += 1;
    int64_t gen = sc->gen;
    Side *f = &sc->f;
    Side *b = &sc->b;
    f->hlen = 0;
    b->hlen = 0;
    f->gen[s] = gen;
    f->dist[s] = 0;
    f->par_node[s] = -1;
    f->par_edge[s] = -1;
    b->gen[t] = gen;
    b->dist[t] = 0;
    b->par_node[t] = -1;
    b->par_edge[t] = -1;
    heap_push(f->heap, &f->hlen, s);
    heap_push(b->heap, &b->hlen, t);

    int64_t mu = INF_DIST;
    int64_t meet = -1;
    int64_t settled = 0;
    int64_t stalled = 0;
    int turn = 0;

    while (f->hlen > 0 || b->hlen > 0) {
        int64_t kf = f->hlen > 0 ? (f->heap[0] / NODE_SHIFT) : INF_DIST;
        int64_t kb = b->hlen > 0 ? (b->heap[0] / NODE_SHIFT) : INF_DIST;
        if (kf >= mu && kb >= mu) {
            break;
        }
        int do_fwd = 0;
        if (kf < mu && kb < mu) {
            do_fwd = (turn == 0);
            turn = 1 - turn;
        } else if (kf < mu) {
            do_fwd = 1;
        } else {
            do_fwd = 0;
        }

        if (do_fwd) {
            int64_t key = heap_pop(f->heap, &f->hlen);
            int64_t d = key / NODE_SHIFT;
            int64_t u = key & NODE_MASK;
            if (d >= mu || f->gen[u] != gen || d != f->dist[u]) {
                continue;
            }
            settled += 1;
            if (b->gen[u] == gen && d + b->dist[u] < mu) {
                mu = d + b->dist[u];
                meet = u;
            }
            if (is_stalled_fwd(g, f, gen, u, d)) {
                stalled += 1;
                continue;
            }
            int64_t ru = g->rank[u];
            for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
                int64_t v = g->fwd.to[e];
                if (g->rank[v] <= ru) {
                    continue;
                }
                int64_t nd = d + g->wt[e];
                if (nd < mu && (f->gen[v] != gen || nd < f->dist[v])) {
                    f->gen[v] = gen;
                    f->dist[v] = nd;
                    f->par_node[v] = u;
                    f->par_edge[v] = e;
                    heap_push(f->heap, &f->hlen, nd * NODE_SHIFT + v);
                }
            }
        } else {
            int64_t key = heap_pop(b->heap, &b->hlen);
            int64_t d = key / NODE_SHIFT;
            int64_t u = key & NODE_MASK;
            if (d >= mu || b->gen[u] != gen || d != b->dist[u]) {
                continue;
            }
            settled += 1;
            if (f->gen[u] == gen && d + f->dist[u] < mu) {
                mu = d + f->dist[u];
                meet = u;
            }
            if (is_stalled_bwd(g, b, gen, u, d)) {
                stalled += 1;
                continue;
            }
            int64_t ru = g->rank[u];
            for (int64_t e = g->bwd.head[u]; e >= 0; e = g->bwd.nxt[e]) {
                int64_t v = g->bwd.to[e];
                if (g->rank[v] <= ru) {
                    continue;
                }
                int64_t nd = d + g->wt[e];
                if (nd < mu && (b->gen[v] != gen || nd < b->dist[v])) {
                    b->gen[v] = gen;
                    b->dist[v] = nd;
                    b->par_node[v] = u;
                    b->par_edge[v] = e;
                    heap_push(b->heap, &b->hlen, nd * NODE_SHIFT + v);
                }
            }
        }
    }

    QRes res;
    res.dist = (mu < INF_DIST) ? mu : -1;
    res.settled = settled;
    res.stalled = stalled;
    res.meet = meet;
    return res;
}

static QRes query_ch_bidir_astar(const Graph *g, Scratch *sc, int64_t s, int64_t t) {
    sc->gen += 1;
    int64_t gen = sc->gen;
    Side *f = &sc->f;
    Side *b = &sc->b;
    f->hlen = 0;
    b->hlen = 0;
    f->gen[s] = gen;
    f->dist[s] = 0;
    b->gen[t] = gen;
    b->dist[t] = 0;
    int64_t h0 = manhattan_h(g, s, t);
    heap_push(f->heap, &f->hlen, h0 * NODE_SHIFT + s);
    heap_push(b->heap, &b->hlen, h0 * NODE_SHIFT + t);

    int64_t mu = INF_DIST;
    int64_t meet = -1;
    int64_t settled = 0;

    while (f->hlen > 0 || b->hlen > 0) {
        int64_t kf = f->hlen > 0 ? (f->heap[0] / NODE_SHIFT) : INF_DIST;
        int64_t kb = b->hlen > 0 ? (b->heap[0] / NODE_SHIFT) : INF_DIST;
        if (kf >= mu && kb >= mu) {
            break;
        }
        int do_fwd = (kf <= kb);

        if (do_fwd) {
            int64_t key = heap_pop(f->heap, &f->hlen);
            int64_t fk = key / NODE_SHIFT;
            int64_t u = key & NODE_MASK;
            if (fk >= mu || f->gen[u] != gen) {
                continue;
            }
            int64_t d = f->dist[u];
            if (d + manhattan_h(g, u, t) != fk) {
                continue;
            }
            settled += 1;
            if (b->gen[u] == gen && d + b->dist[u] < mu) {
                mu = d + b->dist[u];
                meet = u;
            }
            int64_t ru = g->rank[u];
            for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
                int64_t v = g->fwd.to[e];
                if (g->rank[v] <= ru) {
                    continue;
                }
                int64_t nd = d + g->wt[e];
                int64_t nf = nd + manhattan_h(g, v, t);
                if (nf < mu && (f->gen[v] != gen || nd < f->dist[v])) {
                    f->gen[v] = gen;
                    f->dist[v] = nd;
                    heap_push(f->heap, &f->hlen, nf * NODE_SHIFT + v);
                }
            }
        } else {
            int64_t key = heap_pop(b->heap, &b->hlen);
            int64_t fk = key / NODE_SHIFT;
            int64_t u = key & NODE_MASK;
            if (fk >= mu || b->gen[u] != gen) {
                continue;
            }
            int64_t d = b->dist[u];
            if (d + manhattan_h(g, s, u) != fk) {
                continue;
            }
            settled += 1;
            if (f->gen[u] == gen && d + f->dist[u] < mu) {
                mu = d + f->dist[u];
                meet = u;
            }
            int64_t ru = g->rank[u];
            for (int64_t e = g->bwd.head[u]; e >= 0; e = g->bwd.nxt[e]) {
                int64_t v = g->bwd.to[e];
                if (g->rank[v] <= ru) {
                    continue;
                }
                int64_t nd = d + g->wt[e];
                int64_t nf = nd + manhattan_h(g, s, v);
                if (nf < mu && (b->gen[v] != gen || nd < b->dist[v])) {
                    b->gen[v] = gen;
                    b->dist[v] = nd;
                    heap_push(b->heap, &b->hlen, nf * NODE_SHIFT + v);
                }
            }
        }
    }

    QRes res;
    res.dist = (mu < INF_DIST) ? mu : -1;
    res.settled = settled;
    res.stalled = 0;
    res.meet = meet;
    return res;
}

static QRes query_orig_astar(const Graph *g, Scratch *sc, int64_t s, int64_t t) {
    sc->gen += 1;
    int64_t gen = sc->gen;
    Side *f = &sc->f;
    f->hlen = 0;
    f->gen[s] = gen;
    f->dist[s] = 0;
    heap_push(f->heap, &f->hlen, manhattan_h(g, s, t) * NODE_SHIFT + s);
    int64_t settled = 0;
    int64_t ans = -1;

    while (f->hlen > 0) {
        int64_t key = heap_pop(f->heap, &f->hlen);
        int64_t fk = key / NODE_SHIFT;
        int64_t u = key & NODE_MASK;
        if (f->gen[u] != gen) {
            continue;
        }
        int64_t d = f->dist[u];
        if (d + manhattan_h(g, u, t) != fk) {
            continue;
        }
        settled += 1;
        if (u == t) {
            ans = d;
            break;
        }
        for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
            if (e >= g->orig_m) {
                continue;
            }
            int64_t v = g->fwd.to[e];
            int64_t nd = d + g->wt[e];
            if (f->gen[v] != gen || nd < f->dist[v]) {
                f->gen[v] = gen;
                f->dist[v] = nd;
                int64_t nf = nd + manhattan_h(g, v, t);
                heap_push(f->heap, &f->hlen, nf * NODE_SHIFT + v);
            }
        }
    }

    QRes res;
    res.dist = ans;
    res.settled = settled;
    res.stalled = 0;
    res.meet = t;
    return res;
}

static UnpackRes unpack_ch_path(const Graph *g, Scratch *sc, int64_t s, int64_t t, int64_t meet) {
    UnpackRes res = {0, 0};
    if (meet < 0) {
        return res;
    }
    int64_t sp = 0;

    int64_t cur = meet;
    while (cur != t && sp < UNPACK_CAP) {
        int64_t p = sc->b.par_node[cur];
        int64_t e = sc->b.par_edge[cur];
        if (p < 0 || e < 0) {
            break;
        }
        sc->unpack_u[sp] = cur;
        sc->unpack_v[sp] = p;
        sc->unpack_e[sp] = e;
        sp += 1;
        cur = p;
    }

    cur = meet;
    while (cur != s && sp < UNPACK_CAP) {
        int64_t p = sc->f.par_node[cur];
        int64_t e = sc->f.par_edge[cur];
        if (p < 0 || e < 0) {
            break;
        }
        sc->unpack_u[sp] = p;
        sc->unpack_v[sp] = cur;
        sc->unpack_e[sp] = e;
        sp += 1;
        cur = p;
    }

    while (sp > 0) {
        sp -= 1;
        int64_t u = sc->unpack_u[sp];
        int64_t v = sc->unpack_v[sp];
        int64_t e = sc->unpack_e[sp];
        int64_t mid = g->mid[e];
        if (mid < 0) {
            res.hops += 1;
            res.weight_sum += g->wt[e];
        } else {
            int64_t e2 = find_fwd_edge(g, mid, v);
            int64_t e1 = find_fwd_edge(g, u, mid);
            if (e2 >= 0 && sp < UNPACK_CAP) {
                sc->unpack_u[sp] = mid;
                sc->unpack_v[sp] = v;
                sc->unpack_e[sp] = e2;
                sp += 1;
            }
            if (e1 >= 0 && sp < UNPACK_CAP) {
                sc->unpack_u[sp] = u;
                sc->unpack_v[sp] = mid;
                sc->unpack_e[sp] = e1;
                sp += 1;
            }
        }
    }
    return res;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; ++i) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    Graph *g = (Graph *)calloc(1, sizeof(Graph));
    Scratch *sc = (Scratch *)calloc(1, sizeof(Scratch));
    if (!g || !sc) {
        free(g);
        free(sc);
        return 1;
    }

    build_road_grid(g, 13374209LL);
    ch_preprocess(g, sc);

    int64_t n_queries = QUERIES_PER_SCALE * scale;
    int64_t verified = 0;
    int64_t agree_ch = 0;
    int64_t agree_astar = 0;
    int64_t agree_unpack = 0;
    int64_t sum_dist = 0;
    int64_t sum_hops = 0;
    int64_t ch_dijk_settled = 0;
    int64_t ch_dijk_stalled = 0;
    int64_t ch_astar_settled = 0;
    int64_t gt_astar_settled = 0;

    uint64_t h = FNV64_OFF;
    h = fnv64_i64(h, g->orig_m);
    h = fnv64_i64(h, g->shortcuts);

    int64_t qrng = 987654321LL;
    for (int64_t q = 0; q < n_queries; ++q) {
        qrng = lcg_next(qrng);
        int64_t s = qrng % N_NODES;
        qrng = lcg_next(qrng);
        int64_t t = qrng % N_NODES;
        if (t == s) {
            t = (s + 137) % N_NODES;
        }

        QRes rd = query_ch_bidir_dijkstra(g, sc, s, t);
        UnpackRes up = {0, 0};
        if ((q % VERIFY_STRIDE) == 0) {
            up = unpack_ch_path(g, sc, s, t, rd.meet);
        }
        QRes ra = query_ch_bidir_astar(g, sc, s, t);

        ch_dijk_settled += rd.settled;
        ch_dijk_stalled += rd.stalled;
        ch_astar_settled += ra.settled;
        sum_dist += rd.dist;
        if (rd.dist == ra.dist && rd.dist >= 0) {
            agree_astar += 1;
        }

        h = fnv64_i64(h, rd.dist);
        h = fnv64_i64(h, ra.dist);
        h = fnv64_i64(h, rd.settled);
        h = fnv64_i64(h, ra.settled);

        if ((q % VERIFY_STRIDE) == 0) {
            QRes rg = query_orig_astar(g, sc, s, t);
            verified += 1;
            gt_astar_settled += rg.settled;
            sum_hops += up.hops;
            if (rd.dist == rg.dist) {
                agree_ch += 1;
            }
            if (up.weight_sum == rd.dist && up.hops > 0) {
                agree_unpack += 1;
            }
            h = fnv64_i64(h, rg.dist);
            h = fnv64_i64(h, up.hops);
            h = fnv64_i64(h, up.weight_sum);
        }
    }

    h = fnv64_i64(h, agree_ch);
    h = fnv64_i64(h, agree_astar);
    h = fnv64_i64(h, agree_unpack);
    h = fnv64_i64(h, sum_dist);
    h = fnv64_i64(h, sum_hops);

    printf(
        "graph_a_star_contraction_hier scale=%lld nodes=%d orig_edges=%lld shortcuts=%lld\n"
        "queries=%lld verified=%lld agree_ch=%lld agree_astar=%lld agree_unpack=%lld\n"
        "sum_dist=%lld sum_hops=%lld ch_dijk_settled=%lld ch_dijk_stalled=%lld "
        "ch_astar_settled=%lld gt_astar_settled=%lld fnv64=%016llx\n",
        (long long)scale,
        N_NODES,
        (long long)g->orig_m,
        (long long)g->shortcuts,
        (long long)n_queries,
        (long long)verified,
        (long long)agree_ch,
        (long long)agree_astar,
        (long long)agree_unpack,
        (long long)sum_dist,
        (long long)sum_hops,
        (long long)ch_dijk_settled,
        (long long)ch_dijk_stalled,
        (long long)ch_astar_settled,
        (long long)gt_astar_settled,
        (unsigned long long)h
    );

    free(g);
    free(sc);
    return 0;
}
