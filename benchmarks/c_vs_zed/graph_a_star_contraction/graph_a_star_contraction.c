/*
 * Contraction Hierarchies Preprocessing & Bidirectional Dijkstra/A* Benchmark (C99).
 *
 * Generates deterministic 17x17 directed multi-tier planar road networks with an exact integer
 * octile norm (6*L_inf + 4*L_1), runs Contraction Hierarchies preprocessing (lazy edge-difference
 * priority queue, bounded witness Dijkstra, shortcut insertion/relaxation), and verifies both
 * CH Bidirectional Dijkstra (with stall-on-demand) and CH Bidirectional A* against ground-truth
 * unidirectional Dijkstra on original edges with a 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_W = 17,
    GRID_H = 17,
    N_NODES = 289,
    MAX_EDGES = 12288,
    HEAP_CAP = 8192,
    QUERIES_PER_INST = 32,
    INSTS_PER_SCALE = 2,
    WITNESS_SETTLE_LIMIT = 64,
    PRIO_BIAS = 100000,
    NODE_SHIFT = 1024,
    NODE_MASK = 1023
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
    int64_t rank[N_NODES];
    int64_t c_nbrs[N_NODES];
    int64_t level[N_NODES];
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

static int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int64_t abs_i(int64_t x) {
    return x < 0 ? -x : x;
}

static int64_t octile_norm(const Graph *g, int64_t u, int64_t v) {
    int64_t dx = abs_i(g->xy[u * 2] - g->xy[v * 2]);
    int64_t dy = abs_i(g->xy[u * 2 + 1] - g->xy[v * 2 + 1]);
    int64_t mx = dx >= dy ? dx : dy;
    int64_t mn = dx < dy ? dx : dy;
    return mx * 10 + mn * 4;
}

static uint64_t fnv_u8(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV64_PRIME;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t x = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h = fnv_u8(h, (uint8_t)(x & 0xffU));
        x >>= 8;
    }
    return h;
}

static int64_t heap_push(int64_t *heap, int64_t hlen, int64_t key) {
    if (hlen >= HEAP_CAP) {
        return hlen;
    }
    int64_t i = hlen;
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
    return hlen + 1;
}

static int64_t heap_pop(int64_t *heap, int64_t hlen, int64_t *out_key) {
    *out_key = heap[0];
    int64_t nlen = hlen - 1;
    if (nlen <= 0) {
        return 0;
    }
    heap[0] = heap[nlen];
    int64_t i = 0;
    while (1) {
        int64_t l = i * 2 + 1;
        if (l >= nlen) {
            break;
        }
        int64_t r = l + 1;
        int64_t sm = (r < nlen && heap[r] < heap[l]) ? r : l;
        if (heap[i] <= heap[sm]) {
            break;
        }
        int64_t tmp = heap[i];
        heap[i] = heap[sm];
        heap[sm] = tmp;
        i = sm;
    }
    return nlen;
}

static int add_or_relax_edge(Graph *g, int64_t u, int64_t v, int64_t w) {
    for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
        if (g->fwd.to[e] == v) {
            if (w < g->wt[e]) {
                g->wt[e] = w;
            }
            return 0;
        }
    }
    if (g->m >= MAX_EDGES) {
        return 0;
    }
    int64_t e = g->m++;
    g->fwd.to[e] = v;
    g->fwd.nxt[e] = g->fwd.head[u];
    g->fwd.head[u] = e;
    g->bwd.to[e] = u;
    g->bwd.nxt[e] = g->bwd.head[v];
    g->bwd.head[v] = e;
    g->wt[e] = w;
    return 1;
}

static int64_t road_tier(int64_t r, int64_t c, int64_t rng) {
    if ((r % 5) == 2 || (c % 5) == 2) {
        return 10;
    }
    if ((r % 3) == 0 || (c % 3) == 0) {
        return 13;
    }
    return ((rng & 1) == 0) ? 18 : 22;
}

static void build_graph(Graph *g, int64_t inst) {
    g->m = 0;
    g->orig_m = 0;
    g->shortcuts = 0;
    for (int64_t i = 0; i < N_NODES; i++) {
        g->fwd.head[i] = -1;
        g->bwd.head[i] = -1;
        g->rank[i] = -1;
        g->c_nbrs[i] = 0;
        g->level[i] = 0;
    }
    int64_t rng = 1357913LL + inst * 98764321LL;
    for (int64_t r = 0; r < GRID_H; r++) {
        for (int64_t c = 0; c < GRID_W; c++) {
            int64_t u = r * GRID_W + c;
            rng = lcg_next(rng);
            int64_t jx = rng % 320;
            rng = lcg_next(rng);
            int64_t jy = rng % 320;
            g->xy[u * 2] = c * 1000 + jx;
            g->xy[u * 2 + 1] = r * 1000 + jy;
        }
    }
    for (int64_t r = 0; r < GRID_H; r++) {
        for (int64_t c = 0; c < GRID_W; c++) {
            int64_t u = r * GRID_W + c;
            if (c + 1 < GRID_W) {
                int64_t v = u + 1;
                rng = lcg_next(rng);
                int64_t tier = road_tier(r, c, rng);
                int64_t base = octile_norm(g, u, v);
                rng = lcg_next(rng);
                int64_t wf = (base * tier) / 10 + (rng % 120) + 1;
                rng = lcg_next(rng);
                int64_t wb = (base * tier) / 10 + (rng % 120) + 1;
                rng = lcg_next(rng);
                int64_t ow = (tier > 10 && (rng % 17) == 0) ? 1 : 0;
                add_or_relax_edge(g, u, v, wf);
                if (!ow) {
                    add_or_relax_edge(g, v, u, wb);
                }
            }
            if (r + 1 < GRID_H) {
                int64_t v = u + GRID_W;
                rng = lcg_next(rng);
                int64_t tier = road_tier(r, c, rng);
                int64_t base = octile_norm(g, u, v);
                rng = lcg_next(rng);
                int64_t wf = (base * tier) / 10 + (rng % 120) + 1;
                rng = lcg_next(rng);
                int64_t wb = (base * tier) / 10 + (rng % 120) + 1;
                rng = lcg_next(rng);
                int64_t ow = (tier > 10 && (rng % 17) == 1) ? 1 : 0;
                if (!ow) {
                    add_or_relax_edge(g, u, v, wf);
                }
                add_or_relax_edge(g, v, u, wb);
            }
            if (r + 1 < GRID_H && c + 1 < GRID_W) {
                rng = lcg_next(rng);
                int64_t kind = rng % 5;
                if (kind == 0) {
                    int64_t v = u + GRID_W + 1;
                    int64_t base = octile_norm(g, u, v);
                    rng = lcg_next(rng);
                    int64_t wf = (base * 14) / 10 + (rng % 90) + 1;
                    add_or_relax_edge(g, u, v, wf);
                    rng = lcg_next(rng);
                    if ((rng & 1) == 0) {
                        int64_t wb = (base * 14) / 10 + (rng % 90) + 1;
                        add_or_relax_edge(g, v, u, wb);
                    }
                } else if (kind == 1) {
                    int64_t a = u + 1;
                    int64_t b = u + GRID_W;
                    int64_t base = octile_norm(g, a, b);
                    rng = lcg_next(rng);
                    int64_t wf = (base * 14) / 10 + (rng % 90) + 1;
                    add_or_relax_edge(g, a, b, wf);
                    rng = lcg_next(rng);
                    if ((rng & 1) == 0) {
                        int64_t wb = (base * 14) / 10 + (rng % 90) + 1;
                        add_or_relax_edge(g, b, a, wb);
                    }
                }
            }
            if ((r % 5) == 2 && c + 3 < GRID_W && (c % 3) == 0) {
                int64_t v = u + 3;
                int64_t base = octile_norm(g, u, v);
                rng = lcg_next(rng);
                int64_t wf = base + (rng % 40) + 1;
                rng = lcg_next(rng);
                int64_t wb = base + (rng % 40) + 1;
                add_or_relax_edge(g, u, v, wf);
                add_or_relax_edge(g, v, u, wb);
            }
            if ((c % 5) == 2 && r + 3 < GRID_H && (r % 3) == 0) {
                int64_t v = u + 3 * GRID_W;
                int64_t base = octile_norm(g, u, v);
                rng = lcg_next(rng);
                int64_t wf = base + (rng % 40) + 1;
                rng = lcg_next(rng);
                int64_t wb = base + (rng % 40) + 1;
                add_or_relax_edge(g, u, v, wf);
                add_or_relax_edge(g, v, u, wb);
            }
        }
    }
    g->orig_m = g->m;
}

static void witness_search(const Graph *g, Scratch *sc, int64_t src, int64_t avoid_v, int64_t max_d) {
    sc->gen++;
    int64_t cg = sc->gen;
    sc->f.gen[src] = cg;
    sc->f.dist[src] = 0;
    int64_t hlen = heap_push(sc->f.heap, 0, src);
    int64_t settled = 0;
    while (hlen > 0 && settled < WITNESS_SETTLE_LIMIT) {
        int64_t key = 0;
        hlen = heap_pop(sc->f.heap, hlen, &key);
        int64_t d = key / NODE_SHIFT;
        int64_t u = key & NODE_MASK;
        if (sc->f.gen[u] != cg || d > sc->f.dist[u]) {
            continue;
        }
        if (d > max_d) {
            break;
        }
        settled++;
        for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
            int64_t w = g->fwd.to[e];
            if (w == avoid_v || g->rank[w] >= 0) {
                continue;
            }
            int64_t nd = d + g->wt[e];
            if (nd <= max_d && (sc->f.gen[w] != cg || nd < sc->f.dist[w])) {
                sc->f.gen[w] = cg;
                sc->f.dist[w] = nd;
                hlen = heap_push(sc->f.heap, hlen, nd * NODE_SHIFT + w);
            }
        }
    }
}

static int64_t eval_node(Graph *g, Scratch *sc, int64_t v, int do_insert) {
    int64_t in_deg = 0;
    int64_t out_deg = 0;
    int64_t max_out_w = 0;
    for (int64_t e = g->bwd.head[v]; e >= 0; e = g->bwd.nxt[e]) {
        int64_t u = g->bwd.to[e];
        if (u != v && g->rank[u] < 0) {
            in_deg++;
        }
    }
    for (int64_t e = g->fwd.head[v]; e >= 0; e = g->fwd.nxt[e]) {
        int64_t w = g->fwd.to[e];
        if (w != v && g->rank[w] < 0) {
            out_deg++;
            if (g->wt[e] > max_out_w) {
                max_out_w = g->wt[e];
            }
        }
    }
    int64_t sc_needed = 0;
    if (in_deg > 0 && out_deg > 0) {
        for (int64_t ei = g->bwd.head[v]; ei >= 0; ei = g->bwd.nxt[ei]) {
            int64_t u = g->bwd.to[ei];
            if (u == v || g->rank[u] >= 0) {
                continue;
            }
            int64_t w_uv = g->wt[ei];
            witness_search(g, sc, u, v, w_uv + max_out_w);
            int64_t cg = sc->gen;
            for (int64_t eo = g->fwd.head[v]; eo >= 0; eo = g->fwd.nxt[eo]) {
                int64_t w = g->fwd.to[eo];
                if (w == v || w == u || g->rank[w] >= 0) {
                    continue;
                }
                int64_t via = w_uv + g->wt[eo];
                int witnessed = (sc->f.gen[w] == cg && sc->f.dist[w] <= via);
                if (!witnessed) {
                    sc_needed++;
                    if (do_insert) {
                        int added = add_or_relax_edge(g, u, w, via);
                        if (added) {
                            g->shortcuts++;
                        }
                    }
                }
            }
        }
    }
    int64_t ed = sc_needed - in_deg - out_deg;
    return ed * 4 + g->c_nbrs[v] * 2 + g->level[v] * 3 + PRIO_BIAS;
}

static void contract_graph(Graph *g, Scratch *sc) {
    int64_t ch_heap[HEAP_CAP];
    int64_t hlen = 0;
    for (int64_t v = 0; v < N_NODES; v++) {
        int64_t prio = eval_node(g, sc, v, 0);
        hlen = heap_push(ch_heap, hlen, prio * NODE_SHIFT + v);
    }
    int64_t cur_rank = 0;
    while (hlen > 0) {
        int64_t key = 0;
        hlen = heap_pop(ch_heap, hlen, &key);
        int64_t v = key & NODE_MASK;
        if (g->rank[v] >= 0) {
            continue;
        }
        int64_t np = eval_node(g, sc, v, 0);
        if (hlen > 0 && np > (ch_heap[0] / NODE_SHIFT)) {
            hlen = heap_push(ch_heap, hlen, np * NODE_SHIFT + v);
            continue;
        }
        eval_node(g, sc, v, 1);
        g->rank[v] = cur_rank++;
        int64_t nl = g->level[v] + 1;
        for (int64_t e = g->fwd.head[v]; e >= 0; e = g->fwd.nxt[e]) {
            int64_t w = g->fwd.to[e];
            if (g->rank[w] < 0) {
                g->c_nbrs[w]++;
                if (nl > g->level[w]) {
                    g->level[w] = nl;
                }
            }
        }
        for (int64_t e = g->bwd.head[v]; e >= 0; e = g->bwd.nxt[e]) {
            int64_t u = g->bwd.to[e];
            if (g->rank[u] < 0) {
                g->c_nbrs[u]++;
                if (nl > g->level[u]) {
                    g->level[u] = nl;
                }
            }
        }
    }
}

typedef struct {
    int64_t dist;
    int64_t settled;
} QueryRes;

static QueryRes query_dijkstra(const Graph *g, Scratch *sc, int64_t s, int64_t t) {
    sc->gen++;
    int64_t cg = sc->gen;
    sc->f.gen[s] = cg;
    sc->f.dist[s] = 0;
    int64_t hlen = heap_push(sc->f.heap, 0, s);
    int64_t settled = 0;
    while (hlen > 0) {
        int64_t key = 0;
        hlen = heap_pop(sc->f.heap, hlen, &key);
        int64_t d = key / NODE_SHIFT;
        int64_t u = key & NODE_MASK;
        if (sc->f.gen[u] != cg || d > sc->f.dist[u]) {
            continue;
        }
        settled++;
        if (u == t) {
            QueryRes r = {d, settled};
            return r;
        }
        for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
            if (e >= g->orig_m) {
                continue;
            }
            int64_t w = g->fwd.to[e];
            int64_t nd = d + g->wt[e];
            if (sc->f.gen[w] != cg || nd < sc->f.dist[w]) {
                sc->f.gen[w] = cg;
                sc->f.dist[w] = nd;
                hlen = heap_push(sc->f.heap, hlen, nd * NODE_SHIFT + w);
            }
        }
    }
    QueryRes r = {-1, settled};
    return r;
}

static int is_stalled(const Graph *g, const Side *side, int64_t cg, int64_t u, int64_t d, int is_fwd) {
    const Adj *rev = is_fwd ? &g->bwd : &g->fwd;
    int64_t ru = g->rank[u];
    for (int64_t e = rev->head[u]; e >= 0; e = rev->nxt[e]) {
        int64_t v = rev->to[e];
        if (g->rank[v] > ru && side->gen[v] == cg && side->dist[v] + g->wt[e] < d) {
            return 1;
        }
    }
    return 0;
}

static QueryRes query_ch_bidir(const Graph *g, Scratch *sc, int64_t s, int64_t t, int use_astar) {
    if (s == t) {
        QueryRes r = {0, 1};
        return r;
    }
    sc->gen++;
    int64_t cg = sc->gen;
    sc->f.gen[s] = cg;
    sc->f.dist[s] = 0;
    sc->b.gen[t] = cg;
    sc->b.dist[t] = 0;
    int64_t hf0 = use_astar ? octile_norm(g, s, t) : 0;
    int64_t hb0 = use_astar ? octile_norm(g, s, t) : 0;
    int64_t f_hlen = heap_push(sc->f.heap, 0, hf0 * NODE_SHIFT + s);
    int64_t b_hlen = heap_push(sc->b.heap, 0, hb0 * NODE_SHIFT + t);
    int64_t mu = INF_DIST;
    int64_t settled = 0;
    int turn = 0;
    while (f_hlen > 0 || b_hlen > 0) {
        int f_ok = f_hlen > 0 && (sc->f.heap[0] / NODE_SHIFT) < mu;
        int b_ok = b_hlen > 0 && (sc->b.heap[0] / NODE_SHIFT) < mu;
        if (!f_ok && !b_ok) {
            break;
        }
        int do_fwd = (turn == 0) ? (f_ok ? 1 : 0) : (b_ok ? 0 : 1);
        turn = 1 - turn;
        if (do_fwd) {
            int64_t key = 0;
            f_hlen = heap_pop(sc->f.heap, f_hlen, &key);
            int64_t u = key & NODE_MASK;
            int64_t kpri = key / NODE_SHIFT;
            int64_t d = sc->f.dist[u];
            int64_t h = use_astar ? octile_norm(g, u, t) : 0;
            if (sc->f.gen[u] != cg || kpri != d + h) {
                continue;
            }
            if (kpri >= mu) {
                continue;
            }
            settled++;
            if (sc->b.gen[u] == cg && d + sc->b.dist[u] < mu) {
                mu = d + sc->b.dist[u];
            }
            if (is_stalled(g, &sc->f, cg, u, d, 1)) {
                continue;
            }
            int64_t ru = g->rank[u];
            for (int64_t e = g->fwd.head[u]; e >= 0; e = g->fwd.nxt[e]) {
                int64_t w = g->fwd.to[e];
                if (g->rank[w] <= ru) {
                    continue;
                }
                int64_t nd = d + g->wt[e];
                if (nd < mu && (sc->f.gen[w] != cg || nd < sc->f.dist[w])) {
                    sc->f.gen[w] = cg;
                    sc->f.dist[w] = nd;
                    int64_t pri = nd + (use_astar ? octile_norm(g, w, t) : 0);
                    f_hlen = heap_push(sc->f.heap, f_hlen, pri * NODE_SHIFT + w);
                }
            }
        } else {
            int64_t key = 0;
            b_hlen = heap_pop(sc->b.heap, b_hlen, &key);
            int64_t u = key & NODE_MASK;
            int64_t kpri = key / NODE_SHIFT;
            int64_t d = sc->b.dist[u];
            int64_t h = use_astar ? octile_norm(g, s, u) : 0;
            if (sc->b.gen[u] != cg || kpri != d + h) {
                continue;
            }
            if (kpri >= mu) {
                continue;
            }
            settled++;
            if (sc->f.gen[u] == cg && d + sc->f.dist[u] < mu) {
                mu = d + sc->f.dist[u];
            }
            if (is_stalled(g, &sc->b, cg, u, d, 0)) {
                continue;
            }
            int64_t ru = g->rank[u];
            for (int64_t e = g->bwd.head[u]; e >= 0; e = g->bwd.nxt[e]) {
                int64_t w = g->bwd.to[e];
                if (g->rank[w] <= ru) {
                    continue;
                }
                int64_t nd = d + g->wt[e];
                if (nd < mu && (sc->b.gen[w] != cg || nd < sc->b.dist[w])) {
                    sc->b.gen[w] = cg;
                    sc->b.dist[w] = nd;
                    int64_t pri = nd + (use_astar ? octile_norm(g, s, w) : 0);
                    b_hlen = heap_push(sc->b.heap, b_hlen, pri * NODE_SHIFT + w);
                }
            }
        }
    }
    QueryRes r = {mu < INF_DIST ? mu : -1, settled};
    return r;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    Graph *g = (Graph *)calloc(1, sizeof(Graph));
    Scratch *sc = (Scratch *)calloc(1, sizeof(Scratch));
    if (!g || !sc) {
        free(g);
        free(sc);
        return 1;
    }
    int64_t total_orig = 0;
    int64_t total_sc = 0;
    int64_t total_q = 0;
    int64_t agree_ch = 0;
    int64_t agree_astar = 0;
    int64_t sum_dist = 0;
    int64_t dijk_settled = 0;
    int64_t ch_settled = 0;
    int64_t astar_settled = 0;
    uint64_t fnv = FNV64_OFF;

    for (int64_t inst = 0; inst < n_inst; inst++) {
        build_graph(g, inst);
        contract_graph(g, sc);
        total_orig += g->orig_m;
        total_sc += g->shortcuts;
        fnv = fnv_i64(fnv, g->orig_m);
        fnv = fnv_i64(fnv, g->shortcuts);

        int64_t qrng = 7654321LL + inst * 12345679LL;
        for (int64_t q = 0; q < QUERIES_PER_INST; q++) {
            qrng = lcg_next(qrng);
            int64_t s = qrng % N_NODES;
            qrng = lcg_next(qrng);
            int64_t t = qrng % N_NODES;
            QueryRes rd = query_dijkstra(g, sc, s, t);
            QueryRes rc = query_ch_bidir(g, sc, s, t, 0);
            QueryRes ra = query_ch_bidir(g, sc, s, t, 1);
            total_q++;
            if (rd.dist == rc.dist) {
                agree_ch++;
            }
            if (rd.dist == ra.dist) {
                agree_astar++;
            }
            if (rd.dist >= 0) {
                sum_dist += rd.dist;
            }
            dijk_settled += rd.settled;
            ch_settled += rc.settled;
            astar_settled += ra.settled;
            fnv = fnv_i64(fnv, s);
            fnv = fnv_i64(fnv, t);
            fnv = fnv_i64(fnv, rd.dist);
            fnv = fnv_i64(fnv, rc.dist);
            fnv = fnv_i64(fnv, ra.dist);
            fnv = fnv_i64(fnv, rc.settled);
            fnv = fnv_i64(fnv, ra.settled);
        }
    }
    fnv = fnv_i64(fnv, agree_ch);
    fnv = fnv_i64(fnv, agree_astar);
    fnv = fnv_i64(fnv, sum_dist);

    static const char HEX[] = "0123456789abcdef";
    char hex_buf[17];
    for (int i = 0; i < 16; i++) {
        hex_buf[15 - i] = HEX[(fnv >> (i * 4)) & 0xfU];
    }
    hex_buf[16] = '\0';

    printf("graph_a_star_contraction scale=%lld instances=%lld nodes=%d orig_edges=%lld shortcuts=%lld\n",
           (long long)scale, (long long)n_inst, N_NODES, (long long)total_orig, (long long)total_sc);
    printf("queries=%lld agree_ch=%lld agree_astar=%lld sum_dist=%lld dijk_settled=%lld ch_settled=%lld "
           "astar_settled=%lld fnv64=%s\n",
           (long long)total_q, (long long)agree_ch, (long long)agree_astar, (long long)sum_dist,
           (long long)dijk_settled, (long long)ch_settled, (long long)astar_settled, hex_buf);

    free(g);
    free(sc);
    return 0;
}
