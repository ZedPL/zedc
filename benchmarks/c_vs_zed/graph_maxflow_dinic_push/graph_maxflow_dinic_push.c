/*
 * Deterministic Dinic Level-Graph + Blocking-Flow Push Maximum Flow Benchmark
 * on Layered Sparse Residual Networks with Incremental Capacity Boost and
 * Residual Min-Cut / Flow-Conservation Verification (C99 Reference).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    LAYERS = 16,
    WIDTH = 32,
    NUM_V = 2 + LAYERS * WIDTH,
    SRC_NODE = 0,
    SNK_NODE = NUM_V - 1,
    INSTS_PER_SCALE = 8
};

static const int64_t FLOW_INF = 1000000000000LL;
static const int64_t M32 = 4294967295LL;
static const int64_t FNV_HI0 = 3421674724LL;
static const int64_t FNV_LO0 = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t cap_alloc;
    int64_t *head;
    int64_t *to;
    int64_t *nxt;
    int64_t *cap;
    int64_t *orig_cap;
} Graph;

typedef struct {
    int64_t flow;
    int64_t phases;
    int64_t pushes;
    int64_t bfs_visits;
} DinicStats;

typedef struct {
    int64_t ok;
    int64_t cut_cap;
    int64_t cut_edges;
    int64_t s_nodes;
} CutVerify;

static int64_t min_i64(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv_i64(U64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        int64_t b = ((uint64_t)v >> (k * 8)) & 255ULL;
        int64_t x = h.lo ^ b;
        int64_t p = x * 435LL;
        h.hi = (h.hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        h.lo = p & M32;
    }
    return h;
}

static int64_t parse_scale(const char *s) {
    if (!s || !*s) return 1;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 1000000) return 1;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 1;
}

static void graph_init(Graph *g, int64_t n, int64_t max_arcs) {
    g->n = n;
    g->m = 0;
    g->cap_alloc = max_arcs;
    g->head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    g->to = (int64_t *)malloc((size_t)max_arcs * sizeof(int64_t));
    g->nxt = (int64_t *)malloc((size_t)max_arcs * sizeof(int64_t));
    g->cap = (int64_t *)malloc((size_t)max_arcs * sizeof(int64_t));
    g->orig_cap = (int64_t *)malloc((size_t)max_arcs * sizeof(int64_t));
    if (!g->head || !g->to || !g->nxt || !g->cap || !g->orig_cap) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    for (int64_t i = 0; i < n; i++) g->head[i] = -1;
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

static int64_t build_layered_network(Graph *g, int64_t seed) {
    int64_t rng = seed;
    for (int64_t i = 0; i < WIDTH; i++) {
        rng = lcg_next(rng);
        add_edge(g, SRC_NODE, 1 + i, 400 + (rng % 1024));
    }
    for (int64_t l = 0; l < LAYERS; l++) {
        int64_t base = 1 + l * WIDTH;
        int64_t is_bottle = (l == 4 || l == 10);
        for (int64_t i = 0; i < WIDTH; i++) {
            int64_t u = base + i;
            if (l + 1 < LAYERS) {
                int64_t nbase = base + WIDTH;
                int64_t t0 = nbase + i;
                int64_t t1 = nbase + ((i + 1) % WIDTH);
                int64_t t2 = nbase + ((i + WIDTH - 1) % WIDTH);
                rng = lcg_next(rng);
                int64_t c0 = is_bottle ? (25 + (rng % 256)) : (80 + (rng % 512));
                add_edge(g, u, t0, c0);
                rng = lcg_next(rng);
                int64_t c1 = is_bottle ? (25 + (rng % 256)) : (80 + (rng % 512));
                add_edge(g, u, t1, c1);
                rng = lcg_next(rng);
                int64_t c2 = is_bottle ? (25 + (rng % 256)) : (80 + (rng % 512));
                add_edge(g, u, t2, c2);
                rng = lcg_next(rng);
                int64_t tj = nbase + (rng % WIDTH);
                rng = lcg_next(rng);
                int64_t cj = is_bottle ? (25 + (rng % 256)) : (80 + (rng % 512));
                add_edge(g, u, tj, cj);
            }
            if (l + 2 < LAYERS && ((i + l) % 2 == 0)) {
                rng = lcg_next(rng);
                int64_t s_off = (i + 5 + (rng % 7)) % WIDTH;
                rng = lcg_next(rng);
                add_edge(g, u, base + 2 * WIDTH + s_off, 40 + (rng % 256));
            }
            if ((i + l) % 3 == 0) {
                rng = lcg_next(rng);
                int64_t x_off = (i + 1 + (rng % 5)) % WIDTH;
                rng = lcg_next(rng);
                add_edge(g, u, base + x_off, 30 + (rng % 128));
            }
        }
    }
    int64_t last_base = 1 + (LAYERS - 1) * WIDTH;
    for (int64_t i = 0; i < WIDTH; i++) {
        rng = lcg_next(rng);
        add_edge(g, last_base + i, SNK_NODE, 400 + (rng % 1024));
    }
    return rng;
}

static int64_t dinic_bfs(const Graph *g, int64_t *level, int64_t *queue, int64_t *visits_out) {
    for (int64_t i = 0; i < g->n; i++) level[i] = -1;
    level[SRC_NODE] = 0;
    queue[0] = SRC_NODE;
    int64_t qh = 0;
    int64_t qt = 1;
    int64_t visits = 1;
    while (qh < qt) {
        int64_t u = queue[qh++];
        int64_t lu = level[u];
        int64_t e = g->head[u];
        while (e != -1) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && level[v] < 0) {
                level[v] = lu + 1;
                queue[qt++] = v;
                visits++;
            }
            e = g->nxt[e];
        }
    }
    *visits_out += visits;
    return level[SNK_NODE] >= 0 ? 1 : 0;
}

static void dinic_blocking_flow(
    Graph *g,
    int64_t *level,
    int64_t *cur,
    int64_t *stk_u,
    int64_t *stk_e,
    int64_t *stk_lim,
    DinicStats *st
) {
    for (int64_t i = 0; i < g->n; i++) cur[i] = g->head[i];
    while (cur[SRC_NODE] != -1) {
        stk_u[0] = SRC_NODE;
        stk_e[0] = -1;
        stk_lim[0] = FLOW_INF;
        int64_t sp = 1;
        while (sp > 0) {
            int64_t top = sp - 1;
            int64_t u = stk_u[top];
            int64_t lim = stk_lim[top];
            if (u == SNK_NODE) {
                int64_t pushed = lim;
                int64_t first_sat = top;
                for (int64_t k = 1; k <= top; k++) {
                    int64_t pe = stk_e[k];
                    int64_t nc = g->cap[pe] - pushed;
                    g->cap[pe] = nc;
                    g->cap[pe ^ 1] += pushed;
                    stk_lim[k] -= pushed;
                    if (nc == 0 && first_sat == top) first_sat = k;
                }
                st->flow += pushed;
                st->pushes += 1;
                sp = first_sat;
            } else {
                int64_t lu = level[u];
                int64_t e = cur[u];
                while (e != -1) {
                    int64_t v = g->to[e];
                    if (g->cap[e] > 0 && level[v] == lu + 1) break;
                    e = g->nxt[e];
                }
                cur[u] = e;
                if (e != -1) {
                    int64_t v = g->to[e];
                    stk_u[sp] = v;
                    stk_e[sp] = e;
                    stk_lim[sp] = min_i64(lim, g->cap[e]);
                    sp++;
                } else {
                    level[u] = -1;
                    sp--;
                    if (sp > 0) {
                        int64_t pu = stk_u[sp - 1];
                        int64_t pe = cur[pu];
                        if (pe != -1) cur[pu] = g->nxt[pe];
                    }
                }
            }
        }
    }
}

static void solve_dinic(
    Graph *g,
    int64_t *level,
    int64_t *queue,
    int64_t *cur,
    int64_t *stk_u,
    int64_t *stk_e,
    int64_t *stk_lim,
    DinicStats *st
) {
    while (dinic_bfs(g, level, queue, &st->bfs_visits)) {
        st->phases += 1;
        dinic_blocking_flow(g, level, cur, stk_u, stk_e, stk_lim, st);
    }
}

static int64_t boost_saturated_edges(Graph *g, int64_t inst, int64_t rng, int64_t *boosted_out) {
    int64_t boosted = 0;
    for (int64_t k = 0; k < g->m / 2; k++) {
        int64_t e = k * 2;
        if (g->cap[e] == 0 && ((k + inst) % 3 == 0)) {
            rng = lcg_next(rng);
            int64_t add_c = 40 + (rng % 160);
            g->cap[e] += add_c;
            g->orig_cap[e] += add_c;
            boosted++;
        }
    }
    *boosted_out += boosted;
    return rng;
}

static CutVerify verify_maxflow_mincut(
    const Graph *g,
    int64_t total_flow,
    int64_t *vis,
    int64_t *queue,
    int64_t *net_flow
) {
    for (int64_t i = 0; i < g->n; i++) {
        vis[i] = 0;
        net_flow[i] = 0;
    }
    vis[SRC_NODE] = 1;
    queue[0] = SRC_NODE;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = queue[qh++];
        int64_t e = g->head[u];
        while (e != -1) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && vis[v] == 0) {
                vis[v] = 1;
                queue[qt++] = v;
            }
            e = g->nxt[e];
        }
    }

    int64_t cut_cap = 0;
    int64_t cut_edges = 0;
    for (int64_t k = 0; k < g->m / 2; k++) {
        int64_t e = k * 2;
        int64_t u = g->to[e + 1];
        int64_t v = g->to[e];
        int64_t used = g->orig_cap[e] - g->cap[e];
        net_flow[u] += used;
        net_flow[v] -= used;
        if (vis[u] == 1 && vis[v] == 0) {
            cut_cap += g->orig_cap[e];
            cut_edges++;
        }
    }

    int64_t cons_ok = 1;
    for (int64_t i = 1; i < g->n - 1; i++) {
        if (net_flow[i] != 0) cons_ok = 0;
    }
    int64_t ok = (vis[SNK_NODE] == 0 && cut_cap == total_flow &&
                  net_flow[SRC_NODE] == total_flow &&
                  net_flow[SNK_NODE] == -total_flow && cons_ok)
                     ? 1
                     : 0;
    CutVerify cv = {ok, cut_cap, cut_edges, qt};
    return cv;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int64_t num_insts = INSTS_PER_SCALE * scale;

    int64_t level[NUM_V];
    int64_t queue[NUM_V];
    int64_t cur[NUM_V];
    int64_t stk_u[NUM_V + 2];
    int64_t stk_e[NUM_V + 2];
    int64_t stk_lim[NUM_V + 2];
    int64_t net_flow[NUM_V];

    int64_t sum_f1 = 0;
    int64_t sum_f2 = 0;
    int64_t sum_phases = 0;
    int64_t sum_pushes = 0;
    int64_t sum_bfs = 0;
    int64_t sum_boosted = 0;
    int64_t sum_cut_edges = 0;
    int64_t sum_s_nodes = 0;
    int64_t ok_count = 0;
    int64_t total_arcs = 0;
    U64 h = {FNV_HI0, FNV_LO0};

    int64_t rng = 918273645LL;
    for (int64_t inst = 0; inst < num_insts; inst++) {
        Graph g;
        graph_init(&g, NUM_V, 8192);
        rng = build_layered_network(&g, rng);
        total_arcs += g.m;

        DinicStats st1 = {0, 0, 0, 0};
        solve_dinic(&g, level, queue, cur, stk_u, stk_e, stk_lim, &st1);

        rng = boost_saturated_edges(&g, inst, rng, &sum_boosted);

        DinicStats st2 = {0, 0, 0, 0};
        solve_dinic(&g, level, queue, cur, stk_u, stk_e, stk_lim, &st2);

        int64_t tot_f = st1.flow + st2.flow;
        CutVerify cv = verify_maxflow_mincut(&g, tot_f, level, queue, net_flow);

        sum_f1 += st1.flow;
        sum_f2 += st2.flow;
        sum_phases += st1.phases + st2.phases;
        sum_pushes += st1.pushes + st2.pushes;
        sum_bfs += st1.bfs_visits + st2.bfs_visits;
        sum_cut_edges += cv.cut_edges;
        sum_s_nodes += cv.s_nodes;
        ok_count += cv.ok;

        h = fnv_i64(h, st1.flow);
        h = fnv_i64(h, st2.flow);
        h = fnv_i64(h, cv.cut_cap);
        h = fnv_i64(h, cv.cut_edges);
        for (int64_t k = 0; k < g.m / 2; k++) {
            int64_t e = k * 2;
            int64_t used = g.orig_cap[e] - g.cap[e];
            if (used != 0) h = fnv_i64(h, (k << 20) ^ used);
        }
        graph_free(&g);
    }

    printf("graph_maxflow_dinic_push scale=%lld insts=%lld layers=%d width=%d nodes=%d arcs=%lld\n",
           (long long)scale, (long long)num_insts, LAYERS, WIDTH, NUM_V, (long long)total_arcs);
    printf("solve flow_stage1=%lld flow_stage2=%lld total_flow=%lld phases=%lld pushes=%lld "
           "bfs_visits=%lld boosted=%lld\n",
           (long long)sum_f1, (long long)sum_f2, (long long)(sum_f1 + sum_f2),
           (long long)sum_phases, (long long)sum_pushes, (long long)sum_bfs,
           (long long)sum_boosted);
    printf("verify mincut_ok=%lld/%lld cut_edges=%lld s_nodes=%lld fnv64=%08llx%08llx\n",
           (long long)ok_count, (long long)num_insts, (long long)sum_cut_edges,
           (long long)sum_s_nodes, (unsigned long long)h.hi, (unsigned long long)h.lo);
    return 0;
}
