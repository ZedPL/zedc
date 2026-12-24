/* C99 (-O3) Graph Algorithms Benchmark:
 * 1. Binary-heap Dijkstra SSSP (sparse & dense weighted directed graphs)
 * 2. Iterative Tarjan SCC (strongly connected components)
 * 3. Dinic Max-Flow (BFS level graph + DFS blocking flow with current-arc)
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

/* --- 1. Binary-Heap Dijkstra SSSP --- */

typedef struct {
    int64_t n;
    int64_t *head;
    int64_t *to;
    int64_t *wt;
    int64_t *next_e;
    int64_t m;
} WGraph;

static WGraph build_weighted_graph(int64_t n, int64_t edges_per_node, int64_t seed0) {
    int64_t cap = n * (edges_per_node + 1);
    WGraph g;
    g.n = n;
    g.head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    g.to = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    g.wt = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    g.next_e = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    g.m = 0;
    for (int64_t i = 0; i < n; i++) g.head[i] = -1;

    int64_t s = seed0;
    for (int64_t u = 0; u < n; u++) {
        /* Spine edge guarantees full reachability from node 0. */
        int64_t v0 = (u + 1) % n;
        int64_t w0 = 1 + (u % 17);
        int64_t e0 = g.m++;
        g.to[e0] = v0;
        g.wt[e0] = w0;
        g.next_e[e0] = g.head[u];
        g.head[u] = e0;

        for (int64_t k = 0; k < edges_per_node; k++) {
            s = lcg_next(s);
            int64_t v = s % n;
            s = lcg_next(s);
            int64_t w = 1 + (s % 1000);
            if (v == u) v = (u + 1) % n;
            int64_t e = g.m++;
            g.to[e] = v;
            g.wt[e] = w;
            g.next_e[e] = g.head[u];
            g.head[u] = e;
        }
    }
    return g;
}

static void free_wgraph(WGraph *g) {
    free(g->head);
    free(g->to);
    free(g->wt);
    free(g->next_e);
}

static int64_t dijkstra_sssp(const WGraph *g, int64_t src, int64_t *out_reach) {
    const int64_t inf = 1000000000000LL;
    int64_t n = g->n;
    int64_t *dist = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    for (int64_t i = 0; i < n; i++) dist[i] = inf;
    dist[src] = 0;

    int64_t hcap = g->m + n + 8;
    int64_t *hd = (int64_t *)malloc((size_t)hcap * sizeof(int64_t));
    int64_t *hu = (int64_t *)malloc((size_t)hcap * sizeof(int64_t));
    int64_t hlen = 0;

    /* Push (0, src) */
    hd[hlen] = 0;
    hu[hlen] = src;
    hlen++;

    while (hlen > 0) {
        int64_t d = hd[0];
        int64_t u = hu[0];
        hlen--;
        if (hlen > 0) {
            hd[0] = hd[hlen];
            hu[0] = hu[hlen];
            int64_t idx = 0;
            for (;;) {
                int64_t l = idx * 2 + 1;
                int64_t r = l + 1;
                int64_t best = idx;
                if (l < hlen && (hd[l] < hd[best] || (hd[l] == hd[best] && hu[l] < hu[best]))) {
                    best = l;
                }
                if (r < hlen && (hd[r] < hd[best] || (hd[r] == hd[best] && hu[r] < hu[best]))) {
                    best = r;
                }
                if (best == idx) break;
                int64_t td = hd[idx]; hd[idx] = hd[best]; hd[best] = td;
                int64_t tu = hu[idx]; hu[idx] = hu[best]; hu[best] = tu;
                idx = best;
            }
        }
        if (d > dist[u]) continue;

        for (int64_t e = g->head[u]; e >= 0; e = g->next_e[e]) {
            int64_t v = g->to[e];
            int64_t nd = d + g->wt[e];
            if (nd < dist[v]) {
                dist[v] = nd;
                int64_t cur = hlen++;
                hd[cur] = nd;
                hu[cur] = v;
                while (cur > 0) {
                    int64_t p = (cur - 1) / 2;
                    if (hd[cur] < hd[p] || (hd[cur] == hd[p] && hu[cur] < hu[p])) {
                        int64_t td = hd[cur]; hd[cur] = hd[p]; hd[p] = td;
                        int64_t tu = hu[cur]; hu[cur] = hu[p]; hu[p] = tu;
                        cur = p;
                    } else {
                        break;
                    }
                }
            }
        }
    }

    int64_t sum = 0;
    int64_t reach = 0;
    for (int64_t i = 0; i < n; i++) {
        if (dist[i] < inf) {
            sum += dist[i];
            reach++;
        }
    }
    *out_reach = reach;
    free(dist);
    free(hd);
    free(hu);
    return sum;
}

/* --- 2. Iterative Tarjan SCC --- */

static void build_scc_graph(int64_t n, int64_t seed0, int64_t **out_head, int64_t **out_to,
                            int64_t **out_next) {
    int64_t cap = n * 4 + 8;
    int64_t *head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *to = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t *next_e = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    for (int64_t i = 0; i < n; i++) head[i] = -1;
    int64_t m = 0;
    int64_t s = seed0;

    /* Create structured clusters + forward cross-edges for rich non-trivial SCCs. */
    for (int64_t u = 0; u < n; u++) {
        int64_t blk = u / 25;
        int64_t base = blk * 25;
        int64_t sz = (base + 25 <= n) ? 25 : (n - base);
        /* Intra-block cycle edge on 70% of blocks. */
        if (blk % 3 != 2) {
            int64_t v = base + ((u - base + 1) % sz);
            int64_t e = m++;
            to[e] = v; next_e[e] = head[u]; head[u] = e;
        }
        /* Deterministic forward/local LCG edges. */
        for (int64_t k = 0; k < 2; k++) {
            s = lcg_next(s);
            int64_t step = 1 + (s % 37);
            int64_t v = u + step;
            if (v < n) {
                int64_t e = m++;
                to[e] = v; next_e[e] = head[u]; head[u] = e;
            }
        }
        /* Occasional back-edge merging adjacent blocks. */
        s = lcg_next(s);
        if ((s % 19) == 0 && u >= 30) {
            int64_t v = u - 27;
            int64_t e = m++;
            to[e] = v; next_e[e] = head[u]; head[u] = e;
        }
    }
    *out_head = head;
    *out_to = to;
    *out_next = next_e;
}

static void tarjan_scc(int64_t n, const int64_t *head, const int64_t *to, const int64_t *next_e,
                       int64_t *out_count, int64_t *out_chk) {
    int64_t *disc = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *low = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *on_stk = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *tstack = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *call_u = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *call_e = (int64_t *)malloc((size_t)n * sizeof(int64_t));

    for (int64_t i = 0; i < n; i++) {
        disc[i] = -1;
        low[i] = 0;
        on_stk[i] = 0;
    }

    int64_t timer = 0;
    int64_t ttop = 0;
    int64_t scc_count = 0;
    int64_t scc_chk = 0;

    for (int64_t root = 0; root < n; root++) {
        if (disc[root] != -1) continue;
        int64_t ctop = 0;
        disc[root] = timer;
        low[root] = timer;
        timer++;
        tstack[ttop++] = root;
        on_stk[root] = 1;
        call_u[ctop] = root;
        call_e[ctop] = head[root];
        ctop++;

        while (ctop > 0) {
            int64_t u = call_u[ctop - 1];
            int64_t e = call_e[ctop - 1];
            if (e >= 0) {
                call_e[ctop - 1] = next_e[e];
                int64_t v = to[e];
                if (disc[v] == -1) {
                    disc[v] = timer;
                    low[v] = timer;
                    timer++;
                    tstack[ttop++] = v;
                    on_stk[v] = 1;
                    call_u[ctop] = v;
                    call_e[ctop] = head[v];
                    ctop++;
                } else if (on_stk[v] == 1) {
                    if (disc[v] < low[u]) low[u] = disc[v];
                }
            } else {
                ctop--;
                if (ctop > 0) {
                    int64_t p = call_u[ctop - 1];
                    if (low[u] < low[p]) low[p] = low[u];
                }
                if (low[u] == disc[u]) {
                    scc_count++;
                    int64_t comp_sz = 0;
                    for (;;) {
                        int64_t w = tstack[--ttop];
                        on_stk[w] = 0;
                        comp_sz++;
                        if (w == u) break;
                    }
                    scc_chk += comp_sz * comp_sz;
                }
            }
        }
    }

    *out_count = scc_count;
    *out_chk = scc_chk;
    free(disc);
    free(low);
    free(on_stk);
    free(tstack);
    free(call_u);
    free(call_e);
}

/* --- 3. Dinic Max-Flow --- */

typedef struct {
    int64_t n;
    int64_t *head;
    int64_t *to;
    int64_t *cap;
    int64_t *next_e;
    int64_t m;
} FlowNet;

static void fn_add_edge(FlowNet *fn, int64_t u, int64_t v, int64_t c) {
    int64_t e1 = fn->m++;
    fn->to[e1] = v; fn->cap[e1] = c; fn->next_e[e1] = fn->head[u]; fn->head[u] = e1;
    int64_t e2 = fn->m++;
    fn->to[e2] = u; fn->cap[e2] = 0; fn->next_e[e2] = fn->head[v]; fn->head[v] = e2;
}

static FlowNet build_flow_net(int64_t n, int64_t seed0) {
    int64_t max_e = n * 16 + 64;
    FlowNet fn;
    fn.n = n;
    fn.head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    fn.to = (int64_t *)malloc((size_t)max_e * sizeof(int64_t));
    fn.cap = (int64_t *)malloc((size_t)max_e * sizeof(int64_t));
    fn.next_e = (int64_t *)malloc((size_t)max_e * sizeof(int64_t));
    fn.m = 0;
    for (int64_t i = 0; i < n; i++) fn.head[i] = -1;

    int64_t s = seed0;
    /* Layered DAG + cross edges from source 0 to sink n-1. */
    for (int64_t u = 0; u < n - 1; u++) {
        for (int64_t k = 0; k < 6; k++) {
            s = lcg_next(s);
            int64_t jump = 1 + (s % 29);
            int64_t v = u + jump;
            if (v >= n) v = n - 1;
            s = lcg_next(s);
            int64_t c = 5 + (s % 95);
            fn_add_edge(&fn, u, v, c);
        }
    }
    return fn;
}

static int64_t dinic_dfs(FlowNet *fn, int64_t u, int64_t sink, int64_t pushed,
                         const int64_t *level, int64_t *ptr) {
    if (pushed == 0 || u == sink) return pushed;
    for (; ptr[u] >= 0; ptr[u] = fn->next_e[ptr[u]]) {
        int64_t e = ptr[u];
        int64_t v = fn->to[e];
        int64_t rem = fn->cap[e];
        if (rem > 0 && level[v] == level[u] + 1) {
            int64_t lim = pushed < rem ? pushed : rem;
            int64_t tr = dinic_dfs(fn, v, sink, lim, level, ptr);
            if (tr > 0) {
                fn->cap[e] -= tr;
                fn->cap[e ^ 1] += tr;
                return tr;
            }
        }
    }
    return 0;
}

static int64_t dinic_max_flow(FlowNet *fn, int64_t src, int64_t sink) {
    int64_t n = fn->n;
    int64_t *level = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *ptr = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t flow = 0;

    for (;;) {
        for (int64_t i = 0; i < n; i++) level[i] = -1;
        level[src] = 0;
        int64_t qh = 0, qt = 0;
        q[qt++] = src;
        while (qh < qt) {
            int64_t u = q[qh++];
            for (int64_t e = fn->head[u]; e >= 0; e = fn->next_e[e]) {
                int64_t v = fn->to[e];
                if (fn->cap[e] > 0 && level[v] == -1) {
                    level[v] = level[u] + 1;
                    q[qt++] = v;
                }
            }
        }
        if (level[sink] == -1) break;

        for (int64_t i = 0; i < n; i++) ptr[i] = fn->head[i];
        for (;;) {
            int64_t pushed = dinic_dfs(fn, src, sink, 1000000000LL, level, ptr);
            if (pushed == 0) break;
            flow += pushed;
        }
    }

    free(level);
    free(ptr);
    free(q);
    return flow;
}

static void free_flow_net(FlowNet *fn) {
    free(fn->head);
    free(fn->to);
    free(fn->cap);
    free(fn->next_e);
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) scale = v; }
    int64_t n_sp = 250 * scale;
    int64_t n_scc = 250 * scale;
    int64_t n_flow = 50 * scale;
    int64_t t0 = now_ns();

    WGraph g_sparse = build_weighted_graph(n_sp, 6, 42);
    int64_t reach_sp = 0;
    int64_t sum_sp = dijkstra_sssp(&g_sparse, 0, &reach_sp);
    free_wgraph(&g_sparse);

    WGraph g_dense = build_weighted_graph(256, 64, 1337);
    int64_t reach_dn = 0;
    int64_t sum_dn = dijkstra_sssp(&g_dense, 0, &reach_dn);
    free_wgraph(&g_dense);

    int64_t *s_head = NULL, *s_to = NULL, *s_next = NULL;
    build_scc_graph(n_scc, 9001, &s_head, &s_to, &s_next);
    int64_t scc_cnt = 0, scc_chk = 0;
    tarjan_scc(n_scc, s_head, s_to, s_next, &scc_cnt, &scc_chk);
    free(s_head); free(s_to); free(s_next);

    FlowNet fn = build_flow_net(n_flow, 7777);
    int64_t max_flow = dinic_max_flow(&fn, 0, n_flow - 1);
    free_flow_net(&fn);

    int64_t t1 = now_ns();
    printf("dijkstra_sparse_sum=%lld reach=%lld\n", (long long)sum_sp, (long long)reach_sp);
    printf("dijkstra_dense_sum=%lld reach=%lld\n", (long long)sum_dn, (long long)reach_dn);
    printf("tarjan_scc_count=%lld scc_chk=%lld\n", (long long)scc_cnt, (long long)scc_chk);
    printf("dinic_max_flow=%lld\n", (long long)max_flow);
    fprintf(stderr, "elapsed_us=%lld\n", (long long)((t1 - t0) / 1000));
    return 0;
}
