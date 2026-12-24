/* C99 (-O3) 2D Bowyer-Watson Delaunay Triangulation + A* NavMesh Benchmark.
 *
 * Generates deterministic jittered 2D point clouds, triangulates each tile via
 * Bowyer-Watson circumcircle predicates and cavity boundary re-triangulation,
 * builds the dual triangle adjacency graph, and executes binary-heap A*
 * shortest-path queries across the navigation mesh.
 */

#define _POSIX_C_SOURCE 200809L
#include <math.h>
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

static double orient2d(double ax, double ay, double bx, double by, double cx, double cy) {
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}

static int in_circumcircle(double ax, double ay, double bx, double by,
                           double cx, double cy, double px, double py) {
    double adx = ax - px;
    double ady = ay - py;
    double ad2 = adx * adx + ady * ady;
    double bdx = bx - px;
    double bdy = by - py;
    double bd2 = bdx * bdx + bdy * bdy;
    double cdx = cx - px;
    double cdy = cy - py;
    double cd2 = cdx * cdx + cdy * cdy;
    double det = adx * (bdy * cd2 - cdy * bd2)
               - ady * (bdx * cd2 - cdx * bd2)
               + ad2 * (bdx * cdy - bdy * cdx);
    return det > 0.0;
}

static double dist2d(double x0, double y0, double x1, double y1) {
    double dx = x1 - x0;
    double dy = y1 - y0;
    return sqrt(dx * dx + dy * dy);
}

typedef struct {
    double *px;
    double *py;
    int64_t *ta;
    int64_t *tb;
    int64_t *tc;
    int64_t ntri;
    int64_t npts;
} Mesh;

static Mesh build_delaunay(int64_t grid, int64_t seed0) {
    int64_t npts = grid * grid;
    double *px = (double *)malloc((size_t)(npts + 3) * sizeof(double));
    double *py = (double *)malloc((size_t)(npts + 3) * sizeof(double));
    int64_t s = seed0;
    int64_t idx = 0;
    for (int64_t gy = 0; gy < grid; gy++) {
        for (int64_t gx = 0; gx < grid; gx++) {
            s = lcg_next(s);
            double jx = (double)(s % 10000) / 10000.0;
            s = lcg_next(s);
            double jy = (double)(s % 10000) / 10000.0;
            px[idx] = (double)gx + 0.12 + 0.76 * jx;
            py[idx] = (double)gy + 0.12 + 0.76 * jy;
            idx++;
        }
    }
    /* Enclosing CCW super-triangle vertices at indices npts, npts+1, npts+2. */
    px[npts] = -100.0;     py[npts] = -100.0;
    px[npts + 1] = 300.0;  py[npts + 1] = -100.0;
    px[npts + 2] = 100.0;  py[npts + 2] = 300.0;

    int64_t tcap = npts * 4 + 32;
    int64_t *ta = (int64_t *)malloc((size_t)tcap * sizeof(int64_t));
    int64_t *tb = (int64_t *)malloc((size_t)tcap * sizeof(int64_t));
    int64_t *tc = (int64_t *)malloc((size_t)tcap * sizeof(int64_t));
    ta[0] = npts; tb[0] = npts + 1; tc[0] = npts + 2;
    int64_t ntri = 1;

    int64_t ecap = npts * 6 + 64;
    int64_t *eu = (int64_t *)malloc((size_t)ecap * sizeof(int64_t));
    int64_t *ev = (int64_t *)malloc((size_t)ecap * sizeof(int64_t));

    for (int64_t p = 0; p < npts; p++) {
        double ppx = px[p];
        double ppy = py[p];
        int64_t ne = 0;
        int64_t t = 0;
        while (t < ntri) {
            int64_t a = ta[t];
            int64_t b = tb[t];
            int64_t c = tc[t];
            if (in_circumcircle(px[a], py[a], px[b], py[b], px[c], py[c], ppx, ppy)) {
                eu[ne] = a; ev[ne] = b; ne++;
                eu[ne] = b; ev[ne] = c; ne++;
                eu[ne] = c; ev[ne] = a; ne++;
                ntri--;
                ta[t] = ta[ntri];
                tb[t] = tb[ntri];
                tc[t] = tc[ntri];
            } else {
                t++;
            }
        }
        for (int64_t i = 0; i < ne; i++) {
            int64_t u = eu[i];
            int64_t v = ev[i];
            int shared = 0;
            for (int64_t j = 0; j < ne; j++) {
                if (j != i && eu[j] == v && ev[j] == u) {
                    shared = 1;
                    break;
                }
            }
            if (!shared) {
                if (orient2d(px[u], py[u], px[v], py[v], ppx, ppy) >= 0.0) {
                    ta[ntri] = u; tb[ntri] = v; tc[ntri] = p;
                } else {
                    ta[ntri] = v; tb[ntri] = u; tc[ntri] = p;
                }
                ntri++;
            }
        }
    }

    int64_t ftri = 0;
    for (int64_t t = 0; t < ntri; t++) {
        if (ta[t] < npts && tb[t] < npts && tc[t] < npts) {
            ta[ftri] = ta[t];
            tb[ftri] = tb[t];
            tc[ftri] = tc[t];
            ftri++;
        }
    }

    free(eu);
    free(ev);
    Mesh m = { px, py, ta, tb, tc, ftri, npts };
    return m;
}

typedef struct {
    int64_t *adj;
    double *cx;
    double *cy;
    int64_t unique_edges;
} AdjGraph;

static AdjGraph build_adj_graph(const Mesh *m) {
    int64_t ntri = m->ntri;
    int64_t npts = m->npts;
    int64_t *adj = (int64_t *)malloc((size_t)(ntri * 3 + 1) * sizeof(int64_t));
    double *cx = (double *)malloc((size_t)(ntri + 1) * sizeof(double));
    double *cy = (double *)malloc((size_t)(ntri + 1) * sizeof(double));
    for (int64_t i = 0; i < ntri * 3; i++) adj[i] = -1;

    int64_t *vhead = (int64_t *)malloc((size_t)npts * sizeof(int64_t));
    for (int64_t i = 0; i < npts; i++) vhead[i] = -1;

    int64_t ecap = ntri * 3 + 8;
    int64_t *ev = (int64_t *)malloc((size_t)ecap * sizeof(int64_t));
    int64_t *etri = (int64_t *)malloc((size_t)ecap * sizeof(int64_t));
    int64_t *eslot = (int64_t *)malloc((size_t)ecap * sizeof(int64_t));
    int64_t *enext = (int64_t *)malloc((size_t)ecap * sizeof(int64_t));
    int64_t ecnt = 0;
    int64_t int_edges = 0;

    for (int64_t t = 0; t < ntri; t++) {
        int64_t a = m->ta[t];
        int64_t b = m->tb[t];
        int64_t c = m->tc[t];
        cx[t] = (m->px[a] + m->px[b] + m->px[c]) / 3.0;
        cy[t] = (m->py[a] + m->py[b] + m->py[c]) / 3.0;

        int64_t ep0[3] = { a, b, c };
        int64_t ep1[3] = { b, c, a };
        for (int64_t slot = 0; slot < 3; slot++) {
            int64_t p0 = ep0[slot];
            int64_t p1 = ep1[slot];
            int64_t u = p0 < p1 ? p0 : p1;
            int64_t v = p0 < p1 ? p1 : p0;
            int64_t match = -1;
            for (int64_t e = vhead[u]; e >= 0; e = enext[e]) {
                if (ev[e] == v) {
                    match = e;
                    break;
                }
            }
            if (match >= 0) {
                int64_t ot = etri[match];
                int64_t os = eslot[match];
                adj[t * 3 + slot] = ot;
                adj[ot * 3 + os] = t;
                int_edges++;
            } else {
                int64_t idx = ecnt++;
                ev[idx] = v;
                etri[idx] = t;
                eslot[idx] = slot;
                enext[idx] = vhead[u];
                vhead[u] = idx;
            }
        }
    }

    free(vhead);
    free(ev);
    free(etri);
    free(eslot);
    free(enext);
    AdjGraph g = { adj, cx, cy, ntri * 3 - int_edges };
    return g;
}

typedef struct {
    int64_t hops;
    int64_t expanded;
    int64_t cost_q;
} AStarRes;

static AStarRes astar_search(const AdjGraph *g, int64_t ntri, int64_t src, int64_t dst) {
    const double inf = 1.0e18;
    double *gcost = (double *)malloc((size_t)ntri * sizeof(double));
    int64_t *hops = (int64_t *)malloc((size_t)ntri * sizeof(int64_t));
    int64_t *closed = (int64_t *)malloc((size_t)ntri * sizeof(int64_t));
    for (int64_t i = 0; i < ntri; i++) {
        gcost[i] = inf;
        hops[i] = 0;
        closed[i] = 0;
    }
    gcost[src] = 0.0;

    int64_t hcap = ntri * 4 + 16;
    double *hf = (double *)malloc((size_t)hcap * sizeof(double));
    int64_t *hu = (int64_t *)malloc((size_t)hcap * sizeof(int64_t));
    double dx0 = g->cx[dst];
    double dy0 = g->cy[dst];
    hf[0] = dist2d(g->cx[src], g->cy[src], dx0, dy0);
    hu[0] = src;
    int64_t hlen = 1;
    int64_t expanded = 0;
    int found = 0;

    while (hlen > 0 && !found) {
        int64_t u = hu[0];
        hlen--;
        if (hlen > 0) {
            hf[0] = hf[hlen];
            hu[0] = hu[hlen];
            int64_t idx = 0;
            for (;;) {
                int64_t l = idx * 2 + 1;
                int64_t r = l + 1;
                int64_t best = idx;
                if (l < hlen && (hf[l] < hf[best] || (hf[l] == hf[best] && hu[l] < hu[best]))) {
                    best = l;
                }
                if (r < hlen && (hf[r] < hf[best] || (hf[r] == hf[best] && hu[r] < hu[best]))) {
                    best = r;
                }
                if (best == idx) break;
                double tf = hf[idx]; hf[idx] = hf[best]; hf[best] = tf;
                int64_t tu = hu[idx]; hu[idx] = hu[best]; hu[best] = tu;
                idx = best;
            }
        }
        if (closed[u]) continue;
        closed[u] = 1;
        expanded++;
        if (u == dst) {
            found = 1;
            break;
        }
        double ux = g->cx[u];
        double uy = g->cy[u];
        double gu = gcost[u];
        int64_t hu_hops = hops[u];
        for (int64_t k = 0; k < 3; k++) {
            int64_t v = g->adj[u * 3 + k];
            if (v >= 0 && !closed[v]) {
                double ng = gu + dist2d(ux, uy, g->cx[v], g->cy[v]);
                if (ng < gcost[v]) {
                    gcost[v] = ng;
                    hops[v] = hu_hops + 1;
                    double nf = ng + dist2d(g->cx[v], g->cy[v], dx0, dy0);
                    int64_t cur = hlen++;
                    hf[cur] = nf;
                    hu[cur] = v;
                    while (cur > 0) {
                        int64_t p = (cur - 1) / 2;
                        if (hf[cur] < hf[p] || (hf[cur] == hf[p] && hu[cur] < hu[p])) {
                            double tf = hf[cur]; hf[cur] = hf[p]; hf[p] = tf;
                            int64_t tu = hu[cur]; hu[cur] = hu[p]; hu[p] = tu;
                            cur = p;
                        } else {
                            break;
                        }
                    }
                }
            }
        }
    }

    int64_t out_hops = hops[dst];
    int64_t out_cost = (int64_t)floor(gcost[dst] * 1000.0 + 0.5);
    free(gcost);
    free(hops);
    free(closed);
    free(hf);
    free(hu);
    AStarRes res = { out_hops, expanded, out_cost };
    return res;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int64_t tiles = 4 * scale;
    int64_t grid = 12;
    int64_t queries = 16;

    int64_t total_tris = 0;
    int64_t total_edges = 0;
    int64_t total_hops = 0;
    int64_t total_expanded = 0;
    int64_t path_cost_chk = 0;
    int64_t mesh_chk = 0;

    int64_t t0 = now_ns();
    for (int64_t tile = 0; tile < tiles; tile++) {
        Mesh m = build_delaunay(grid, 1337 + tile * 7919);
        AdjGraph g = build_adj_graph(&m);
        total_tris += m.ntri;
        total_edges += g.unique_edges;
        for (int64_t t = 0; t < m.ntri; t++) {
            mesh_chk = (mesh_chk * 31 + m.ta[t] * 3 + m.tb[t] * 7 + m.tc[t] * 13) % 1000000007LL;
        }
        for (int64_t q = 0; q < queries; q++) {
            int64_t src = (q * 17 + tile * 5) % m.ntri;
            int64_t dst = (q * 53 + m.ntri / 2 + tile * 11) % m.ntri;
            AStarRes r = astar_search(&g, m.ntri, src, dst);
            total_hops += r.hops;
            total_expanded += r.expanded;
            path_cost_chk += r.cost_q;
        }
        free(g.adj);
        free(g.cx);
        free(g.cy);
        free(m.px);
        free(m.py);
        free(m.ta);
        free(m.tb);
        free(m.tc);
    }
    int64_t t1 = now_ns();

    printf("delaunay_tiles=%lld tris=%lld edges=%lld mesh_chk=%lld\n",
           (long long)tiles, (long long)total_tris,
           (long long)total_edges, (long long)mesh_chk);
    printf("astar_hops=%lld expanded=%lld path_cost_chk=%lld\n",
           (long long)total_hops, (long long)total_expanded,
           (long long)path_cost_chk);
    fprintf(stderr, "elapsed_us=%lld\n", (long long)((t1 - t0) / 1000));
    return 0;
}
