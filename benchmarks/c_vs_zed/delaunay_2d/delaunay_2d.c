/*
 * 2D Computational Geometry Suite Benchmark (C99 Reference).
 *
 * Runs Andrew Monotone-Chain Convex Hull, Rotating Calipers Diameter, and
 * Bowyer-Watson Delaunay Triangulation with exact integer orientation and
 * incircle predicates over N * 4 deterministic 192-point clouds (1x: N=1,
 * 8x: N=8), reporting hull vertices, diameter^2, triangle count, edge-flip
 * count, and a 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int NPTS = 192;
static const int GRID_X = 16;
static const int GRID_Y = 12;
static const int TCAP = 800;
static const int ECAP = 1216;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static inline int64_t orient2d(int64_t ax, int64_t ay, int64_t bx, int64_t by,
                               int64_t cx, int64_t cy) {
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}

static inline int in_circumcircle(int64_t ax, int64_t ay, int64_t bx, int64_t by,
                                  int64_t cx, int64_t cy, int64_t px, int64_t py) {
    int64_t adx = ax - px;
    int64_t ady = ay - py;
    int64_t ad2 = adx * adx + ady * ady;
    int64_t bdx = bx - px;
    int64_t bdy = by - py;
    int64_t bd2 = bdx * bdx + bdy * bdy;
    int64_t cdx = cx - px;
    int64_t cdy = cy - py;
    int64_t cd2 = cdx * cdx + cdy * cdy;
    int64_t det = adx * (bdy * cd2 - cdy * bd2)
                - ady * (bdx * cd2 - cdx * bd2)
                + ad2 * (bdx * cdy - bdy * cdx);
    return det > 0;
}

static inline int64_t dist2_pts(const int64_t *px, const int64_t *py, int a, int b) {
    int64_t dx = px[a] - px[b];
    int64_t dy = py[a] - py[b];
    return dx * dx + dy * dy;
}

static inline int pt_less(const int64_t *px, const int64_t *py, int a, int b) {
    if (px[a] != px[b]) {
        return px[a] < px[b];
    }
    return py[a] < py[b];
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void gen_cloud(int64_t *px, int64_t *py, int cloud_idx) {
    int64_t s = 1337LL + (int64_t)cloud_idx * 7919LL;
    int idx = 0;
    for (int gy = 0; gy < GRID_Y; gy++) {
        for (int gx = 0; gx < GRID_X; gx++) {
            s = lcg_next(s);
            int64_t jx = s % 14LL;
            s = lcg_next(s);
            int64_t jy = s % 19LL;
            px[idx] = (int64_t)gx * 16LL + 1LL + jx;
            py[idx] = (int64_t)gy * 21LL + 1LL + jy;
            idx++;
        }
    }
    px[NPTS] = -8192LL;     py[NPTS] = -8192LL;
    px[NPTS + 1] = 24576LL; py[NPTS + 1] = -8192LL;
    px[NPTS + 2] = 8192LL;  py[NPTS + 2] = 24576LL;
}

static void sort_indices(const int64_t *px, const int64_t *py, int *ord, int n) {
    for (int i = 0; i < n; i++) {
        ord[i] = i;
    }
    for (int gap = n / 2; gap > 0; gap /= 2) {
        for (int i = gap; i < n; i++) {
            int key = ord[i];
            int j = i;
            while (j >= gap && pt_less(px, py, key, ord[j - gap])) {
                ord[j] = ord[j - gap];
                j -= gap;
            }
            ord[j] = key;
        }
    }
}

static int convex_hull(const int64_t *px, const int64_t *py, const int *ord, int n, int *hull) {
    int k = 0;
    for (int i = 0; i < n; i++) {
        int p = ord[i];
        while (k >= 2 && orient2d(px[hull[k - 2]], py[hull[k - 2]],
                                  px[hull[k - 1]], py[hull[k - 1]],
                                  px[p], py[p]) <= 0) {
            k--;
        }
        hull[k++] = p;
    }
    int t = k + 1;
    for (int i = n - 2; i >= 0; i--) {
        int p = ord[i];
        while (k >= t && orient2d(px[hull[k - 2]], py[hull[k - 2]],
                                  px[hull[k - 1]], py[hull[k - 1]],
                                  px[p], py[p]) <= 0) {
            k--;
        }
        hull[k++] = p;
    }
    return k - 1;
}

static int64_t rotating_calipers_diam2(const int64_t *px, const int64_t *py,
                                       const int *hull, int h) {
    if (h < 2) {
        return 0;
    }
    if (h == 2) {
        return dist2_pts(px, py, hull[0], hull[1]);
    }
    int j = 1;
    int64_t best = 0;
    for (int i = 0; i < h; i++) {
        int ni = (i + 1 == h) ? 0 : i + 1;
        int pi = hull[i];
        int pni = hull[ni];
        for (;;) {
            int nj = (j + 1 == h) ? 0 : j + 1;
            int64_t cur = orient2d(px[pi], py[pi], px[pni], py[pni], px[hull[j]], py[hull[j]]);
            int64_t nxt = orient2d(px[pi], py[pi], px[pni], py[pni], px[hull[nj]], py[hull[nj]]);
            if (nxt > cur) {
                j = nj;
            } else {
                break;
            }
        }
        int64_t d1 = dist2_pts(px, py, pi, hull[j]);
        int64_t d2 = dist2_pts(px, py, pni, hull[j]);
        if (d1 > best) {
            best = d1;
        }
        if (d2 > best) {
            best = d2;
        }
    }
    return best;
}

static int is_shared_edge(const int *eu, const int *ev, int ne, int idx, int u, int v) {
    for (int j = 0; j < ne; j++) {
        if (j != idx && eu[j] == v && ev[j] == u) {
            return 1;
        }
    }
    return 0;
}

typedef struct {
    int ntri;
    int flips;
} TriRes;

static TriRes bowyer_watson(const int64_t *px, const int64_t *py, int n,
                            int *ta, int *tb, int *tc, int *eu, int *ev) {
    ta[0] = n;
    tb[0] = n + 1;
    tc[0] = n + 2;
    int ntri = 1;
    int flips = 0;

    for (int p = 0; p < n; p++) {
        int64_t ppx = px[p];
        int64_t ppy = py[p];
        int ne = 0;
        int t = 0;
        while (t < ntri) {
            int a = ta[t];
            int b = tb[t];
            int c = tc[t];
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
        int shared_cnt = 0;
        for (int i = 0; i < ne; i++) {
            int u = eu[i];
            int v = ev[i];
            if (is_shared_edge(eu, ev, ne, i, u, v)) {
                shared_cnt++;
            } else {
                if (orient2d(px[u], py[u], px[v], py[v], ppx, ppy) < 0) {
                    ta[ntri] = v;
                    tb[ntri] = u;
                    tc[ntri] = p;
                } else {
                    ta[ntri] = u;
                    tb[ntri] = v;
                    tc[ntri] = p;
                }
                ntri++;
            }
        }
        flips += shared_cnt / 2;
    }

    int t = 0;
    while (t < ntri) {
        if (ta[t] >= n || tb[t] >= n || tc[t] >= n) {
            ntri--;
            ta[t] = ta[ntri];
            tb[t] = tb[ntri];
            tc[t] = tc[ntri];
        } else {
            t++;
        }
    }

    TriRes res;
    res.ntri = ntri;
    res.flips = flips;
    return res;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int clouds = scale * 4;

    int64_t *px = (int64_t *)malloc((size_t)(NPTS + 3) * sizeof(int64_t));
    int64_t *py = (int64_t *)malloc((size_t)(NPTS + 3) * sizeof(int64_t));
    int *ord = (int *)malloc((size_t)NPTS * sizeof(int));
    int *hull = (int *)malloc((size_t)(NPTS * 2) * sizeof(int));
    int *ta = (int *)malloc((size_t)TCAP * sizeof(int));
    int *tb = (int *)malloc((size_t)TCAP * sizeof(int));
    int *tc = (int *)malloc((size_t)TCAP * sizeof(int));
    int *eu = (int *)malloc((size_t)ECAP * sizeof(int));
    int *ev = (int *)malloc((size_t)ECAP * sizeof(int));

    if (!px || !py || !ord || !hull || !ta || !tb || !tc || !eu || !ev) {
        free(px); free(py); free(ord); free(hull);
        free(ta); free(tb); free(tc); free(eu); free(ev);
        return 1;
    }

    int64_t total_hull = 0;
    int64_t total_diam2 = 0;
    int64_t total_tris = 0;
    int64_t total_flips = 0;
    uint64_t hash = FNV64_OFFSET;

    for (int c = 0; c < clouds; c++) {
        gen_cloud(px, py, c);
        sort_indices(px, py, ord, NPTS);
        int h = convex_hull(px, py, ord, NPTS, hull);
        int64_t diam2 = rotating_calipers_diam2(px, py, hull, h);
        TriRes tr = bowyer_watson(px, py, NPTS, ta, tb, tc, eu, ev);

        total_hull += (int64_t)h;
        total_diam2 += diam2;
        total_tris += (int64_t)tr.ntri;
        total_flips += (int64_t)tr.flips;

        hash = fnv64_u32(hash, (uint32_t)h);
        hash = fnv64_u32(hash, (uint32_t)diam2);
        hash = fnv64_u32(hash, (uint32_t)tr.ntri);
        hash = fnv64_u32(hash, (uint32_t)tr.flips);
        for (int i = 0; i < h; i++) {
            hash = fnv64_u32(hash, (uint32_t)hull[i]);
        }
        for (int t = 0; t < tr.ntri; t++) {
            hash = fnv64_u32(hash, (uint32_t)ta[t]);
            hash = fnv64_u32(hash, (uint32_t)tb[t]);
            hash = fnv64_u32(hash, (uint32_t)tc[t]);
        }
    }

    printf("delaunay_2d scale=%d clouds=%d npts=%d\n", scale, clouds, NPTS);
    printf("result hull_verts=%lld diam2=%lld tris=%lld flips=%lld fnv64=%016llx\n",
           (long long)total_hull,
           (long long)total_diam2,
           (long long)total_tris,
           (long long)total_flips,
           (unsigned long long)hash);

    free(px); free(py); free(ord); free(hull);
    free(ta); free(tb); free(tc); free(eu); free(ev);
    return 0;
}
