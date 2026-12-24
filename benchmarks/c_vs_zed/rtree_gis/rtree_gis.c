/*
 * Dynamic 2D R-Tree Spatial Index Benchmark (C99 Reference).
 *
 * Flat-arena node pool (M=8, m=4), Guttman quadratic node split, bounding-box range queries,
 * and best-first priority-queue k-NN search (k=8) over N * 2048 GIS spatial rectangles.
 * Strict IEEE-754 arithmetic (-ffp-contract=off), zero libm transcendental calls, and
 * deterministic 64-bit FNV-1a checksums over range and k-NN query outputs.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_E 8
#define MIN_E 4
#define KNN_K 8
#define RECTS_PER_SCALE 2048
#define RANGE_PER_SCALE 256
#define KNN_PER_SCALE 128
#define PQ_CAP 8192

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double x0, y0, x1, y1;
} Box;

typedef struct {
    double *bb;      /* stride 4 per entry, 32 per node: [node*32 + slot*4 + 0..3] */
    int *ref_id;     /* stride 8 per node: leaf object id or internal child node */
    int *is_leaf;    /* per node: 1 = leaf, 0 = internal */
    int *cnt;        /* per node: entry count 0..MAX_E */
    int root;
    int num_nodes;
    int height;
    int splits;
    int max_nodes;
} RTree;

typedef struct {
    int64_t hits;
    int64_t visited;
    int64_t id_sum;
    uint64_t fnv64;
} QueryStats;

static inline int lcg_next(int s) {
    return (int)(((int64_t)s * 1103515245LL + 12345LL) & 2147483647LL);
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = (h ^ (uint64_t)(v & 0xFFu)) * FNV64_PRIME;
    h = (h ^ (uint64_t)((v >> 8) & 0xFFu)) * FNV64_PRIME;
    h = (h ^ (uint64_t)((v >> 16) & 0xFFu)) * FNV64_PRIME;
    h = (h ^ (uint64_t)((v >> 24) & 0xFFu)) * FNV64_PRIME;
    return h;
}

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fabs2(double a) { return a < 0.0 ? -a : a; }

static inline double box_area(Box b) {
    return (b.x1 - b.x0) * (b.y1 - b.y0);
}

static inline Box box_union(Box a, Box b) {
    Box r;
    r.x0 = fmin2(a.x0, b.x0);
    r.y0 = fmin2(a.y0, b.y0);
    r.x1 = fmax2(a.x1, b.x1);
    r.y1 = fmax2(a.y1, b.y1);
    return r;
}

static inline int box_intersects(Box a, Box b) {
    return a.x0 <= b.x1 && a.x1 >= b.x0 && a.y0 <= b.y1 && a.y1 >= b.y0;
}

static inline double mindist2(double px, double py, Box b) {
    double dx = (px < b.x0) ? (b.x0 - px) : ((px > b.x1) ? (px - b.x1) : 0.0);
    double dy = (py < b.y0) ? (b.y0 - py) : ((py > b.y1) ? (py - b.y1) : 0.0);
    return dx * dx + dy * dy;
}

static inline Box get_box(const double *bb, int idx4) {
    Box b;
    b.x0 = bb[idx4];
    b.y0 = bb[idx4 + 1];
    b.x1 = bb[idx4 + 2];
    b.y1 = bb[idx4 + 3];
    return b;
}

static inline void set_box(double *bb, int idx4, Box b) {
    bb[idx4] = b.x0;
    bb[idx4 + 1] = b.y0;
    bb[idx4 + 2] = b.x1;
    bb[idx4 + 3] = b.y1;
}

static Box node_mbr(const RTree *rt, int u) {
    int n = rt->cnt[u];
    int base = u << 5;
    Box b = get_box(rt->bb, base);
    for (int i = 1; i < n; i++) {
        b = box_union(b, get_box(rt->bb, base + (i << 2)));
    }
    return b;
}

static int choose_leaf(const RTree *rt, Box ins, int *path_n, int *path_s) {
    int u = rt->root;
    int depth = 0;
    while (!rt->is_leaf[u]) {
        int n = rt->cnt[u];
        int base = u << 5;
        int best = 0;
        Box b0 = get_box(rt->bb, base);
        double best_area = box_area(b0);
        double best_enl = box_area(box_union(b0, ins)) - best_area;
        for (int i = 1; i < n; i++) {
            Box bi = get_box(rt->bb, base + (i << 2));
            double ai = box_area(bi);
            double enl = box_area(box_union(bi, ins)) - ai;
            if (enl < best_enl || (enl == best_enl && ai < best_area)) {
                best = i;
                best_enl = enl;
                best_area = ai;
            }
        }
        path_n[depth] = u;
        path_s[depth] = best;
        depth++;
        u = rt->ref_id[(u << 3) + best];
    }
    path_n[depth] = u;
    path_s[depth] = -1;
    return depth;
}

static void pick_seeds(const double *tbb, int *out_s1, int *out_s2) {
    int s1 = 0;
    int s2 = 1;
    double best_d = -1.0e30;
    for (int i = 0; i < MAX_E + 1; i++) {
        Box bi = get_box(tbb, i << 2);
        double ai = box_area(bi);
        for (int j = i + 1; j < MAX_E + 1; j++) {
            Box bj = get_box(tbb, j << 2);
            double d = box_area(box_union(bi, bj)) - ai - box_area(bj);
            if (d > best_d) {
                best_d = d;
                s1 = i;
                s2 = j;
            }
        }
    }
    *out_s1 = s1;
    *out_s2 = s2;
}

static int split_node(RTree *rt, int u, Box ins, int ref, Box *out_a, Box *out_b) {
    double tbb[(MAX_E + 1) * 4];
    int tref[MAX_E + 1];
    int ubase = u << 5;
    int rbase = u << 3;
    for (int i = 0; i < MAX_E; i++) {
        set_box(tbb, i << 2, get_box(rt->bb, ubase + (i << 2)));
        tref[i] = rt->ref_id[rbase + i];
    }
    set_box(tbb, MAX_E << 2, ins);
    tref[MAX_E] = ref;

    int s1 = 0, s2 = 1;
    pick_seeds(tbb, &s1, &s2);

    int v = rt->num_nodes++;
    rt->is_leaf[v] = rt->is_leaf[u];
    rt->splits++;

    int vbase = v << 5;
    int vrbase = v << 3;
    Box bb_a = get_box(tbb, s1 << 2);
    Box bb_b = get_box(tbb, s2 << 2);
    set_box(rt->bb, ubase, bb_a);
    rt->ref_id[rbase] = tref[s1];
    set_box(rt->bb, vbase, bb_b);
    rt->ref_id[vrbase] = tref[s2];
    int ca = 1;
    int cb = 1;
    int mask = ((1 << (MAX_E + 1)) - 1) ^ (1 << s1) ^ (1 << s2);
    int rem = MAX_E - 1;

    while (rem > 0) {
        int pick = -1;
        int to_a = 1;
        if (ca + rem == MIN_E) {
            for (int e = 0; e < MAX_E + 1; e++) {
                if ((mask >> e) & 1) { pick = e; break; }
            }
            to_a = 1;
        } else if (cb + rem == MIN_E) {
            for (int e = 0; e < MAX_E + 1; e++) {
                if ((mask >> e) & 1) { pick = e; break; }
            }
            to_a = 0;
        } else {
            double aa = box_area(bb_a);
            double ab = box_area(bb_b);
            double best_diff = -1.0;
            double pick_da = 0.0;
            double pick_db = 0.0;
            for (int e = 0; e < MAX_E + 1; e++) {
                if (!((mask >> e) & 1)) continue;
                Box be = get_box(tbb, e << 2);
                double da = box_area(box_union(bb_a, be)) - aa;
                double db = box_area(box_union(bb_b, be)) - ab;
                double diff = fabs2(da - db);
                if (diff > best_diff) {
                    best_diff = diff;
                    pick = e;
                    pick_da = da;
                    pick_db = db;
                }
            }
            if (pick_da < pick_db) {
                to_a = 1;
            } else if (pick_db < pick_da) {
                to_a = 0;
            } else if (aa < ab) {
                to_a = 1;
            } else if (ab < aa) {
                to_a = 0;
            } else {
                to_a = (ca <= cb) ? 1 : 0;
            }
        }
        Box bp = get_box(tbb, pick << 2);
        if (to_a) {
            set_box(rt->bb, ubase + (ca << 2), bp);
            rt->ref_id[rbase + ca] = tref[pick];
            bb_a = box_union(bb_a, bp);
            ca++;
        } else {
            set_box(rt->bb, vbase + (cb << 2), bp);
            rt->ref_id[vrbase + cb] = tref[pick];
            bb_b = box_union(bb_b, bp);
            cb++;
        }
        mask ^= (1 << pick);
        rem--;
    }

    rt->cnt[u] = ca;
    rt->cnt[v] = cb;
    *out_a = bb_a;
    *out_b = bb_b;
    return v;
}

static void insert_rect(RTree *rt, Box ins, int id) {
    int path_n[32];
    int path_s[32];
    int depth = choose_leaf(rt, ins, path_n, path_s);
    int leaf = path_n[depth];
    int has_split = 0;
    int split_node_id = -1;
    Box cur_a, cur_b;

    if (rt->cnt[leaf] < MAX_E) {
        int c = rt->cnt[leaf];
        set_box(rt->bb, (leaf << 5) + (c << 2), ins);
        rt->ref_id[(leaf << 3) + c] = id;
        rt->cnt[leaf] = c + 1;
        cur_a = node_mbr(rt, leaf);
    } else {
        split_node_id = split_node(rt, leaf, ins, id, &cur_a, &cur_b);
        has_split = 1;
    }

    for (int d = depth - 1; d >= 0; d--) {
        int p = path_n[d];
        int ps = path_s[d];
        set_box(rt->bb, (p << 5) + (ps << 2), cur_a);
        if (has_split) {
            if (rt->cnt[p] < MAX_E) {
                int c = rt->cnt[p];
                set_box(rt->bb, (p << 5) + (c << 2), cur_b);
                rt->ref_id[(p << 3) + c] = split_node_id;
                rt->cnt[p] = c + 1;
                cur_a = node_mbr(rt, p);
                has_split = 0;
            } else {
                split_node_id = split_node(rt, p, cur_b, split_node_id, &cur_a, &cur_b);
            }
        } else {
            cur_a = node_mbr(rt, p);
        }
    }

    if (has_split) {
        int nr = rt->num_nodes++;
        rt->is_leaf[nr] = 0;
        rt->cnt[nr] = 2;
        set_box(rt->bb, nr << 5, cur_a);
        rt->ref_id[nr << 3] = rt->root;
        set_box(rt->bb, (nr << 5) + 4, cur_b);
        rt->ref_id[(nr << 3) + 1] = split_node_id;
        rt->root = nr;
        rt->height++;
    }
}

static RTree build_rtree(int n_rects) {
    int max_nodes = (n_rects / 2) + 128;
    RTree rt;
    rt.bb = (double *)calloc((size_t)max_nodes * 32u, sizeof(double));
    rt.ref_id = (int *)calloc((size_t)max_nodes * 8u, sizeof(int));
    rt.is_leaf = (int *)calloc((size_t)max_nodes, sizeof(int));
    rt.cnt = (int *)calloc((size_t)max_nodes, sizeof(int));
    rt.root = 0;
    rt.num_nodes = 1;
    rt.height = 1;
    rt.splits = 0;
    rt.max_nodes = max_nodes;
    rt.is_leaf[0] = 1;

    int s = 135792468;
    for (int i = 0; i < n_rects; i++) {
        s = lcg_next(s);
        int r1 = s;
        s = lcg_next(s);
        int r2 = s;
        s = lcg_next(s);
        int r3 = s;
        s = lcg_next(s);
        int r4 = s;

        double x0, y0, w, h;
        if ((i & 3) != 0) {
            int hub = i & 15;
            double hx = (double)((hub & 3) * 2400 + 1200);
            double hy = (double)(((hub >> 2) & 3) * 2400 + 1200);
            x0 = hx + (double)((r1 & 65535) - 32768) * 0.03125;
            y0 = hy + (double)((r2 & 65535) - 32768) * 0.03125;
            w = 2.0 + (double)(r3 & 1023) * 0.03125;
            h = 2.0 + (double)(r4 & 1023) * 0.03125;
        } else {
            x0 = (double)(r1 & 65535) * 0.125 + 500.0;
            y0 = (double)(r2 & 65535) * 0.125 + 500.0;
            w = 5.0 + (double)(r3 & 2047) * 0.0625;
            h = 5.0 + (double)(r4 & 2047) * 0.0625;
        }
        Box b = { x0, y0, x0 + w, y0 + h };
        insert_rect(&rt, b, i);
    }
    return rt;
}

static QueryStats run_range_queries(const RTree *rt, int n_queries) {
    int *stack = (int *)malloc((size_t)rt->max_nodes * sizeof(int));
    QueryStats st = { 0, 0, 0, FNV64_OFFSET };
    int s = 246813579;
    for (int q = 0; q < n_queries; q++) {
        s = lcg_next(s); int r1 = s;
        s = lcg_next(s); int r2 = s;
        s = lcg_next(s); int r3 = s;
        s = lcg_next(s); int r4 = s;
        double qx0 = (double)(r1 & 65535) * 0.125 + 400.0;
        double qy0 = (double)(r2 & 65535) * 0.125 + 400.0;
        double qw = 40.0 + (double)(r3 & 4095) * 0.125;
        double qh = 40.0 + (double)(r4 & 4095) * 0.125;
        Box qb = { qx0, qy0, qx0 + qw, qy0 + qh };

        int sp = 0;
        stack[sp++] = rt->root;
        while (sp > 0) {
            int u = stack[--sp];
            st.visited++;
            int n = rt->cnt[u];
            int base = u << 5;
            int rbase = u << 3;
            int leaf = rt->is_leaf[u];
            for (int i = 0; i < n; i++) {
                Box eb = get_box(rt->bb, base + (i << 2));
                if (box_intersects(eb, qb)) {
                    int rid = rt->ref_id[rbase + i];
                    if (leaf) {
                        st.hits++;
                        st.id_sum += (int64_t)rid;
                        st.fnv64 = fnv64_u32(st.fnv64, (uint32_t)rid);
                    } else {
                        stack[sp++] = rid;
                    }
                }
            }
        }
    }
    free(stack);
    return st;
}

typedef struct {
    double *d;
    int *tag;
    int len;
} MinHeap;

static inline int pq_less(const MinHeap *h, int a, int b) {
    return h->d[a] < h->d[b] || (h->d[a] == h->d[b] && h->tag[a] < h->tag[b]);
}

static void pq_push(MinHeap *h, double d, int tag) {
    int i = h->len++;
    h->d[i] = d;
    h->tag[i] = tag;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (pq_less(h, i, p)) {
            double td = h->d[p]; int tt = h->tag[p];
            h->d[p] = h->d[i]; h->tag[p] = h->tag[i];
            h->d[i] = td; h->tag[i] = tt;
            i = p;
        } else {
            break;
        }
    }
}

static void pq_pop(MinHeap *h, double *out_d, int *out_tag) {
    *out_d = h->d[0];
    *out_tag = h->tag[0];
    int n = --h->len;
    if (n > 0) {
        h->d[0] = h->d[n];
        h->tag[0] = h->tag[n];
        int i = 0;
        for (;;) {
            int l = (i << 1) + 1;
            if (l >= n) break;
            int r = l + 1;
            int best = (r < n && pq_less(h, r, l)) ? r : l;
            if (pq_less(h, best, i)) {
                double td = h->d[i]; int tt = h->tag[i];
                h->d[i] = h->d[best]; h->tag[i] = h->tag[best];
                h->d[best] = td; h->tag[best] = tt;
                i = best;
            } else {
                break;
            }
        }
    }
}

static QueryStats run_knn_queries(const RTree *rt, int n_queries) {
    MinHeap pq;
    pq.d = (double *)malloc((size_t)PQ_CAP * sizeof(double));
    pq.tag = (int *)malloc((size_t)PQ_CAP * sizeof(int));
    QueryStats st = { 0, 0, 0, FNV64_OFFSET };
    int s = 987654321;

    for (int q = 0; q < n_queries; q++) {
        s = lcg_next(s); int r1 = s;
        s = lcg_next(s); int r2 = s;
        double qx = (double)(r1 & 65535) * 0.125 + 400.0;
        double qy = (double)(r2 & 65535) * 0.125 + 400.0;

        pq.len = 0;
        pq_push(&pq, 0.0, (1 << 30) | rt->root);
        int found = 0;
        while (pq.len > 0 && found < KNN_K) {
            double d = 0.0;
            int tag = 0;
            pq_pop(&pq, &d, &tag);
            int is_node = tag >> 30;
            int id = tag & ((1 << 30) - 1);
            if (!is_node) {
                found++;
                st.hits++;
                st.id_sum += (int64_t)id;
                st.fnv64 = fnv64_u32(st.fnv64, (uint32_t)id);
                st.fnv64 = fnv64_u32(st.fnv64, (uint32_t)(int64_t)(d * 16.0));
            } else {
                st.visited++;
                int n = rt->cnt[id];
                int base = id << 5;
                int rbase = id << 3;
                int child_is_node = rt->is_leaf[id] ? 0 : (1 << 30);
                for (int i = 0; i < n; i++) {
                    Box eb = get_box(rt->bb, base + (i << 2));
                    double ed = mindist2(qx, qy, eb);
                    if (pq.len < PQ_CAP) {
                        pq_push(&pq, ed, child_is_node | rt->ref_id[rbase + i]);
                    }
                }
            }
        }
    }
    free(pq.d);
    free(pq.tag);
    return st;
}

static int parse_pos_int(const char *s, int def_val) {
    int acc = 0;
    if (!s || !s[0]) return def_val;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_rects = scale * RECTS_PER_SCALE;
    int n_range = scale * RANGE_PER_SCALE;
    int n_knn = scale * KNN_PER_SCALE;

    RTree rt = build_rtree(n_rects);
    QueryStats rs = run_range_queries(&rt, n_range);
    QueryStats ks = run_knn_queries(&rt, n_knn);

    printf("rtree_gis scale=%d rects=%d nodes=%d height=%d splits=%d\n",
           scale, n_rects, rt.num_nodes, rt.height, rt.splits);
    printf("range queries=%d hits=%lld visited=%lld id_sum=%lld fnv64=%016llx\n",
           n_range, (long long)rs.hits, (long long)rs.visited,
           (long long)rs.id_sum, (unsigned long long)rs.fnv64);
    printf("knn queries=%d k=%d hits=%lld visited=%lld id_sum=%lld fnv64=%016llx\n",
           n_knn, KNN_K, (long long)ks.hits, (long long)ks.visited,
           (long long)ks.id_sum, (unsigned long long)ks.fnv64);

    free(rt.bb);
    free(rt.ref_id);
    free(rt.is_leaf);
    free(rt.cnt);
    return 0;
}
