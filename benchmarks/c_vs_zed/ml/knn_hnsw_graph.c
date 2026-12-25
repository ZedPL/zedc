#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_VECS = 2048,
    DIM = 16,
    N_CLUSTERS = 32,
    MAX_LAYERS = 4,
    M0 = 24,
    M_HI = 12,
    EF_CONST = 80,
    EF_SEARCH = 96,
    TOP_K = 10,
    N_QUERIES = 2048
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) % 4294967296LL;
}

static inline double lcg_unit_signed(int64_t s) {
    double u = (double)(s / 256LL) / 16777216.0;
    return 2.0 * u - 1.0;
}

static inline int is_closer(double d1, int id1, double d2, int id2) {
    return (d1 < d2) || (d1 == d2 && id1 < id2);
}

static inline double dist_sq(const double *a, int a_off, const double *b, int b_off) {
    double sum = 0.0;
    for (int d = 0; d < DIM; d++) {
        double diff = a[a_off + d] - b[b_off + d];
        double sq = diff * diff;
        sum = sum + sq;
    }
    return sum;
}

static inline int64_t round_e6(double x) {
    double s = x * 1.0e6;
    return (int64_t)(s + 0.5);
}

static inline U64 fnv64_init(void) {
    U64 h = {3421674724u, 2216829733u};
    return h;
}

static inline U64 fnv64_byte(U64 h, int64_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (uint32_t)(b & 255LL));
    uint64_t lo_prod = lo * 435ULL;
    uint64_t hi_prod = (uint64_t)h.hi * 435ULL + lo * 256ULL + (lo_prod >> 32);
    U64 out = {(uint32_t)(hi_prod & 0xffffffffULL), (uint32_t)(lo_prod & 0xffffffffULL)};
    return out;
}

static inline U64 fnv64_u32(U64 h, int64_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline int get_deg(const int *deg0, const int *deg_hi, int layer, int u) {
    if (layer == 0) {
        return deg0[u];
    }
    return deg_hi[(layer - 1) * N_VECS + u];
}

static inline int get_nbr(const int *adj0, const int *adj_hi, int layer, int u, int j) {
    if (layer == 0) {
        return adj0[u * M0 + j];
    }
    return adj_hi[((layer - 1) * N_VECS + u) * M_HI + j];
}

static int greedy_descent(const double *vecs, const int *adj0, const int *deg0, const int *adj_hi,
                          const int *deg_hi, const double *q_arr, int q_off, int ep, int layer,
                          int64_t *evals_io) {
    int cur = ep;
    double cur_d = dist_sq(vecs, cur * DIM, q_arr, q_off);
    int64_t evals = *evals_io + 1;
    int improved = 1;
    while (improved) {
        improved = 0;
        int deg = get_deg(deg0, deg_hi, layer, cur);
        int next_id = cur;
        double next_d = cur_d;
        for (int j = 0; j < deg; j++) {
            int nb = get_nbr(adj0, adj_hi, layer, cur, j);
            double d = dist_sq(vecs, nb * DIM, q_arr, q_off);
            evals++;
            if (is_closer(d, nb, next_d, next_id)) {
                next_id = nb;
                next_d = d;
                improved = 1;
            }
        }
        cur = next_id;
        cur_d = next_d;
    }
    *evals_io = evals;
    return cur;
}

static int insert_beam(int *beam_id, double *beam_dist, int *beam_exp, int len, int ef, int nid,
                       double ndist) {
    if (len >= ef && !is_closer(ndist, nid, beam_dist[len - 1], beam_id[len - 1])) {
        return len;
    }
    int pos = len;
    while (pos > 0 && is_closer(ndist, nid, beam_dist[pos - 1], beam_id[pos - 1])) {
        pos--;
    }
    int new_len = (len < ef) ? (len + 1) : ef;
    for (int k = new_len - 1; k > pos; k--) {
        beam_id[k] = beam_id[k - 1];
        beam_dist[k] = beam_dist[k - 1];
        beam_exp[k] = beam_exp[k - 1];
    }
    if (pos < ef) {
        beam_id[pos] = nid;
        beam_dist[pos] = ndist;
        beam_exp[pos] = 0;
    }
    return new_len;
}

static int search_layer(const double *vecs, const int *adj0, const int *deg0, const int *adj_hi,
                        const int *deg_hi, const double *q_arr, int q_off, int ep, int ef,
                        int layer, int *visited, int stamp, int *beam_id, double *beam_dist,
                        int *beam_exp, int64_t *evals_io) {
    visited[ep] = stamp;
    beam_id[0] = ep;
    beam_dist[0] = dist_sq(vecs, ep * DIM, q_arr, q_off);
    beam_exp[0] = 0;
    int len = 1;
    int64_t evals = *evals_io + 1;

    for (;;) {
        int pick = -1;
        for (int i = 0; i < len; i++) {
            if (beam_exp[i] == 0) {
                pick = i;
                break;
            }
        }
        if (pick < 0) {
            break;
        }
        beam_exp[pick] = 1;
        int cur = beam_id[pick];
        int deg = get_deg(deg0, deg_hi, layer, cur);
        for (int j = 0; j < deg; j++) {
            int nb = get_nbr(adj0, adj_hi, layer, cur, j);
            if (visited[nb] != stamp) {
                visited[nb] = stamp;
                double d = dist_sq(vecs, nb * DIM, q_arr, q_off);
                evals++;
                len = insert_beam(beam_id, beam_dist, beam_exp, len, ef, nb, d);
            }
        }
    }
    *evals_io = evals;
    return len;
}

static void add_directed_edge(const double *vecs, int *adj, int *deg, int base_deg, int cap, int u,
                              int v, double d_uv) {
    int d_cur = deg[base_deg];
    int adj_base = base_deg * cap;
    for (int j = 0; j < d_cur; j++) {
        if (adj[adj_base + j] == v) {
            return;
        }
    }
    if (d_cur < cap) {
        adj[adj_base + d_cur] = v;
        deg[base_deg] = d_cur + 1;
        return;
    }
    int worst_j = 0;
    int worst_id = adj[adj_base];
    double worst_d = dist_sq(vecs, u * DIM, vecs, worst_id * DIM);
    for (int j = 1; j < cap; j++) {
        int nb = adj[adj_base + j];
        double nd = dist_sq(vecs, u * DIM, vecs, nb * DIM);
        if (is_closer(worst_d, worst_id, nd, nb)) {
            worst_j = j;
            worst_id = nb;
            worst_d = nd;
        }
    }
    if (is_closer(d_uv, v, worst_d, worst_id)) {
        adj[adj_base + worst_j] = v;
    }
}

static void exact_topk(const double *vecs, const double *q_arr, int q_off, int *gt_id,
                       double *gt_dist) {
    int len = 0;
    for (int i = 0; i < N_VECS; i++) {
        double d = dist_sq(vecs, i * DIM, q_arr, q_off);
        if (len < TOP_K || is_closer(d, i, gt_dist[len - 1], gt_id[len - 1])) {
            int pos = len;
            while (pos > 0 && is_closer(d, i, gt_dist[pos - 1], gt_id[pos - 1])) {
                pos--;
            }
            int new_len = (len < TOP_K) ? (len + 1) : TOP_K;
            for (int k = new_len - 1; k > pos; k--) {
                gt_id[k] = gt_id[k - 1];
                gt_dist[k] = gt_dist[k - 1];
            }
            if (pos < TOP_K) {
                gt_id[pos] = i;
                gt_dist[pos] = d;
            }
            len = new_len;
        }
    }
}

int main(void) {
    double *centers = (double *)calloc((size_t)(N_CLUSTERS * DIM), sizeof(double));
    double *vecs = (double *)calloc((size_t)(N_VECS * DIM), sizeof(double));
    double *queries = (double *)calloc((size_t)(N_QUERIES * DIM), sizeof(double));
    int *levels = (int *)calloc((size_t)N_VECS, sizeof(int));
    int *adj0 = (int *)calloc((size_t)(N_VECS * M0), sizeof(int));
    int *deg0 = (int *)calloc((size_t)N_VECS, sizeof(int));
    int *adj_hi = (int *)calloc((size_t)((MAX_LAYERS - 1) * N_VECS * M_HI), sizeof(int));
    int *deg_hi = (int *)calloc((size_t)((MAX_LAYERS - 1) * N_VECS), sizeof(int));
    int *visited = (int *)calloc((size_t)N_VECS, sizeof(int));
    int *beam_id = (int *)calloc((size_t)EF_SEARCH, sizeof(int));
    double *beam_dist = (double *)calloc((size_t)EF_SEARCH, sizeof(double));
    int *beam_exp = (int *)calloc((size_t)EF_SEARCH, sizeof(int));
    int *gt_id = (int *)calloc((size_t)TOP_K, sizeof(int));
    double *gt_dist = (double *)calloc((size_t)TOP_K, sizeof(double));

    int64_t seed = 13374209LL;
    for (int i = 0; i < N_CLUSTERS * DIM; i++) {
        seed = lcg_next(seed);
        centers[i] = lcg_unit_signed(seed);
    }
    for (int i = 0; i < N_VECS; i++) {
        int c = i % N_CLUSTERS;
        for (int d = 0; d < DIM; d++) {
            seed = lcg_next(seed);
            vecs[i * DIM + d] = centers[c * DIM + d] + 0.35 * lcg_unit_signed(seed);
        }
    }
    for (int i = 0; i < N_VECS; i++) {
        seed = lcg_next(seed);
        int64_t r = seed / 4096LL;
        int lvl = 0;
        if (r < 2048LL) {
            lvl = 3;
        } else if (r < 16384LL) {
            lvl = 2;
        } else if (r < 131072LL) {
            lvl = 1;
        }
        levels[i] = lvl;
    }
    for (int q = 0; q < N_QUERIES; q++) {
        int c = (q * 7 + 3) % N_CLUSTERS;
        for (int d = 0; d < DIM; d++) {
            seed = lcg_next(seed);
            queries[q * DIM + d] = centers[c * DIM + d] + 0.42 * lcg_unit_signed(seed);
        }
    }

    int entry_point = 0;
    int max_level = levels[0];
    int stamp = 0;
    int64_t build_evals = 0;

    for (int u = 1; u < N_VECS; u++) {
        int u_lvl = levels[u];
        int ep = entry_point;
        for (int l = max_level; l > u_lvl; l--) {
            ep = greedy_descent(vecs, adj0, deg0, adj_hi, deg_hi, vecs, u * DIM, ep, l,
                                &build_evals);
        }
        int top_l = (u_lvl < max_level) ? u_lvl : max_level;
        for (int l = top_l; l >= 0; l--) {
            stamp++;
            int blen = search_layer(vecs, adj0, deg0, adj_hi, deg_hi, vecs, u * DIM, ep, EF_CONST,
                                    l, visited, stamp, beam_id, beam_dist, beam_exp, &build_evals);
            int cap = (l == 0) ? M0 : M_HI;
            int n_conn = (blen < cap) ? blen : cap;
            for (int j = 0; j < n_conn; j++) {
                int v = beam_id[j];
                double d_uv = beam_dist[j];
                if (l == 0) {
                    add_directed_edge(vecs, adj0, deg0, u, M0, u, v, d_uv);
                    add_directed_edge(vecs, adj0, deg0, v, M0, v, u, d_uv);
                } else {
                    int off = (l - 1) * N_VECS;
                    add_directed_edge(vecs, adj_hi, deg_hi, off + u, M_HI, u, v, d_uv);
                    add_directed_edge(vecs, adj_hi, deg_hi, off + v, M_HI, v, u, d_uv);
                }
            }
            if (blen > 0) {
                ep = beam_id[0];
            }
        }
        if (u_lvl > max_level) {
            entry_point = u;
            max_level = u_lvl;
        }
    }

    int64_t total_edges = 0;
    for (int i = 0; i < N_VECS; i++) {
        total_edges += deg0[i];
    }
    for (int i = 0; i < (MAX_LAYERS - 1) * N_VECS; i++) {
        total_edges += deg_hi[i];
    }

    int64_t search_evals = 0;
    int64_t recall_hits = 0;
    int64_t top1_hits = 0;
    double dist_sum = 0.0;
    U64 h = fnv64_u32(fnv64_u32(fnv64_init(), total_edges), entry_point);

    for (int q = 0; q < N_QUERIES; q++) {
        int ep = entry_point;
        for (int l = max_level; l >= 1; l--) {
            ep = greedy_descent(vecs, adj0, deg0, adj_hi, deg_hi, queries, q * DIM, ep, l,
                                &search_evals);
        }
        stamp++;
        int blen = search_layer(vecs, adj0, deg0, adj_hi, deg_hi, queries, q * DIM, ep, EF_SEARCH,
                                0, visited, stamp, beam_id, beam_dist, beam_exp, &search_evals);
        exact_topk(vecs, queries, q * DIM, gt_id, gt_dist);

        int k_lim = (blen < TOP_K) ? blen : TOP_K;
        if (k_lim > 0 && beam_id[0] == gt_id[0]) {
            top1_hits++;
        }
        for (int i = 0; i < k_lim; i++) {
            int hid = beam_id[i];
            double hd = beam_dist[i];
            dist_sum = dist_sum + hd;
            h = fnv64_u32(h, hid);
            h = fnv64_u32(h, round_e6(hd));
            for (int j = 0; j < TOP_K; j++) {
                if (hid == gt_id[j]) {
                    recall_hits++;
                    break;
                }
            }
        }
    }

    int64_t recall_ppm = (recall_hits * 1000000LL) / (int64_t)(N_QUERIES * TOP_K);
    int64_t dist_sum_e6 = round_e6(dist_sum);
    h = fnv64_u32(fnv64_u32(h, recall_hits), top1_hits);

    printf("bench=knn_hnsw_graph n=%d d=%d q=%d k=%d layers=%d edges=%lld build_evals=%lld "
           "search_evals=%lld top1=%lld/%d recall=%lld/%d recall_ppm=%lld dist_sum_e6=%lld "
           "fnv64=%08x%08x\n",
           N_VECS, DIM, N_QUERIES, TOP_K, MAX_LAYERS, (long long)total_edges,
           (long long)build_evals, (long long)search_evals, (long long)top1_hits, N_QUERIES,
           (long long)recall_hits, N_QUERIES * TOP_K, (long long)recall_ppm,
           (long long)dist_sum_e6, h.hi, h.lo);

    free(centers);
    free(vecs);
    free(queries);
    free(levels);
    free(adj0);
    free(deg0);
    free(adj_hi);
    free(deg_hi);
    free(visited);
    free(beam_id);
    free(beam_dist);
    free(beam_exp);
    free(gt_id);
    free(gt_dist);
    return 0;
}
