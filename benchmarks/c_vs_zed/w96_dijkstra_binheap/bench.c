/*
 * Binary-Heap Dijkstra Shortest-Path Benchmark (C99 Reference).
 *
 * Deterministic 8,192-vertex, 65,536-edge weighted directed CSR graph with an
 * array-backed binary min-heap and exact 64-bit FNV-1a distance-vector checksum.
 *
 * Compile:
 *   gcc -O3 -ffp-contract=off benchmarks/c_vs_zed/w96_dijkstra_binheap/bench.c -o /tmp/c_bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_VERTICES = 8192,
    VERTEX_MASK = 8191,
    DEG = 8,
    N_EDGES = 65536,
    BASE_SOURCES = 16,
    MAX_SCALE = 1000000,
    HEAP_CAP = 131072,
    INF_DIST = 1073741823,
    SEED_GRAPH = 1357924681,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    RING_W_MASK = 255,
    RAND_W_MASK = 1023,
    DST_SHIFT = 10,
    W_SHIFT = 16,
    SRC_STRIDE = 4099,
    SRC_OFFSET = 17
};

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    int64_t settled;
    int64_t relax_cnt;
    int64_t stale_cnt;
} SsspStats;

typedef struct {
    int64_t reachable;
    int64_t max_dist;
    int64_t dist_sum;
    int64_t violations;
    uint64_t h;
} VerifyStats;

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= FNV_PRIME;
    }
    return h;
}

static void build_graph(int64_t *row_ptr, int64_t *col_idx, int64_t *weights) {
    int64_t rng = SEED_GRAPH;
    for (int64_t u = 0; u < N_VERTICES; u++) {
        row_ptr[u] = u * DEG;
        int64_t base = u * DEG;
        for (int64_t k = 0; k < DEG; k++) {
            int64_t r1 = lcg_next(rng);
            int64_t r2 = lcg_next(r1);
            int64_t dst;
            int64_t w;
            if (k == 0) {
                dst = (u + 1) & VERTEX_MASK;
                w = 1 + ((r2 >> W_SHIFT) & RING_W_MASK);
            } else {
                int64_t raw = (r1 >> DST_SHIFT) & VERTEX_MASK;
                dst = (raw == u) ? ((u + 1) & VERTEX_MASK) : raw;
                w = 1 + ((r2 >> W_SHIFT) & RAND_W_MASK);
            }
            col_idx[base + k] = dst;
            weights[base + k] = w;
            rng = r2;
        }
    }
    row_ptr[N_VERTICES] = N_EDGES;
}

static inline int64_t heap_push(
    int64_t *h_key,
    int64_t *h_node,
    int64_t h_size,
    int64_t key,
    int64_t node
) {
    int64_t pos = h_size;
    while (pos > 0) {
        int64_t parent = (pos - 1) >> 1;
        if (h_key[parent] <= key) {
            break;
        }
        h_key[pos] = h_key[parent];
        h_node[pos] = h_node[parent];
        pos = parent;
    }
    h_key[pos] = key;
    h_node[pos] = node;
    return h_size + 1;
}

static inline int64_t heap_sift_down(
    int64_t *h_key,
    int64_t *h_node,
    int64_t h_size,
    int64_t key,
    int64_t node
) {
    int64_t pos = 0;
    for (;;) {
        int64_t left = (pos << 1) + 1;
        if (left >= h_size) {
            break;
        }
        int64_t right = left + 1;
        int64_t best = left;
        if (right < h_size && h_key[right] < h_key[left]) {
            best = right;
        }
        if (h_key[best] >= key) {
            break;
        }
        h_key[pos] = h_key[best];
        h_node[pos] = h_node[best];
        pos = best;
    }
    h_key[pos] = key;
    h_node[pos] = node;
    return h_size;
}

static SsspStats dijkstra_sssp(
    int64_t src,
    const int64_t *row_ptr,
    const int64_t *col_idx,
    const int64_t *weights,
    int64_t *dist,
    int64_t *h_key,
    int64_t *h_node
) {
    for (int64_t i = 0; i < N_VERTICES; i++) {
        dist[i] = INF_DIST;
    }
    dist[src] = 0;
    h_key[0] = 0;
    h_node[0] = src;
    int64_t h_size = 1;
    int64_t settled = 0;
    int64_t relax_cnt = 0;
    int64_t stale_cnt = 0;

    while (h_size > 0) {
        int64_t d = h_key[0];
        int64_t u = h_node[0];
        h_size--;
        if (h_size > 0) {
            int64_t last_k = h_key[h_size];
            int64_t last_n = h_node[h_size];
            h_size = heap_sift_down(h_key, h_node, h_size, last_k, last_n);
        }
        if (d > dist[u]) {
            stale_cnt++;
            continue;
        }
        settled++;
        int64_t e_begin = row_ptr[u];
        int64_t e_end = row_ptr[u + 1];
        for (int64_t e = e_begin; e < e_end; e++) {
            int64_t v = col_idx[e];
            int64_t nd = d + weights[e];
            if (nd < dist[v]) {
                dist[v] = nd;
                relax_cnt++;
                if (h_size < HEAP_CAP) {
                    h_size = heap_push(h_key, h_node, h_size, nd, v);
                }
            }
        }
    }

    SsspStats st = { settled, relax_cnt, stale_cnt };
    return st;
}

static VerifyStats verify_and_hash(
    int64_t src,
    const int64_t *row_ptr,
    const int64_t *col_idx,
    const int64_t *weights,
    const int64_t *dist,
    uint64_t h_in
) {
    uint64_t h = h_in;
    int64_t reachable = 0;
    int64_t max_dist = 0;
    int64_t dist_sum = 0;
    int64_t violations = (dist[src] == 0) ? 0 : 1;

    for (int64_t u = 0; u < N_VERTICES; u++) {
        int64_t du = dist[u];
        h = fnv_i64(h, du);
        if (du < INF_DIST) {
            reachable++;
            dist_sum += du;
            if (du > max_dist) {
                max_dist = du;
            }
            int64_t e_begin = row_ptr[u];
            int64_t e_end = row_ptr[u + 1];
            for (int64_t e = e_begin; e < e_end; e++) {
                int64_t v = col_idx[e];
                if (du + weights[e] < dist[v]) {
                    violations++;
                }
            }
        }
    }

    VerifyStats vs = { reachable, max_dist, dist_sum, violations, h };
    return vs;
}

static int parse_scale(int argc, char **argv) {
    if (argc < 2 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t a = 0;
    const char *s = argv[1];
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - (int)'0';
        if (d < 0 || d > 9 || a > MAX_SCALE) {
            return 1;
        }
        a = a * 10 + d;
    }
    if (a > 0 && a <= MAX_SCALE) {
        return (int)a;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_sources = BASE_SOURCES * scale;

    int64_t *row_ptr = (int64_t *)malloc((size_t)(N_VERTICES + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *weights = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *dist = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *h_key = (int64_t *)malloc((size_t)HEAP_CAP * sizeof(int64_t));
    int64_t *h_node = (int64_t *)malloc((size_t)HEAP_CAP * sizeof(int64_t));
    if (!row_ptr || !col_idx || !weights || !dist || !h_key || !h_node) {
        free(row_ptr);
        free(col_idx);
        free(weights);
        free(dist);
        free(h_key);
        free(h_node);
        return 2;
    }

    build_graph(row_ptr, col_idx, weights);

    int64_t total_settled = 0;
    int64_t total_relax = 0;
    int64_t total_stale = 0;
    int64_t total_reach = 0;
    int64_t global_max_dist = 0;
    int64_t total_dist_sum = 0;
    int64_t total_viol = 0;
    uint64_t h = FNV_OFFSET;

    for (int s_idx = 0; s_idx < total_sources; s_idx++) {
        int64_t src = ((int64_t)s_idx * SRC_STRIDE + SRC_OFFSET) & VERTEX_MASK;
        SsspStats st = dijkstra_sssp(src, row_ptr, col_idx, weights, dist, h_key, h_node);
        VerifyStats vs = verify_and_hash(src, row_ptr, col_idx, weights, dist, h);
        total_settled += st.settled;
        total_relax += st.relax_cnt;
        total_stale += st.stale_cnt;
        total_reach += vs.reachable;
        if (vs.max_dist > global_max_dist) {
            global_max_dist = vs.max_dist;
        }
        total_dist_sum += vs.dist_sum;
        total_viol += vs.violations;
        h = vs.h;
    }

    int ok = (total_viol == 0 && total_reach == (int64_t)total_sources * N_VERTICES &&
              total_settled == (int64_t)total_sources * N_VERTICES)
                 ? 1
                 : 0;

    printf("w96_dijkstra_binheap scale=%d vertices=%d edges=%d sources=%d "
           "settled=%lld relax=%lld stale=%lld reach=%lld max_dist=%lld "
           "dist_sum=%lld violations=%lld ok=%d checksum=%016llx\n",
           scale, N_VERTICES, N_EDGES, total_sources,
           (long long)total_settled, (long long)total_relax, (long long)total_stale,
           (long long)total_reach, (long long)global_max_dist,
           (long long)total_dist_sum, (long long)total_viol, ok,
           (unsigned long long)h);

    free(row_ptr);
    free(col_idx);
    free(weights);
    free(dist);
    free(h_key);
    free(h_node);
    return ok ? 0 : 1;
}
