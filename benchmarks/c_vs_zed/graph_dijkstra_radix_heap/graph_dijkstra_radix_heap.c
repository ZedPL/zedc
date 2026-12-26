/*
 * Single-Source Shortest Paths via Radix Min-Heap Dijkstra Benchmark (C99 Reference).
 *
 * Deterministic 32,768-node, 262,144-edge weighted directed CSR graph with an
 * intrusive zero-allocation 33-bucket monotone radix min-heap.
 *
 * Compile:
 *   gcc -O3 -ffp-contract=off graph_dijkstra_radix_heap.c -o c.bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_NODES = 32768,
    NODE_MASK = 32767,
    DEG = 8,
    N_EDGES = 262144,
    BASE_SOURCES = 1,
    N_BUCKETS = 33,
    POOL_CAP = 262160,
    INF_DIST = 1073741823,
    SEED_GRAPH = 1357924681,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345
};

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void init_msb8(int64_t *msb8) {
    msb8[0] = 0;
    for (int i = 1; i < 256; i++) {
        int b = 0;
        int x = i;
        while (x > 1) {
            x >>= 1;
            b++;
        }
        msb8[i] = b;
    }
}

static inline int64_t bucket_of(int64_t diff, const int64_t *msb8) {
    if (diff == 0) {
        return 0;
    }
    if (diff >= 65536) {
        if (diff >= 16777216) {
            return 25 + msb8[diff >> 24];
        }
        return 17 + msb8[diff >> 16];
    }
    if (diff >= 256) {
        return 9 + msb8[diff >> 8];
    }
    return 1 + msb8[diff];
}

static void build_graph(int64_t *row_ptr, int64_t *col_idx, int64_t *weights) {
    int64_t rng = SEED_GRAPH;
    for (int u = 0; u < N_NODES; u++) {
        row_ptr[u] = (int64_t)u * DEG;
        for (int k = 0; k < DEG; k++) {
            rng = lcg_next(rng);
            int64_t r1 = rng >> 7;
            rng = lcg_next(rng);
            int64_t r2 = rng >> 7;
            int64_t v = 0;
            int64_t w = 1;
            if (k == 0) {
                v = (u + 1) & NODE_MASK;
                w = 1 + (r2 & 15);
            } else if (k == 1) {
                v = (u + 128) & NODE_MASK;
                w = 4 + (r2 & 31);
            } else if (k == 2) {
                v = (u + 32767 - (r1 & 7)) & NODE_MASK;
                w = 8 + (r2 & 63);
            } else if (k <= 6) {
                v = (u + 1 + (r1 & 1023)) & NODE_MASK;
                w = 16 + (r2 & 255);
            } else {
                v = r1 & NODE_MASK;
                w = 64 + (r2 & 2047);
            }
            if (v == u) {
                v = (u + 1) & NODE_MASK;
            }
            int e = u * DEG + k;
            col_idx[e] = v;
            weights[e] = w;
        }
    }
    row_ptr[N_NODES] = N_EDGES;
}

typedef struct {
    int64_t settled;
    int64_t relax_cnt;
    int64_t pull_cnt;
} SsspStats;

static SsspStats dijkstra_sssp(
    int64_t src,
    const int64_t *row_ptr,
    const int64_t *col_idx,
    const int64_t *weights,
    const int64_t *msb8,
    int64_t *dist,
    int64_t *b_head,
    int64_t *pool_key,
    int64_t *pool_node,
    int64_t *pool_next
) {
    for (int i = 0; i < N_NODES; i++) {
        dist[i] = INF_DIST;
    }
    for (int b = 0; b < N_BUCKETS; b++) {
        b_head[b] = -1;
    }

    dist[src] = 0;
    pool_key[0] = 0;
    pool_node[0] = src;
    pool_next[0] = -1;
    b_head[0] = 0;

    int64_t pool_top = 1;
    int64_t heap_cnt = 1;
    int64_t last_min = 0;
    int64_t settled = 0;
    int64_t relax_cnt = 0;
    int64_t pull_cnt = 0;

    while (heap_cnt > 0) {
        if (b_head[0] == -1) {
            int64_t nb_src = 1;
            while (nb_src < N_BUCKETS && b_head[nb_src] == -1) {
                nb_src++;
            }
            int64_t cur = b_head[nb_src];
            int64_t new_min = INF_DIST;
            while (cur != -1) {
                int64_t k = pool_key[cur];
                if (k < new_min) {
                    new_min = k;
                }
                cur = pool_next[cur];
            }
            last_min = new_min;
            cur = b_head[nb_src];
            b_head[nb_src] = -1;
            while (cur != -1) {
                int64_t nxt = pool_next[cur];
                int64_t dst_b = bucket_of(pool_key[cur] ^ new_min, msb8);
                pool_next[cur] = b_head[dst_b];
                b_head[dst_b] = cur;
                cur = nxt;
            }
            pull_cnt++;
        }

        int64_t pop_idx = b_head[0];
        b_head[0] = pool_next[pop_idx];
        heap_cnt--;
        int64_t d = pool_key[pop_idx];
        int64_t u = pool_node[pop_idx];

        if (d != dist[u]) {
            continue;
        }
        settled++;

        int64_t e_end = row_ptr[u + 1];
        for (int64_t e = row_ptr[u]; e < e_end; e++) {
            int64_t v = col_idx[e];
            int64_t nd = d + weights[e];
            if (nd < dist[v]) {
                dist[v] = nd;
                int64_t dst_b = bucket_of(nd ^ last_min, msb8);
                int64_t idx = pool_top++;
                pool_key[idx] = nd;
                pool_node[idx] = v;
                pool_next[idx] = b_head[dst_b];
                b_head[dst_b] = idx;
                heap_cnt++;
                relax_cnt++;
            }
        }
    }

    SsspStats st = {settled, relax_cnt, pull_cnt};
    return st;
}

typedef struct {
    int64_t reachable;
    int64_t max_dist;
    int64_t dist_sum;
    int64_t violations;
    uint64_t h;
} VerifyStats;

static VerifyStats verify_and_hash(
    int64_t src,
    const int64_t *row_ptr,
    const int64_t *col_idx,
    const int64_t *weights,
    const int64_t *dist,
    uint64_t h0
) {
    int64_t reachable = 0;
    int64_t max_dist = 0;
    int64_t dist_sum = 0;
    int64_t violations = (dist[src] == 0) ? 0 : 1;
    uint64_t h = h0;

    for (int u = 0; u < N_NODES; u++) {
        int64_t du = dist[u];
        if (du < INF_DIST) {
            reachable++;
            dist_sum += du;
            if (du > max_dist) {
                max_dist = du;
            }
        }
        if ((u & 15) == 0) {
            h = fnv_i64(h, du);
        }
    }

    for (int u = 0; u < N_NODES; u++) {
        int64_t du = dist[u];
        if (du < INF_DIST) {
            int64_t e_end = row_ptr[u + 1];
            for (int64_t e = row_ptr[u]; e < e_end; e++) {
                if (dist[col_idx[e]] > du + weights[e]) {
                    violations++;
                }
            }
        }
    }

    h = fnv_i64(fnv_i64(fnv_i64(h, reachable), max_dist), dist_sum);
    VerifyStats vs = {reachable, max_dist, dist_sum, violations, h};
    return vs;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t a = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        a = a * 10 + (*p - '0');
        if (a > 1000000) {
            return 1;
        }
    }
    return (a > 0) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_sources = BASE_SOURCES * scale;

    int64_t *row_ptr = (int64_t *)malloc((size_t)(N_NODES + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *weights = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *msb8 = (int64_t *)malloc(256 * sizeof(int64_t));
    int64_t *dist = (int64_t *)malloc((size_t)N_NODES * sizeof(int64_t));
    int64_t *b_head = (int64_t *)malloc((size_t)N_BUCKETS * sizeof(int64_t));
    int64_t *pool_key = (int64_t *)malloc((size_t)POOL_CAP * sizeof(int64_t));
    int64_t *pool_node = (int64_t *)malloc((size_t)POOL_CAP * sizeof(int64_t));
    int64_t *pool_next = (int64_t *)malloc((size_t)POOL_CAP * sizeof(int64_t));

    if (!row_ptr || !col_idx || !weights || !msb8 || !dist || !b_head ||
        !pool_key || !pool_node || !pool_next) {
        return 1;
    }

    init_msb8(msb8);
    build_graph(row_ptr, col_idx, weights);

    int64_t total_settled = 0;
    int64_t total_relax = 0;
    int64_t total_pulls = 0;
    int64_t total_reach = 0;
    int64_t global_max_dist = 0;
    int64_t total_dist_sum = 0;
    int64_t total_viol = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int s_idx = 0; s_idx < total_sources; s_idx++) {
        int64_t src = ((int64_t)s_idx * 4099 + 17) & NODE_MASK;
        SsspStats st = dijkstra_sssp(
            src, row_ptr, col_idx, weights, msb8,
            dist, b_head, pool_key, pool_node, pool_next
        );
        VerifyStats vs = verify_and_hash(src, row_ptr, col_idx, weights, dist, h);
        total_settled += st.settled;
        total_relax += st.relax_cnt;
        total_pulls += st.pull_cnt;
        total_reach += vs.reachable;
        if (vs.max_dist > global_max_dist) {
            global_max_dist = vs.max_dist;
        }
        total_dist_sum += vs.dist_sum;
        total_viol += vs.violations;
        h = fnv_i64(fnv_i64(fnv_i64(vs.h, st.settled), st.relax_cnt), st.pull_cnt);
    }

    int ok = (total_viol == 0 && total_reach == (int64_t)total_sources * N_NODES &&
              total_settled == (int64_t)total_sources * N_NODES)
                 ? 1
                 : 0;
    h = fnv_i64(fnv_i64(fnv_i64(h, total_sources), global_max_dist), total_dist_sum);

    printf("graph_dijkstra_radix_heap scale=%d nodes=%d edges=%d sources=%d "
           "settled=%lld relax=%lld pulls=%lld reach=%lld max_dist=%lld "
           "dist_sum=%lld violations=%lld ok=%d checksum=%016llx\n",
           scale, N_NODES, N_EDGES, total_sources,
           (long long)total_settled, (long long)total_relax, (long long)total_pulls,
           (long long)total_reach, (long long)global_max_dist,
           (long long)total_dist_sum, (long long)total_viol, ok,
           (unsigned long long)h);

    free(row_ptr);
    free(col_idx);
    free(weights);
    free(msb8);
    free(dist);
    free(b_head);
    free(pool_key);
    free(pool_node);
    free(pool_next);
    return ok ? 0 : 1;
}
