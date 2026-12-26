/*
 * Dense 256x256 All-Pairs Shortest Paths (Floyd-Warshall) Benchmark (C99 Reference).
 *
 * Deterministic dense 256-vertex integer-weighted directed graph (75% off-diagonal
 * edge density plus a strongly connected directed ring), O(N^3) Floyd-Warshall
 * dynamic programming relaxation, O(N^2) shortest-path invariant check, and exact
 * 64-bit FNV-1a distance-matrix checksum.
 *
 * Compile:
 *   gcc -O3 -ffp-contract=off benchmarks/c_vs_zed/w97_floyd_warshall/bench.c -o /tmp/c_bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_VERTICES = 256,
    VERTEX_MASK = 255,
    N_CELLS = 65536,
    INF_DIST = 1000000000,
    SEED_GRAPH = 987654321,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    EDGE_DROP_MASK = 3,
    RING_W_MASK = 63,
    RAND_W_MASK = 1023,
    W_SHIFT = 8,
    MAX_SCALE = 1000000
};

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static inline int64_t lcg_next(int64_t s) {
    return (((s & M31) * LCG_MUL) + LCG_INC) & M31;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= FNV_PRIME;
    }
    return h;
}

static int64_t build_graph(int64_t *dist) {
    int64_t rng = SEED_GRAPH;
    int64_t edge_cnt = 0;
    for (int i = 0; i < N_VERTICES; i++) {
        int base = i * N_VERTICES;
        int ring_next = (i + 1) & VERTEX_MASK;
        for (int j = 0; j < N_VERTICES; j++) {
            if (i == j) {
                dist[base + j] = 0;
            } else {
                rng = lcg_next(rng);
                if (j == ring_next) {
                    dist[base + j] = 1 + ((rng >> W_SHIFT) & RING_W_MASK);
                    edge_cnt++;
                } else if ((rng & EDGE_DROP_MASK) == 0) {
                    dist[base + j] = INF_DIST;
                } else {
                    dist[base + j] = 1 + ((rng >> W_SHIFT) & RAND_W_MASK);
                    edge_cnt++;
                }
            }
        }
    }
    return edge_cnt;
}

static int64_t floyd_warshall(int64_t *dist) {
    int64_t relax_cnt = 0;
    for (int k = 0; k < N_VERTICES; k++) {
        int row_k = k * N_VERTICES;
        for (int i = 0; i < N_VERTICES; i++) {
            if (i == k) {
                continue;
            }
            int row_i = i * N_VERTICES;
            int64_t dik = dist[row_i + k];
            if (dik >= INF_DIST) {
                continue;
            }
            for (int j = 0; j < N_VERTICES; j++) {
                int64_t cand = dik + dist[row_k + j];
                int idx = row_i + j;
                if (cand < dist[idx]) {
                    dist[idx] = cand;
                    relax_cnt++;
                }
            }
        }
    }
    return relax_cnt;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        acc = acc * 10 + (*p - '0');
        if (acc > MAX_SCALE) {
            return 1;
        }
    }
    return (acc > 0 && acc <= MAX_SCALE) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int64_t *dist = (int64_t *)malloc((size_t)N_CELLS * sizeof(int64_t));
    if (!dist) {
        return 2;
    }

    int64_t total_edges = 0;
    int64_t total_relax = 0;
    int64_t total_reachable = 0;
    int64_t global_max_dist = 0;
    int64_t total_dist_sum = 0;
    int64_t total_viol = 0;
    uint64_t h = FNV_OFFSET;

    for (int rep = 0; rep < scale; rep++) {
        int64_t edges = build_graph(dist);
        int64_t relax = floyd_warshall(dist);
        total_edges += edges;
        total_relax += relax;

        for (int i = 0; i < N_VERTICES; i++) {
            int row_i = i * N_VERTICES;
            int pivot = (i + 1) & VERTEX_MASK;
            int row_p = pivot * N_VERTICES;
            int64_t dip = dist[row_i + pivot];
            if (dist[row_i + i] != 0) {
                total_viol++;
            }
            for (int j = 0; j < N_VERTICES; j++) {
                int64_t d = dist[row_i + j];
                h = fnv_i64(h, d);
                if (d < INF_DIST) {
                    total_reachable++;
                    if (d > global_max_dist) {
                        global_max_dist = d;
                    }
                    total_dist_sum += d;
                }
                if (dip + dist[row_p + j] < d) {
                    total_viol++;
                }
            }
        }
    }

    int ok = (total_viol == 0 && total_reachable == (int64_t)scale * N_CELLS) ? 1 : 0;
    printf("w97_floyd_warshall scale=%d n=%d edges=%lld relax=%lld reachable=%lld "
           "max_dist=%lld dist_sum=%lld violations=%lld ok=%d fnv64=%016llx\n",
           scale, N_VERTICES, (long long)total_edges, (long long)total_relax,
           (long long)total_reachable, (long long)global_max_dist,
           (long long)total_dist_sum, (long long)total_viol, ok,
           (unsigned long long)h);

    free(dist);
    return ok ? 0 : 1;
}
