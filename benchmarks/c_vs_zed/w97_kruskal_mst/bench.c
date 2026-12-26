/*
 * Kruskal Minimum Spanning Tree with 4-Pass LSD Radix Edge Sort and
 * Path-Compressed Union-Find over 16,384 Vertices and 131,072 Edges (C99).
 *
 * Bit-exact C99 reference for `benchmarks/c_vs_zed/w97_kruskal_mst/bench.zed`.
 * Generates 131,072 deterministic weighted undirected edges over 16,384 vertices
 * (a spanning backbone plus deterministic pseudo-random chords), sorts packed
 * `(weight << 17) | edge_idx` keys via 4-pass 256-bucket LSD radix sort, runs
 * Kruskal's algorithm with two-pass path-compressed union-find by rank, and
 * prints the exact MST weight and verification checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_VERTICES = 16384,
    VERTEX_MASK = 16383,
    N_EDGES = 131072,
    EDGE_MASK = 131071,
    EDGE_SHIFT = 17,
    N_PASSES = 4,
    N_BUCKETS = 256,
    BYTE_MASK = 255,
    DST_SHIFT = 10,
};

static const int64_t SEED_GRAPH = 987654321LL;
static const int64_t M31 = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t W_MASK = 1073741823LL;

static inline int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static void build_edges(int64_t *eu, int64_t *ev, int64_t *keys) {
    int64_t rng = SEED_GRAPH;
    for (int i = 0; i < N_VERTICES - 1; i++) {
        rng = lcg_next(rng);
        int64_t w = (rng & W_MASK) + 1;
        eu[i] = i;
        ev[i] = i + 1;
        keys[i] = (w << EDGE_SHIFT) | (int64_t)i;
    }
    for (int i = N_VERTICES - 1; i < N_EDGES; i++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t r3 = lcg_next(r2);
        rng = r3;
        int64_t u = (r1 >> DST_SHIFT) & VERTEX_MASK;
        int64_t v0 = (r2 >> DST_SHIFT) & VERTEX_MASK;
        int64_t v = (v0 == u) ? ((u + 1) & VERTEX_MASK) : v0;
        int64_t w = (r3 & W_MASK) + 1;
        eu[i] = u;
        ev[i] = v;
        keys[i] = (w << EDGE_SHIFT) | (int64_t)i;
    }
}

static void radix_sort_edges(int64_t *keys, int64_t *tmp) {
    int counts[N_BUCKETS];
    int offsets[N_BUCKETS];
    int64_t *src = keys;
    int64_t *dst = tmp;

    for (int pass = 0; pass < N_PASSES; pass++) {
        int shift = EDGE_SHIFT + pass * 8;
        for (int b = 0; b < N_BUCKETS; b++) {
            counts[b] = 0;
        }
        for (int i = 0; i < N_EDGES; i++) {
            int b = (int)((src[i] >> shift) & BYTE_MASK);
            counts[b]++;
        }
        int acc = 0;
        for (int b = 0; b < N_BUCKETS; b++) {
            offsets[b] = acc;
            acc += counts[b];
        }
        for (int i = 0; i < N_EDGES; i++) {
            int64_t k = src[i];
            int b = (int)((k >> shift) & BYTE_MASK);
            int pos = offsets[b]++;
            dst[pos] = k;
        }
        int64_t *swap = src;
        src = dst;
        dst = swap;
    }
}

static int64_t uf_find(int64_t *parent, int64_t x) {
    int64_t root = x;
    while (parent[root] != root) {
        root = parent[root];
    }
    int64_t cur = x;
    while (parent[cur] != root) {
        int64_t nxt = parent[cur];
        parent[cur] = root;
        cur = nxt;
    }
    return root;
}

int main(void) {
    int64_t *eu = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *ev = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *keys = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *tmp = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *parent = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *rank = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    if (!eu || !ev || !keys || !tmp || !parent || !rank) {
        free(eu);
        free(ev);
        free(keys);
        free(tmp);
        free(parent);
        free(rank);
        return 1;
    }

    build_edges(eu, ev, keys);
    radix_sort_edges(keys, tmp);

    int sort_violations = 0;
    for (int i = 1; i < N_EDGES; i++) {
        if ((keys[i - 1] >> EDGE_SHIFT) > (keys[i] >> EDGE_SHIFT)) {
            sort_violations++;
        }
    }

    for (int i = 0; i < N_VERTICES; i++) {
        parent[i] = i;
        rank[i] = 0;
    }

    int64_t mst_weight = 0;
    int64_t mst_edges = 0;
    int64_t scanned = 0;
    int64_t min_mst_w = 0;
    int64_t max_mst_w = 0;
    int64_t mst_hash = 0;
    const int64_t target_edges = N_VERTICES - 1;

    for (int i = 0; i < N_EDGES && mst_edges < target_edges; i++) {
        scanned++;
        int64_t k = keys[i];
        int64_t w = k >> EDGE_SHIFT;
        int64_t idx = k & EDGE_MASK;
        int64_t ru = uf_find(parent, eu[idx]);
        int64_t rv = uf_find(parent, ev[idx]);
        if (ru != rv) {
            if (rank[ru] < rank[rv]) {
                parent[ru] = rv;
            } else if (rank[ru] > rank[rv]) {
                parent[rv] = ru;
            } else {
                parent[rv] = ru;
                rank[ru] = rank[ru] + 1;
            }
            if (mst_edges == 0) {
                min_mst_w = w;
            }
            max_mst_w = w;
            mst_weight += w;
            mst_edges++;
            mst_hash = ((mst_hash ^ (idx + 1)) * LCG_MUL + w) & M31;
        }
    }

    int64_t components = 0;
    for (int i = 0; i < N_VERTICES; i++) {
        if (parent[i] == i) {
            components++;
        }
    }

    int ok = (sort_violations == 0 && mst_edges == target_edges && components == 1) ? 1 : 0;

    printf(
        "w97_kruskal_mst v=%d e=%d mst_edges=%" PRId64 " components=%" PRId64
        " scanned=%" PRId64 " sort_violations=%d min_w=%" PRId64 " max_w=%" PRId64
        " mst_weight=%" PRId64 " mst_hash=%" PRId64 " ok=%d\n",
        N_VERTICES,
        N_EDGES,
        mst_edges,
        components,
        scanned,
        sort_violations,
        min_mst_w,
        max_mst_w,
        mst_weight,
        mst_hash,
        ok
    );

    free(eu);
    free(ev);
    free(keys);
    free(tmp);
    free(parent);
    free(rank);
    return ok ? 0 : 1;
}
