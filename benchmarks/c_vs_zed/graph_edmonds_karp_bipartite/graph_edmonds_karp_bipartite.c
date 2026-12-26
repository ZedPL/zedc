/*
 * Hopcroft-Karp Maximum Bipartite Matching on a Deterministic 8000x8000 Sparse
 * Bipartite Graph (64,000 Edges) — C99 Reference.
 *
 * Builds a deterministic simple sparse bipartite graph in CSR format
 * (8000 left vertices, 8000 right vertices, 64,000 edges), computes the
 * maximum cardinality matching via iterative Hopcroft-Karp (level-graph BFS
 * plus current-arc iterative DFS), certifies optimality via Konig's minimum
 * vertex cover theorem, and outputs the exact matching cardinality and 64-bit
 * FNV-1a matched-vertex checksum.
 *
 * Build:
 *   gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       graph_edmonds_karp_bipartite.c -o graph_edmonds_karp_bipartite -lm
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LEFT = 8000,
    N_RIGHT = 8000,
    M_EDGES = 64000,
    INF_DIST = 1000000000
};

static const uint32_t M31 = 2147483647u;
static const uint64_t LCG_MUL = 1103515245ull;
static const uint64_t LCG_INC = 12345ull;
static const uint32_t SEED_BASE = 246813579u;
static const uint32_t SEED_STRIDE = 26544357u;
static const uint64_t FNV_OFFSET = 14695981039346656037ull;
static const uint64_t FNV_PRIME = 1099511628211ull;

typedef struct {
    int *row_ptr;
    int *col_idx;
    int *pair_u;
    int *pair_v;
    int *dist;
    int *queue;
    int *cur_iter;
    int *stk_u;
    int *stk_v;
    int *right_cover;
} HkState;

typedef struct {
    int64_t matching;
    int64_t phases;
    int64_t cover;
    int64_t verify_err;
    uint64_t hash;
} RoundResult;

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & M31) * LCG_MUL + LCG_INC) & (uint64_t)M31);
}

static uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (uint8_t)((u >> (k * 8)) & 255ull));
    }
    return h;
}

static int deg_for_u(int u) {
    int r = u & 3;
    if (r == 0) {
        return 10;
    }
    if (r == 3) {
        return 6;
    }
    return 8;
}

static int contains_range(const int *col_idx, int start, int stop, int v) {
    for (int i = start; i < stop; i++) {
        if (col_idx[i] == v) {
            return 1;
        }
    }
    return 0;
}

static void build_graph(int round_idx, int *row_ptr, int *col_idx) {
    uint32_t seed = (uint32_t)(((uint64_t)SEED_BASE + (uint64_t)round_idx * SEED_STRIDE) & M31);
    int pos = 0;
    row_ptr[0] = 0;
    for (int u = 0; u < N_LEFT; u++) {
        int start = pos;
        int deg = deg_for_u(u);
        int band_base = (u * 3 + 7 + round_idx * 17) % N_RIGHT;
        int mid_base = (u * 5 + 13 + round_idx * 29) % N_RIGHT;
        for (int k = 0; k < deg; k++) {
            seed = lcg_next(seed);
            int cand;
            if (k < 2) {
                cand = (band_base + (int)(seed % 48u)) % N_RIGHT;
            } else if (k < 4) {
                cand = (mid_base + (int)(seed % 256u)) % N_RIGHT;
            } else {
                cand = (int)(seed % (uint32_t)N_RIGHT);
            }
            while (contains_range(col_idx, start, pos, cand)) {
                cand = (cand + 1) % N_RIGHT;
            }
            col_idx[pos] = cand;
            pos++;
        }
        row_ptr[u + 1] = pos;
    }
}

static int hk_bfs(HkState *st) {
    int q_head = 0;
    int q_tail = 0;
    int dist_nil = INF_DIST;
    for (int u = 0; u < N_LEFT; u++) {
        if (st->pair_u[u] == -1) {
            st->dist[u] = 0;
            st->queue[q_tail++] = u;
        } else {
            st->dist[u] = INF_DIST;
        }
    }
    while (q_head < q_tail) {
        int u = st->queue[q_head++];
        int du = st->dist[u];
        if (du < dist_nil) {
            int e_end = st->row_ptr[u + 1];
            for (int e = st->row_ptr[u]; e < e_end; e++) {
                int v = st->col_idx[e];
                int pu = st->pair_v[v];
                if (pu == -1) {
                    if (dist_nil == INF_DIST) {
                        dist_nil = du + 1;
                    }
                } else if (st->dist[pu] == INF_DIST) {
                    st->dist[pu] = du + 1;
                    st->queue[q_tail++] = pu;
                }
            }
        }
    }
    return dist_nil;
}

static int hk_dfs_from(HkState *st, int start_u, int dist_nil) {
    st->stk_u[0] = start_u;
    int sp = 1;
    while (sp > 0) {
        int u = st->stk_u[sp - 1];
        int e = st->cur_iter[u];
        int e_end = st->row_ptr[u + 1];
        if (e >= e_end) {
            st->dist[u] = INF_DIST;
            sp--;
        } else {
            st->cur_iter[u] = e + 1;
            int v = st->col_idx[e];
            int pu = st->pair_v[v];
            int du = st->dist[u];
            if (pu == -1) {
                if (du + 1 == dist_nil) {
                    st->stk_v[sp - 1] = v;
                    for (int k = 0; k < sp; k++) {
                        int uk = st->stk_u[k];
                        int vk = st->stk_v[k];
                        st->pair_u[uk] = vk;
                        st->pair_v[vk] = uk;
                        st->dist[uk] = INF_DIST;
                    }
                    return 1;
                }
            } else if (st->dist[pu] == du + 1) {
                st->stk_v[sp - 1] = v;
                st->stk_u[sp] = pu;
                sp++;
            }
        }
    }
    return 0;
}

static RoundResult verify_and_hash(
    int round_idx,
    int64_t matching,
    int64_t phases,
    HkState *st,
    uint64_t h
) {
    int64_t verify_err = (st->row_ptr[N_LEFT] != M_EDGES) ? 1 : 0;
    int64_t matched_u = 0;
    int64_t cover_left = 0;
    for (int u = 0; u < N_LEFT; u++) {
        int v = st->pair_u[u];
        if (v != -1) {
            matched_u++;
            if (v < 0 || v >= N_RIGHT || st->pair_v[v] != u ||
                !contains_range(st->col_idx, st->row_ptr[u], st->row_ptr[u + 1], v)) {
                verify_err++;
            }
        }
        if (st->dist[u] == INF_DIST) {
            cover_left++;
        } else {
            int e_end = st->row_ptr[u + 1];
            for (int e = st->row_ptr[u]; e < e_end; e++) {
                st->right_cover[st->col_idx[e]] = 1;
            }
        }
    }
    int64_t matched_v = 0;
    int64_t cover_right = 0;
    for (int v = 0; v < N_RIGHT; v++) {
        if (st->pair_v[v] != -1) {
            matched_v++;
        }
        if (st->right_cover[v] != 0) {
            cover_right++;
        }
    }
    int64_t cover = cover_left + cover_right;
    if (matched_u != matching || matched_v != matching || cover != matching) {
        verify_err++;
    }
    for (int u = 0; u < N_LEFT; u++) {
        if (st->dist[u] < INF_DIST) {
            int e_end = st->row_ptr[u + 1];
            for (int e = st->row_ptr[u]; e < e_end; e++) {
                if (st->right_cover[st->col_idx[e]] == 0) {
                    verify_err++;
                }
            }
        }
    }

    h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, round_idx), matching), phases), cover);
    for (int u = 0; u < N_LEFT; u++) {
        h = fnv_i64(h, st->pair_u[u]);
    }
    for (int v = 0; v < N_RIGHT; v++) {
        h = fnv_i64(h, st->pair_v[v]);
    }

    RoundResult res = {matching, phases, cover, verify_err, h};
    return res;
}

static RoundResult run_round(int round_idx, HkState *st, uint64_t h) {
    build_graph(round_idx, st->row_ptr, st->col_idx);
    for (int u = 0; u < N_LEFT; u++) {
        st->pair_u[u] = -1;
    }
    for (int v = 0; v < N_RIGHT; v++) {
        st->pair_v[v] = -1;
        st->right_cover[v] = 0;
    }

    int64_t matching = 0;
    int64_t phases = 0;
    for (;;) {
        int dist_nil = hk_bfs(st);
        if (dist_nil == INF_DIST) {
            break;
        }
        phases++;
        for (int u = 0; u < N_LEFT; u++) {
            st->cur_iter[u] = st->row_ptr[u];
        }
        int64_t augmented = 0;
        for (int u = 0; u < N_LEFT; u++) {
            if (st->pair_u[u] == -1) {
                augmented += hk_dfs_from(st, u, dist_nil);
            }
        }
        matching += augmented;
        if (augmented == 0) {
            break;
        }
    }

    return verify_and_hash(round_idx, matching, phases, st, h);
}

static int parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);

    HkState st;
    st.row_ptr = (int *)malloc((size_t)(N_LEFT + 1) * sizeof(int));
    st.col_idx = (int *)malloc((size_t)M_EDGES * sizeof(int));
    st.pair_u = (int *)malloc((size_t)N_LEFT * sizeof(int));
    st.pair_v = (int *)malloc((size_t)N_RIGHT * sizeof(int));
    st.dist = (int *)malloc((size_t)N_LEFT * sizeof(int));
    st.queue = (int *)malloc((size_t)N_LEFT * sizeof(int));
    st.cur_iter = (int *)malloc((size_t)N_LEFT * sizeof(int));
    st.stk_u = (int *)malloc((size_t)N_LEFT * sizeof(int));
    st.stk_v = (int *)malloc((size_t)N_LEFT * sizeof(int));
    st.right_cover = (int *)malloc((size_t)N_RIGHT * sizeof(int));

    if (!st.row_ptr || !st.col_idx || !st.pair_u || !st.pair_v || !st.dist ||
        !st.queue || !st.cur_iter || !st.stk_u || !st.stk_v || !st.right_cover) {
        return 2;
    }

    int64_t total_matching = 0;
    int64_t total_phases = 0;
    int64_t total_cover = 0;
    int64_t total_err = 0;
    uint64_t h = FNV_OFFSET;

    for (int r = 0; r < scale; r++) {
        RoundResult rr = run_round(r, &st, h);
        total_matching += rr.matching;
        total_phases += rr.phases;
        total_cover += rr.cover;
        total_err += rr.verify_err;
        h = rr.hash;
    }

    int ok = (total_err == 0) && (total_matching > 0) && (total_phases > 0) &&
             (total_cover == total_matching);
    printf(
        "graph_edmonds_karp_bipartite scale=%d left=%d right=%d edges=%d"
        " matching=%" PRId64 " phases=%" PRId64 " cover=%" PRId64
        " ok=%d checksum=%016" PRIx64 "\n",
        scale,
        N_LEFT,
        N_RIGHT,
        M_EDGES,
        total_matching,
        total_phases,
        total_cover,
        ok ? 1 : 0,
        h
    );

    free(st.row_ptr);
    free(st.col_idx);
    free(st.pair_u);
    free(st.pair_v);
    free(st.dist);
    free(st.queue);
    free(st.cur_iter);
    free(st.stk_u);
    free(st.stk_v);
    free(st.right_cover);
    return ok ? 0 : 1;
}
