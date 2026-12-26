/*
 * POSIX `tsort` Deterministic Lexicographic Kahn Topological Sort Benchmark (C99):
 * Builds a deterministic 40,000-node, 160,000-edge DAG per round from a Fisher-Yates
 * hidden topological rank permutation, converts to CSR, runs binary min-heap Kahn
 * topological sort (lexicographically smallest valid order), verifies every edge
 * constraint and node bijection, and prints the 64-bit positional weighted checksum
 * and FNV-1a digest.
 *
 * Bit-exact C99 counterpart to `coreutils_tsort_kahn_order.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_NODES = 40000,
    N_EDGES = 160000,
    BASE_ROUNDS = 16,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 135792468,
    SEED_STRIDE = 26544357
};

static const uint64_t FNV_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV_PRIME = UINT64_C(0x00000100000001b3);

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & UINT64_C(0xff);
        h *= FNV_PRIME;
    }
    return h;
}

static inline uint64_t fnv_u64(uint64_t h, uint64_t u) {
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & UINT64_C(0xff);
        h *= FNV_PRIME;
    }
    return h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (argv[i][0] == '-' && argv[i][1] == '-' && argv[i][2] == 's' &&
            argv[i][3] == 'c' && argv[i][4] == 'a' && argv[i][5] == 'l' &&
            argv[i][6] == 'e' && argv[i][7] == '\0' && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

static inline void heap_push(int64_t *heap, int64_t *hsize, int64_t val) {
    int64_t idx = *hsize;
    heap[idx] = val;
    *hsize = idx + 1;
    while (idx > 0) {
        int64_t parent = (idx - 1) >> 1;
        if (heap[parent] > heap[idx]) {
            int64_t tmp = heap[parent];
            heap[parent] = heap[idx];
            heap[idx] = tmp;
            idx = parent;
        } else {
            break;
        }
    }
}

static inline int64_t heap_pop(int64_t *heap, int64_t *hsize) {
    int64_t min_val = heap[0];
    int64_t nh = *hsize - 1;
    *hsize = nh;
    if (nh <= 0) {
        return min_val;
    }
    heap[0] = heap[nh];
    int64_t idx = 0;
    for (;;) {
        int64_t left = idx * 2 + 1;
        int64_t right = left + 1;
        int64_t sm = idx;
        if (left < nh && heap[left] < heap[sm]) {
            sm = left;
        }
        if (right < nh && heap[right] < heap[sm]) {
            sm = right;
        }
        if (sm != idx) {
            int64_t tmp = heap[idx];
            heap[idx] = heap[sm];
            heap[sm] = tmp;
            idx = sm;
        } else {
            break;
        }
    }
    return min_val;
}

typedef struct {
    int64_t *perm;
    int64_t *edge_u;
    int64_t *edge_v;
    int64_t *out_deg;
    int64_t *in_deg;
    int64_t *row_ptr;
    int64_t *cursor;
    int64_t *col_idx;
    int64_t *heap;
    int64_t *order;
    int64_t *pos;
} Workspace;

static int alloc_workspace(Workspace *ws, int64_t n, int64_t m) {
    ws->perm = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    ws->edge_u = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    ws->edge_v = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    ws->out_deg = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    ws->in_deg = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    ws->row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    ws->cursor = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    ws->col_idx = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    ws->heap = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    ws->order = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    ws->pos = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!ws->perm || !ws->edge_u || !ws->edge_v || !ws->out_deg || !ws->in_deg ||
        !ws->row_ptr || !ws->cursor || !ws->col_idx || !ws->heap || !ws->order ||
        !ws->pos) {
        return 0;
    }
    return 1;
}

static void free_workspace(Workspace *ws) {
    free(ws->perm);
    free(ws->edge_u);
    free(ws->edge_v);
    free(ws->out_deg);
    free(ws->in_deg);
    free(ws->row_ptr);
    free(ws->cursor);
    free(ws->col_idx);
    free(ws->heap);
    free(ws->order);
    free(ws->pos);
}

typedef struct {
    int64_t emitted;
    int64_t heap_ops;
    int64_t verify_err;
    uint64_t wsum;
    int64_t first_node;
    int64_t mid_node;
    int64_t last_node;
} RoundResult;

static RoundResult run_round(Workspace *ws, int64_t round_idx, int64_t n, int64_t m) {
    int64_t s = lcg_next(((int64_t)SEED_BASE + round_idx * (int64_t)SEED_STRIDE) & (int64_t)M31);

    for (int64_t i = 0; i < n; ++i) {
        ws->perm[i] = i;
        ws->out_deg[i] = 0;
        ws->in_deg[i] = 0;
    }

    for (int64_t step = 0; step < n - 1; ++step) {
        int64_t i = n - 1 - step;
        s = lcg_next(s);
        int64_t j = (s >> 8) % (i + 1);
        int64_t tmp = ws->perm[i];
        ws->perm[i] = ws->perm[j];
        ws->perm[j] = tmp;
    }

    for (int64_t e = 0; e < n - 1; ++e) {
        int64_t rem = n - 1 - e;
        int64_t lim = rem < 16 ? rem : 16;
        s = lcg_next(s);
        int64_t b = e + 1 + ((s >> 8) % lim);
        int64_t u = ws->perm[e];
        int64_t v = ws->perm[b];
        ws->edge_u[e] = u;
        ws->edge_v[e] = v;
        ws->out_deg[u] += 1;
        ws->in_deg[v] += 1;
    }

    for (int64_t e = n - 1; e < m; ++e) {
        s = lcg_next(s);
        int64_t a = (s >> 8) % (n - 1);
        int64_t rem = n - 1 - a;
        int64_t lim = ((e & 3) == 0) ? rem : (rem < 64 ? rem : 64);
        s = lcg_next(s);
        int64_t b = a + 1 + ((s >> 8) % lim);
        int64_t u = ws->perm[a];
        int64_t v = ws->perm[b];
        ws->edge_u[e] = u;
        ws->edge_v[e] = v;
        ws->out_deg[u] += 1;
        ws->in_deg[v] += 1;
    }

    int64_t off = 0;
    ws->row_ptr[0] = 0;
    for (int64_t u = 0; u < n; ++u) {
        ws->cursor[u] = off;
        off += ws->out_deg[u];
        ws->row_ptr[u + 1] = off;
    }

    for (int64_t e = 0; e < m; ++e) {
        int64_t u = ws->edge_u[e];
        int64_t p = ws->cursor[u];
        ws->col_idx[p] = ws->edge_v[e];
        ws->cursor[u] = p + 1;
    }

    int64_t hsize = 0;
    int64_t heap_ops = 0;
    for (int64_t u = 0; u < n; ++u) {
        if (ws->in_deg[u] == 0) {
            heap_push(ws->heap, &hsize, u);
            heap_ops += 1;
        }
    }

    int64_t emitted = 0;
    while (hsize > 0) {
        int64_t u = heap_pop(ws->heap, &hsize);
        heap_ops += 1;
        ws->order[emitted] = u;
        ws->pos[u] = emitted;
        emitted += 1;
        int64_t start = ws->row_ptr[u];
        int64_t end = ws->row_ptr[u + 1];
        for (int64_t idx = start; idx < end; ++idx) {
            int64_t v = ws->col_idx[idx];
            int64_t nd = ws->in_deg[v] - 1;
            ws->in_deg[v] = nd;
            if (nd == 0) {
                heap_push(ws->heap, &hsize, v);
                heap_ops += 1;
            }
        }
    }

    int64_t verify_err = (emitted == n) ? 0 : 1;
    for (int64_t e = 0; e < m; ++e) {
        if (ws->pos[ws->edge_u[e]] >= ws->pos[ws->edge_v[e]]) {
            verify_err += 1;
        }
    }

    uint64_t wsum = 0;
    int64_t esum = 0;
    int64_t exor = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t v = ws->order[i];
        wsum += (uint64_t)(i + 1) * (uint64_t)(v + 1);
        esum += v;
        exor ^= v;
    }
    if (esum != (n * (n - 1)) / 2 || exor != 0) {
        verify_err += 1;
    }

    RoundResult rr;
    rr.emitted = emitted;
    rr.heap_ops = heap_ops;
    rr.verify_err = verify_err;
    rr.wsum = wsum;
    rr.first_node = ws->order[0];
    rr.mid_node = ws->order[n / 2];
    rr.last_node = ws->order[n - 1];
    return rr;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rounds = (int64_t)BASE_ROUNDS * scale;
    int64_t n = (int64_t)N_NODES;
    int64_t m = (int64_t)N_EDGES;

    Workspace ws;
    if (!alloc_workspace(&ws, n, m)) {
        free_workspace(&ws);
        return 2;
    }

    int64_t total_emitted = 0;
    int64_t total_heap_ops = 0;
    int64_t total_verify_err = 0;
    uint64_t total_wsum = 0;
    uint64_t fnv_h = FNV_OFFSET;

    for (int64_t r = 0; r < total_rounds; ++r) {
        RoundResult rr = run_round(&ws, r, n, m);
        total_emitted += rr.emitted;
        total_heap_ops += rr.heap_ops;
        total_verify_err += rr.verify_err;
        total_wsum += rr.wsum;

        fnv_h = fnv_u64(fnv_h, rr.wsum);
        fnv_h = fnv_i64(fnv_h, rr.first_node);
        fnv_h = fnv_i64(fnv_h, rr.mid_node);
        fnv_h = fnv_i64(fnv_h, rr.last_node);
        fnv_h = fnv_i64(fnv_h, rr.emitted);
        fnv_h = fnv_i64(fnv_h, rr.heap_ops);
    }

    fnv_h = fnv_i64(fnv_h, total_rounds);
    fnv_h = fnv_i64(fnv_h, total_emitted);
    fnv_h = fnv_i64(fnv_h, total_heap_ops);
    fnv_h = fnv_u64(fnv_h, total_wsum);

    int64_t ok = (total_verify_err == 0 && total_emitted == total_rounds * n) ? 1 : 0;

    printf(
        "coreutils_tsort_kahn_order scale=%" PRId64 " nodes=%" PRId64
        " edges=%" PRId64 " rounds=%" PRId64 " emitted=%" PRId64
        " heap_ops=%" PRId64 " ok=%" PRId64
        " weighted_checksum=%016" PRIx64 " fnv_checksum=%016" PRIx64 "\n",
        scale,
        n,
        m,
        total_rounds,
        total_emitted,
        total_heap_ops,
        ok,
        total_wsum,
        fnv_h
    );

    free_workspace(&ws);
    return ok ? 0 : 1;
}
