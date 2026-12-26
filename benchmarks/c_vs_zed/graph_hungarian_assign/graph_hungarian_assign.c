/*
 * O(n^3) Kuhn-Munkres / Hungarian (Jonker-Volgenant Shortest Augmenting Path)
 * Optimal Linear Assignment Solver Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG schedule, zero external inputs):
 *   - N = 160 (160x160 dense minimum-cost bipartite assignment)
 *   - 32 * scale instances cycling across 4 cost-matrix families:
 *       0: Dense uniform random
 *       1: 2D Manhattan geometric assignment with jitter
 *       2: Degenerate tie-heavy low-rank + small noise
 *       3: Skewed corridor + heavy-tail quadratic costs
 *   - Exact LP duality & complementary slackness optimality certificate per instance
 *   - Split-32 64-bit FNV-1a checksum over costs, dual potentials, and matchings
 *
 * Compile:
 *   gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *       graph_hungarian_assign.c -o /tmp/hungarian_c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_DIM 160
#define BASE_INSTANCES 32
#define INF_COST ((int64_t)1000000000000000LL)
#define SEED_BASE 246813579LL
#define SEED_STRIDE 2654435761LL
#define LCG_MASK 2147483647LL
#define FNV_HI_INIT 3421674724ULL
#define FNV_LO_INIT 2216829733ULL
#define U32_MASK 4294967295ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    int64_t cost[N_DIM * N_DIM];
    int64_t u[N_DIM + 1];
    int64_t v[N_DIM + 1];
    int64_t minv[N_DIM + 1];
    int64_t p[N_DIM + 1];
    int64_t way[N_DIM + 1];
    int64_t used[N_DIM + 1];
    int64_t match_row[N_DIM + 1];
    int64_t aux_a[N_DIM];
    int64_t aux_b[N_DIM];
    int64_t aux_c[N_DIM];
    int64_t aux_d[N_DIM];
} HungarianWorkspace;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static int64_t iabs64(int64_t x) {
    return x < 0 ? -x : x;
}

static Hash64 fnv_byte(Hash64 h, uint64_t b) {
    uint64_t x = h.lo ^ (b & 255ULL);
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & U32_MASK;
    Hash64 out;
    out.hi = nh;
    out.lo = prod & U32_MASK;
    return out;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (uv >> (k * 8)) & 255ULL);
    }
    return h;
}

static void generate_cost_matrix(HungarianWorkspace *ws, int64_t inst_idx) {
    int64_t seed = (SEED_BASE + inst_idx * SEED_STRIDE) & LCG_MASK;
    int64_t family = inst_idx & 3;

    if (family == 0) {
        for (int i = 0; i < N_DIM; i++) {
            int row_off = i * N_DIM;
            for (int j = 0; j < N_DIM; j++) {
                seed = lcg_next(seed);
                ws->cost[row_off + j] = 1 + (seed % 100000);
            }
        }
    } else if (family == 1) {
        for (int i = 0; i < N_DIM; i++) {
            seed = lcg_next(seed);
            ws->aux_a[i] = seed % 1000;
            seed = lcg_next(seed);
            ws->aux_b[i] = seed % 1000;
            seed = lcg_next(seed);
            ws->aux_c[i] = seed % 1000;
            seed = lcg_next(seed);
            ws->aux_d[i] = seed % 1000;
        }
        for (int i = 0; i < N_DIM; i++) {
            int row_off = i * N_DIM;
            int64_t ax = ws->aux_a[i];
            int64_t ay = ws->aux_b[i];
            for (int j = 0; j < N_DIM; j++) {
                seed = lcg_next(seed);
                int64_t dist = iabs64(ax - ws->aux_c[j]) + iabs64(ay - ws->aux_d[j]);
                ws->cost[row_off + j] = dist + (seed % 17);
            }
        }
    } else if (family == 2) {
        for (int i = 0; i < N_DIM; i++) {
            seed = lcg_next(seed);
            ws->aux_a[i] = seed % 5000;
            seed = lcg_next(seed);
            ws->aux_b[i] = seed % 5000;
        }
        for (int i = 0; i < N_DIM; i++) {
            int row_off = i * N_DIM;
            int64_t rb = ws->aux_a[i];
            for (int j = 0; j < N_DIM; j++) {
                seed = lcg_next(seed);
                ws->cost[row_off + j] = rb + ws->aux_b[j] + (seed % 23);
            }
        }
    } else {
        for (int i = 0; i < N_DIM; i++) {
            int row_off = i * N_DIM;
            for (int j = 0; j < N_DIM; j++) {
                seed = lcg_next(seed);
                int64_t d = iabs64((int64_t)i - (int64_t)j);
                int64_t corr = (d <= 6) ? (d * 13) : (400 + ((d * d) % 3500));
                ws->cost[row_off + j] = corr + (seed % 2500);
            }
        }
    }
}

static void solve_hungarian(
    HungarianWorkspace *ws,
    int64_t *out_dual_steps,
    int64_t *out_aug_edges
) {
    int64_t dual_steps = 0;
    int64_t aug_edges = 0;

    for (int j = 0; j <= N_DIM; j++) {
        ws->u[j] = 0;
        ws->v[j] = 0;
        ws->p[j] = 0;
        ws->way[j] = 0;
    }

    for (int i = 1; i <= N_DIM; i++) {
        ws->p[0] = i;
        int j0 = 0;
        for (int j = 0; j <= N_DIM; j++) {
            ws->minv[j] = INF_COST;
            ws->used[j] = 0;
        }

        for (;;) {
            ws->used[j0] = 1;
            int64_t i0 = ws->p[j0];
            int64_t row_off = (i0 - 1) * N_DIM;
            int64_t ui0 = ws->u[i0];
            int64_t delta = INF_COST;
            int j1 = 0;

            for (int j = 1; j <= N_DIM; j++) {
                if (ws->used[j] == 0) {
                    int64_t cur = ws->cost[row_off + (j - 1)] - ui0 - ws->v[j];
                    if (cur < ws->minv[j]) {
                        ws->minv[j] = cur;
                        ws->way[j] = j0;
                    }
                    if (ws->minv[j] < delta) {
                        delta = ws->minv[j];
                        j1 = j;
                    }
                }
            }

            for (int j = 0; j <= N_DIM; j++) {
                if (ws->used[j] != 0) {
                    ws->u[ws->p[j]] += delta;
                    ws->v[j] -= delta;
                } else {
                    ws->minv[j] -= delta;
                }
            }

            dual_steps += 1;
            j0 = j1;
            if (ws->p[j0] == 0) {
                break;
            }
        }

        for (;;) {
            int j1 = (int)ws->way[j0];
            ws->p[j0] = ws->p[j1];
            aug_edges += 1;
            j0 = j1;
            if (j0 == 0) {
                break;
            }
        }
    }

    *out_dual_steps = dual_steps;
    *out_aug_edges = aug_edges;
}

static int64_t verify_assignment(HungarianWorkspace *ws, int64_t *out_cost) {
    int64_t err = 0;
    for (int i = 0; i <= N_DIM; i++) {
        ws->match_row[i] = 0;
    }

    for (int j = 1; j <= N_DIM; j++) {
        int64_t r = ws->p[j];
        if (r < 1 || r > N_DIM) {
            err += 1;
        } else if (ws->match_row[r] != 0) {
            err += 1;
        } else {
            ws->match_row[r] = j;
        }
    }

    int64_t primal_cost = 0;
    int64_t dual_sum = 0;
    for (int i = 1; i <= N_DIM; i++) {
        int64_t j = ws->match_row[i];
        if (j < 1 || j > N_DIM) {
            err += 1;
        } else {
            int64_t cij = ws->cost[(i - 1) * N_DIM + (j - 1)];
            primal_cost += cij;
            if (ws->u[i] + ws->v[j] != cij) {
                err += 1;
            }
        }
        dual_sum += ws->u[i] + ws->v[i];
    }

    for (int i = 1; i <= N_DIM; i++) {
        int row_off = (i - 1) * N_DIM;
        int64_t ui = ws->u[i];
        for (int j = 1; j <= N_DIM; j++) {
            if (ui + ws->v[j] > ws->cost[row_off + (j - 1)]) {
                err += 1;
            }
        }
    }

    if (primal_cost != dual_sum || primal_cost != -ws->v[0]) {
        err += 1;
    }

    *out_cost = primal_cost;
    return err == 0 ? 1 : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc < 2) {
        return 1;
    }
    int64_t s = 0;
    const char *p = argv[1];
    while (*p >= '0' && *p <= '9') {
        s = s * 10 + (*p - '0');
        p++;
    }
    return s > 0 ? s : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_instances = BASE_INSTANCES * scale;

    HungarianWorkspace *ws = (HungarianWorkspace *)malloc(sizeof(HungarianWorkspace));
    if (ws == NULL) {
        return 2;
    }

    int64_t total_cost = 0;
    int64_t total_dual_steps = 0;
    int64_t total_aug_edges = 0;
    int64_t verified_ok = 0;
    Hash64 h;
    h.hi = FNV_HI_INIT;
    h.lo = FNV_LO_INIT;

    for (int64_t inst = 0; inst < total_instances; inst++) {
        int64_t dual_steps = 0;
        int64_t aug_edges = 0;
        int64_t opt_cost = 0;

        generate_cost_matrix(ws, inst);
        solve_hungarian(ws, &dual_steps, &aug_edges);
        int64_t ok = verify_assignment(ws, &opt_cost);

        total_cost += opt_cost;
        total_dual_steps += dual_steps;
        total_aug_edges += aug_edges;
        verified_ok += ok;

        h = fnv_i64(h, opt_cost);
        h = fnv_i64(h, dual_steps);
        h = fnv_i64(h, aug_edges);
        h = fnv_i64(h, ok);
        for (int i = 1; i <= N_DIM; i++) {
            h = fnv_i64(h, ws->match_row[i]);
            h = fnv_i64(h, ws->u[i]);
            h = fnv_i64(h, ws->v[i]);
        }
    }

    printf(
        "graph_hungarian_assign scale=%lld instances=%lld n=%d total_cost=%lld "
        "dual_steps=%lld aug_edges=%lld opt_check=%lld/%lld fnv64=%08llx%08llx\n",
        (long long)scale,
        (long long)total_instances,
        N_DIM,
        (long long)total_cost,
        (long long)total_dual_steps,
        (long long)total_aug_edges,
        (long long)verified_ok,
        (long long)total_instances,
        (unsigned long long)h.hi,
        (unsigned long long)h.lo
    );

    free(ws);
    return verified_ok == total_instances ? 0 : 1;
}
