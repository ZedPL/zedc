/*
 * Multi-Agent A* Pathfinding on Weighted 2D Terrain Maps Benchmark (C99 Reference).
 *
 * Generates deterministic 64x64 procedural weighted obstacle+terrain grids,
 * runs 8-directional octile-heuristic A* with a flat binary min-heap open set,
 * generation-stamped closed/g-score arrays, and full path reconstruction across
 * N * 32 queries (1x: N=1, 8x: N=8), reporting paths found, total path cost,
 * total path steps, nodes expanded, and a 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_W = 64,
    GRID_H = 64,
    GRID_SIZE = 4096,
    HEAP_CAP = 32768,
    QUERIES_PER_SCALE = 32,
    QUERIES_PER_MAP = 8,
    ORTHO_COST = 10,
    DIAG_COST = 14,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    LCG_MASK = 2147483647
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)v;
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
}

static inline int hill_weight(int x, int y, int map_idx) {
    int64_t bx = (int64_t)(x >> 3);
    int64_t by = (int64_t)(y >> 3);
    int64_t h = ((bx * 73856093LL) ^ (by * 19349663LL) ^ ((int64_t)(map_idx + 1) * 83492791LL)) &
                (int64_t)LCG_MASK;
    return (int)(h % 7);
}

static void build_grid(int *grid, int map_idx) {
    int64_t s = (135792468LL + (int64_t)map_idx * 1000003LL) & (int64_t)LCG_MASK;
    for (int idx = 0; idx < GRID_SIZE; idx++) {
        int x = idx & 63;
        int y = idx >> 6;
        s = lcg_next(s);
        int r = (int)(s >> 16);
        if ((r % 100) < 20) {
            grid[idx] = 0;
        } else {
            grid[idx] = 1 + (r % 9) + hill_weight(x, y, map_idx);
        }
    }
    for (int b = 0; b < 6; b++) {
        s = lcg_next(s);
        int horiz = (int)((s >> 16) & 1);
        s = lcg_next(s);
        int pos = 4 + (int)((s >> 16) % 56);
        s = lcg_next(s);
        int start_t = 2 + (int)((s >> 16) % 24);
        s = lcg_next(s);
        int wlen = 18 + (int)((s >> 16) % 18);
        s = lcg_next(s);
        int gap = start_t + 4 + (int)((s >> 16) % (wlen - 8));
        int end_t = start_t + wlen;
        if (end_t > 62) {
            end_t = 62;
        }
        for (int t = start_t; t < end_t; t++) {
            if (t != gap && t != gap + 1) {
                int c = horiz ? (pos * GRID_W + t) : (t * GRID_W + pos);
                grid[c] = 0;
            }
        }
    }
}

static int find_passable(const int *grid, int base, int forbid) {
    for (int k = 0; k < GRID_SIZE; k++) {
        int c = (base + k) & 4095;
        if (grid[c] > 0 && c != forbid) {
            return c;
        }
    }
    return base & 4095;
}

static inline int octile_h(int u, int gx, int gy) {
    int ux = u & 63;
    int uy = u >> 6;
    int dx = (ux >= gx) ? (ux - gx) : (gx - ux);
    int dy = (uy >= gy) ? (uy - gy) : (gy - uy);
    return (dx >= dy) ? (ORTHO_COST * dx + (DIAG_COST - ORTHO_COST) * dy)
                      : (ORTHO_COST * dy + (DIAG_COST - ORTHO_COST) * dx);
}

static inline int dir_dx(int d) {
    static const int DX[8] = {1, -1, 0, 0, 1, -1, 1, -1};
    return DX[d];
}

static inline int dir_dy(int d) {
    static const int DY[8] = {0, 0, 1, -1, 1, 1, -1, -1};
    return DY[d];
}

static inline void heap_push(int64_t *heap, int *hlen, int64_t key) {
    int i = *hlen;
    if (i >= HEAP_CAP) {
        return;
    }
    *hlen = i + 1;
    while (i > 0) {
        int p = (i - 1) >> 1;
        int64_t pk = heap[p];
        if (pk <= key) {
            break;
        }
        heap[i] = pk;
        i = p;
    }
    heap[i] = key;
}

static inline int64_t heap_pop(int64_t *heap, int *hlen) {
    int64_t top = heap[0];
    int nlen = *hlen - 1;
    *hlen = nlen;
    if (nlen <= 0) {
        return top;
    }
    int64_t last = heap[nlen];
    int i = 0;
    for (;;) {
        int l = (i << 1) + 1;
        if (l >= nlen) {
            break;
        }
        int r = l + 1;
        int best = (r < nlen && heap[r] < heap[l]) ? r : l;
        int64_t bk = heap[best];
        if (last <= bk) {
            break;
        }
        heap[i] = bk;
        i = best;
    }
    heap[i] = last;
    return top;
}

typedef struct {
    int64_t paths_found;
    int64_t total_cost;
    int64_t total_steps;
    int64_t nodes_expanded;
    uint64_t fnv64;
} BenchStats;

static BenchStats run_benchmark(int scale) {
    int total_queries = scale * QUERIES_PER_SCALE;
    int *grid = (int *)calloc(GRID_SIZE, sizeof(int));
    int *g_score = (int *)calloc(GRID_SIZE, sizeof(int));
    int *seen_gen = (int *)calloc(GRID_SIZE, sizeof(int));
    int *closed_gen = (int *)calloc(GRID_SIZE, sizeof(int));
    int *parent = (int *)calloc(GRID_SIZE, sizeof(int));
    int64_t *heap = (int64_t *)calloc(HEAP_CAP, sizeof(int64_t));

    BenchStats st = {0, 0, 0, 0, FNV64_OFFSET};

    for (int q = 0; q < total_queries; q++) {
        if ((q % QUERIES_PER_MAP) == 0) {
            build_grid(grid, q / QUERIES_PER_MAP);
        }
        int64_t qs = (987654321LL + (int64_t)q * 48271LL) & (int64_t)LCG_MASK;
        qs = lcg_next(qs);
        int sx0 = (int)((qs >> 16) & 31);
        qs = lcg_next(qs);
        int sy0 = (int)((qs >> 16) & 63);
        qs = lcg_next(qs);
        int gx0 = 32 + (int)((qs >> 16) & 31);
        qs = lcg_next(qs);
        int gy0 = (int)((qs >> 16) & 63);
        if ((q & 1) == 1) {
            int tx = sx0;
            sx0 = gx0;
            gx0 = tx;
            int ty = sy0;
            sy0 = gy0;
            gy0 = ty;
        }
        int start = find_passable(grid, sy0 * GRID_W + sx0, -1);
        int goal = find_passable(grid, gy0 * GRID_W + gx0, start);
        int gx = goal & 63;
        int gy = goal >> 6;
        int gen = q + 1;

        seen_gen[start] = gen;
        g_score[start] = 0;
        parent[start] = -1;
        int hlen = 0;
        int64_t h0 = (int64_t)octile_h(start, gx, gy);
        heap_push(heap, &hlen, (h0 << 12) | (int64_t)start);

        int found = 0;
        int64_t expanded = 0;

        while (hlen > 0 && !found) {
            int64_t key = heap_pop(heap, &hlen);
            int u = (int)(key & 4095);
            if (closed_gen[u] == gen) {
                continue;
            }
            closed_gen[u] = gen;
            expanded++;
            if (u == goal) {
                found = 1;
                break;
            }
            int ux = u & 63;
            int uy = u >> 6;
            int gu = g_score[u];
            for (int d = 0; d < 8; d++) {
                int dx = dir_dx(d);
                int dy = dir_dy(d);
                int nx = ux + dx;
                int ny = uy + dy;
                if (nx < 0 || nx >= GRID_W || ny < 0 || ny >= GRID_H) {
                    continue;
                }
                int v = (ny << 6) + nx;
                int w = grid[v];
                if (w <= 0) {
                    continue;
                }
                if (d >= 4) {
                    if (grid[(uy << 6) + nx] <= 0 || grid[(ny << 6) + ux] <= 0) {
                        continue;
                    }
                }
                if (closed_gen[v] == gen) {
                    continue;
                }
                int step = (d < 4) ? (ORTHO_COST * w) : (DIAG_COST * w);
                int ng = gu + step;
                if (seen_gen[v] != gen || ng < g_score[v]) {
                    seen_gen[v] = gen;
                    g_score[v] = ng;
                    parent[v] = u;
                    int64_t nf = (int64_t)(ng + octile_h(v, gx, gy));
                    heap_push(heap, &hlen, (nf << 12) | (int64_t)v);
                }
            }
        }

        st.nodes_expanded += expanded;
        if (found) {
            int64_t pcost = (int64_t)g_score[goal];
            int64_t psteps = 0;
            int cur = goal;
            while (cur >= 0 && cur != start && psteps < GRID_SIZE) {
                st.fnv64 = fnv64_u32(st.fnv64, cur);
                cur = parent[cur];
                psteps++;
            }
            st.fnv64 = fnv64_u32(st.fnv64, start);
            st.fnv64 = fnv64_u32(st.fnv64, pcost);
            st.fnv64 = fnv64_u32(st.fnv64, psteps);
            st.fnv64 = fnv64_u32(st.fnv64, expanded);
            st.paths_found++;
            st.total_cost += pcost;
            st.total_steps += psteps;
        } else {
            st.fnv64 = fnv64_u32(st.fnv64, 0);
            st.fnv64 = fnv64_u32(st.fnv64, start);
            st.fnv64 = fnv64_u32(st.fnv64, goal);
            st.fnv64 = fnv64_u32(st.fnv64, expanded);
        }
    }

    free(grid);
    free(g_score);
    free(seen_gen);
    free(closed_gen);
    free(parent);
    free(heap);
    return st;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    long long acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_queries = scale * QUERIES_PER_SCALE;
    BenchStats st = run_benchmark(scale);
    printf("astar_grid scale=%d grid=64x64 queries=%d\n", scale, total_queries);
    printf("result paths_found=%lld total_cost=%lld total_steps=%lld nodes_expanded=%lld fnv64=%016llx\n",
           (long long)st.paths_found,
           (long long)st.total_cost,
           (long long)st.total_steps,
           (long long)st.nodes_expanded,
           (unsigned long long)st.fnv64);
    return 0;
}
