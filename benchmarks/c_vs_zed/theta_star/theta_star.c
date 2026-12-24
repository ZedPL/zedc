/*
 * 2D Any-Angle Theta* Pathfinding Engine Benchmark (C99 Reference).
 *
 * Generates deterministic 64x64 procedural obstacle grids and runs N * 32 start-to-goal
 * queries (1x: N=1 => 32 queries, 8x: N=8 => 256 queries). Each query executes both
 * 8-directional Euclidean Grid A* and Basic Any-Angle Theta* (Bresenham line-of-sight
 * smoothing with corner-cutting prevention) on a flat binary min-heap open set with
 * generation-stamped closed/g-score arrays, comparing shortest any-angle path length
 * and waypoint count against Grid A*, and folding all reconstructed paths into FNV-1a.
 */

#include <math.h>
#include <stdbool.h>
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
    ORTHO_COST = 10000,
    DIAG_COST = 14142
};

static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MASK = 2147483647LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const int DIR_DX[8] = {1, -1, 0, 0, 1, -1, 1, -1};
static const int DIR_DY[8] = {0, 0, 1, -1, 1, 1, -1, -1};

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) & LCG_MASK;
}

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

static inline int64_t edge_cost(int a, int b) {
    int dx = (a & 63) - (b & 63);
    int dy = (a >> 6) - (b >> 6);
    return (int64_t)(sqrt((double)(dx * dx + dy * dy)) * 10000.0 + 0.5);
}

static inline int64_t euclid_h(int v, int gx, int gy) {
    int dx = (v & 63) - gx;
    int dy = (v >> 6) - gy;
    return (int64_t)(sqrt((double)(dx * dx + dy * dy)) * 10000.0);
}

/* Populates a 64x64 procedural obstacle map with scattered blocks and slotted walls. */
static void build_grid(int *grid, int map_idx) {
    int64_t s = (135792468LL + (int64_t)map_idx * 1000003LL) & LCG_MASK;
    for (int idx = 0; idx < GRID_SIZE; idx++) {
        s = lcg_next(s);
        int64_t r = s >> 16;
        grid[idx] = ((r % 100) < 12) ? 1 : 0;
    }
    for (int b = 0; b < 6; b++) {
        s = lcg_next(s);
        int horiz = (int)((s >> 16) & 1);
        s = lcg_next(s);
        int pos = 4 + (int)((s >> 16) % 56);
        s = lcg_next(s);
        int start_t = 2 + (int)((s >> 16) % 24);
        s = lcg_next(s);
        int wlen = 16 + (int)((s >> 16) % 18);
        s = lcg_next(s);
        int gap = start_t + 4 + (int)((s >> 16) % (wlen - 8));
        int end_t = start_t + wlen;
        if (end_t > 62) {
            end_t = 62;
        }
        for (int t = start_t; t < end_t; t++) {
            if (t != gap && t != gap + 1 && t != gap + 2) {
                int c = horiz ? (pos * GRID_W + t) : (t * GRID_W + pos);
                grid[c] = 1;
            }
        }
    }
}

static int find_passable(const int *grid, int base, int forbid) {
    for (int k = 0; k < GRID_SIZE; k++) {
        int c = (base + k) & 4095;
        if (grid[c] == 0 && c != forbid) {
            return c;
        }
    }
    return base & 4095;
}

/* Bresenham integer line-of-sight check with diagonal corner-cutting prevention. */
static bool line_of_sight(const int *grid, int a, int b) {
    int x0 = a & 63;
    int y0 = a >> 6;
    int x1 = b & 63;
    int y1 = b >> 6;
    int dx = (x1 >= x0) ? (x1 - x0) : (x0 - x1);
    int dy = (y1 >= y0) ? (y1 - y0) : (y0 - y1);
    int sx = (x0 < x1) ? 1 : -1;
    int sy = (y0 < y1) ? 1 : -1;
    int err = dx - dy;
    int x = x0;
    int y = y0;

    while (x != x1 || y != y1) {
        int e2 = err * 2;
        bool step_x = e2 > -dy;
        bool step_y = e2 < dx;
        if (step_x && step_y) {
            if (grid[y * GRID_W + (x + sx)] != 0 || grid[(y + sy) * GRID_W + x] != 0) {
                return false;
            }
            x += sx;
            y += sy;
            err = err - dy + dx;
        } else if (step_x) {
            x += sx;
            err -= dy;
        } else {
            y += sy;
            err += dx;
        }
        if (grid[y * GRID_W + x] != 0) {
            return false;
        }
    }
    return true;
}

static inline void heap_push(int64_t *heap, int hlen, int64_t key) {
    int i = hlen;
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

static inline void heap_pop_sift(int64_t *heap, int nlen) {
    int64_t last = heap[nlen];
    int i = 0;
    for (;;) {
        int l = i * 2 + 1;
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
}

typedef struct {
    bool found;
    int64_t expanded;
} SearchOutcome;

/* Runs either Grid A* (use_los=false) or Any-Angle Theta* (use_los=true). */
static SearchOutcome run_search(
    const int *grid,
    int64_t *g_score,
    int *seen_gen,
    int *closed_gen,
    int *parent,
    int64_t *heap,
    int gen,
    int start,
    int goal,
    bool use_los
) {
    int gx = goal & 63;
    int gy = goal >> 6;
    seen_gen[start] = gen;
    g_score[start] = 0;
    parent[start] = -1;
    heap[0] = euclid_h(start, gx, gy) * 4096LL + (int64_t)start;
    int hlen = 1;
    int64_t expanded = 0;

    while (hlen > 0) {
        int64_t key = heap[0];
        int u = (int)(key & 4095LL);
        hlen--;
        if (hlen > 0) {
            heap_pop_sift(heap, hlen);
        }
        if (closed_gen[u] == gen) {
            continue;
        }
        closed_gen[u] = gen;
        expanded++;
        if (u == goal) {
            SearchOutcome out = {true, expanded};
            return out;
        }
        int ux = u & 63;
        int uy = u >> 6;
        int64_t gu = g_score[u];
        int pu = parent[u];
        int64_t gpu = (pu >= 0) ? g_score[pu] : 0;

        for (int d = 0; d < 8; d++) {
            int nx = ux + DIR_DX[d];
            int ny = uy + DIR_DY[d];
            if (nx < 0 || nx >= GRID_W || ny < 0 || ny >= GRID_H) {
                continue;
            }
            int v = ny * GRID_W + nx;
            if (grid[v] != 0) {
                continue;
            }
            if (d >= 4 && (grid[uy * GRID_W + nx] != 0 || grid[ny * GRID_W + ux] != 0)) {
                continue;
            }
            if (closed_gen[v] == gen) {
                continue;
            }
            int64_t ng;
            int new_par;
            if (use_los && pu >= 0 && line_of_sight(grid, pu, v)) {
                ng = gpu + edge_cost(pu, v);
                new_par = pu;
            } else {
                ng = gu + ((d < 4) ? ORTHO_COST : DIAG_COST);
                new_par = u;
            }
            if (seen_gen[v] != gen || ng < g_score[v]) {
                seen_gen[v] = gen;
                g_score[v] = ng;
                parent[v] = new_par;
                if (hlen < HEAP_CAP) {
                    int64_t nf = ng + euclid_h(v, gx, gy);
                    heap_push(heap, hlen, nf * 4096LL + (int64_t)v);
                    hlen++;
                }
            }
        }
    }
    SearchOutcome out = {false, expanded};
    return out;
}

static int reconstruct_and_hash(const int *parent, int start, int goal, uint64_t *fnv) {
    int cur = goal;
    int steps = 0;
    uint64_t h = *fnv;
    while (cur >= 0 && cur != start && steps < GRID_SIZE) {
        h = fnv64_u32(h, cur);
        cur = parent[cur];
        steps++;
    }
    *fnv = h;
    return steps;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_queries = scale * QUERIES_PER_SCALE;

    int *grid = (int *)calloc(GRID_SIZE, sizeof(int));
    int64_t *g_score = (int64_t *)calloc(GRID_SIZE, sizeof(int64_t));
    int *seen_gen = (int *)calloc(GRID_SIZE, sizeof(int));
    int *closed_gen = (int *)calloc(GRID_SIZE, sizeof(int));
    int *parent = (int *)calloc(GRID_SIZE, sizeof(int));
    int64_t *heap = (int64_t *)calloc(HEAP_CAP, sizeof(int64_t));
    if (!grid || !g_score || !seen_gen || !closed_gen || !parent || !heap) {
        free(grid);
        free(g_score);
        free(seen_gen);
        free(closed_gen);
        free(parent);
        free(heap);
        return 1;
    }

    int64_t paths_found = 0;
    int64_t astar_len = 0;
    int64_t theta_len = 0;
    int64_t astar_steps = 0;
    int64_t theta_segs = 0;
    int64_t nodes_expanded = 0;
    uint64_t fnv = FNV64_OFFSET;

    for (int q = 0; q < total_queries; q++) {
        if ((q % QUERIES_PER_MAP) == 0) {
            build_grid(grid, q / QUERIES_PER_MAP);
        }
        int64_t qs = (987654321LL + (int64_t)q * 48271LL) & LCG_MASK;
        qs = lcg_next(qs);
        int sx_raw = (int)((qs >> 16) & 31);
        qs = lcg_next(qs);
        int sy_raw = (int)((qs >> 16) & 63);
        qs = lcg_next(qs);
        int gx_raw = 32 + (int)((qs >> 16) & 31);
        qs = lcg_next(qs);
        int gy_raw = (int)((qs >> 16) & 63);
        int swap = q & 1;
        int sx0 = swap ? gx_raw : sx_raw;
        int sy0 = swap ? gy_raw : sy_raw;
        int gx0 = swap ? sx_raw : gx_raw;
        int gy0 = swap ? sy_raw : gy_raw;
        int start = find_passable(grid, sy0 * GRID_W + sx0, -1);
        int goal = find_passable(grid, gy0 * GRID_W + gx0, start);

        SearchOutcome ar = run_search(
            grid, g_score, seen_gen, closed_gen, parent, heap, q * 2 + 1, start, goal, false);
        nodes_expanded += ar.expanded;
        int64_t alen = ar.found ? g_score[goal] : 0;
        int asteps = ar.found ? reconstruct_and_hash(parent, start, goal, &fnv) : 0;

        SearchOutcome tr = run_search(
            grid, g_score, seen_gen, closed_gen, parent, heap, q * 2 + 2, start, goal, true);
        nodes_expanded += tr.expanded;
        if (ar.found && tr.found) {
            int64_t tlen = g_score[goal];
            int tsegs = reconstruct_and_hash(parent, start, goal, &fnv);
            fnv = fnv64_u32(fnv, start);
            fnv = fnv64_u32(fnv, alen);
            fnv = fnv64_u32(fnv, tlen);
            fnv = fnv64_u32(fnv, asteps);
            fnv = fnv64_u32(fnv, tsegs);
            fnv = fnv64_u32(fnv, ar.expanded + tr.expanded);
            paths_found++;
            astar_len += alen;
            theta_len += tlen;
            astar_steps += asteps;
            theta_segs += tsegs;
        } else {
            fnv = fnv64_u32(fnv, 0);
            fnv = fnv64_u32(fnv, start);
            fnv = fnv64_u32(fnv, goal);
            fnv = fnv64_u32(fnv, ar.expanded + tr.expanded);
        }
    }

    free(grid);
    free(g_score);
    free(seen_gen);
    free(closed_gen);
    free(parent);
    free(heap);

    printf("theta_star scale=%d grid=64x64 queries=%d\n", scale, total_queries);
    printf("result paths_found=%lld astar_len=%lld theta_len=%lld saved_len=%lld astar_steps=%lld "
           "theta_segs=%lld nodes_expanded=%lld fnv64=%016llx\n",
           (long long)paths_found,
           (long long)astar_len,
           (long long)theta_len,
           (long long)(astar_len - theta_len),
           (long long)astar_steps,
           (long long)theta_segs,
           (long long)nodes_expanded,
           (unsigned long long)fnv);
    return 0;
}
