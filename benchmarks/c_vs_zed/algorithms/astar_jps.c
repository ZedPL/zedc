#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum {
    GRID_1X = 64,
    GRID_8X = 128,
    QUERIES_1X = 8,
    QUERIES_8X = 16,
    SCALE_8X_TAG = 8,
    COST_ORTHO = 1000,
    COST_DIAG = 1414,
    COST_DIAG_DIFF = 414,
    INF_COST = 1000000000,
    ROOM_STRIDE = 8,
    DOOR_MOD = 7,
    DOOR_WIDTH = 2,
    OBSTACLE_PCT = 18,
    NUM_DIRS = 8,
    QUAD_COUNT = 4
};

static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MOD = 2147483647LL;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const int DIR_DX[NUM_DIRS] = {-1, 1, 0, 0, -1, 1, -1, 1};
static const int DIR_DY[NUM_DIRS] = {0, 0, -1, 1, -1, -1, 1, 1};
static const int DIR_COST[NUM_DIRS] = {
    COST_ORTHO, COST_ORTHO, COST_ORTHO, COST_ORTHO,
    COST_DIAG, COST_DIAG, COST_DIAG, COST_DIAG
};

typedef struct {
    int found;
    int path_cost;
    int path_steps;
    int expanded;
    uint64_t hash;
} QueryRes;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) % LCG_MOD;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    h ^= (uint64_t)(uint32_t)(v & 0xffffffffLL);
    h *= FNV64_PRIME;
    return h;
}

static inline int octile_h(int x, int y, int gx, int gy) {
    int dx = (x >= gx) ? (x - gx) : (gx - x);
    int dy = (y >= gy) ? (y - gy) : (gy - y);
    int dmin = (dx < dy) ? dx : dy;
    int dmax = (dx > dy) ? dx : dy;
    return COST_ORTHO * dmax + COST_DIAG_DIFF * dmin;
}

static inline int64_t pack_key(int f, int h, int u) {
    return ((int64_t)f << 36) | ((int64_t)h << 16) | (int64_t)u;
}

static void build_maze(int w, int *grid) {
    int n = w * w;
    int64_t s = 1337LL + (int64_t)w * 97LL;
    for (int idx = 0; idx < n; idx++) {
        int y = idx / w;
        int x = idx % w;
        s = lcg_next(s);
        int cell = 0;
        if (x == 0 || y == 0 || x == w - 1 || y == w - 1) {
            cell = 1;
        } else {
            int xm = x % ROOM_STRIDE;
            int ym = y % ROOM_STRIDE;
            if (xm == 0 && ym == 0) {
                cell = 1;
            } else if (xm == 0) {
                int door = (y + (x / ROOM_STRIDE) * 11) % DOOR_MOD;
                cell = (door < DOOR_WIDTH) ? 0 : 1;
            } else if (ym == 0) {
                int door = (x + (y / ROOM_STRIDE) * 7) % DOOR_MOD;
                cell = (door < DOOR_WIDTH) ? 0 : 1;
            } else if (xm == 1 || xm == ROOM_STRIDE - 1 || ym == 1 || ym == ROOM_STRIDE - 1) {
                cell = 0;
            } else {
                cell = ((s % 100) < OBSTACLE_PCT) ? 1 : 0;
            }
        }
        grid[idx] = cell;
    }
}

static int heap_push(int64_t *heap, int hlen, int64_t key) {
    int cur = hlen;
    heap[cur] = key;
    while (cur > 0) {
        int p = (cur - 1) / 2;
        if (heap[cur] < heap[p]) {
            int64_t tmp = heap[p];
            heap[p] = heap[cur];
            heap[cur] = tmp;
            cur = p;
        } else {
            break;
        }
    }
    return hlen + 1;
}

static int heap_pop_sift(int64_t *heap, int nlen) {
    if (nlen <= 0) return 0;
    heap[0] = heap[nlen];
    int idx = 0;
    while (1) {
        int l = idx * 2 + 1;
        int r = l + 1;
        int best = idx;
        if (l < nlen && heap[l] < heap[best]) best = l;
        if (r < nlen && heap[r] < heap[best]) best = r;
        if (best == idx) break;
        int64_t tmp = heap[idx];
        heap[idx] = heap[best];
        heap[best] = tmp;
        idx = best;
    }
    return nlen;
}

static int pick_room_cell(int w, int qx, int qy, int64_t seed) {
    int rooms = (w - 2) / ROOM_STRIDE;
    int half = rooms / 2;
    int rx = (int)(seed % half) + (qx ? (rooms - half) : 0);
    int64_t s2 = lcg_next(seed);
    int ry = (int)(s2 % half) + (qy ? (rooms - half) : 0);
    int x = rx * ROOM_STRIDE + 1;
    int y = ry * ROOM_STRIDE + 1;
    return y * w + x;
}

static QueryRes run_astar_query(
    int w,
    const int *grid,
    int src,
    int dst,
    int *g_score,
    int *parent,
    int *closed,
    int64_t *heap,
    uint64_t hash_in
) {
    int n = w * w;
    for (int i = 0; i < n; i++) {
        g_score[i] = INF_COST;
        parent[i] = -1;
        closed[i] = 0;
    }

    int sx = src % w;
    int sy = src / w;
    int gx = dst % w;
    int gy = dst / w;

    g_score[src] = 0;
    int h0 = octile_h(sx, sy, gx, gy);
    heap[0] = pack_key(h0, h0, src);
    int hlen = 1;
    int expanded = 0;
    int found = 0;

    while (hlen > 0) {
        int64_t top = heap[0];
        hlen = heap_pop_sift(heap, hlen - 1);
        int u = (int)(top & 65535LL);
        if (closed[u] != 0) continue;
        closed[u] = 1;
        expanded++;
        if (u == dst) {
            found = 1;
            break;
        }
        int ux = u % w;
        int uy = u / w;
        int gu = g_score[u];
        for (int d = 0; d < NUM_DIRS; d++) {
            int dx = DIR_DX[d];
            int dy = DIR_DY[d];
            int nx = ux + dx;
            int ny = uy + dy;
            if (nx < 0 || nx >= w || ny < 0 || ny >= w) continue;
            int v = ny * w + nx;
            if (grid[v] != 0 || closed[v] != 0) continue;
            if (d >= QUAD_COUNT) {
                if (grid[uy * w + nx] != 0 || grid[ny * w + ux] != 0) continue;
            }
            int ng = gu + DIR_COST[d];
            if (ng < g_score[v]) {
                g_score[v] = ng;
                parent[v] = u;
                int hv = octile_h(nx, ny, gx, gy);
                hlen = heap_push(heap, hlen, pack_key(ng + hv, hv, v));
            }
        }
    }

    uint64_t h = hash_in;
    int path_steps = 0;
    int path_cost = 0;
    if (found) {
        path_cost = g_score[dst];
        int cur = dst;
        while (cur >= 0) {
            h = fnv64_step(h, (int64_t)cur);
            if (cur == src) break;
            cur = parent[cur];
            path_steps++;
        }
    }
    h = fnv64_step(h, (int64_t)found);
    h = fnv64_step(h, (int64_t)path_cost);
    h = fnv64_step(h, (int64_t)path_steps);
    h = fnv64_step(h, (int64_t)expanded);

    QueryRes res;
    res.found = found;
    res.path_cost = path_cost;
    res.path_steps = path_steps;
    res.expanded = expanded;
    res.hash = h;
    return res;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int w = (scale == SCALE_8X_TAG) ? GRID_8X : GRID_1X;
    int n_queries = (scale == SCALE_8X_TAG) ? QUERIES_8X : (QUERIES_1X * scale);
    int n = w * w;

    int *grid = (int *)malloc((size_t)n * sizeof(int));
    int *g_score = (int *)malloc((size_t)n * sizeof(int));
    int *parent = (int *)malloc((size_t)n * sizeof(int));
    int *closed = (int *)malloc((size_t)n * sizeof(int));
    int64_t *heap = (int64_t *)malloc((size_t)(n * 8) * sizeof(int64_t));
    if (!grid || !g_score || !parent || !closed || !heap) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t t0 = now_ns();
    build_maze(w, grid);

    int64_t qseed = 9001LL + (int64_t)w * 313LL;
    int64_t sum_cost = 0;
    int64_t sum_steps = 0;
    int64_t sum_expanded = 0;
    int found_cnt = 0;
    uint64_t chk = FNV64_OFFSET;

    for (int q = 0; q < n_queries; q++) {
        qseed = lcg_next(qseed);
        int mode = q % QUAD_COUNT;
        int sx_hi = (mode == 2 || mode == 3) ? 1 : 0;
        int sy_hi = (mode == 1 || mode == 3) ? 1 : 0;
        int gx_hi = 1 - sx_hi;
        int gy_hi = 1 - sy_hi;
        int src = pick_room_cell(w, sx_hi, sy_hi, qseed);
        qseed = lcg_next(qseed);
        int dst = pick_room_cell(w, gx_hi, gy_hi, qseed);
        QueryRes r = run_astar_query(w, grid, src, dst, g_score, parent, closed, heap, chk);
        found_cnt += r.found;
        sum_cost += (int64_t)r.path_cost;
        sum_steps += (int64_t)r.path_steps;
        sum_expanded += (int64_t)r.expanded;
        chk = r.hash;
    }
    int64_t t1 = now_ns();

    printf("bench=astar_jps scale=%d grid=%dx%d queries=%d found=%d\n",
           scale, w, w, n_queries, found_cnt);
    printf("result path_cost=%lld path_steps=%lld expanded=%lld fnv64=%016llx\n",
           (long long)sum_cost, (long long)sum_steps,
           (long long)sum_expanded, (unsigned long long)chk);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));

    free(grid);
    free(g_score);
    free(parent);
    free(closed);
    free(heap);
    return (found_cnt == n_queries) ? 0 : 1;
}
