#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/*
 * 2D RRT* Kinodynamic Motion Planner Benchmark
 *
 * Asymptotically optimal 2D kinodynamic RRT* in a [0, 100] x [0, 100] workspace
 * with 18 AABB obstacles and 6 circular obstacles:
 *   1. Deterministic 32-bit LCG sampling with 8% goal bias
 *   2. Exact 20x20 spatial hash grid nearest-neighbor lookup (expanding Chebyshev rings)
 *   3. Curvature- and acceleration-bounded kinodynamic steering
 *   4. Exact continuous segment collision checking (Liang-Barsky AABB + circle distance)
 *   5. RRT* best-parent selection within dynamic rewiring radius
 *   6. Parent rewiring with exact iterative descendant cost propagation
 */

#define MAX_NODES 3072
#define ITERS_PER_TRIAL 3000
#define BASE_TRIALS 32
#define GRID_W 20
#define GRID_CELLS (GRID_W * GRID_W)
#define MAX_NEAR 64
#define N_RECTS 18
#define N_CIRCS 6

#define INV_CELL 0.2
#define ROBOT_RAD 0.75
#define BOUND_MIN 1.5
#define BOUND_MAX 98.5
#define STEP_MAX 4.2
#define VEL_BLEND 0.65
#define V_MIN 1.0
#define V_MAX 4.0
#define W_TURN 0.45
#define W_ACCEL 0.18
#define R_REWIRE_MAX 12.0
#define R_REWIRE_MIN 3.5
#define GAMMA_RRT 52.0
#define GOAL_BIAS 0.08
#define GOAL_RAD 5.0
#define REWIRE_EPS 1.0e-9
#define EPS_LEN 1.0e-12
#define INF_COST 1.0e30
#define SCALE_E6 1.0e6

#define LCG_MUL 1664525ULL
#define LCG_INC 1013904223ULL
#define U32_MASK 0xFFFFFFFFULL
#define INV_24BIT (1.0 / 16777216.0)
#define SEED_BASE 0x13579BDFULL
#define SEED_STRIDE 0x9E3779B9ULL

#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 0x100000001b3ULL

typedef struct {
    double rx0[N_RECTS];
    double ry0[N_RECTS];
    double rx1[N_RECTS];
    double ry1[N_RECTS];
    double cx[N_CIRCS];
    double cy[N_CIRCS];
    double cr2[N_CIRCS];
} Obstacles;

typedef struct {
    double x[MAX_NODES];
    double y[MAX_NODES];
    double vx[MAX_NODES];
    double vy[MAX_NODES];
    double cost[MAX_NODES];
    int parent[MAX_NODES];
    int first_child[MAX_NODES];
    int next_sib[MAX_NODES];
    int grid_head[GRID_CELLS];
    int grid_next[MAX_NODES];
    int near_buf[MAX_NEAR];
    int prop_stack[MAX_NODES];
    int count;
    int rewires;
    int coll_checks;
    uint64_t rng;
} Planner;

typedef struct {
    int64_t total_nodes;
    int64_t total_rewires;
    int64_t total_checks;
    int64_t goals_found;
    double sum_goal_cost;
    int64_t sum_path_len;
    uint64_t hash;
} BenchSummary;

static inline int iclamp(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline double dclamp(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline uint64_t lcg_next(uint64_t s) {
    return (s * LCG_MUL + LCG_INC) & U32_MASK;
}

static inline double rand_u01(uint64_t s) {
    return (double)(s >> 8) * INV_24BIT;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xFFULL;
        h *= FNV_PRIME;
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void init_obstacles(Obstacles *obs) {
    static const double rects[N_RECTS][4] = {
        {16.0, 0.0, 19.0, 26.0},   {16.0, 42.0, 19.0, 72.0},  {32.0, 18.0, 35.0, 50.0},
        {32.0, 66.0, 35.0, 90.0},  {48.0, 0.0, 51.0, 30.0},   {48.0, 46.0, 51.0, 78.0},
        {64.0, 20.0, 67.0, 54.0},  {64.0, 70.0, 67.0, 94.0},  {80.0, 10.0, 83.0, 40.0},
        {80.0, 56.0, 83.0, 82.0},  {20.0, 24.0, 28.0, 27.0},  {36.0, 48.0, 44.0, 51.0},
        {52.0, 28.0, 60.0, 31.0},  {68.0, 68.0, 76.0, 71.0},  {22.0, 74.0, 30.0, 77.0},
        {40.0, 80.0, 50.0, 83.0},  {56.0, 58.0, 63.0, 61.0},  {72.0, 38.0, 79.0, 41.0}
    };
    static const double circs[N_CIRCS][3] = {
        {25.0, 12.0, 2.8}, {41.0, 34.0, 3.0}, {57.0, 44.0, 2.9},
        {73.0, 24.0, 2.8}, {88.0, 48.0, 3.0}, {60.0, 86.0, 2.7}
    };
    for (int i = 0; i < N_RECTS; i++) {
        obs->rx0[i] = rects[i][0] - ROBOT_RAD;
        obs->ry0[i] = rects[i][1] - ROBOT_RAD;
        obs->rx1[i] = rects[i][2] + ROBOT_RAD;
        obs->ry1[i] = rects[i][3] + ROBOT_RAD;
    }
    for (int i = 0; i < N_CIRCS; i++) {
        double r = circs[i][2] + ROBOT_RAD;
        obs->cx[i] = circs[i][0];
        obs->cy[i] = circs[i][1];
        obs->cr2[i] = r * r;
    }
}

static int seg_hits_aabb(double x0, double y0, double dx, double dy,
                         double rx0, double ry0, double rx1, double ry1) {
    double tmin = 0.0;
    double tmax = 1.0;
    if (dx > EPS_LEN || dx < -EPS_LEN) {
        double inv_dx = 1.0 / dx;
        double tx0 = (rx0 - x0) * inv_dx;
        double tx1 = (rx1 - x0) * inv_dx;
        double tlo = tx0 < tx1 ? tx0 : tx1;
        double thi = tx0 < tx1 ? tx1 : tx0;
        if (tlo > tmin) {
            tmin = tlo;
        }
        if (thi < tmax) {
            tmax = thi;
        }
        if (tmin > tmax) {
            return 0;
        }
    } else if (x0 < rx0 || x0 > rx1) {
        return 0;
    }
    if (dy > EPS_LEN || dy < -EPS_LEN) {
        double inv_dy = 1.0 / dy;
        double ty0 = (ry0 - y0) * inv_dy;
        double ty1 = (ry1 - y0) * inv_dy;
        double tlo = ty0 < ty1 ? ty0 : ty1;
        double thi = ty0 < ty1 ? ty1 : ty0;
        if (tlo > tmin) {
            tmin = tlo;
        }
        if (thi < tmax) {
            tmax = thi;
        }
        if (tmin > tmax) {
            return 0;
        }
    } else if (y0 < ry0 || y0 > ry1) {
        return 0;
    }
    return 1;
}

static int seg_free(const Obstacles *obs, double x0, double y0, double x1, double y1) {
    double dx = x1 - x0;
    double dy = y1 - y0;
    for (int i = 0; i < N_RECTS; i++) {
        if (seg_hits_aabb(x0, y0, dx, dy, obs->rx0[i], obs->ry0[i], obs->rx1[i], obs->ry1[i])) {
            return 0;
        }
    }
    double len2 = dx * dx + dy * dy;
    for (int i = 0; i < N_CIRCS; i++) {
        double fx = obs->cx[i] - x0;
        double fy = obs->cy[i] - y0;
        double t = len2 > EPS_LEN ? dclamp((fx * dx + fy * dy) / len2, 0.0, 1.0) : 0.0;
        double px = x0 + t * dx - obs->cx[i];
        double py = y0 + t * dy - obs->cy[i];
        if (px * px + py * py <= obs->cr2[i]) {
            return 0;
        }
    }
    return 1;
}

static double edge_cost(double x0, double y0, double vx0, double vy0,
                        double x1, double y1, double *out_vx, double *out_vy) {
    double dx = x1 - x0;
    double dy = y1 - y0;
    double d2 = dx * dx + dy * dy;
    double dist = sqrt(d2 > 0.0 ? d2 : 0.0);
    if (dist <= EPS_LEN) {
        *out_vx = vx0;
        *out_vy = vy0;
        return 0.0;
    }
    double ux = dx / dist;
    double uy = dy / dist;
    double v0_len = sqrt(vx0 * vx0 + vy0 * vy0);
    double cos_a = v0_len > EPS_LEN ? dclamp((vx0 * ux + vy0 * uy) / v0_len, -1.0, 1.0) : 1.0;
    double target_spd = dclamp(dist, V_MIN, V_MAX);
    double bvx = (1.0 - VEL_BLEND) * vx0 + VEL_BLEND * (ux * target_spd);
    double bvy = (1.0 - VEL_BLEND) * vy0 + VEL_BLEND * (uy * target_spd);
    double bspd = sqrt(bvx * bvx + bvy * bvy);
    double cl_spd = dclamp(bspd, V_MIN, V_MAX);
    double nvx = bspd > EPS_LEN ? bvx * (cl_spd / bspd) : ux * V_MIN;
    double nvy = bspd > EPS_LEN ? bvy * (cl_spd / bspd) : uy * V_MIN;
    double dvx = nvx - vx0;
    double dvy = nvy - vy0;
    double dv = sqrt(dvx * dvx + dvy * dvy);
    *out_vx = nvx;
    *out_vy = nvy;
    return dist * (1.0 + W_TURN * (1.0 - cos_a)) + W_ACCEL * dv;
}

static inline int grid_coord(double v) {
    return iclamp((int)(v * INV_CELL), 0, GRID_W - 1);
}

static double rewire_radius(int n) {
    double ln_approx = 1.0;
    int m = n + 1;
    while (m > 1) {
        m = m >> 1;
        ln_approx = ln_approx + 0.6931471805599453;
    }
    double r = GAMMA_RRT * sqrt(ln_approx / (double)(n + 4));
    return dclamp(r, R_REWIRE_MIN, R_REWIRE_MAX);
}

static int find_nearest(const Planner *pl, double sx, double sy) {
    int cx = grid_coord(sx);
    int cy = grid_coord(sy);
    int best_id = 0;
    double best_d2 = INF_COST;
    int max_ring = GRID_W - 1;
    for (int ring = 0; ring <= max_ring; ring++) {
        int x0 = iclamp(cx - ring, 0, GRID_W - 1);
        int x1 = iclamp(cx + ring, 0, GRID_W - 1);
        int y0 = iclamp(cy - ring, 0, GRID_W - 1);
        int y1 = iclamp(cy + ring, 0, GRID_W - 1);
        for (int gy = y0; gy <= y1; gy++) {
            for (int gx = x0; gx <= x1; gx++) {
                if (ring > 0 && gx > cx - ring && gx < cx + ring && gy > cy - ring && gy < cy + ring) {
                    continue;
                }
                int idx = pl->grid_head[gy * GRID_W + gx];
                while (idx >= 0) {
                    double dx = pl->x[idx] - sx;
                    double dy = pl->y[idx] - sy;
                    double d2 = dx * dx + dy * dy;
                    if (d2 < best_d2) {
                        best_d2 = d2;
                        best_id = idx;
                    }
                    idx = pl->grid_next[idx];
                }
            }
        }
        if (best_d2 < INF_COST) {
            int bound = (int)(sqrt(best_d2) * INV_CELL) + 1;
            if (bound < max_ring) {
                max_ring = bound;
            }
        }
    }
    return best_id;
}

static int collect_near(Planner *pl, double qx, double qy, double rad) {
    int x0 = grid_coord(qx - rad);
    int x1 = grid_coord(qx + rad);
    int y0 = grid_coord(qy - rad);
    int y1 = grid_coord(qy + rad);
    double r2 = rad * rad;
    int n_near = 0;
    for (int gy = y0; gy <= y1; gy++) {
        for (int gx = x0; gx <= x1; gx++) {
            int idx = pl->grid_head[gy * GRID_W + gx];
            while (idx >= 0) {
                double dx = pl->x[idx] - qx;
                double dy = pl->y[idx] - qy;
                if (dx * dx + dy * dy <= r2 && n_near < MAX_NEAR) {
                    pl->near_buf[n_near] = idx;
                    n_near++;
                }
                idx = pl->grid_next[idx];
            }
        }
    }
    return n_near;
}

static void detach_child(Planner *pl, int old_p, int u) {
    int cur = pl->first_child[old_p];
    int prev = -1;
    while (cur >= 0) {
        if (cur == u) {
            if (prev < 0) {
                pl->first_child[old_p] = pl->next_sib[u];
            } else {
                pl->next_sib[prev] = pl->next_sib[u];
            }
            pl->next_sib[u] = -1;
            return;
        }
        prev = cur;
        cur = pl->next_sib[cur];
    }
}

static void propagate_cost(Planner *pl, int root_u, double delta) {
    int top = 0;
    pl->prop_stack[top++] = root_u;
    while (top > 0) {
        int cur = pl->prop_stack[--top];
        int ch = pl->first_child[cur];
        while (ch >= 0) {
            pl->cost[ch] = pl->cost[ch] - delta;
            if (pl->cost[ch] < 0.0) {
                pl->cost[ch] = 0.0;
            }
            pl->prop_stack[top++] = ch;
            ch = pl->next_sib[ch];
        }
    }
}

static void reset_planner(Planner *pl, double sx, double sy, uint64_t seed) {
    for (int c = 0; c < GRID_CELLS; c++) {
        pl->grid_head[c] = -1;
    }
    for (int i = 0; i < MAX_NODES; i++) {
        pl->parent[i] = -1;
        pl->first_child[i] = -1;
        pl->next_sib[i] = -1;
        pl->grid_next[i] = -1;
    }
    pl->x[0] = sx;
    pl->y[0] = sy;
    pl->vx[0] = 1.5;
    pl->vy[0] = 1.5;
    pl->cost[0] = 0.0;
    int cell0 = grid_coord(sy) * GRID_W + grid_coord(sx);
    pl->grid_head[cell0] = 0;
    pl->count = 1;
    pl->rewires = 0;
    pl->coll_checks = 0;
    pl->rng = seed & U32_MASK;
}

static void run_trial(Planner *pl, const Obstacles *obs, int trial_id, BenchSummary *sm) {
    double sx = 5.0 + (double)(trial_id % 4) * 1.25;
    double sy = 5.0 + (double)((trial_id / 4) % 4) * 1.25;
    double gx = 94.5 - (double)(trial_id % 3) * 1.1;
    double gy = 94.5 - (double)((trial_id / 3) % 3) * 1.1;
    uint64_t seed = (SEED_BASE + (uint64_t)trial_id * SEED_STRIDE) & U32_MASK;
    reset_planner(pl, sx, sy, seed);

    for (int it = 0; it < ITERS_PER_TRIAL && pl->count < MAX_NODES; it++) {
        pl->rng = lcg_next(pl->rng);
        double u_bias = rand_u01(pl->rng);
        double rx = gx;
        double ry = gy;
        if (u_bias >= GOAL_BIAS) {
            pl->rng = lcg_next(pl->rng);
            rx = BOUND_MIN + rand_u01(pl->rng) * (BOUND_MAX - BOUND_MIN);
            pl->rng = lcg_next(pl->rng);
            ry = BOUND_MIN + rand_u01(pl->rng) * (BOUND_MAX - BOUND_MIN);
        }

        int near_id = find_nearest(pl, rx, ry);
        double nx = pl->x[near_id];
        double ny = pl->y[near_id];
        double dx = rx - nx;
        double dy = ry - ny;
        double d = sqrt(dx * dx + dy * dy);
        if (d <= EPS_LEN) {
            continue;
        }
        double step = d < STEP_MAX ? d : STEP_MAX;
        double qx = dclamp(nx + (dx / d) * step, BOUND_MIN, BOUND_MAX);
        double qy = dclamp(ny + (dy / d) * step, BOUND_MIN, BOUND_MAX);

        pl->coll_checks++;
        if (!seg_free(obs, nx, ny, qx, qy)) {
            continue;
        }

        double qvx = 0.0;
        double qvy = 0.0;
        double best_cost = pl->cost[near_id]
            + edge_cost(nx, ny, pl->vx[near_id], pl->vy[near_id], qx, qy, &qvx, &qvy);
        int best_parent = near_id;

        double rad = rewire_radius(pl->count);
        int n_near = collect_near(pl, qx, qy, rad);
        for (int k = 0; k < n_near; k++) {
            int u = pl->near_buf[k];
            if (u == near_id) {
                continue;
            }
            double cvx = 0.0;
            double cvy = 0.0;
            double cand = pl->cost[u]
                + edge_cost(pl->x[u], pl->y[u], pl->vx[u], pl->vy[u], qx, qy, &cvx, &cvy);
            if (cand + REWIRE_EPS < best_cost) {
                pl->coll_checks++;
                if (seg_free(obs, pl->x[u], pl->y[u], qx, qy)) {
                    best_cost = cand;
                    best_parent = u;
                    qvx = cvx;
                    qvy = cvy;
                }
            }
        }

        int nid = pl->count;
        pl->count = nid + 1;
        pl->x[nid] = qx;
        pl->y[nid] = qy;
        pl->vx[nid] = qvx;
        pl->vy[nid] = qvy;
        pl->cost[nid] = best_cost;
        pl->parent[nid] = best_parent;
        pl->next_sib[nid] = pl->first_child[best_parent];
        pl->first_child[best_parent] = nid;

        int cell = grid_coord(qy) * GRID_W + grid_coord(qx);
        pl->grid_next[nid] = pl->grid_head[cell];
        pl->grid_head[cell] = nid;

        for (int k = 0; k < n_near; k++) {
            int u = pl->near_buf[k];
            if (u == best_parent || u == 0) {
                continue;
            }
            double rvx = 0.0;
            double rvy = 0.0;
            double rew = best_cost + edge_cost(qx, qy, qvx, qvy, pl->x[u], pl->y[u], &rvx, &rvy);
            if (rew + REWIRE_EPS < pl->cost[u]) {
                pl->coll_checks++;
                if (seg_free(obs, qx, qy, pl->x[u], pl->y[u])) {
                    double delta = pl->cost[u] - rew;
                    int old_p = pl->parent[u];
                    if (old_p >= 0) {
                        detach_child(pl, old_p, u);
                    }
                    pl->parent[u] = nid;
                    pl->next_sib[u] = pl->first_child[nid];
                    pl->first_child[nid] = u;
                    pl->cost[u] = rew;
                    pl->vx[u] = rvx;
                    pl->vy[u] = rvy;
                    propagate_cost(pl, u, delta);
                    pl->rewires++;
                }
            }
        }
    }

    int best_g = -1;
    double best_gc = INF_COST;
    for (int i = 0; i < pl->count; i++) {
        double gdx = pl->x[i] - gx;
        double gdy = pl->y[i] - gy;
        if (gdx * gdx + gdy * gdy <= GOAL_RAD * GOAL_RAD && pl->cost[i] < best_gc) {
            best_gc = pl->cost[i];
            best_g = i;
        }
    }

    int plen = 0;
    if (best_g >= 0) {
        int cur = best_g;
        while (cur >= 0 && plen < MAX_NODES) {
            plen++;
            cur = pl->parent[cur];
        }
        sm->goals_found++;
        sm->sum_goal_cost = sm->sum_goal_cost + best_gc;
        sm->sum_path_len = sm->sum_path_len + plen;
    }

    sm->total_nodes = sm->total_nodes + pl->count;
    sm->total_rewires = sm->total_rewires + pl->rewires;
    sm->total_checks = sm->total_checks + pl->coll_checks;

    uint64_t h = sm->hash;
    h = fnv64_i64(h, pl->count);
    h = fnv64_i64(h, pl->rewires);
    h = fnv64_i64(h, pl->coll_checks);
    h = fnv64_i64(h, best_g);
    h = fnv64_i64(h, plen);
    for (int i = 0; i < pl->count; i++) {
        h = fnv64_i64(h, pl->parent[i]);
        h = fnv64_i64(h, round_i64(pl->x[i] * SCALE_E6));
        h = fnv64_i64(h, round_i64(pl->y[i] * SCALE_E6));
        h = fnv64_i64(h, round_i64(pl->cost[i] * SCALE_E6));
    }
    sm->hash = h;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int trials = scale * BASE_TRIALS;
    Obstacles obs;
    init_obstacles(&obs);
    Planner *pl = (Planner *)calloc(1, sizeof(Planner));
    if (pl == NULL) {
        return 1;
    }
    BenchSummary sm = {0, 0, 0, 0, 0.0, 0, FNV_OFFSET};
    for (int t = 0; t < trials; t++) {
        run_trial(pl, &obs, t, &sm);
    }

    printf("rob_rrt_star_kinodynamic scale=%d trials=%d iters=%d grid=%dx%d obs=%d\n",
           scale, trials, ITERS_PER_TRIAL, GRID_W, GRID_W, N_RECTS + N_CIRCS);
    printf("result nodes=%lld rewires=%lld checks=%lld goals=%lld path_len=%lld"
           " goal_cost_e6=%lld checksum=%016llx\n",
           (long long)sm.total_nodes,
           (long long)sm.total_rewires,
           (long long)sm.total_checks,
           (long long)sm.goals_found,
           (long long)sm.sum_path_len,
           (long long)round_i64(sm.sum_goal_cost * SCALE_E6),
           (unsigned long long)sm.hash);

    free(pl);
    return 0;
}
