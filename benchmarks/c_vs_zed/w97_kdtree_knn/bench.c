/*
 * Static Flat-Array 3D KD-Tree Construction + Nearest-Neighbor Benchmark (C99 Reference)
 *
 * Generates 16,384 deterministic 3D points (clustered + uniform), constructs a
 * static flat-array 3D KD-tree via iterative longest-axis midpoint splitting,
 * reorders points into tree-leaf layout for contiguous scans, and runs 8,192
 * deterministic nearest-neighbor queries with near-child-first pruning,
 * printing exact neighbor index and squared-distance IEEE-754 FNV-1a hex checksum.
 *
 * Compile: gcc -O3 -ffp-contract=off benchmarks/c_vs_zed/w97_kdtree_knn/bench.c -o /tmp/c_bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_POINTS     16384
#define BASE_QUERIES 8192
#define LEAF_MAX     8
#define MAX_NODES    16384
#define MAX_DEPTH    48
#define STACK_CAP    64
#define N_CLUSTERS   16
#define INF_D2       1.0e30
#define INV_2P24     0.000000059604644775390625
#define COORD_SCALE  100.0
#define CLUSTER_SPAN 8.0
#define POINT_SEED   2463534242U
#define QUERY_SEED   1357924681U
#define FNV_OFFSET   0xcbf29ce484222325ULL
#define FNV_PRIME    0x00000100000001b3ULL

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static inline double lcg_u01(uint32_t s) {
    return (double)(s >> 8) * INV_2P24;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    h ^= (uint64_t)(b & 0xFFu);
    h *= FNV_PRIME;
    return h;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_f64_bits(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static double g_px[N_POINTS];
static double g_py[N_POINTS];
static double g_pz[N_POINTS];
static double g_tpx[N_POINTS];
static double g_tpy[N_POINTS];
static double g_tpz[N_POINTS];
static int32_t g_perm[N_POINTS];

static int32_t g_node_axis[MAX_NODES];
static double g_node_split[MAX_NODES];
static int32_t g_node_left[MAX_NODES];
static int32_t g_node_right[MAX_NODES];

static void build_points(void) {
    double cx[N_CLUSTERS];
    double cy[N_CLUSTERS];
    double cz[N_CLUSTERS];
    uint32_t rng = POINT_SEED;

    for (int i = 0; i < N_CLUSTERS; i++) {
        rng = lcg_next(rng);
        cx[i] = lcg_u01(rng) * COORD_SCALE;
        rng = lcg_next(rng);
        cy[i] = lcg_u01(rng) * COORD_SCALE;
        rng = lcg_next(rng);
        cz[i] = lcg_u01(rng) * COORD_SCALE;
    }

    for (int i = 0; i < N_POINTS; i++) {
        rng = lcg_next(rng);
        double ux = lcg_u01(rng);
        rng = lcg_next(rng);
        double uy = lcg_u01(rng);
        rng = lcg_next(rng);
        double uz = lcg_u01(rng);
        if ((i & 3) == 0) {
            g_px[i] = ux * COORD_SCALE;
            g_py[i] = uy * COORD_SCALE;
            g_pz[i] = uz * COORD_SCALE;
        } else {
            int c = i & (N_CLUSTERS - 1);
            g_px[i] = cx[c] + (ux - 0.5) * CLUSTER_SPAN;
            g_py[i] = cy[c] + (uy - 0.5) * CLUSTER_SPAN;
            g_pz[i] = cz[c] + (uz - 0.5) * CLUSTER_SPAN;
        }
        g_perm[i] = i;
    }
}

static inline double pt_coord(int32_t idx, int axis) {
    if (axis == 0) {
        return g_px[idx];
    } else if (axis == 1) {
        return g_py[idx];
    }
    return g_pz[idx];
}

typedef struct {
    int32_t node_count;
    int32_t leaf_count;
    int32_t max_depth;
} BuildStats;

static BuildStats build_kdtree(void) {
    int32_t stk_ni[STACK_CAP];
    int32_t stk_lo[STACK_CAP];
    int32_t stk_hi[STACK_CAP];
    int32_t stk_dp[STACK_CAP];

    int32_t sp = 1;
    int32_t next_node = 1;
    int32_t leaf_count = 0;
    int32_t max_depth = 0;

    stk_ni[0] = 0;
    stk_lo[0] = 0;
    stk_hi[0] = N_POINTS;
    stk_dp[0] = 0;

    while (sp > 0) {
        sp--;
        int32_t ni = stk_ni[sp];
        int32_t lo = stk_lo[sp];
        int32_t hi = stk_hi[sp];
        int32_t dp = stk_dp[sp];
        if (dp > max_depth) {
            max_depth = dp;
        }
        int32_t cnt = hi - lo;
        if (cnt <= LEAF_MAX || dp >= MAX_DEPTH || next_node + 2 > MAX_NODES) {
            g_node_axis[ni] = -1;
            g_node_split[ni] = 0.0;
            g_node_left[ni] = lo;
            g_node_right[ni] = cnt;
            leaf_count++;
            continue;
        }

        int32_t p0 = g_perm[lo];
        double minx = g_px[p0], maxx = g_px[p0];
        double miny = g_py[p0], maxy = g_py[p0];
        double minz = g_pz[p0], maxz = g_pz[p0];

        for (int32_t k = lo + 1; k < hi; k++) {
            int32_t p = g_perm[k];
            double vx = g_px[p];
            double vy = g_py[p];
            double vz = g_pz[p];
            if (vx < minx) minx = vx;
            if (vx > maxx) maxx = vx;
            if (vy < miny) miny = vy;
            if (vy > maxy) maxy = vy;
            if (vz < minz) minz = vz;
            if (vz > maxz) maxz = vz;
        }

        double sx = maxx - minx;
        double sy = maxy - miny;
        double sz = maxz - minz;
        int32_t axis = 2;
        double split = (minz + maxz) * 0.5;
        if (sx >= sy && sx >= sz) {
            axis = 0;
            split = (minx + maxx) * 0.5;
        } else if (sy >= sz) {
            axis = 1;
            split = (miny + maxy) * 0.5;
        }

        int32_t mid = lo;
        for (int32_t k = lo; k < hi; k++) {
            int32_t pk = g_perm[k];
            if (pt_coord(pk, axis) < split) {
                int32_t tmp = g_perm[mid];
                g_perm[mid] = pk;
                g_perm[k] = tmp;
                mid++;
            }
        }

        if (mid == lo || mid == hi) {
            g_node_axis[ni] = -1;
            g_node_split[ni] = 0.0;
            g_node_left[ni] = lo;
            g_node_right[ni] = cnt;
            leaf_count++;
            continue;
        }

        int32_t lc = next_node;
        int32_t rc = next_node + 1;
        next_node += 2;
        g_node_axis[ni] = axis;
        g_node_split[ni] = split;
        g_node_left[ni] = lc;
        g_node_right[ni] = rc;

        stk_ni[sp] = rc;
        stk_lo[sp] = mid;
        stk_hi[sp] = hi;
        stk_dp[sp] = dp + 1;
        sp++;

        stk_ni[sp] = lc;
        stk_lo[sp] = lo;
        stk_hi[sp] = mid;
        stk_dp[sp] = dp + 1;
        sp++;
    }

    for (int32_t i = 0; i < N_POINTS; i++) {
        int32_t orig = g_perm[i];
        g_tpx[i] = g_px[orig];
        g_tpy[i] = g_py[orig];
        g_tpz[i] = g_pz[orig];
    }

    BuildStats st = { next_node, leaf_count, max_depth };
    return st;
}

typedef struct {
    int64_t nodes_visited;
    int64_t point_tests;
    int64_t idx_sum;
    uint64_t hash;
} QueryStats;

static QueryStats run_queries(int32_t n_queries, uint64_t h_init) {
    int32_t stk_node[STACK_CAP];
    double stk_pd2[STACK_CAP];
    int64_t nodes_visited = 0;
    int64_t point_tests = 0;
    int64_t idx_sum = 0;
    uint64_t h = h_init;
    uint32_t rng = QUERY_SEED;

    for (int32_t q = 0; q < n_queries; q++) {
        rng = lcg_next(rng);
        double qx = lcg_u01(rng) * COORD_SCALE;
        rng = lcg_next(rng);
        double qy = lcg_u01(rng) * COORD_SCALE;
        rng = lcg_next(rng);
        double qz = lcg_u01(rng) * COORD_SCALE;

        double best_d2 = INF_D2;
        int32_t best_idx = -1;
        stk_node[0] = 0;
        stk_pd2[0] = 0.0;
        int32_t sp = 1;

        while (sp > 0) {
            sp--;
            double pd2 = stk_pd2[sp];
            if (pd2 > best_d2) {
                continue;
            }
            int32_t ni = stk_node[sp];
            nodes_visited++;
            int32_t axis = g_node_axis[ni];
            if (axis < 0) {
                int32_t lo = g_node_left[ni];
                int32_t hi = lo + g_node_right[ni];
                for (int32_t k = lo; k < hi; k++) {
                    double dx = qx - g_tpx[k];
                    double dy = qy - g_tpy[k];
                    double dz = qz - g_tpz[k];
                    double d2 = dx * dx + dy * dy + dz * dz;
                    point_tests++;
                    int32_t orig = g_perm[k];
                    if (d2 < best_d2 || (d2 == best_d2 && (best_idx < 0 || orig < best_idx))) {
                        best_d2 = d2;
                        best_idx = orig;
                    }
                }
            } else {
                double qv = (axis == 0) ? qx : ((axis == 1) ? qy : qz);
                double diff = qv - g_node_split[ni];
                double diff2 = diff * diff;
                int32_t near_c = (diff < 0.0) ? g_node_left[ni] : g_node_right[ni];
                int32_t far_c = (diff < 0.0) ? g_node_right[ni] : g_node_left[ni];
                if (diff2 <= best_d2) {
                    stk_node[sp] = far_c;
                    stk_pd2[sp] = diff2;
                    sp++;
                }
                stk_node[sp] = near_c;
                stk_pd2[sp] = 0.0;
                sp++;
            }
        }

        idx_sum += (int64_t)best_idx;
        h = fnv64_u32(h, (uint32_t)best_idx);
        h = fnv64_f64_bits(h, best_d2);
    }

    QueryStats qs = { nodes_visited, point_tests, idx_sum, h };
    return qs;
}

int main(int argc, char **argv) {
    int32_t scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) {
            scale = v;
        }
    }
    int32_t n_queries = BASE_QUERIES * scale;

    build_points();
    BuildStats st = build_kdtree();

    uint64_t h0 = FNV_OFFSET;
    h0 = fnv64_u32(h0, (uint32_t)st.node_count);
    h0 = fnv64_u32(h0, (uint32_t)st.leaf_count);
    h0 = fnv64_u32(h0, (uint32_t)st.max_depth);

    QueryStats qs = run_queries(n_queries, h0);

    printf(
        "w97_kdtree_knn points=%d queries=%d nodes=%d leaves=%d max_depth=%d "
        "nodes_visited=%lld point_tests=%lld idx_sum=%lld nn_fnv64=%016llx\n",
        N_POINTS,
        n_queries,
        st.node_count,
        st.leaf_count,
        st.max_depth,
        (long long)qs.nodes_visited,
        (long long)qs.point_tests,
        (long long)qs.idx_sum,
        (unsigned long long)qs.hash
    );
    return 0;
}
