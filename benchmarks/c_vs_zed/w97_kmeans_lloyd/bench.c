/*
 * Lloyd K-Means Clustering over f64 (C99).
 *
 * Generates N=8192 deterministic 16-dimensional f64 points distributed around
 * K=32 synthetic cluster centers, initializes K=32 starting centroids via
 * deterministic strided sampling, and executes 25 full Lloyd iterations
 * (exact squared Euclidean assignment, inertia accumulation, and centroid
 * mean update) under `-ffp-contract=off`.
 *
 * Emits a deterministic single-line summary with exact IEEE-754 binary64 hex
 * checksums for final inertia, cluster assignments, and centroid coordinates.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_POINTS 8192
#define N_DIMS 16
#define N_CLUSTERS 32
#define N_ITERS 25
#define CENTER_SEED 1357924681LL
#define POINT_SEED 987654321LL
#define CENTER_SCALE 4.0
#define JITTER_SCALE 0.75

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Parts;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64Parts fnv_init(void) {
    U64Parts h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64Parts fnv_step_u32_pair(U64Parts h, uint32_t hi, uint32_t lo) {
    uint64_t xlo = (uint64_t)(h.lo ^ lo);
    uint64_t xhi = (uint64_t)(h.hi ^ hi);
    uint64_t plo = xlo * 435ULL;
    U64Parts out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64Parts fnv_step_i64(U64Parts h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv_step_u32_pair(
        h,
        (uint32_t)((uv >> 32) & 0xFFFFFFFFULL),
        (uint32_t)(uv & 0xFFFFFFFFULL)
    );
}

static U64Parts f64_to_ieee_parts(double x) {
    U64Parts p;
    if (x == 0.0) {
        p.hi = 0U;
        p.lo = 0U;
        return p;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    p.hi = (uint32_t)((bits >> 32) & 0xFFFFFFFFULL);
    p.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return p;
}

static void build_dataset(double *points) {
    double centers[N_CLUSTERS * N_DIMS];
    int64_t sc = CENTER_SEED & 2147483647LL;
    for (int64_t idx = 0; idx < N_CLUSTERS * N_DIMS; ++idx) {
        sc = lcg_next(sc);
        centers[idx] = (double)(sc - 1073741824LL) * (1.0 / 2147483648.0) * CENTER_SCALE;
    }

    int64_t sp = POINT_SEED & 2147483647LL;
    for (int64_t i = 0; i < N_POINTS; ++i) {
        int64_t true_c = i & 31;
        int64_t c_off = true_c * N_DIMS;
        int64_t p_off = i * N_DIMS;
        for (int64_t d = 0; d < N_DIMS; ++d) {
            sp = lcg_next(sp);
            double jitter = (double)(sp - 1073741824LL) * (1.0 / 2147483648.0) * JITTER_SCALE;
            points[p_off + d] = centers[c_off + d] + jitter;
        }
    }
}

static void init_centroids(const double *points, double *centroids) {
    for (int64_t k = 0; k < N_CLUSTERS; ++k) {
        int64_t src_i = (k * 251 + 17) & 8191;
        int64_t src_off = src_i * N_DIMS;
        int64_t dst_off = k * N_DIMS;
        for (int64_t d = 0; d < N_DIMS; ++d) {
            centroids[dst_off + d] = points[src_off + d];
        }
    }
}

static double lloyd_iteration(
    const double *points,
    double *centroids,
    double *sums,
    int64_t *counts,
    int64_t *assign
) {
    for (int64_t idx = 0; idx < N_CLUSTERS * N_DIMS; ++idx) {
        sums[idx] = 0.0;
    }
    for (int64_t k = 0; k < N_CLUSTERS; ++k) {
        counts[k] = 0;
    }

    double inertia = 0.0;
    for (int64_t i = 0; i < N_POINTS; ++i) {
        int64_t p_off = i * N_DIMS;
        int64_t best_k = 0;
        double best_dist = 0.0;

        for (int64_t k = 0; k < N_CLUSTERS; ++k) {
            int64_t c_off = k * N_DIMS;
            double dist = 0.0;
            for (int64_t d = 0; d < N_DIMS; d += 4) {
                double df0 = points[p_off + d] - centroids[c_off + d];
                double a1 = dist + df0 * df0;
                double df1 = points[p_off + d + 1] - centroids[c_off + d + 1];
                double a2 = a1 + df1 * df1;
                double df2 = points[p_off + d + 2] - centroids[c_off + d + 2];
                double a3 = a2 + df2 * df2;
                double df3 = points[p_off + d + 3] - centroids[c_off + d + 3];
                dist = a3 + df3 * df3;
            }
            if (k == 0 || dist < best_dist) {
                best_dist = dist;
                best_k = k;
            }
        }

        assign[i] = best_k;
        inertia = inertia + best_dist;
        counts[best_k] = counts[best_k] + 1;

        int64_t s_off = best_k * N_DIMS;
        for (int64_t d = 0; d < N_DIMS; d += 4) {
            sums[s_off + d] = sums[s_off + d] + points[p_off + d];
            sums[s_off + d + 1] = sums[s_off + d + 1] + points[p_off + d + 1];
            sums[s_off + d + 2] = sums[s_off + d + 2] + points[p_off + d + 2];
            sums[s_off + d + 3] = sums[s_off + d + 3] + points[p_off + d + 3];
        }
    }

    for (int64_t k = 0; k < N_CLUSTERS; ++k) {
        int64_t cnt = counts[k];
        if (cnt > 0) {
            double denom = (double)cnt;
            int64_t c_off = k * N_DIMS;
            for (int64_t d = 0; d < N_DIMS; ++d) {
                centroids[c_off + d] = sums[c_off + d] / denom;
            }
        }
    }

    return inertia;
}

int main(void) {
    double *points = (double *)malloc((size_t)(N_POINTS * N_DIMS) * sizeof(double));
    double *centroids = (double *)malloc((size_t)(N_CLUSTERS * N_DIMS) * sizeof(double));
    double *sums = (double *)malloc((size_t)(N_CLUSTERS * N_DIMS) * sizeof(double));
    int64_t *counts = (int64_t *)malloc((size_t)N_CLUSTERS * sizeof(int64_t));
    int64_t *assign = (int64_t *)malloc((size_t)N_POINTS * sizeof(int64_t));

    if (!points || !centroids || !sums || !counts || !assign) {
        fprintf(stderr, "allocation failed\n");
        free(points);
        free(centroids);
        free(sums);
        free(counts);
        free(assign);
        return 1;
    }

    build_dataset(points);
    init_centroids(points, centroids);

    double inertia = 0.0;
    for (int64_t iter = 0; iter < N_ITERS; ++iter) {
        inertia = lloyd_iteration(points, centroids, sums, counts, assign);
    }

    U64Parts ah = fnv_init();
    ah = fnv_step_i64(ah, N_POINTS);
    ah = fnv_step_i64(ah, N_DIMS);
    ah = fnv_step_i64(ah, N_CLUSTERS);
    ah = fnv_step_i64(ah, N_ITERS);
    for (int64_t i = 0; i < N_POINTS; ++i) {
        ah = fnv_step_i64(ah, assign[i]);
    }
    int64_t nonempty = 0;
    for (int64_t k = 0; k < N_CLUSTERS; ++k) {
        if (counts[k] > 0) {
            ++nonempty;
        }
        ah = fnv_step_i64(ah, counts[k]);
    }

    U64Parts ch = fnv_init();
    for (int64_t idx = 0; idx < N_CLUSTERS * N_DIMS; ++idx) {
        U64Parts cp = f64_to_ieee_parts(centroids[idx]);
        ch = fnv_step_u32_pair(ch, cp.hi, cp.lo);
    }
    U64Parts ip = f64_to_ieee_parts(inertia);
    ch = fnv_step_u32_pair(ch, ip.hi, ip.lo);

    printf(
        "w97_kmeans_lloyd n=%d d=%d k=%d iters=%d nonempty=%" PRId64
        " inertia_hex=%08" PRIx32 "%08" PRIx32
        " assign_fnv64=%08" PRIx32 "%08" PRIx32
        " centroid_fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        N_POINTS,
        N_DIMS,
        N_CLUSTERS,
        N_ITERS,
        nonempty,
        ip.hi,
        ip.lo,
        ah.hi,
        ah.lo,
        ch.hi,
        ch.lo
    );

    free(points);
    free(centroids);
    free(sums);
    free(counts);
    free(assign);
    return 0;
}
