/*
 * Elkan Triangle-Inequality Accelerated Lloyd k-Means Clustering Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - N_PTS = 2048, DIM = 16, K_CLUSTERS = 16, N_ITERS = 25, N_TRIALS = 20
 *   - Synthetic clustered f64 dataset + deterministic k-means++ seeding per trial
 *   - Full Elkan (2003) triangle-inequality accelerated Lloyd iterations:
 *       1. Pairwise inter-centroid distance matrix d(c, c') and half-nearest s(c)
 *       2. Lemma-1 global skip (u(x) <= s(c(x))) and per-center lower/half-cc pruning
 *       3. Lazy upper-bound tightening (r(x) flag) and exact assignment updates
 *       4. Lloyd centroid recomputation with per-centroid drift tracking
 *       5. Lower-bound relaxation max(0, l(x, c) - drift(c)) and upper-bound shift
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and bit-cast inertia
 *
 * Bit-exact parity with Pure Zed (`ml_k_means_lloyd_elkan_f64.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_PTS = 2048,
    DIM = 16,
    K_CLUSTERS = 16,
    N_ITERS = 25,
    N_TRIALS = 20,
    PTS_LEN = N_PTS * DIM,
    CENT_LEN = K_CLUSTERS * DIM,
    LOWER_LEN = N_PTS * K_CLUSTERS,
    CC_LEN = K_CLUSTERS * K_CLUSTERS,
    SQRT_ITERS = 24
};

static const double BIG_DIST = 1.0e30;
static const double CENTER_SCALE = 4.0;
static const double NOISE_SCALE = 0.45;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 75017LL;

typedef struct {
    double *points;
    double *centroids;
    double *min_sq;
    double *upper;
    double *lower;
    double *cc_dist;
    double *s_half;
    double *sums;
    double *drift;
    int64_t *assign;
    int64_t *stale;
    int64_t *counts;
    int64_t evals;
    int64_t skipped;
} ElkanState;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double sqrt_f64(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double g = x >= 1.0 ? x * 0.5 : 1.0;
    for (int k = 0; k < SQRT_ITERS; k++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static uint64_t fnv64_i64_slice(uint64_t h, const int64_t *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, (uint64_t)arr[i]);
    }
    return h;
}

static double dist_sq_vecs(const double *a, int a_off, const double *b, int b_off) {
    double acc = 0.0;
    for (int d = 0; d < DIM; d++) {
        double diff = a[a_off + d] - b[b_off + d];
        acc = acc + diff * diff;
    }
    return acc;
}

static double dist_vecs(const double *a, int a_off, const double *b, int b_off) {
    return sqrt_f64(dist_sq_vecs(a, a_off, b, b_off));
}

static int64_t generate_dataset(double *points, double *true_centers, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < CENT_LEN; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        true_centers[i] = u * CENTER_SCALE;
    }
    for (int x = 0; x < N_PTS; x++) {
        int tc = x % K_CLUSTERS;
        int p_off = x * DIM;
        int c_off = tc * DIM;
        for (int d = 0; d < DIM; d++) {
            s = lcg_next(s);
            double u1 = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
            s = lcg_next(s);
            double u2 = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
            points[p_off + d] = true_centers[c_off + d] + (u1 + u2) * NOISE_SCALE;
        }
    }
    return s;
}

static int64_t init_centroids_kpp(
    const double *points,
    double *centroids,
    double *min_sq,
    int64_t seed
) {
    int64_t s = lcg_next(seed);
    int idx0 = (int)(s % N_PTS);
    for (int d = 0; d < DIM; d++) {
        centroids[d] = points[idx0 * DIM + d];
    }
    for (int x = 0; x < N_PTS; x++) {
        min_sq[x] = dist_sq_vecs(points, x * DIM, centroids, 0);
    }
    for (int c = 1; c < K_CLUSTERS; c++) {
        double total_w = 0.0;
        for (int x = 0; x < N_PTS; x++) {
            total_w = total_w + min_sq[x];
        }
        s = lcg_next(s);
        double target = (double)(s & 65535LL) * (1.0 / 65536.0) * total_w;
        int chosen = N_PTS - 1;
        double acc = 0.0;
        int found = 0;
        for (int x = 0; x < N_PTS; x++) {
            acc = acc + min_sq[x];
            if (found == 0 && acc >= target) {
                chosen = x;
                found = 1;
            }
        }
        int c_off = c * DIM;
        int p_off = chosen * DIM;
        for (int d = 0; d < DIM; d++) {
            centroids[c_off + d] = points[p_off + d];
        }
        for (int x = 0; x < N_PTS; x++) {
            double d2 = dist_sq_vecs(points, x * DIM, centroids, c_off);
            if (d2 < min_sq[x]) {
                min_sq[x] = d2;
            }
        }
    }
    return s;
}

static void elkan_init_bounds(ElkanState *st) {
    for (int x = 0; x < N_PTS; x++) {
        int best_c = 0;
        double best_d = BIG_DIST;
        int p_off = x * DIM;
        int l_off = x * K_CLUSTERS;
        for (int c = 0; c < K_CLUSTERS; c++) {
            double d_xc = dist_vecs(st->points, p_off, st->centroids, c * DIM);
            st->lower[l_off + c] = d_xc;
            if (d_xc < best_d) {
                best_d = d_xc;
                best_c = c;
            }
        }
        st->assign[x] = (int64_t)best_c;
        st->upper[x] = best_d;
        st->stale[x] = 0;
        st->evals += K_CLUSTERS;
    }
}

static void compute_cc_and_s(const double *centroids, double *cc_dist, double *s_half) {
    for (int c1 = 0; c1 < K_CLUSTERS; c1++) {
        double min_d = BIG_DIST;
        int row_off = c1 * K_CLUSTERS;
        for (int c2 = 0; c2 < K_CLUSTERS; c2++) {
            double d12 = (c1 == c2) ? 0.0 : dist_vecs(centroids, c1 * DIM, centroids, c2 * DIM);
            cc_dist[row_off + c2] = d12;
            if (c1 != c2 && d12 < min_d) {
                min_d = d12;
            }
        }
        s_half[c1] = 0.5 * min_d;
    }
}

static void elkan_assign_points(ElkanState *st) {
    for (int x = 0; x < N_PTS; x++) {
        int cx = (int)st->assign[x];
        double ux = st->upper[x];
        int rx = (int)st->stale[x];
        if (ux <= st->s_half[cx]) {
            st->skipped += (K_CLUSTERS - 1);
            continue;
        }
        int p_off = x * DIM;
        int l_off = x * K_CLUSTERS;
        for (int c = 0; c < K_CLUSTERS; c++) {
            if (c == cx) {
                continue;
            }
            double lb = st->lower[l_off + c];
            double half_cc = 0.5 * st->cc_dist[cx * K_CLUSTERS + c];
            if (ux > lb && ux > half_cc) {
                if (rx == 1) {
                    ux = dist_vecs(st->points, p_off, st->centroids, cx * DIM);
                    st->lower[l_off + cx] = ux;
                    rx = 0;
                    st->evals += 1;
                }
                if (ux > lb && ux > half_cc) {
                    double d_xc = dist_vecs(st->points, p_off, st->centroids, c * DIM);
                    st->lower[l_off + c] = d_xc;
                    st->evals += 1;
                    if (d_xc < ux) {
                        cx = c;
                        ux = d_xc;
                    }
                } else {
                    st->skipped += 1;
                }
            } else {
                st->skipped += 1;
            }
        }
        st->assign[x] = (int64_t)cx;
        st->upper[x] = ux;
        st->stale[x] = (int64_t)rx;
    }
}

static void elkan_update_centroids_and_bounds(ElkanState *st) {
    for (int i = 0; i < CENT_LEN; i++) {
        st->sums[i] = 0.0;
    }
    for (int c = 0; c < K_CLUSTERS; c++) {
        st->counts[c] = 0;
    }
    for (int x = 0; x < N_PTS; x++) {
        int cx = (int)st->assign[x];
        st->counts[cx] += 1;
        int s_off = cx * DIM;
        int p_off = x * DIM;
        for (int d = 0; d < DIM; d++) {
            st->sums[s_off + d] = st->sums[s_off + d] + st->points[p_off + d];
        }
    }
    for (int c = 0; c < K_CLUSTERS; c++) {
        int64_t cnt = st->counts[c];
        if (cnt > 0) {
            double inv_cnt = 1.0 / (double)cnt;
            int c_off = c * DIM;
            double dsq = 0.0;
            for (int d = 0; d < DIM; d++) {
                double nv = st->sums[c_off + d] * inv_cnt;
                double diff = nv - st->centroids[c_off + d];
                dsq = dsq + diff * diff;
                st->centroids[c_off + d] = nv;
            }
            st->drift[c] = sqrt_f64(dsq);
        } else {
            st->drift[c] = 0.0;
        }
    }
    for (int x = 0; x < N_PTS; x++) {
        int l_off = x * K_CLUSTERS;
        for (int c = 0; c < K_CLUSTERS; c++) {
            double nl = st->lower[l_off + c] - st->drift[c];
            st->lower[l_off + c] = nl > 0.0 ? nl : 0.0;
        }
        int cx = (int)st->assign[x];
        st->upper[x] = st->upper[x] + st->drift[cx];
        st->stale[x] = 1;
    }
}

static double compute_inertia(const ElkanState *st) {
    double acc = 0.0;
    for (int x = 0; x < N_PTS; x++) {
        int cx = (int)st->assign[x];
        acc = acc + dist_sq_vecs(st->points, x * DIM, st->centroids, cx * DIM);
    }
    return acc;
}

int main(void) {
    ElkanState st;
    st.points = (double *)calloc((size_t)PTS_LEN, sizeof(double));
    st.centroids = (double *)calloc((size_t)CENT_LEN, sizeof(double));
    st.min_sq = (double *)calloc((size_t)N_PTS, sizeof(double));
    st.upper = (double *)calloc((size_t)N_PTS, sizeof(double));
    st.lower = (double *)calloc((size_t)LOWER_LEN, sizeof(double));
    st.cc_dist = (double *)calloc((size_t)CC_LEN, sizeof(double));
    st.s_half = (double *)calloc((size_t)K_CLUSTERS, sizeof(double));
    st.sums = (double *)calloc((size_t)CENT_LEN, sizeof(double));
    st.drift = (double *)calloc((size_t)K_CLUSTERS, sizeof(double));
    st.assign = (int64_t *)calloc((size_t)N_PTS, sizeof(int64_t));
    st.stale = (int64_t *)calloc((size_t)N_PTS, sizeof(int64_t));
    st.counts = (int64_t *)calloc((size_t)K_CLUSTERS, sizeof(int64_t));
    st.evals = 0;
    st.skipped = 0;

    if (!st.points || !st.centroids || !st.min_sq || !st.upper || !st.lower
        || !st.cc_dist || !st.s_half || !st.sums || !st.drift
        || !st.assign || !st.stale || !st.counts) {
        return 1;
    }

    int64_t seed = INIT_SEED;
    uint64_t fnv = FNV64_OFFSET;
    double total_inertia = 0.0;

    for (int trial = 0; trial < N_TRIALS; trial++) {
        seed = generate_dataset(st.points, st.sums, seed);
        seed = init_centroids_kpp(st.points, st.centroids, st.min_sq, seed);
        elkan_init_bounds(&st);
        for (int iter = 0; iter < N_ITERS; iter++) {
            compute_cc_and_s(st.centroids, st.cc_dist, st.s_half);
            elkan_assign_points(&st);
            elkan_update_centroids_and_bounds(&st);
        }
        double inertia = compute_inertia(&st);
        total_inertia = total_inertia + inertia;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(inertia));
        fnv = fnv64_f64_slice(fnv, st.centroids, CENT_LEN);
        fnv = fnv64_i64_slice(fnv, st.assign, N_PTS);
    }

    uint64_t inertia_bits = f64_to_u64_bits(total_inertia);
    printf("ml_k_means_lloyd_elkan_f64 n=%d d=%d k=%d iters=%d trials=%d "
           "evals=%lld skipped=%lld inertia_bits=%016llx checksum=%016llx\n",
           N_PTS, DIM, K_CLUSTERS, N_ITERS, N_TRIALS,
           (long long)st.evals,
           (long long)st.skipped,
           (unsigned long long)inertia_bits,
           (unsigned long long)fnv);

    free(st.points);
    free(st.centroids);
    free(st.min_sq);
    free(st.upper);
    free(st.lower);
    free(st.cc_dist);
    free(st.s_half);
    free(st.sums);
    free(st.drift);
    free(st.assign);
    free(st.stale);
    free(st.counts);
    return 0;
}
