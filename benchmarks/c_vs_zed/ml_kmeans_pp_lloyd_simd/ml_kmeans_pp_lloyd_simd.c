/*
 * High-Dimensional 32D k-means++ Deterministic Seeding + Multi-Iteration Lloyd Clustering
 * (SIMD-friendly 4-way unrolled Euclidean distance & centroid accumulation kernels).
 *
 * Bit-exact IEEE-754 f64 parity baseline for `ml_kmeans_pp_lloyd_simd.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    DIM = 32,
    N_PTS = 4096,
    ROUNDS_PER_SCALE = 2,
    K_TRUE = 24,
    K_CLUST = 32,
    MAX_ITERS = 24
};

static const int64_t LCG_MASK = 2147483647LL;
static const double INV_2P31 = 1.0 / 2147483648.0;
static const double HUGE_D2 = 1.0e30;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t iters;
    int64_t changes;
    int64_t reseeds;
    int64_t min_cnt;
    int64_t max_cnt;
    double init_sse;
    double final_sse;
    double min_sep;
    double mean_sep;
    Hash64 fnv;
} RoundRes;

typedef struct {
    int64_t iters;
    int64_t changes;
    int64_t reseeds;
    int64_t min_cnt;
    int64_t max_cnt;
    double init_sse;
    double final_sse;
    double min_sep;
    double mean_sep;
    Hash64 fnv;
} RunTotals;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static double lcg_u01(int64_t s) {
    return (double)s * INV_2P31;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = lo ^ byte;
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL;
        hi = nhi;
        lo = p & 4294967295ULL;
    }
    Hash64 out = { (uint32_t)hi, (uint32_t)lo };
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(b - '0');
    }
    if (acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
    }
    if (argc > 1) {
        return parse_pos_int(argv[1], 1);
    }
    return 1;
}

/* 4-way unrolled 32D squared Euclidean distance (identical FP tree to Zed). */
static double dist2_32(const double *a, int a_off, const double *b, int b_off) {
    double s0 = 0.0;
    double s1 = 0.0;
    double s2 = 0.0;
    double s3 = 0.0;
    for (int d = 0; d < DIM; d += 4) {
        double d0 = a[a_off + d] - b[b_off + d];
        double d1 = a[a_off + d + 1] - b[b_off + d + 1];
        double d2 = a[a_off + d + 2] - b[b_off + d + 2];
        double d3 = a[a_off + d + 3] - b[b_off + d + 3];
        s0 += d0 * d0;
        s1 += d1 * d1;
        s2 += d2 * d2;
        s3 += d3 * d3;
    }
    return (s0 + s1) + (s2 + s3);
}

static void copy_vec32(double *dst, int dst_off, const double *src, int src_off) {
    for (int d = 0; d < DIM; d += 4) {
        dst[dst_off + d] = src[src_off + d];
        dst[dst_off + d + 1] = src[src_off + d + 1];
        dst[dst_off + d + 2] = src[src_off + d + 2];
        dst[dst_off + d + 3] = src[src_off + d + 3];
    }
}

static void add_vec32(double *dst, int dst_off, const double *src, int src_off) {
    for (int d = 0; d < DIM; d += 4) {
        dst[dst_off + d] += src[src_off + d];
        dst[dst_off + d + 1] += src[src_off + d + 1];
        dst[dst_off + d + 2] += src[src_off + d + 2];
        dst[dst_off + d + 3] += src[src_off + d + 3];
    }
}

static int64_t gen_corpus(double *pts, int64_t seed0) {
    double true_c[K_TRUE * DIM];
    int64_t s = seed0;
    for (int k = 0; k < K_TRUE * DIM; k++) {
        s = lcg_next(s);
        true_c[k] = (lcg_u01(s) - 0.5) * 6.0;
    }
    for (int i = 0; i < N_PTS; i++) {
        int c_idx = i % K_TRUE;
        double spread = (i % 20 == 0) ? 1.85 : (0.45 + 0.05 * (double)(c_idx % 8));
        int p_off = i * DIM;
        int c_off = c_idx * DIM;
        for (int d = 0; d < DIM; d++) {
            double acc = 0.0;
            for (int j = 0; j < 4; j++) {
                s = lcg_next(s);
                acc += lcg_u01(s);
            }
            pts[p_off + d] = true_c[c_off + d] + (acc - 2.0) * spread;
        }
    }
    return s;
}

static double kmeans_pp_seed(
    const double *pts,
    double *cents,
    double *min_d2,
    int64_t *seed_io
) {
    int64_t s = lcg_next(*seed_io);
    int first = (int)(s & (N_PTS - 1));
    copy_vec32(cents, 0, pts, first * DIM);
    double tot_w = 0.0;
    for (int i = 0; i < N_PTS; i++) {
        double d2 = dist2_32(pts, i * DIM, cents, 0);
        min_d2[i] = d2;
        tot_w += d2;
    }
    for (int k = 1; k < K_CLUST; k++) {
        s = lcg_next(s);
        double target = lcg_u01(s) * tot_w;
        double acc = 0.0;
        int chosen = N_PTS - 1;
        int found = 0;
        for (int i = 0; i < N_PTS; i++) {
            acc += min_d2[i];
            if (!found && acc >= target) {
                chosen = i;
                found = 1;
            }
        }
        int c_off = k * DIM;
        copy_vec32(cents, c_off, pts, chosen * DIM);
        double next_w = 0.0;
        for (int i = 0; i < N_PTS; i++) {
            double d2 = dist2_32(pts, i * DIM, cents, c_off);
            double cur = min_d2[i];
            double md = (d2 < cur) ? d2 : cur;
            min_d2[i] = md;
            next_w += md;
        }
        tot_w = next_w;
    }
    *seed_io = s;
    return tot_w;
}

static RoundRes run_round(int r_idx, Hash64 h0) {
    double *pts = (double *)malloc((size_t)(N_PTS * DIM) * sizeof(double));
    double *cents = (double *)malloc((size_t)(K_CLUST * DIM) * sizeof(double));
    double *sums = (double *)malloc((size_t)(K_CLUST * DIM) * sizeof(double));
    double *min_d2 = (double *)malloc((size_t)N_PTS * sizeof(double));
    int *assign = (int *)malloc((size_t)N_PTS * sizeof(int));
    int *counts = (int *)malloc((size_t)K_CLUST * sizeof(int));

    int64_t seed = 13374209LL + (int64_t)r_idx * 99991LL;
    seed = gen_corpus(pts, seed);
    double init_sse = kmeans_pp_seed(pts, cents, min_d2, &seed);

    for (int i = 0; i < N_PTS; i++) {
        assign[i] = -1;
    }

    int64_t iters_run = 0;
    int64_t total_changes = 0;
    int64_t empty_reseeds = 0;
    double final_sse = init_sse;

    for (int it = 0; it < MAX_ITERS; it++) {
        for (int k = 0; k < K_CLUST; k++) {
            counts[k] = 0;
        }
        for (int j = 0; j < K_CLUST * DIM; j++) {
            sums[j] = 0.0;
        }

        int64_t changes = 0;
        double iter_sse = 0.0;
        double max_d2 = -1.0;
        int farthest = 0;

        for (int i = 0; i < N_PTS; i++) {
            int p_off = i * DIM;
            double best_d2 = HUGE_D2;
            int best_k = 0;
            for (int k = 0; k < K_CLUST; k++) {
                double d2 = dist2_32(pts, p_off, cents, k * DIM);
                if (d2 < best_d2) {
                    best_d2 = d2;
                    best_k = k;
                }
            }
            if (assign[i] != best_k) {
                assign[i] = best_k;
                changes++;
            }
            counts[best_k]++;
            add_vec32(sums, best_k * DIM, pts, p_off);
            iter_sse += best_d2;
            if (best_d2 > max_d2) {
                max_d2 = best_d2;
                farthest = i;
            }
        }

        int reseed_pt = farthest;
        for (int k = 0; k < K_CLUST; k++) {
            int cnt = counts[k];
            int c_off = k * DIM;
            if (cnt > 0) {
                double inv = 1.0 / (double)cnt;
                for (int d = 0; d < DIM; d += 4) {
                    cents[c_off + d] = sums[c_off + d] * inv;
                    cents[c_off + d + 1] = sums[c_off + d + 1] * inv;
                    cents[c_off + d + 2] = sums[c_off + d + 2] * inv;
                    cents[c_off + d + 3] = sums[c_off + d + 3] * inv;
                }
            } else {
                copy_vec32(cents, c_off, pts, reseed_pt * DIM);
                reseed_pt = (reseed_pt + 131) % N_PTS;
                empty_reseeds++;
            }
        }

        iters_run = it + 1;
        total_changes += changes;
        final_sse = iter_sse;
        if (changes == 0) {
            break;
        }
    }

    int64_t min_cnt = N_PTS;
    int64_t max_cnt = 0;
    for (int k = 0; k < K_CLUST; k++) {
        if (counts[k] < min_cnt) {
            min_cnt = counts[k];
        }
        if (counts[k] > max_cnt) {
            max_cnt = counts[k];
        }
    }

    double min_sep = HUGE_D2;
    double sep_sum = 0.0;
    int64_t sep_pairs = 0;
    for (int a = 0; a < K_CLUST; a++) {
        for (int b = a + 1; b < K_CLUST; b++) {
            double d2 = dist2_32(cents, a * DIM, cents, b * DIM);
            if (d2 < min_sep) {
                min_sep = d2;
            }
            sep_sum += d2;
            sep_pairs++;
        }
    }
    double mean_sep = sep_sum / (double)sep_pairs;

    Hash64 h = h0;
    h = fnv64_i64(h, iters_run);
    h = fnv64_i64(h, total_changes);
    h = fnv64_i64(h, empty_reseeds);
    for (int k = 0; k < K_CLUST; k++) {
        h = fnv64_i64(h, counts[k]);
    }
    for (int i = 0; i < N_PTS; i += 4) {
        h = fnv64_i64(h, assign[i]);
    }
    for (int j = 0; j < K_CLUST * DIM; j++) {
        h = fnv64_i64(h, round_i64(cents[j] * 10000.0));
    }

    free(pts);
    free(cents);
    free(sums);
    free(min_d2);
    free(assign);
    free(counts);

    RoundRes res = {
        iters_run,
        total_changes,
        empty_reseeds,
        min_cnt,
        max_cnt,
        init_sse,
        final_sse,
        min_sep,
        mean_sep,
        h
    };
    return res;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int rounds = scale * ROUNDS_PER_SCALE;
    RunTotals tot = {
        0, 0, 0, N_PTS, 0,
        0.0, 0.0, HUGE_D2, 0.0,
        { 3421674724U, 2216829733U }
    };

    for (int r = 0; r < rounds; r++) {
        RoundRes rr = run_round(r, tot.fnv);
        tot.iters += rr.iters;
        tot.changes += rr.changes;
        tot.reseeds += rr.reseeds;
        if (rr.min_cnt < tot.min_cnt) {
            tot.min_cnt = rr.min_cnt;
        }
        if (rr.max_cnt > tot.max_cnt) {
            tot.max_cnt = rr.max_cnt;
        }
        tot.init_sse += rr.init_sse;
        tot.final_sse += rr.final_sse;
        if (rr.min_sep < tot.min_sep) {
            tot.min_sep = rr.min_sep;
        }
        tot.mean_sep += rr.mean_sep;
        tot.fnv = rr.fnv;
    }

    printf(
        "ml_kmeans_pp_lloyd_simd scale=%d rounds=%d n=%d k=%d d=%d max_iters=%d\n"
        "lloyd iters=%lld changes=%lld reseeds=%lld min_cnt=%lld max_cnt=%lld\n"
        "metrics init_sse_e3=%lld final_sse_e3=%lld min_sep_e4=%lld"
        " mean_sep_e4=%lld fnv64=%08x%08x\n",
        scale,
        rounds,
        N_PTS,
        K_CLUST,
        DIM,
        MAX_ITERS,
        (long long)tot.iters,
        (long long)tot.changes,
        (long long)tot.reseeds,
        (long long)tot.min_cnt,
        (long long)tot.max_cnt,
        (long long)round_i64(tot.init_sse * 1000.0),
        (long long)round_i64(tot.final_sse * 1000.0),
        (long long)round_i64(tot.min_sep * 10000.0),
        (long long)round_i64((tot.mean_sep / (double)rounds) * 10000.0),
        tot.fnv.hi,
        tot.fnv.lo
    );
    return 0;
}
