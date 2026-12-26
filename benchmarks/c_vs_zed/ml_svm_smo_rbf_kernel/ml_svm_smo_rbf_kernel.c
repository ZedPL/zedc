/* Sequential Minimal Optimization (SMO) Kernel SVM Benchmark (C99 Reference).
 *
 * Workload: Soft-margin C-SVC binary classifier trained via Platt's SMO algorithm with an
 *           RBF kernel K(x, z) = exp(-gamma * ||x - z||^2), a 64-row LRU kernel row cache,
 *           error-cache second-choice heuristic, full KKT optimality residual + dual
 *           objective verification, and held-out test-set accuracy and margin digest.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (no libm).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_FEAT = 16,
    N_TRAIN = 256,
    N_TEST = 128,
    N_TOTAL = N_TRAIN + N_TEST,
    CACHE_SLOTS = 64,
    MAX_PASSES = 36,
    PROBLEMS_PER_SCALE = 12,
    OFF_ALPHA = 0,
    OFF_ERR = N_TRAIN,
    OFF_CACHE = 2 * N_TRAIN,
    FBUF_SIZE = OFF_CACHE + CACHE_SLOTS * N_TRAIN,
    IOFF_SLOT_ROW = 0,
    IOFF_SLOT_AGE = CACHE_SLOTS,
    IOFF_ROW_TO_SLOT = 2 * CACHE_SLOTS,
    IBUF_SIZE = IOFF_ROW_TO_SLOT + N_TRAIN
};

static const double C_REG = 2.0;
static const double GAMMA = 0.125;
static const double KKT_TOL = 1.0e-3;
static const double SMO_EPS = 1.0e-5;
static const double SV_EPS = 1.0e-7;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;

typedef struct {
    double *fbuf;
    int64_t *ibuf;
    double b;
    int64_t tick;
    int64_t cursor;
    int64_t updates;
    int64_t cache_hits;
    int64_t cache_misses;
} SmoState;

typedef struct {
    int64_t total_updates;
    int64_t total_sv;
    int64_t total_bsv;
    int64_t total_hits;
    int64_t total_misses;
    int64_t total_correct;
    int64_t total_test;
    double sum_dual_obj;
    double sum_max_kkt;
    double sum_margin;
    uint64_t hash;
} BenchStats;

typedef struct {
    int64_t n_sv;
    int64_t n_bsv;
    double dual_obj;
    double max_kkt;
} KktSummary;

static int64_t round_i64(double x) { return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5)); }
static double fabs_d(double x) { return x < 0.0 ? (0.0 - x) : x; }
static double fmax_d(double a, double b) { return a >= b ? a : b; }
static double fmin_d(double a, double b) { return a <= b ? a : b; }
static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
        - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
        + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
        + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : (0 - k);
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static uint64_t fnv64_mix_u32(uint64_t h, uint32_t whi, uint32_t wlo) {
    uint64_t hi = h >> 32;
    uint64_t lo = h & 0xffffffffULL;
    uint64_t xlo = lo ^ (uint64_t)wlo;
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((hi ^ (uint64_t)whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
        & 0xffffffffULL;
    return (nhi << 32) | (plo & 0xffffffffULL);
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0) ? 1 : 0;
    double m = small ? (ax * 1024.0) : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    int64_t mhi = ((int64_t)t) & 1048575LL;
    uint32_t whi = (x == 0.0)
        ? 0U
        : (uint32_t)(((x < 0.0) ? 2147483648LL : 0LL) + e * 1048576LL + mhi);
    uint32_t wlo = (x == 0.0)
        ? 0U
        : (uint32_t)(((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
    return fnv64_mix_u32(h, whi, wlo);
}

static double rbf_kernel(const double *x, int64_t off_a, int64_t off_b) {
    double dist2 = 0.0;
    for (int64_t d = 0; d < N_FEAT; ++d) {
        double diff = x[off_a + d] - x[off_b + d];
        dist2 = dist2 + diff * diff;
    }
    return fast_exp(0.0 - GAMMA * dist2);
}

static double center_bias(int64_t c, int64_t d) {
    if (d == 0) return (c == 0 || c == 2) ? 0.95 : -0.95;
    if (d == 1) return (c == 0 || c == 3) ? 0.95 : -0.95;
    if (d == 2) return (c == 1 || c == 2) ? 0.65 : -0.65;
    if (d == 3) return (c == 0 || c == 2) ? 0.55 : -0.55;
    return 0.0;
}

static void generate_problem(double *x, int64_t *y, int64_t prob_idx) {
    double centers[4 * N_FEAT];
    int64_t s = lcg_next(135792468LL + prob_idx * 7919LL);
    for (int64_t idx = 0; idx < 4 * N_FEAT; ++idx) {
        s = lcg_next(s);
        centers[idx] = (double)(s % 2001LL - 1000LL) * 0.0008 + center_bias(idx / N_FEAT, idx % N_FEAT);
    }
    for (int64_t i = 0; i < N_TOTAL; ++i) {
        int64_t c = i % 4;
        int64_t lbl = (c < 2) ? -1LL : 1LL;
        s = lcg_next(s);
        if (i < N_TRAIN && (s % 100LL) < 6LL) {
            lbl = 0LL - lbl;
        }
        y[i] = lbl;
        for (int64_t d = 0; d < N_FEAT; ++d) {
            s = lcg_next(s);
            double n1 = (double)(s % 2001LL - 1000LL) * 0.00055;
            s = lcg_next(s);
            double n2 = (double)(s % 2001LL - 1000LL) * 0.00055;
            x[i * N_FEAT + d] = centers[c * N_FEAT + d] + n1 + n2;
        }
    }
}

static int64_t get_kernel_row(const double *x, SmoState *st, int64_t row_idx) {
    int64_t existing = st->ibuf[IOFF_ROW_TO_SLOT + row_idx];
    if (existing >= 0) {
        st->ibuf[IOFF_SLOT_AGE + existing] = st->tick;
        st->tick = st->tick + 1;
        st->cache_hits = st->cache_hits + 1;
        return existing;
    }
    int64_t victim = 0;
    int64_t min_age = st->ibuf[IOFF_SLOT_AGE];
    for (int64_t sl = 1; sl < CACHE_SLOTS; ++sl) {
        int64_t age = st->ibuf[IOFF_SLOT_AGE + sl];
        if (age < min_age) {
            min_age = age;
            victim = sl;
        }
    }
    int64_t old_row = st->ibuf[IOFF_SLOT_ROW + victim];
    if (old_row >= 0) {
        st->ibuf[IOFF_ROW_TO_SLOT + old_row] = -1;
    }
    int64_t cbase = OFF_CACHE + victim * N_TRAIN;
    int64_t xbase = row_idx * N_FEAT;
    for (int64_t j = 0; j < N_TRAIN; ++j) {
        st->fbuf[cbase + j] = rbf_kernel(x, xbase, j * N_FEAT);
    }
    st->ibuf[IOFF_SLOT_ROW + victim] = row_idx;
    st->ibuf[IOFF_ROW_TO_SLOT + row_idx] = victim;
    st->ibuf[IOFF_SLOT_AGE + victim] = st->tick;
    st->tick = st->tick + 1;
    st->cache_misses = st->cache_misses + 1;
    return victim;
}

static int64_t take_step(const double *x, const int64_t *y, SmoState *st, int64_t i1, int64_t i2) {
    if (i1 == i2) {
        return 0;
    }
    double alph1 = st->fbuf[OFF_ALPHA + i1];
    double alph2 = st->fbuf[OFF_ALPHA + i2];
    double y1 = (double)y[i1];
    double y2 = (double)y[i2];
    double e1 = st->fbuf[OFF_ERR + i1];
    double e2 = st->fbuf[OFF_ERR + i2];
    double lo = (y[i1] != y[i2]) ? fmax_d(0.0, alph2 - alph1) : fmax_d(0.0, alph1 + alph2 - C_REG);
    double hi = (y[i1] != y[i2]) ? fmin_d(C_REG, C_REG + alph2 - alph1) : fmin_d(C_REG, alph1 + alph2);
    if (lo >= hi) {
        return 0;
    }
    int64_t s1 = get_kernel_row(x, st, i1);
    int64_t s2 = get_kernel_row(x, st, i2);
    int64_t c1 = OFF_CACHE + s1 * N_TRAIN;
    int64_t c2 = OFF_CACHE + s2 * N_TRAIN;
    double k11 = st->fbuf[c1 + i1];
    double k12 = st->fbuf[c1 + i2];
    double k22 = st->fbuf[c2 + i2];
    double eta = k11 + k22 - 2.0 * k12;
    if (eta <= 1.0e-12) {
        return 0;
    }
    double a2_raw = alph2 + y2 * (e1 - e2) / eta;
    double a2 = a2_raw >= hi ? hi : (a2_raw <= lo ? lo : a2_raw);
    if (fabs_d(a2 - alph2) < SMO_EPS * (a2 + alph2 + SMO_EPS)) {
        return 0;
    }
    double a1 = alph1 + (y1 * y2) * (alph2 - a2);
    a1 = (a1 < 1.0e-12) ? 0.0 : ((a1 > C_REG - 1.0e-12) ? C_REG : a1);
    a2 = (a2 < 1.0e-12) ? 0.0 : ((a2 > C_REG - 1.0e-12) ? C_REG : a2);
    double da1 = a1 - alph1;
    double da2 = a2 - alph2;
    double b1 = e1 + y1 * da1 * k11 + y2 * da2 * k12 + st->b;
    double b2 = e2 + y1 * da1 * k12 + y2 * da2 * k22 + st->b;
    double b_new = (a1 > 0.0 && a1 < C_REG) ? b1 : ((a2 > 0.0 && a2 < C_REG) ? b2 : 0.5 * (b1 + b2));
    double d1 = y1 * da1;
    double d2 = y2 * da2;
    double db = b_new - st->b;
    for (int64_t k = 0; k < N_TRAIN; ++k) {
        st->fbuf[OFF_ERR + k] =
            st->fbuf[OFF_ERR + k] + d1 * st->fbuf[c1 + k] + d2 * st->fbuf[c2 + k] - db;
    }
    st->fbuf[OFF_ALPHA + i1] = a1;
    st->fbuf[OFF_ALPHA + i2] = a2;
    st->b = b_new;
    st->updates = st->updates + 1;
    return 1;
}

static int64_t examine_example(const double *x, const int64_t *y, SmoState *st, int64_t i2) {
    double y2 = (double)y[i2];
    double alph2 = st->fbuf[OFF_ALPHA + i2];
    double e2 = st->fbuf[OFF_ERR + i2];
    double r2 = e2 * y2;
    if (!((r2 < 0.0 - KKT_TOL && alph2 < C_REG) || (r2 > KKT_TOL && alph2 > 0.0))) {
        return 0;
    }
    int64_t best_i1 = -1;
    double best_de = -1.0;
    for (int64_t i = 0; i < N_TRAIN; ++i) {
        double a = st->fbuf[OFF_ALPHA + i];
        if (a > 0.0 && a < C_REG) {
            double de = fabs_d(e2 - st->fbuf[OFF_ERR + i]);
            if (de > best_de) {
                best_de = de;
                best_i1 = i;
            }
        }
    }
    if (best_i1 >= 0 && take_step(x, y, st, best_i1, i2) != 0) {
        return 1;
    }
    int64_t start1 = st->cursor;
    st->cursor = (st->cursor + 37) % N_TRAIN;
    for (int64_t k = 0; k < N_TRAIN; ++k) {
        int64_t i1 = (start1 + k) % N_TRAIN;
        double a = st->fbuf[OFF_ALPHA + i1];
        if (a > 0.0 && a < C_REG && take_step(x, y, st, i1, i2) != 0) {
            return 1;
        }
    }
    int64_t start2 = st->cursor;
    st->cursor = (st->cursor + 19) % N_TRAIN;
    for (int64_t k = 0; k < N_TRAIN; ++k) {
        int64_t i1 = (start2 + k) % N_TRAIN;
        if (take_step(x, y, st, i1, i2) != 0) {
            return 1;
        }
    }
    return 0;
}

static KktSummary verify_kkt_and_dual(const double *x, const int64_t *y, SmoState *st) {
    KktSummary out = {0, 0, 0.0, 0.0};
    double sum_alpha = 0.0;
    double quad_sum = 0.0;
    for (int64_t i = 0; i < N_TRAIN; ++i) {
        double ai = st->fbuf[OFF_ALPHA + i];
        int64_t sl = get_kernel_row(x, st, i);
        int64_t cbase = OFF_CACHE + sl * N_TRAIN;
        double sum_k = 0.0;
        for (int64_t j = 0; j < N_TRAIN; ++j) {
            double aj = st->fbuf[OFF_ALPHA + j];
            if (aj > 0.0) {
                sum_k = sum_k + aj * (double)y[j] * st->fbuf[cbase + j];
            }
        }
        double fi = sum_k - st->b;
        double yi = (double)y[i];
        double viol = (ai <= SV_EPS)
            ? fmax_d(0.0, 1.0 - yi * fi)
            : ((ai >= C_REG - SV_EPS) ? fmax_d(0.0, yi * fi - 1.0) : fabs_d(1.0 - yi * fi));
        if (viol > out.max_kkt) {
            out.max_kkt = viol;
        }
        if (ai > SV_EPS) {
            out.n_sv = out.n_sv + 1;
        }
        if (ai >= C_REG - SV_EPS) {
            out.n_bsv = out.n_bsv + 1;
        }
        sum_alpha = sum_alpha + ai;
        quad_sum = quad_sum + ai * yi * sum_k;
    }
    out.dual_obj = sum_alpha - 0.5 * quad_sum;
    return out;
}

static void eval_test_set(
    const double *x,
    const int64_t *y,
    const SmoState *st,
    BenchStats *stats,
    uint64_t h
) {
    int64_t correct = 0;
    double margin_sum = 0.0;
    for (int64_t t = 0; t < N_TEST; ++t) {
        int64_t xoff = (N_TRAIN + t) * N_FEAT;
        double score = 0.0 - st->b;
        for (int64_t j = 0; j < N_TRAIN; ++j) {
            double aj = st->fbuf[OFF_ALPHA + j];
            if (aj > 0.0) {
                score = score + aj * (double)y[j] * rbf_kernel(x, xoff, j * N_FEAT);
            }
        }
        int64_t pred = score >= 0.0 ? 1LL : -1LL;
        if (pred == y[N_TRAIN + t]) {
            correct = correct + 1;
        }
        margin_sum = margin_sum + (double)y[N_TRAIN + t] * score;
        h = fnv64_f64(h, score);
    }
    stats->total_correct = stats->total_correct + correct;
    stats->total_test = stats->total_test + N_TEST;
    stats->sum_margin = stats->sum_margin + margin_sum;
    stats->hash = h;
}

static void train_and_eval_problem(
    double *x,
    int64_t *y,
    double *fbuf,
    int64_t *ibuf,
    BenchStats *stats,
    int64_t prob_idx
) {
    generate_problem(x, y, prob_idx);
    for (int64_t i = 0; i < N_TRAIN; ++i) {
        fbuf[OFF_ALPHA + i] = 0.0;
        fbuf[OFF_ERR + i] = 0.0 - (double)y[i];
        ibuf[IOFF_ROW_TO_SLOT + i] = -1;
    }
    for (int64_t sl = 0; sl < CACHE_SLOTS; ++sl) {
        ibuf[IOFF_SLOT_ROW + sl] = -1;
        ibuf[IOFF_SLOT_AGE + sl] = 0;
    }
    SmoState st = {fbuf, ibuf, 0.0, 1, (prob_idx * 17) % N_TRAIN, 0, 0, 0};
    int64_t examine_all = 1;
    int64_t num_changed = 0;
    for (int64_t pass = 0; pass < MAX_PASSES && (num_changed > 0 || examine_all != 0); ++pass) {
        num_changed = 0;
        for (int64_t i = 0; i < N_TRAIN; ++i) {
            double a = st.fbuf[OFF_ALPHA + i];
            if (examine_all != 0 || (a > 0.0 && a < C_REG)) {
                num_changed = num_changed + examine_example(x, y, &st, i);
            }
        }
        if (examine_all != 0) {
            examine_all = 0;
        } else if (num_changed == 0) {
            examine_all = 1;
        }
    }
    KktSummary kkt = verify_kkt_and_dual(x, y, &st);
    uint64_t h = stats->hash;
    for (int64_t i = 0; i < N_TRAIN; ++i) {
        h = fnv64_f64(h, st.fbuf[OFF_ALPHA + i]);
    }
    h = fnv64_f64(h, st.b);
    h = fnv64_f64(h, kkt.dual_obj);
    stats->total_updates = stats->total_updates + st.updates;
    stats->total_sv = stats->total_sv + kkt.n_sv;
    stats->total_bsv = stats->total_bsv + kkt.n_bsv;
    stats->total_hits = stats->total_hits + st.cache_hits;
    stats->total_misses = stats->total_misses + st.cache_misses;
    stats->sum_dual_obj = stats->sum_dual_obj + kkt.dual_obj;
    stats->sum_max_kkt = stats->sum_max_kkt + kkt.max_kkt;
    eval_test_set(x, y, &st, stats, h);
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000LL) {
            return def_val;
        }
        acc = acc * 10LL + (int64_t)(b - '0');
    }
    return (acc > 0LL && acc <= 1000000LL) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_probs = (int64_t)PROBLEMS_PER_SCALE * (int64_t)scale;
    double *x = (double *)malloc((size_t)(N_TOTAL * N_FEAT) * sizeof(double));
    int64_t *y = (int64_t *)malloc((size_t)N_TOTAL * sizeof(int64_t));
    double *fbuf = (double *)malloc((size_t)FBUF_SIZE * sizeof(double));
    int64_t *ibuf = (int64_t *)malloc((size_t)IBUF_SIZE * sizeof(int64_t));
    if (x == NULL || y == NULL || fbuf == NULL || ibuf == NULL) {
        free(ibuf); free(fbuf); free(y); free(x);
        return 1;
    }
    BenchStats stats = {0, 0, 0, 0, 0, 0, 0, 0.0, 0.0, 0.0, FNV64_OFFSET};
    for (int64_t p = 0; p < n_probs; ++p) {
        train_and_eval_problem(x, y, fbuf, ibuf, &stats, p);
    }
    printf("ml_svm_smo_rbf_kernel scale=%d probs=%lld n_train=%d n_test=%d d=%d cache=%d\n",
           scale, (long long)n_probs, N_TRAIN, N_TEST, N_FEAT, CACHE_SLOTS);
    printf("smo updates=%lld sv=%lld bsv=%lld hits=%lld misses=%lld correct=%lld/%lld\n",
           (long long)stats.total_updates, (long long)stats.total_sv,
           (long long)stats.total_bsv, (long long)stats.total_hits,
           (long long)stats.total_misses, (long long)stats.total_correct,
           (long long)stats.total_test);
    printf("digest dual_e6=%lld kkt_e6=%lld margin_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(stats.sum_dual_obj * 1.0e6),
           (long long)round_i64(stats.sum_max_kkt * 1.0e6),
           (long long)round_i64(stats.sum_margin * 1.0e6),
           (unsigned long long)stats.hash);
    free(ibuf); free(fbuf); free(y); free(x);
    return 0;
}
