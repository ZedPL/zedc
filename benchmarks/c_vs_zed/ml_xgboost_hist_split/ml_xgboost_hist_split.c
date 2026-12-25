/* Histogram-based Gradient Boosted Decision Tree (XGBoost/LightGBM hist) Benchmark (C99 Reference).
 *
 * Workload: Exact gradient/hessian histogram accumulation, histogram subtraction trick,
 *           regularized optimal split finding (L2 lambda + gamma), and tree inference
 *           across binary log-loss boosting rounds on synthetic non-linear tabular data.
 * Config:   N_TR=1024, N_VA=256, F=16, B=32, MAX_DEPTH=4, trees=8*scale.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_TR = 1024,
    N_VA = 256,
    N_FEAT = 16,
    N_BINS = 32,
    HIST_STRIDE = N_FEAT * N_BINS,
    MAX_DEPTH = 4,
    MAX_NODES = 31,
    MIN_SPLIT_ROWS = 8,
    MIN_CHILD_ROWS = 4,
    TREES_PER_SCALE = 8
};

static const double LAMBDA_REG = 1.0;
static const double GAMMA_REG = 0.05;
static const double ETA_LR = 0.15;
static const double MIN_CHILD_WT = 1.0;
static const double HESS_MIN = 1.0e-6;
static const double PROB_EPS = 1.0e-12;
static const double SQRT_HALF = 0.7071067811865476;
static const double SQRT_TWO = 1.4142135623730951;
static const double LN_TWO = 0.6931471805599453;
static const double NEG_INF = -1.0e30;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return NEG_INF;
    }
    double m = x;
    int64_t e = 0;
    while (m >= SQRT_TWO) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < SQRT_HALF) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
    return 2.0 * u * p + (double)e * LN_TWO;
}

static double sigmoid(double z) {
    if (z >= 0.0) {
        return 1.0 / (1.0 + fast_exp(0.0 - z));
    }
    double ez = fast_exp(z);
    return ez / (1.0 + ez);
}

static uint64_t fnv64_i32(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)(v & 0xFFFFFFFFLL);
    return (h ^ u) * FNV64_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return (h ^ bits) * FNV64_PRIME;
}

static uint64_t fnv64_f64_arr(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static int64_t gen_dataset(int *bins, double *y, int n_rows, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < n_rows; i++) {
        int base = i * N_FEAT;
        for (int f = 0; f < N_FEAT; f++) {
            s = lcg_next(s);
            bins[base + f] = (int)((s >> 14) & 31LL);
        }
        s = lcg_next(s);
        int noise = (int)(((s >> 10) & 63LL) - 32LL);
        int b0 = bins[base + 0];
        int b1 = bins[base + 1];
        int b2 = bins[base + 2];
        int b3 = bins[base + 3];
        int b4 = bins[base + 4];
        int b5 = bins[base + 5];
        int b6 = bins[base + 6];
        int b7 = bins[base + 7];
        int b8 = bins[base + 8];
        int b9 = bins[base + 9];
        int sgn3 = (b3 >= 16) ? 1 : -1;
        int conj = (b6 >= 20 && b7 < 12) ? 110 : -25;
        int quad = (b8 - 16) * (b8 - 16) - (b9 - 15) * (b9 - 15);
        int score = (b0 - 15) * (b1 - 15) + 3 * (b2 - 16) * sgn3 + (b4 - b5) * 6 + conj + (quad >> 1) + noise;
        y[i] = (score >= 0) ? 1.0 : 0.0;
    }
    return s;
}

typedef struct {
    int feat;
    int bin;
    double gain;
    double gl;
    double hl;
} SplitRes;

static void build_hist(double *hg, double *hh, int *hc, int nid,
                       const int *row_idx, int st, int en,
                       const int *bins_tr, const double *grad, const double *hess) {
    int hbase = nid * HIST_STRIDE;
    for (int k = 0; k < HIST_STRIDE; k++) {
        hg[hbase + k] = 0.0;
        hh[hbase + k] = 0.0;
        hc[hbase + k] = 0;
    }
    for (int p = st; p < en; p++) {
        int r = row_idx[p];
        double g = grad[r];
        double h = hess[r];
        int rbase = r * N_FEAT;
        for (int f = 0; f < N_FEAT; f++) {
            int idx = hbase + f * N_BINS + bins_tr[rbase + f];
            hg[idx] = hg[idx] + g;
            hh[idx] = hh[idx] + h;
            hc[idx] = hc[idx] + 1;
        }
    }
}

static void sub_hist(double *hg, double *hh, int *hc, int dst, int par, int src) {
    int db = dst * HIST_STRIDE;
    int pb = par * HIST_STRIDE;
    int sb = src * HIST_STRIDE;
    for (int k = 0; k < HIST_STRIDE; k++) {
        hg[db + k] = hg[pb + k] - hg[sb + k];
        hh[db + k] = hh[pb + k] - hh[sb + k];
        hc[db + k] = hc[pb + k] - hc[sb + k];
    }
}

static SplitRes find_best_split(const double *hg, const double *hh, const int *hc,
                                int nid, double gt, double ht, int cnt) {
    SplitRes best;
    best.feat = -1;
    best.bin = 0;
    best.gain = 0.0;
    best.gl = 0.0;
    best.hl = 0.0;
    double parent_score = (gt * gt) / (ht + LAMBDA_REG);
    int hbase = nid * HIST_STRIDE;
    for (int f = 0; f < N_FEAT; f++) {
        int fbase = hbase + f * N_BINS;
        double gl = 0.0;
        double hl = 0.0;
        int cl = 0;
        for (int b = 0; b < N_BINS - 1; b++) {
            gl = gl + hg[fbase + b];
            hl = hl + hh[fbase + b];
            cl = cl + hc[fbase + b];
            int cr = cnt - cl;
            if (cl >= MIN_CHILD_ROWS && cr >= MIN_CHILD_ROWS) {
                double gr = gt - gl;
                double hr = ht - hl;
                if (hl >= MIN_CHILD_WT && hr >= MIN_CHILD_WT) {
                    double gain = 0.5 * ((gl * gl) / (hl + LAMBDA_REG)
                                         + (gr * gr) / (hr + LAMBDA_REG)
                                         - parent_score) - GAMMA_REG;
                    if (gain > best.gain) {
                        best.feat = f;
                        best.bin = b;
                        best.gain = gain;
                        best.gl = gl;
                        best.hl = hl;
                    }
                }
            }
        }
    }
    return best;
}

static int partition_rows(int *row_idx, int *row_tmp, int st, int en,
                          const int *bins_tr, int feat, int thr_bin) {
    int lcnt = 0;
    for (int p = st; p < en; p++) {
        int r = row_idx[p];
        if (bins_tr[r * N_FEAT + feat] <= thr_bin) {
            row_tmp[st + lcnt] = r;
            lcnt = lcnt + 1;
        }
    }
    int rpos = st + lcnt;
    for (int p = st; p < en; p++) {
        int r = row_idx[p];
        if (bins_tr[r * N_FEAT + feat] > thr_bin) {
            row_tmp[rpos] = r;
            rpos = rpos + 1;
        }
    }
    for (int p = st; p < en; p++) {
        row_idx[p] = row_tmp[p];
    }
    return st + lcnt;
}

static double infer_row(const int *bins, int row,
                        const int *t_feat, const int *t_bin,
                        const int *t_left, const int *t_right, const double *t_val) {
    int nid = 0;
    int rbase = row * N_FEAT;
    while (t_feat[nid] >= 0) {
        int f = t_feat[nid];
        if (bins[rbase + f] <= t_bin[nid]) {
            nid = t_left[nid];
        } else {
            nid = t_right[nid];
        }
    }
    return t_val[nid];
}

static double eval_logloss(const double *pred, const double *y, int n, int *correct_out) {
    double sum = 0.0;
    int corr = 0;
    for (int i = 0; i < n; i++) {
        double p = sigmoid(pred[i]);
        int yhat = (p >= 0.5) ? 1 : 0;
        int ytrue = (y[i] >= 0.5) ? 1 : 0;
        if (yhat == ytrue) {
            corr = corr + 1;
        }
        double pc = p;
        if (pc < PROB_EPS) {
            pc = PROB_EPS;
        }
        if (pc > 1.0 - PROB_EPS) {
            pc = 1.0 - PROB_EPS;
        }
        sum = sum - (y[i] * fast_ln(pc) + (1.0 - y[i]) * fast_ln(1.0 - pc));
    }
    if (correct_out != NULL) {
        *correct_out = corr;
    }
    return sum / (double)n;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_trees = TREES_PER_SCALE * scale;

    static int bins_tr[N_TR * N_FEAT];
    static double y_tr[N_TR];
    static int bins_va[N_VA * N_FEAT];
    static double y_va[N_VA];
    static double pred_tr[N_TR];
    static double pred_va[N_VA];
    static double grad[N_TR];
    static double hess[N_TR];
    static int row_idx[N_TR];
    static int row_tmp[N_TR];
    static double hg[MAX_NODES * HIST_STRIDE];
    static double hh[MAX_NODES * HIST_STRIDE];
    static int hc[MAX_NODES * HIST_STRIDE];
    static int t_feat[MAX_NODES];
    static int t_bin[MAX_NODES];
    static int t_left[MAX_NODES];
    static int t_right[MAX_NODES];
    static double t_val[MAX_NODES];
    static int n_start[MAX_NODES];
    static int n_end[MAX_NODES];
    static int n_depth[MAX_NODES];
    static double n_g[MAX_NODES];
    static double n_h[MAX_NODES];

    int64_t s1 = gen_dataset(bins_tr, y_tr, N_TR, 104729LL);
    (void)gen_dataset(bins_va, y_va, N_VA, s1 + 7919LL);
    for (int i = 0; i < N_TR; i++) {
        pred_tr[i] = 0.0;
    }
    for (int i = 0; i < N_VA; i++) {
        pred_va[i] = 0.0;
    }

    int total_splits = 0;
    int total_leaves = 0;
    int total_hist_builds = 0;
    int total_hist_subs = 0;
    double total_gain = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int tr = 0; tr < n_trees; tr++) {
        double g_sum = 0.0;
        double h_sum = 0.0;
        for (int i = 0; i < N_TR; i++) {
            double p = sigmoid(pred_tr[i]);
            double gi = p - y_tr[i];
            double hi = p * (1.0 - p);
            if (hi < HESS_MIN) {
                hi = HESS_MIN;
            }
            grad[i] = gi;
            hess[i] = hi;
            row_idx[i] = i;
            g_sum = g_sum + gi;
            h_sum = h_sum + hi;
        }
        n_start[0] = 0;
        n_end[0] = N_TR;
        n_depth[0] = 0;
        n_g[0] = g_sum;
        n_h[0] = h_sum;
        build_hist(hg, hh, hc, 0, row_idx, 0, N_TR, bins_tr, grad, hess);
        total_hist_builds = total_hist_builds + 1;

        int node_cnt = 1;
        for (int nid = 0; nid < node_cnt; nid++) {
            int st = n_start[nid];
            int en = n_end[nid];
            int cnt = en - st;
            int dep = n_depth[nid];
            double gt = n_g[nid];
            double ht = n_h[nid];
            SplitRes sp;
            sp.feat = -1;
            sp.bin = 0;
            sp.gain = 0.0;
            sp.gl = 0.0;
            sp.hl = 0.0;
            if (dep < MAX_DEPTH && cnt >= MIN_SPLIT_ROWS && node_cnt + 2 <= MAX_NODES) {
                sp = find_best_split(hg, hh, hc, nid, gt, ht, cnt);
            }
            if (sp.feat >= 0 && sp.gain > 0.0) {
                int mid = partition_rows(row_idx, row_tmp, st, en, bins_tr, sp.feat, sp.bin);
                int lc = node_cnt;
                int rc = node_cnt + 1;
                node_cnt = node_cnt + 2;
                t_feat[nid] = sp.feat;
                t_bin[nid] = sp.bin;
                t_left[nid] = lc;
                t_right[nid] = rc;
                t_val[nid] = 0.0;
                n_start[lc] = st;
                n_end[lc] = mid;
                n_depth[lc] = dep + 1;
                n_g[lc] = sp.gl;
                n_h[lc] = sp.hl;
                n_start[rc] = mid;
                n_end[rc] = en;
                n_depth[rc] = dep + 1;
                n_g[rc] = gt - sp.gl;
                n_h[rc] = ht - sp.hl;
                if (dep + 1 < MAX_DEPTH) {
                    if ((mid - st) <= (en - mid)) {
                        build_hist(hg, hh, hc, lc, row_idx, st, mid, bins_tr, grad, hess);
                        sub_hist(hg, hh, hc, rc, nid, lc);
                    } else {
                        build_hist(hg, hh, hc, rc, row_idx, mid, en, bins_tr, grad, hess);
                        sub_hist(hg, hh, hc, lc, nid, rc);
                    }
                    total_hist_builds = total_hist_builds + 1;
                    total_hist_subs = total_hist_subs + 1;
                }
                total_splits = total_splits + 1;
                total_gain = total_gain + sp.gain;
            } else {
                t_feat[nid] = -1;
                t_bin[nid] = 0;
                t_left[nid] = -1;
                t_right[nid] = -1;
                t_val[nid] = (0.0 - gt) / (ht + LAMBDA_REG);
                total_leaves = total_leaves + 1;
            }
        }
        for (int nid = 0; nid < node_cnt; nid++) {
            h = fnv64_i32(h, t_feat[nid]);
            h = fnv64_i32(h, t_bin[nid]);
            h = fnv64_i32(h, t_left[nid]);
            h = fnv64_i32(h, t_right[nid]);
            h = fnv64_f64(h, t_val[nid]);
        }
        for (int i = 0; i < N_TR; i++) {
            pred_tr[i] = pred_tr[i] + ETA_LR * infer_row(bins_tr, i, t_feat, t_bin, t_left, t_right, t_val);
        }
        for (int i = 0; i < N_VA; i++) {
            pred_va[i] = pred_va[i] + ETA_LR * infer_row(bins_va, i, t_feat, t_bin, t_left, t_right, t_val);
        }
    }

    int va_corr = 0;
    double tr_loss = eval_logloss(pred_tr, y_tr, N_TR, NULL);
    double va_loss = eval_logloss(pred_va, y_va, N_VA, &va_corr);
    int64_t va_acc_bps = round_i64(((double)va_corr * 10000.0) / (double)N_VA);
    h = fnv64_f64_arr(h, pred_tr, N_TR);
    h = fnv64_f64_arr(h, pred_va, N_VA);

    printf("ml_xgboost_hist_split scale=%d trees=%d N=%d val=%d F=%d B=%d depth=%d\n",
           scale, n_trees, N_TR, N_VA, N_FEAT, N_BINS, MAX_DEPTH);
    printf("tree_stats splits=%d leaves=%d hist_builds=%d hist_subs=%d gain_e6=%lld\n",
           total_splits, total_leaves, total_hist_builds, total_hist_subs,
           (long long)round_i64(total_gain * 1.0e6));
    printf("metrics tr_loss_e6=%lld va_loss_e6=%lld va_acc_bps=%lld fnv64=%016llx\n",
           (long long)round_i64(tr_loss * 1.0e6),
           (long long)round_i64(va_loss * 1.0e6),
           (long long)va_acc_bps,
           (unsigned long long)h);
    return 0;
}
