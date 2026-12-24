/*
 * Deterministic Matrix-Chain Tensor Contraction DP Benchmark (C99 Reference).
 *
 * Evaluates `scale * 12` trials of two dense f64 matrix-chain workloads:
 *   1. 40-matrix chain (fits inside a single <=50-window -> exact global O(n^3) MCM DP).
 *   2. 120-matrix chain (partitioned into linear <=48-matrix chunks -> intra-chunk O(w^3) DP
 *      plus inter-chunk O(k^3) super-matrix DP).
 *
 * Compares naive left-to-right contraction vs optimal DP-planned post-order contraction:
 * verifies planned vs executed MAC counts, computes max |C_opt - C_naive| and Frobenius norm,
 * and hashes exact IEEE-754 f64 result bits with 64-bit FNV-1a (100% bit-identical to Pure-Zed).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_WIN = 48,
    N_SHORT = 40,
    N_LONG = 120,
    TRIALS_PER_SCALE = 12,
    MAX_DIM = 24,
    MAT_CAP = MAX_DIM * MAX_DIM,
    VAL_ARENA_CAP = 50 * MAT_CAP,
    CHUNK_CAP = 8,
    WORK_CAP = 128
};

static const int64_t INF_COST = 1000000000000000LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t naive_ops;
    int64_t opt_ops;
    int64_t op_mismatches;
    double fro_norm;
    double max_diff;
    uint64_t hash;
} ChainResult;

static inline double abs_f64(double x) { return x < 0.0 ? 0.0 - x : x; }
static inline double max_f64(double a, double b) { return a > b ? a : b; }

static inline int64_t quant_round(double x, double sc) {
    double s = x * sc;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(u >> 32));
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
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

static int64_t gen_dims(int *dims, int n, int64_t seed) {
    for (int i = 0; i <= n; i++) {
        seed = lcg_next(seed);
        int64_t r1 = (seed >> 16) & 32767LL;
        seed = lcg_next(seed);
        int64_t r2 = (seed >> 16) & 32767LL;
        if (i == 0 || i == n) {
            dims[i] = 16 + (int)((r2 % 5LL) * 2LL);
        } else if ((r1 & 7LL) == 0LL || (i % 7) == 3) {
            dims[i] = 3 + (int)(r2 & 3LL);
        } else {
            dims[i] = 12 + (int)((r2 % 7LL) * 2LL);
        }
    }
    return seed;
}

static int64_t fill_chain(const int *dims, int n, int *offs, double *mats, int64_t seed) {
    int total = 0;
    offs[0] = 0;
    for (int m = 0; m < n; m++) {
        int r = dims[m];
        int c = dims[m + 1];
        int sz = r * c;
        double sc = sqrt(3.0 / (double)c);
        for (int idx = 0; idx < sz; idx++) {
            seed = lcg_next(seed);
            int64_t u_int = ((seed >> 15) & 65535LL) - 32768LL;
            double u = (double)u_int / 32768.0;
            mats[total + idx] = u * sc;
        }
        total += sz;
        offs[m + 1] = total;
    }
    return seed;
}

static void gemm_into(
    const double *a,
    int a_off,
    const double *b,
    int b_off,
    int r,
    int k_dim,
    int c,
    double *out
) {
    for (int i = 0; i < r; i++) {
        int arow = a_off + i * k_dim;
        int crow = i * c;
        for (int j = 0; j < c; j++) {
            double acc = 0.0;
            for (int k = 0; k < k_dim; k++) {
                acc = acc + a[arow + k] * b[b_off + k * c + j];
            }
            out[crow + j] = acc;
        }
    }
}

static int64_t plan_window_dp(
    const int *dims,
    int start,
    int w,
    int64_t *cost,
    int *split
) {
    int w2 = w * w;
    for (int i = 0; i < w2; i++) {
        cost[i] = 0;
        split[i] = 0;
    }
    for (int clen = 2; clen <= w; clen++) {
        for (int i = 0; i <= w - clen; i++) {
            int j = i + clen - 1;
            int64_t pi = (int64_t)dims[start + i];
            int64_t pj1 = (int64_t)dims[start + j + 1];
            int64_t best_c = INF_COST;
            int best_k = i;
            for (int k = i; k < j; k++) {
                int64_t c = cost[i * w + k]
                    + cost[(k + 1) * w + j]
                    + pi * (int64_t)dims[start + k + 1] * pj1;
                if (c < best_c) {
                    best_c = c;
                    best_k = k;
                }
            }
            cost[i * w + j] = best_c;
            split[i * w + j] = best_k;
        }
    }
    return cost[w - 1];
}

static int64_t exec_window_plan(
    const int *dims,
    int start,
    int w,
    const double *mats,
    const int *offs,
    const int *split,
    double *val_arena,
    double *tmp,
    double *out_mat
) {
    int wk_lo[WORK_CAP];
    int wk_hi[WORK_CAP];
    int wk_st[WORK_CAP];
    int vs_r[MAX_WIN + 2];
    int vs_c[MAX_WIN + 2];
    int vs_o[MAX_WIN + 2];

    int wk_top = 1;
    wk_lo[0] = 0;
    wk_hi[0] = w - 1;
    wk_st[0] = 0;

    int vs_top = 0;
    int val_top = 0;
    int64_t exec_ops = 0;

    while (wk_top > 0) {
        wk_top--;
        int lo = wk_lo[wk_top];
        int hi = wk_hi[wk_top];
        int st = wk_st[wk_top];

        if (st == 0) {
            if (lo == hi) {
                int m = start + lo;
                int r = dims[m];
                int c = dims[m + 1];
                int sz = r * c;
                int src = offs[m];
                for (int i = 0; i < sz; i++) {
                    val_arena[val_top + i] = mats[src + i];
                }
                vs_r[vs_top] = r;
                vs_c[vs_top] = c;
                vs_o[vs_top] = val_top;
                vs_top++;
                val_top += sz;
            } else {
                int k = split[lo * w + hi];
                wk_lo[wk_top] = lo;
                wk_hi[wk_top] = hi;
                wk_st[wk_top] = 1;
                wk_top++;

                wk_lo[wk_top] = k + 1;
                wk_hi[wk_top] = hi;
                wk_st[wk_top] = 0;
                wk_top++;

                wk_lo[wk_top] = lo;
                wk_hi[wk_top] = k;
                wk_st[wk_top] = 0;
                wk_top++;
            }
        } else {
            vs_top--;
            int cb = vs_c[vs_top];
            int ob = vs_o[vs_top];
            vs_top--;
            int ra = vs_r[vs_top];
            int ca = vs_c[vs_top];
            int oa = vs_o[vs_top];

            gemm_into(val_arena, oa, val_arena, ob, ra, ca, cb, tmp);
            exec_ops += (int64_t)ra * (int64_t)ca * (int64_t)cb;

            int sz = ra * cb;
            for (int i = 0; i < sz; i++) {
                val_arena[oa + i] = tmp[i];
            }
            vs_r[vs_top] = ra;
            vs_c[vs_top] = cb;
            vs_o[vs_top] = oa;
            vs_top++;
            val_top = oa + sz;
        }
    }

    int out_sz = dims[start] * dims[start + w];
    for (int i = 0; i < out_sz; i++) {
        out_mat[i] = val_arena[i];
    }
    return exec_ops;
}

static void run_naive_contract(
    const int *dims,
    int n,
    const double *mats,
    const int *offs,
    double *cur,
    double *nxt,
    int64_t *out_plan_ops,
    int64_t *out_exec_ops
) {
    int r0 = dims[0];
    int c0 = dims[1];
    int sz0 = r0 * c0;
    for (int i = 0; i < sz0; i++) {
        cur[i] = mats[offs[0] + i];
    }
    int64_t plan_ops = 0;
    int64_t exec_ops = 0;
    for (int m = 1; m < n; m++) {
        int km = dims[m];
        int cm = dims[m + 1];
        int64_t step_ops = (int64_t)r0 * (int64_t)km * (int64_t)cm;
        plan_ops += step_ops;
        gemm_into(cur, 0, mats, offs[m], r0, km, cm, nxt);
        exec_ops += step_ops;
        int sz = r0 * cm;
        for (int i = 0; i < sz; i++) {
            cur[i] = nxt[i];
        }
    }
    *out_plan_ops = plan_ops;
    *out_exec_ops = exec_ops;
}

static ChainResult eval_chain(
    int n,
    int64_t seed,
    double *mats,
    double *val_arena,
    double *chunk_mats,
    int64_t *dp_cost,
    int *dp_split,
    uint64_t h0
) {
    int dims[N_LONG + 1];
    int offs[N_LONG + 1];
    double naive_cur[MAT_CAP];
    double naive_nxt[MAT_CAP];
    double opt_res[MAT_CAP];
    double tmp[MAT_CAP];

    seed = gen_dims(dims, n, seed);
    (void)fill_chain(dims, n, offs, mats, seed);

    int64_t naive_plan = 0;
    int64_t naive_exec = 0;
    run_naive_contract(dims, n, mats, offs, naive_cur, naive_nxt, &naive_plan, &naive_exec);

    int n_chunks = (n + MAX_WIN - 1) / MAX_WIN;
    int chunk_dims[CHUNK_CAP + 1];
    int chunk_offs[CHUNK_CAP + 1];
    chunk_dims[0] = dims[0];
    chunk_offs[0] = 0;

    int64_t opt_plan = 0;
    int64_t opt_exec = 0;
    int c_total = 0;

    for (int ci = 0; ci < n_chunks; ci++) {
        int c_start = ci * MAX_WIN;
        int rem = n - c_start;
        int c_len = rem < MAX_WIN ? rem : MAX_WIN;
        int64_t dp_c = plan_window_dp(dims, c_start, c_len, dp_cost, dp_split);
        int64_t ex_c = exec_window_plan(
            dims, c_start, c_len, mats, offs, dp_split, val_arena, tmp, chunk_mats + c_total
        );
        opt_plan += dp_c;
        opt_exec += ex_c;
        int c_sz = dims[c_start] * dims[c_start + c_len];
        c_total += c_sz;
        chunk_dims[ci + 1] = dims[c_start + c_len];
        chunk_offs[ci + 1] = c_total;
    }

    int out_sz = dims[0] * dims[n];
    if (n_chunks == 1) {
        for (int i = 0; i < out_sz; i++) {
            opt_res[i] = chunk_mats[i];
        }
    } else {
        int64_t ic = plan_window_dp(chunk_dims, 0, n_chunks, dp_cost, dp_split);
        int64_t ie = exec_window_plan(
            chunk_dims, 0, n_chunks, chunk_mats, chunk_offs, dp_split, val_arena, tmp, opt_res
        );
        opt_plan += ic;
        opt_exec += ie;
    }

    double fro_sq = 0.0;
    double max_d = 0.0;
    uint64_t h = fnv64_u32(fnv64_u32(h0, (uint32_t)n), (uint32_t)n_chunks);
    h = fnv64_i64(fnv64_i64(h, naive_plan), opt_plan);
    for (int i = 0; i < out_sz; i++) {
        double v = opt_res[i];
        fro_sq = fro_sq + v * v;
        max_d = max_f64(max_d, abs_f64(v - naive_cur[i]));
        h = fnv64_f64(h, v);
    }
    h = fnv64_f64(h, max_d);

    ChainResult res;
    res.naive_ops = naive_plan;
    res.opt_ops = opt_plan;
    res.op_mismatches = (naive_plan != naive_exec ? 1 : 0) + (opt_plan != opt_exec ? 1 : 0);
    res.fro_norm = sqrt(fro_sq);
    res.max_diff = max_d;
    res.hash = h;
    return res;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_trials = scale * TRIALS_PER_SCALE;

    double *mats = (double *)malloc((size_t)(N_LONG * MAT_CAP) * sizeof(double));
    double *val_arena = (double *)malloc((size_t)VAL_ARENA_CAP * sizeof(double));
    double *chunk_mats = (double *)malloc((size_t)(CHUNK_CAP * MAT_CAP) * sizeof(double));
    int64_t *dp_cost = (int64_t *)malloc((size_t)(MAX_WIN * MAX_WIN) * sizeof(int64_t));
    int *dp_split = (int *)malloc((size_t)(MAX_WIN * MAX_WIN) * sizeof(int));
    if (!mats || !val_arena || !chunk_mats || !dp_cost || !dp_split) {
        free(mats);
        free(val_arena);
        free(chunk_mats);
        free(dp_cost);
        free(dp_split);
        return 1;
    }

    int64_t naive40 = 0;
    int64_t opt40 = 0;
    int64_t naive120 = 0;
    int64_t opt120 = 0;
    int64_t mismatches = 0;
    double fro_sum = 0.0;
    double max_diff = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int t = 0; t < n_trials; t++) {
        int64_t s40 = (13370001LL + (int64_t)t * 2654435LL) & 2147483647LL;
        ChainResult r40 = eval_chain(N_SHORT, s40, mats, val_arena, chunk_mats, dp_cost, dp_split, h);
        naive40 += r40.naive_ops;
        opt40 += r40.opt_ops;
        mismatches += r40.op_mismatches;
        fro_sum = fro_sum + r40.fro_norm;
        max_diff = max_f64(max_diff, r40.max_diff);
        h = r40.hash;

        int64_t s120 = (79190003LL + (int64_t)t * 1597334677LL) & 2147483647LL;
        ChainResult r120 = eval_chain(N_LONG, s120, mats, val_arena, chunk_mats, dp_cost, dp_split, h);
        naive120 += r120.naive_ops;
        opt120 += r120.opt_ops;
        mismatches += r120.op_mismatches;
        fro_sum = fro_sum + r120.fro_norm;
        max_diff = max_f64(max_diff, r120.max_diff);
        h = r120.hash;
    }

    h = fnv64_f64(fnv64_f64(h, fro_sum), max_diff);

    printf(
        "matrix_chain_tensor_dp scale=%d trials=%d max_win=%d short_n=%d long_n=%d\n",
        scale, n_trials, MAX_WIN, N_SHORT, N_LONG
    );
    printf(
        "result naive40_ops=%lld opt40_ops=%lld naive120_ops=%lld opt120_ops=%lld "
        "op_mismatches=%lld fro_sum_e9=%lld max_diff_e15=%lld fnv64=%016llx\n",
        (long long)naive40,
        (long long)opt40,
        (long long)naive120,
        (long long)opt120,
        (long long)mismatches,
        (long long)quant_round(fro_sum, 1.0e9),
        (long long)quant_round(max_diff, 1.0e15),
        (unsigned long long)h
    );

    free(mats);
    free(val_arena);
    free(chunk_mats);
    free(dp_cost);
    free(dp_split);
    return 0;
}
