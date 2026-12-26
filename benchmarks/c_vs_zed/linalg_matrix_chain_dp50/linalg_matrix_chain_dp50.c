/*
 * Matrix-Chain O(n^3) DP Chunked-50 Planner + Execution Benchmark (C99 Reference).
 *
 * Benchmarks optimal matrix-chain parenthesization using O(w^3) dynamic programming
 * chunked at MAX_RUN = 50 (intra-chunk DP + inter-chunk DP) followed by executing
 * the parenthesized 64-matrix chain of rectangular integer matrices modulo MOD_P = 10007.
 *
 * Proves bit-exact FLOP count + result matrix checksum parity with pure Zed
 * (`linalg_matrix_chain_dp50.zed`) at 1x and 4x (and 1..16x) workload scales.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_MATS = 64,
    MAX_RUN = 50,
    MAX_DIM = 48,
    MAX_CELLS = 48 * 48,
    MOD_P = 10007,
    TRIALS_PER_SCALE = 80,
    MAX_OPS = 2 * MAX_RUN + 4,
    MAX_CHUNKS = (N_MATS + MAX_RUN - 1) / MAX_RUN
};

static const int64_t INF_COST = 1000000000000000LL;
static const int64_t LCG_MASK = 2147483647LL;
static const uint32_t FNV_INIT_HI = 3421674724U;
static const uint32_t FNV_INIT_LO = 2216829733U;

static const int64_t DIM_TABLE[8] = {6, 8, 12, 16, 24, 32, 40, 48};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(u & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((u >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    int saw = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return fallback;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        saw = 1;
        if (acc > 1000000) {
            return fallback;
        }
    }
    return (saw && acc > 0) ? acc : fallback;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t raw = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            raw = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            raw = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (raw < 1) {
        return 1;
    }
    if (raw > 16) {
        return 16;
    }
    return raw;
}

/*
 * Standard O(w^3) optimal matrix-chain parenthesization DP for `w` matrices
 * with dimensions `dims[0..w]`. Cost unit is exact scalar FLOPs (`2 * r * k * c`).
 */
static int64_t plan_chain_dp(
    const int64_t *dims,
    int64_t w,
    int64_t *cost,
    int64_t *split
) {
    for (int64_t i = 0; i < w; ++i) {
        cost[i * w + i] = 0;
        split[i * w + i] = i;
    }
    for (int64_t len = 2; len <= w; ++len) {
        for (int64_t i = 0; i <= w - len; ++i) {
            int64_t j = i + len - 1;
            int64_t best = INF_COST;
            int64_t best_k = i;
            int64_t di = dims[i];
            int64_t dj1 = dims[j + 1];
            for (int64_t k = i; k < j; ++k) {
                int64_t c = cost[i * w + k] + cost[(k + 1) * w + j] + 2LL * di * dims[k + 1] * dj1;
                if (c < best) {
                    best = c;
                    best_k = k;
                }
            }
            cost[i * w + j] = best;
            split[i * w + j] = best_k;
        }
    }
    return cost[w - 1];
}

/*
 * Build iterative post-order execution plan from `split[0..w*w]`.
 * Each op is either `>= 0` (push leaf matrix `base + op`) or `-1` (multiply top two stack matrices).
 */
static int64_t build_postorder(
    const int64_t *split,
    int64_t w,
    int64_t base_idx,
    int64_t *st_l,
    int64_t *st_r,
    int64_t *st_vis,
    int64_t *ops
) {
    int64_t sp = 1;
    int64_t nops = 0;
    st_l[0] = 0;
    st_r[0] = w - 1;
    st_vis[0] = 0;

    while (sp > 0) {
        sp -= 1;
        int64_t l = st_l[sp];
        int64_t r = st_r[sp];
        int64_t vis = st_vis[sp];
        if (l == r) {
            ops[nops++] = base_idx + l;
        } else if (vis == 0) {
            int64_t k = split[l * w + r];
            st_l[sp] = l;
            st_r[sp] = r;
            st_vis[sp] = 1;
            sp += 1;
            st_l[sp] = k + 1;
            st_r[sp] = r;
            st_vis[sp] = 0;
            sp += 1;
            st_l[sp] = l;
            st_r[sp] = k;
            st_vis[sp] = 0;
            sp += 1;
        } else {
            ops[nops++] = -1;
        }
    }
    return nops;
}

/*
 * Exact rectangular integer matrix multiplication modulo MOD_P using transposed B for
 * contiguous unit-stride inner dot products.
 */
static void matmul_mod(
    const int64_t *a,
    const int64_t *b,
    int64_t *bt,
    int64_t *out,
    int64_t r,
    int64_t k,
    int64_t c
) {
    for (int64_t t = 0; t < k; ++t) {
        int64_t row_b = t * c;
        for (int64_t j = 0; j < c; ++j) {
            bt[j * k + t] = b[row_b + j];
        }
    }
    for (int64_t i = 0; i < r; ++i) {
        int64_t row_a = i * k;
        int64_t row_c = i * c;
        for (int64_t j = 0; j < c; ++j) {
            int64_t row_bt = j * k;
            int64_t acc = 0;
            for (int64_t t = 0; t < k; ++t) {
                acc += a[row_a + t] * bt[row_bt + t];
            }
            out[row_c + j] = acc % MOD_P;
        }
    }
}

/*
 * Execute a post-order parenthesized matrix-chain plan using a flat pre-allocated value stack.
 * Leaves the single reduced matrix in `stack_buf[0 .. out_r * out_c]`.
 * Returns exact executed FLOP count (`sum(2 * r * k * c)`).
 */
static int64_t exec_postorder(
    const int64_t *ops,
    int64_t nops,
    const int64_t *src_mats,
    const int64_t *src_rows,
    const int64_t *src_cols,
    int64_t *stack_buf,
    int64_t *stack_rows,
    int64_t *stack_cols,
    int64_t *bt_buf,
    int64_t *out_buf
) {
    int64_t top = 0;
    int64_t flops = 0;

    for (int64_t oi = 0; oi < nops; ++oi) {
        int64_t op = ops[oi];
        if (op >= 0) {
            int64_t r = src_rows[op];
            int64_t c = src_cols[op];
            int64_t sz = r * c;
            int64_t dst_off = top * MAX_CELLS;
            int64_t src_off = op * MAX_CELLS;
            for (int64_t p = 0; p < sz; ++p) {
                stack_buf[dst_off + p] = src_mats[src_off + p];
            }
            stack_rows[top] = r;
            stack_cols[top] = c;
            top += 1;
        } else {
            int64_t idx_l = top - 2;
            int64_t idx_r = top - 1;
            int64_t r = stack_rows[idx_l];
            int64_t k = stack_cols[idx_l];
            int64_t c = stack_cols[idx_r];
            int64_t off_l = idx_l * MAX_CELLS;
            int64_t off_r = idx_r * MAX_CELLS;
            matmul_mod(&stack_buf[off_l], &stack_buf[off_r], bt_buf, out_buf, r, k, c);
            int64_t sz = r * c;
            for (int64_t p = 0; p < sz; ++p) {
                stack_buf[off_l + p] = out_buf[p];
            }
            stack_rows[idx_l] = r;
            stack_cols[idx_l] = c;
            top -= 1;
            flops += 2LL * r * k * c;
        }
    }
    return flops;
}

/*
 * Direct left-to-right verification of the 64-matrix chain modulo MOD_P.
 * Returns number of mismatched cells against `expected`.
 */
static int64_t verify_left_to_right(
    const int64_t *mats,
    const int64_t *dims,
    const int64_t *expected,
    int64_t *acc_a,
    int64_t *acc_b,
    int64_t *bt_buf
) {
    int64_t r0 = dims[0];
    int64_t c_cur = dims[1];
    int64_t sz0 = r0 * c_cur;
    for (int64_t p = 0; p < sz0; ++p) {
        acc_a[p] = mats[p];
    }
    for (int64_t m = 1; m < N_MATS; ++m) {
        int64_t c_nxt = dims[m + 1];
        matmul_mod(acc_a, &mats[m * MAX_CELLS], bt_buf, acc_b, r0, c_cur, c_nxt);
        int64_t sz = r0 * c_nxt;
        for (int64_t p = 0; p < sz; ++p) {
            acc_a[p] = acc_b[p];
        }
        c_cur = c_nxt;
    }
    int64_t mismatches = 0;
    int64_t final_sz = r0 * dims[N_MATS];
    for (int64_t p = 0; p < final_sz; ++p) {
        if (acc_a[p] != expected[p]) {
            mismatches += 1;
        }
    }
    return mismatches;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t trials = scale * TRIALS_PER_SCALE;

    int64_t *mats = (int64_t *)calloc((size_t)(N_MATS * MAX_CELLS), sizeof(int64_t));
    int64_t *stack_buf = (int64_t *)calloc((size_t)(MAX_RUN * MAX_CELLS), sizeof(int64_t));
    int64_t *chunk_res = (int64_t *)calloc((size_t)(MAX_CHUNKS * MAX_CELLS), sizeof(int64_t));
    int64_t *bt_buf = (int64_t *)calloc((size_t)MAX_CELLS, sizeof(int64_t));
    int64_t *out_buf = (int64_t *)calloc((size_t)MAX_CELLS, sizeof(int64_t));
    int64_t *ver_a = (int64_t *)calloc((size_t)MAX_CELLS, sizeof(int64_t));
    int64_t *ver_b = (int64_t *)calloc((size_t)MAX_CELLS, sizeof(int64_t));
    int64_t *dp_cost = (int64_t *)calloc((size_t)(MAX_RUN * MAX_RUN), sizeof(int64_t));
    int64_t *dp_split = (int64_t *)calloc((size_t)(MAX_RUN * MAX_RUN), sizeof(int64_t));

    if (!mats || !stack_buf || !chunk_res || !bt_buf || !out_buf || !ver_a || !ver_b ||
        !dp_cost || !dp_split) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t dims[N_MATS + 1];
    int64_t mat_rows[N_MATS];
    int64_t mat_cols[N_MATS];
    int64_t chunk_dims[MAX_CHUNKS + 1];
    int64_t chunk_rows[MAX_CHUNKS];
    int64_t chunk_cols[MAX_CHUNKS];
    int64_t stack_rows[MAX_RUN];
    int64_t stack_cols[MAX_RUN];
    int64_t st_l[MAX_OPS];
    int64_t st_r[MAX_OPS];
    int64_t st_vis[MAX_OPS];
    int64_t ops[MAX_OPS];

    Hash64 h = fnv_init();
    h = fnv_step(h, scale);
    h = fnv_step(h, N_MATS);
    h = fnv_step(h, MAX_RUN);
    h = fnv_step(h, trials);

    int64_t total_naive_flops = 0;
    int64_t total_dp_flops = 0;
    int64_t total_exec_flops = 0;
    int64_t total_mat_sum = 0;
    int64_t total_verify_err = 0;

    for (int64_t tr = 0; tr < trials; ++tr) {
        int64_t seed = (135791113LL + (tr + 1) * 2654435761LL) & LCG_MASK;
        for (int64_t i = 0; i <= N_MATS; ++i) {
            seed = lcg_next(seed);
            int64_t idx = (seed >> 16) & 7;
            dims[i] = DIM_TABLE[idx];
        }
        for (int64_t m = 0; m < N_MATS; ++m) {
            mat_rows[m] = dims[m];
            mat_cols[m] = dims[m + 1];
            int64_t sz = mat_rows[m] * mat_cols[m];
            int64_t off = m * MAX_CELLS;
            for (int64_t p = 0; p < sz; ++p) {
                seed = lcg_next(seed);
                mats[off + p] = (seed >> 12) % MOD_P;
            }
        }

        int64_t naive_flops = 0;
        for (int64_t m = 1; m < N_MATS; ++m) {
            naive_flops += 2LL * dims[0] * dims[m] * dims[m + 1];
        }

        int64_t dp_flops = 0;
        int64_t exec_flops = 0;
        int64_t num_chunks = (N_MATS + MAX_RUN - 1) / MAX_RUN;

        for (int64_t ch = 0; ch < num_chunks; ++ch) {
            int64_t start = ch * MAX_RUN;
            int64_t end = start + MAX_RUN;
            if (end > N_MATS) {
                end = N_MATS;
            }
            int64_t w = end - start;
            dp_flops += plan_chain_dp(&dims[start], w, dp_cost, dp_split);
            int64_t nops = build_postorder(dp_split, w, start, st_l, st_r, st_vis, ops);
            exec_flops += exec_postorder(
                ops, nops, mats, mat_rows, mat_cols,
                stack_buf, stack_rows, stack_cols, bt_buf, out_buf
            );
            int64_t rr = stack_rows[0];
            int64_t rc = stack_cols[0];
            int64_t sz = rr * rc;
            int64_t dst_off = ch * MAX_CELLS;
            for (int64_t p = 0; p < sz; ++p) {
                chunk_res[dst_off + p] = stack_buf[p];
            }
            chunk_dims[ch] = rr;
            chunk_rows[ch] = rr;
            chunk_cols[ch] = rc;
        }
        chunk_dims[num_chunks] = dims[N_MATS];

        dp_flops += plan_chain_dp(chunk_dims, num_chunks, dp_cost, dp_split);
        int64_t inter_ops = build_postorder(dp_split, num_chunks, 0, st_l, st_r, st_vis, ops);
        exec_flops += exec_postorder(
            ops, inter_ops, chunk_res, chunk_rows, chunk_cols,
            stack_buf, stack_rows, stack_cols, bt_buf, out_buf
        );

        if (tr % 20 == 0) {
            total_verify_err += verify_left_to_right(mats, dims, stack_buf, ver_a, ver_b, bt_buf);
        }
        if (exec_flops != dp_flops) {
            total_verify_err += 1;
        }

        int64_t fr = stack_rows[0];
        int64_t fc = stack_cols[0];
        int64_t fsz = fr * fc;
        int64_t mat_sum = 0;
        for (int64_t p = 0; p < fsz; ++p) {
            int64_t v = stack_buf[p];
            mat_sum += v;
            h = fnv_step(h, v);
        }

        total_naive_flops += naive_flops;
        total_dp_flops += dp_flops;
        total_exec_flops += exec_flops;
        total_mat_sum += mat_sum;

        h = fnv_step(h, naive_flops);
        h = fnv_step(h, dp_flops);
        h = fnv_step(h, exec_flops);
        h = fnv_step(h, mat_sum);
    }

    printf(
        "linalg_matrix_chain_dp50 scale=%" PRId64 " n_mats=%" PRId64 " max_run=%" PRId64
        " trials=%" PRId64 " naive_flops=%" PRId64 " dp_flops=%" PRId64
        " exec_flops=%" PRId64 " mat_sum=%" PRId64 " verify_err=%" PRId64
        " fnv64=%08x%08x\n",
        scale,
        (int64_t)N_MATS,
        (int64_t)MAX_RUN,
        trials,
        total_naive_flops,
        total_dp_flops,
        total_exec_flops,
        total_mat_sum,
        total_verify_err,
        h.hi,
        h.lo
    );

    free(mats);
    free(stack_buf);
    free(chunk_res);
    free(bt_buf);
    free(out_buf);
    free(ver_a);
    free(ver_b);
    free(dp_cost);
    free(dp_split);
    return 0;
}
