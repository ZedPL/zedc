/*
 * Dense Blocked Cholesky (L L^T) Factorization and Triangular Solve Benchmark (C99).
 *
 * Runs `scale * SYSTEMS_PER_SCALE` deterministic 160x160 strictly diagonally dominant
 * symmetric positive definite (SPD) f64 linear systems using right-looking blocked
 * Cholesky factorization (`BLK_N = 16`: POTF2 diagonal panel, TRSM lower panel, and
 * 4-way unrolled SYRK trailing lower-triangular updates), multi-RHS forward/backward
 * triangular solves (`L y = b`, `L^T x = y`), full `A x - b` residual verification,
 * and a bit-exact IEEE-754 64-bit FNV-1a checksum.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`linalg_cholesky_ldlt.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAT_N 160
#define BLK_N 16
#define SYSTEMS_PER_SCALE 32
#define RHS_PER_SYS 4
#define MAX_SCALE 8

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double abs_f64(double x) {
    return x >= 0.0 ? x : (0.0 - x);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64 fnv_step(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    U64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_f64_bits(U64 h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return fnv_step(h, (int64_t)bits);
}

static double *alloc_f64(int64_t count) {
    double *p = (double *)calloc((size_t)count, sizeof(double));
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static void build_spd_system(double *a, double *l, int64_t n, int64_t seed) {
    const double inv = 1.0 / 32768.0;
    int64_t rng = seed;
    for (int64_t i = 0; i < n; ++i) {
        int64_t row_i = i * n;
        for (int64_t j = 0; j < i; ++j) {
            rng = lcg_next(rng);
            int64_t bits = rng & 65535LL;
            double v = ((double)bits - 32767.5) * inv;
            a[row_i + j] = v;
            a[j * n + i] = v;
            l[row_i + j] = v;
            l[j * n + i] = 0.0;
        }
        a[row_i + i] = 0.0;
        l[row_i + i] = 0.0;
    }
    for (int64_t i = 0; i < n; ++i) {
        int64_t row_i = i * n;
        double row_sum = 0.0;
        for (int64_t j = 0; j < n; ++j) {
            row_sum = row_sum + abs_f64(a[row_i + j]);
        }
        rng = lcg_next(rng);
        int64_t bits = rng & 65535LL;
        double diag = row_sum + 4.0 + (double)bits * inv;
        a[row_i + i] = diag;
        l[row_i + i] = diag;
    }
}

static void cholesky_potf2_block(double *l, int64_t n, int64_t kb) {
    int64_t kend = kb + BLK_N;
    for (int64_t k = kb; k < kend; ++k) {
        int64_t krow = k * n;
        double sdiag = l[krow + k];
        for (int64_t p = kb; p < k; ++p) {
            double lkp = l[krow + p];
            sdiag = sdiag - lkp * lkp;
        }
        double d = sqrt(sdiag);
        l[krow + k] = d;
        double inv_d = 1.0 / d;
        for (int64_t i = k + 1; i < kend; ++i) {
            int64_t irow = i * n;
            double s = l[irow + k];
            for (int64_t p = kb; p < k; ++p) {
                s = s - l[irow + p] * l[krow + p];
            }
            l[irow + k] = s * inv_d;
        }
    }
}

static void cholesky_trsm_panel(double *l, int64_t n, int64_t kb) {
    int64_t kend = kb + BLK_N;
    for (int64_t i = kend; i < n; ++i) {
        int64_t irow = i * n;
        for (int64_t j = kb; j < kend; ++j) {
            int64_t jrow = j * n;
            double s = l[irow + j];
            for (int64_t p = kb; p < j; ++p) {
                s = s - l[irow + p] * l[jrow + p];
            }
            l[irow + j] = s / l[jrow + j];
        }
    }
}

static void cholesky_syrk_trailing(double *l, int64_t n, int64_t kb) {
    int64_t kend = kb + BLK_N;
    for (int64_t ib = kend; ib < n; ib += BLK_N) {
        for (int64_t jb = kend; jb <= ib; jb += BLK_N) {
            for (int64_t i = ib; i < ib + BLK_N; ++i) {
                int64_t irow = i * n;
                int64_t jend = (ib == jb) ? (i + 1) : (jb + BLK_N);
                for (int64_t j = jb; j < jend; ++j) {
                    int64_t jrow = j * n;
                    double dot = 0.0;
                    for (int64_t p = kb; p < kend; p += 4) {
                        double t0 = l[irow + p] * l[jrow + p];
                        double t1 = l[irow + p + 1] * l[jrow + p + 1];
                        double t2 = l[irow + p + 2] * l[jrow + p + 2];
                        double t3 = l[irow + p + 3] * l[jrow + p + 3];
                        dot = (((dot + t0) + t1) + t2) + t3;
                    }
                    l[irow + j] = l[irow + j] - dot;
                }
            }
        }
    }
}

static void cholesky_blocked(double *l, int64_t n) {
    for (int64_t kb = 0; kb < n; kb += BLK_N) {
        cholesky_potf2_block(l, n, kb);
        cholesky_trsm_panel(l, n, kb);
        cholesky_syrk_trailing(l, n, kb);
    }
}

static void solve_cholesky(const double *l, const double *b, double *x, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        int64_t irow = i * n;
        double s = b[i];
        for (int64_t j = 0; j < i; ++j) {
            s = s - l[irow + j] * x[j];
        }
        x[i] = s / l[irow + i];
    }
    for (int64_t i = n - 1; i >= 0; --i) {
        double s = x[i];
        for (int64_t j = i + 1; j < n; ++j) {
            s = s - l[j * n + i] * x[j];
        }
        x[i] = s / l[i * n + i];
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p != '\0'; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(*p - '0');
        if (nxt > 1000000LL) {
            return def_val;
        }
        acc = nxt;
    }
    return acc > 0 ? acc : def_val;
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
    if (raw > MAX_SCALE) {
        return MAX_SCALE;
    }
    return raw;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t systems = scale * SYSTEMS_PER_SCALE;
    int64_t n = MAT_N;
    int64_t nn = n * n;
    const double inv = 1.0 / 32768.0;

    double *a = alloc_f64(nn);
    double *l = alloc_f64(nn);
    double *b = alloc_f64(n);
    double *x = alloc_f64(n);

    U64 h = fnv_init();
    h = fnv_step(h, scale);
    h = fnv_step(h, n);
    h = fnv_step(h, BLK_N);
    h = fnv_step(h, systems);
    h = fnv_step(h, RHS_PER_SYS);

    double total_diag_trace = 0.0;
    double total_x_norm = 0.0;
    double max_rel_res = 0.0;

    for (int64_t sys = 0; sys < systems; ++sys) {
        int64_t seed_a = (197654321LL + (sys + 1) * 104729LL + n * 37LL) & 2147483647LL;
        build_spd_system(a, l, n, seed_a);
        cholesky_blocked(l, n);

        double diag_trace = 0.0;
        for (int64_t i = 0; i < n; ++i) {
            double d = l[i * n + i];
            diag_trace = diag_trace + d;
            h = fnv_f64_bits(h, d);
        }
        total_diag_trace = total_diag_trace + diag_trace;

        for (int64_t rhs = 0; rhs < RHS_PER_SYS; ++rhs) {
            int64_t rng = (918273645LL + (sys + 1) * 7919LL + (rhs + 1) * 3571LL) & 2147483647LL;
            for (int64_t i = 0; i < n; ++i) {
                rng = lcg_next(rng);
                int64_t bits = rng & 65535LL;
                b[i] = ((double)bits - 32767.5) * inv;
            }
            solve_cholesky(l, b, x, n);

            double r_sq = 0.0;
            double b_sq = 0.0;
            double x_sq = 0.0;
            for (int64_t i = 0; i < n; ++i) {
                int64_t irow = i * n;
                double ax = 0.0;
                for (int64_t j = 0; j < n; ++j) {
                    ax = ax + a[irow + j] * x[j];
                }
                double ri = ax - b[i];
                r_sq = r_sq + ri * ri;
                b_sq = b_sq + b[i] * b[i];
                x_sq = x_sq + x[i] * x[i];
                h = fnv_f64_bits(h, x[i]);
                h = fnv_f64_bits(h, ri);
            }
            double rel_res = sqrt(r_sq) / sqrt(b_sq);
            double x_norm = sqrt(x_sq);
            total_x_norm = total_x_norm + x_norm;
            if (rel_res > max_rel_res) {
                max_rel_res = rel_res;
            }
        }
    }

    printf(
        "linalg_cholesky_ldlt scale=%" PRId64 " n=%" PRId64 " blk=%d systems=%" PRId64
        " rhs=%d diag_trace_e6=%" PRId64 " x_norm_e6=%" PRId64
        " max_rel_res_e15=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        n,
        BLK_N,
        systems,
        RHS_PER_SYS,
        round_i64(total_diag_trace * 1.0e6),
        round_i64(total_x_norm * 1.0e6),
        round_i64(max_rel_res * 1.0e15),
        h.hi,
        h.lo
    );

    free(a);
    free(l);
    free(b);
    free(x);
    return 0;
}
