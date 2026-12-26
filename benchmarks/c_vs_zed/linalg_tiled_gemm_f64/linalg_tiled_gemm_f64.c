/*
 * Cache-Blocked Tiled DGEMM (192x192, 16x16 Micro-Tile, Exact Row-Major i-k-j) over f64 (C99).
 *
 * Runs `scale * BATCHES_PER_SCALE` deterministic 192x192 dense f64 matrix multiplications
 * computing `C := alpha * A * B + beta * C` using 3-level cache-blocked 16x16x16 tiling
 * (`ii -> kk -> jj -> i -> k -> j`) with 4-way unrolled inner `j` accumulation in exact
 * row-major `i-k-j` reduction order (`-ffp-contract=off`), followed by exact Frobenius norm,
 * trace, direct-reference spot-check residual verification, and a full-matrix 64-bit FNV-1a
 * checksum.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`linalg_tiled_gemm_f64.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAT_N 192
#define TILE_N 16
#define BATCHES_PER_SCALE 16
#define CHECK_SAMPLES 32
#define ALPHA_VAL 1.125
#define BETA_VAL 0.25

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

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

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static double *alloc_f64(int64_t count) {
    double *p = (double *)malloc((size_t)count * sizeof(double));
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static void fill_seeded_matrix(double *dst, int64_t nn, int64_t seed) {
    int64_t s = seed & 2147483647LL;
    for (int64_t i = 0; i < nn; ++i) {
        s = lcg_next(s);
        dst[i] = (double)(s - 1073741824LL) * (1.0 / 2147483648.0);
    }
}

static void dgemm_tiled_ikj(
    const double *a,
    const double *b,
    double *c,
    int64_t n,
    double alpha,
    double beta
) {
    int64_t nn = n * n;
    for (int64_t idx = 0; idx < nn; ++idx) {
        c[idx] = c[idx] * beta;
    }

    for (int64_t ii = 0; ii < n; ii += TILE_N) {
        for (int64_t kk = 0; kk < n; kk += TILE_N) {
            for (int64_t jj = 0; jj < n; jj += TILE_N) {
                for (int64_t i = ii; i < ii + TILE_N; ++i) {
                    int64_t a_row = i * n;
                    int64_t c_row = i * n;
                    for (int64_t k = kk; k < kk + TILE_N; ++k) {
                        double aik = alpha * a[a_row + k];
                        int64_t b_row = k * n;
                        for (int64_t j = jj; j < jj + TILE_N; j += 4) {
                            int64_t ci0 = c_row + j;
                            int64_t bi0 = b_row + j;
                            c[ci0] = c[ci0] + aik * b[bi0];
                            c[ci0 + 1] = c[ci0 + 1] + aik * b[bi0 + 1];
                            c[ci0 + 2] = c[ci0 + 2] + aik * b[bi0 + 2];
                            c[ci0 + 3] = c[ci0 + 3] + aik * b[bi0 + 3];
                        }
                    }
                }
            }
        }
    }
}

static double verify_spot_max_err(
    const double *a,
    const double *b,
    const double *c0,
    const double *c,
    int64_t n,
    double alpha,
    double beta,
    int64_t batch
) {
    double max_err = 0.0;
    for (int64_t s = 0; s < CHECK_SAMPLES; ++s) {
        int64_t r = (s * 43 + batch * 17 + 7) % n;
        int64_t col = (s * 71 + batch * 29 + 13) % n;
        int64_t idx = r * n + col;
        double ref = c0[idx] * beta;
        int64_t a_row = r * n;
        for (int64_t k = 0; k < n; ++k) {
            double aik = alpha * a[a_row + k];
            ref = ref + aik * b[k * n + col];
        }
        double err = abs_f64(c[idx] - ref);
        if (err > max_err) {
            max_err = err;
        }
    }
    return max_err;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i]; ++i) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(b - '0');
        if (nxt > 1000000) {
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
    if (raw > 8) {
        return 8;
    }
    return raw;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t batches = scale * BATCHES_PER_SCALE;
    int64_t n = MAT_N;
    int64_t nn = n * n;

    Hash64 h = fnv_init();
    h = fnv_step(h, scale);
    h = fnv_step(h, n);
    h = fnv_step(h, TILE_N);
    h = fnv_step(h, batches);

    double *a = alloc_f64(nn);
    double *b = alloc_f64(nn);
    double *c0 = alloc_f64(nn);
    double *c = alloc_f64(nn);

    double total_trace = 0.0;
    double total_frob = 0.0;
    double total_frob2 = 0.0;
    double global_max_c = 0.0;
    double global_max_err = 0.0;

    for (int64_t batch = 0; batch < batches; ++batch) {
        int64_t seed_a = (2654435761LL + (batch + 1) * 104729LL + n * 31LL) & 2147483647LL;
        int64_t seed_b = (1597334677LL + (batch + 1) * 224737LL + n * 53LL) & 2147483647LL;
        int64_t seed_c = (1013904223LL + (batch + 1) * 350377LL + n * 79LL) & 2147483647LL;

        fill_seeded_matrix(a, nn, seed_a);
        fill_seeded_matrix(b, nn, seed_b);
        fill_seeded_matrix(c0, nn, seed_c);
        memcpy(c, c0, (size_t)nn * sizeof(double));

        dgemm_tiled_ikj(a, b, c, n, ALPHA_VAL, BETA_VAL);

        double trace = 0.0;
        for (int64_t i = 0; i < n; ++i) {
            trace = trace + c[i * n + i];
        }

        double frob2 = 0.0;
        double max_c = 0.0;
        for (int64_t idx = 0; idx < nn; ++idx) {
            double v = c[idx];
            frob2 = frob2 + v * v;
            double av = abs_f64(v);
            if (av > max_c) {
                max_c = av;
            }
            h = fnv_step(h, round_i64(v * 1.0e9));
        }
        double frob = sqrt(frob2);

        double err = verify_spot_max_err(a, b, c0, c, n, ALPHA_VAL, BETA_VAL, batch);

        total_trace = total_trace + trace;
        total_frob = total_frob + frob;
        total_frob2 = total_frob2 + frob2;
        if (max_c > global_max_c) {
            global_max_c = max_c;
        }
        if (err > global_max_err) {
            global_max_err = err;
        }

        h = fnv_step(h, round_i64(trace * 1.0e6));
        h = fnv_step(h, round_i64(frob * 1.0e6));
        h = fnv_step(h, round_i64(frob2 * 1.0e4));
        h = fnv_step(h, round_i64(err * 1.0e12));
    }

    free(a);
    free(b);
    free(c0);
    free(c);

    printf(
        "linalg_tiled_gemm_f64 scale=%" PRId64 " n=%" PRId64 " tile=%" PRId64
        " batches=%" PRId64 " trace_e6=%" PRId64 " frob_e6=%" PRId64 " frob2_e4=%" PRId64
        " max_c_e6=%" PRId64 " max_err_e12=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        n,
        (int64_t)TILE_N,
        batches,
        round_i64(total_trace * 1.0e6),
        round_i64(total_frob * 1.0e6),
        round_i64(total_frob2 * 1.0e4),
        round_i64(global_max_c * 1.0e6),
        round_i64(global_max_err * 1.0e12),
        h.hi,
        h.lo
    );

    return 0;
}
