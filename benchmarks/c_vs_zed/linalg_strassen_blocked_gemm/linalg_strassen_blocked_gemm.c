/*
 * Cache-Blocked Strassen Recursive Matrix Multiplication with 64x64 Micro-Kernel Leaf over f64 (C99).
 *
 * Runs `scale * BATCHES_PER_SCALE` deterministic 256x256 dense f64 matrix multiplications using
 * 2-level Strassen recursion (256 -> 128 -> 64, 49 leaf products per GEMM) over contiguous
 * sub-blocks, terminating in a 16x16x16 L1-cache-blocked 64x64 micro-kernel leaf with 4-way
 * unrolled inner accumulation, followed by direct dot-product residual verification and a full
 * matrix 64-bit FNV-1a checksum.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`linalg_strassen_blocked_gemm.zed`).
 */


#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAT_N 256
#define LEAF_N 64
#define TILE_N 16
#define BATCHES_PER_SCALE 2
#define CHECK_SAMPLES 32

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
    double *p = (double *)calloc((size_t)count, sizeof(double));
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static double *submat_copy(const double *src, int64_t n, int64_t r0, int64_t c0, int64_t h) {
    double *dst = alloc_f64(h * h);
    for (int64_t i = 0; i < h; ++i) {
        int64_t srow = (r0 + i) * n + c0;
        int64_t drow = i * h;
        for (int64_t j = 0; j < h; ++j) {
            dst[drow + j] = src[srow + j];
        }
    }
    return dst;
}

static double *submat_add(
    const double *src,
    int64_t n,
    int64_t r0,
    int64_t c0,
    int64_t r1,
    int64_t c1,
    int64_t h
) {
    double *dst = alloc_f64(h * h);
    for (int64_t i = 0; i < h; ++i) {
        int64_t s0 = (r0 + i) * n + c0;
        int64_t s1 = (r1 + i) * n + c1;
        int64_t drow = i * h;
        for (int64_t j = 0; j < h; ++j) {
            dst[drow + j] = src[s0 + j] + src[s1 + j];
        }
    }
    return dst;
}

static double *submat_sub(
    const double *src,
    int64_t n,
    int64_t r0,
    int64_t c0,
    int64_t r1,
    int64_t c1,
    int64_t h
) {
    double *dst = alloc_f64(h * h);
    for (int64_t i = 0; i < h; ++i) {
        int64_t s0 = (r0 + i) * n + c0;
        int64_t s1 = (r1 + i) * n + c1;
        int64_t drow = i * h;
        for (int64_t j = 0; j < h; ++j) {
            dst[drow + j] = src[s0 + j] - src[s1 + j];
        }
    }
    return dst;
}

static double *gemm_leaf_blocked(const double *a, const double *b, int64_t n) {
    double *c = alloc_f64(n * n);
    for (int64_t ii = 0; ii < n; ii += TILE_N) {
        for (int64_t kk = 0; kk < n; kk += TILE_N) {
            for (int64_t jj = 0; jj < n; jj += TILE_N) {
                for (int64_t i = ii; i < ii + TILE_N; ++i) {
                    int64_t a_row = i * n;
                    int64_t c_row = i * n;
                    for (int64_t k = kk; k < kk + TILE_N; ++k) {
                        double aik = a[a_row + k];
                        int64_t b_row = k * n;
                        for (int64_t j = jj; j < jj + TILE_N; j += 4) {
                            int64_t ci0 = c_row + j;
                            int64_t bi0 = b_row + j;
                            double v0 = c[ci0] + aik * b[bi0];
                            double v1 = c[ci0 + 1] + aik * b[bi0 + 1];
                            double v2 = c[ci0 + 2] + aik * b[bi0 + 2];
                            double v3 = c[ci0 + 3] + aik * b[bi0 + 3];
                            c[ci0] = v0;
                            c[ci0 + 1] = v1;
                            c[ci0 + 2] = v2;
                            c[ci0 + 3] = v3;
                        }
                    }
                }
            }
        }
    }
    return c;
}

static double *strassen_mul(const double *a, const double *b, int64_t n) {
    if (n <= LEAF_N) {
        return gemm_leaf_blocked(a, b, n);
    }
    int64_t h = n / 2;

    double *a1 = submat_add(a, n, 0, 0, h, h, h);
    double *b1 = submat_add(b, n, 0, 0, h, h, h);
    double *m1 = strassen_mul(a1, b1, h);
    free(a1);
    free(b1);

    double *a2 = submat_add(a, n, h, 0, h, h, h);
    double *b2 = submat_copy(b, n, 0, 0, h);
    double *m2 = strassen_mul(a2, b2, h);
    free(a2);
    free(b2);

    double *a3 = submat_copy(a, n, 0, 0, h);
    double *b3 = submat_sub(b, n, 0, h, h, h, h);
    double *m3 = strassen_mul(a3, b3, h);
    free(a3);
    free(b3);

    double *a4 = submat_copy(a, n, h, h, h);
    double *b4 = submat_sub(b, n, h, 0, 0, 0, h);
    double *m4 = strassen_mul(a4, b4, h);
    free(a4);
    free(b4);

    double *a5 = submat_add(a, n, 0, 0, 0, h, h);
    double *b5 = submat_copy(b, n, h, h, h);
    double *m5 = strassen_mul(a5, b5, h);
    free(a5);
    free(b5);

    double *a6 = submat_sub(a, n, h, 0, 0, 0, h);
    double *b6 = submat_add(b, n, 0, 0, 0, h, h);
    double *m6 = strassen_mul(a6, b6, h);
    free(a6);
    free(b6);

    double *a7 = submat_sub(a, n, 0, h, h, h, h);
    double *b7 = submat_add(b, n, h, 0, h, h, h);
    double *m7 = strassen_mul(a7, b7, h);
    free(a7);
    free(b7);

    double *c = alloc_f64(n * n);
    for (int64_t i = 0; i < h; ++i) {
        int64_t mrow = i * h;
        int64_t ctop = i * n;
        int64_t cbot = (i + h) * n;
        for (int64_t j = 0; j < h; ++j) {
            int64_t idx = mrow + j;
            double v1 = m1[idx];
            double v2 = m2[idx];
            double v3 = m3[idx];
            double v4 = m4[idx];
            double v5 = m5[idx];
            double v6 = m6[idx];
            double v7 = m7[idx];
            c[ctop + j] = ((v1 + v4) - v5) + v7;
            c[ctop + h + j] = v3 + v5;
            c[cbot + j] = v2 + v4;
            c[cbot + h + j] = ((v1 - v2) + v3) + v6;
        }
    }

    free(m1);
    free(m2);
    free(m3);
    free(m4);
    free(m5);
    free(m6);
    free(m7);
    return c;
}

static void fill_seeded_matrix(double *mat, int64_t count, int64_t seed) {
    int64_t rng = seed;
    const double inv = 1.0 / 32768.0;
    for (int64_t i = 0; i < count; ++i) {
        rng = lcg_next(rng);
        int64_t bits = rng & 65535LL;
        mat[i] = ((double)bits - 32767.5) * inv;
    }
}

static double verify_spot_max_err(const double *a, const double *b, const double *c, int64_t n, int64_t batch) {
    double max_err = 0.0;
    int64_t rng = (1337911LL + batch * 7919LL + n * 17LL) & 2147483647LL;
    for (int64_t s = 0; s < CHECK_SAMPLES; ++s) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t row = r1 % n;
        int64_t col = r2 % n;
        double acc = 0.0;
        int64_t a_row = row * n;
        for (int64_t k = 0; k < n; ++k) {
            acc = acc + a[a_row + k] * b[k * n + col];
        }
        double err = abs_f64(c[a_row + col] - acc);
        if (err > max_err) {
            max_err = err;
        }
        rng = r2;
    }
    return max_err;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > 8) {
        scale = 8;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t batches = scale * BATCHES_PER_SCALE;
    int64_t n = MAT_N;
    int64_t nn = n * n;

    double *a = alloc_f64(nn);
    double *b = alloc_f64(nn);

    Hash64 h = fnv_init();
    h = fnv_step(h, scale);
    h = fnv_step(h, n);
    h = fnv_step(h, LEAF_N);
    h = fnv_step(h, TILE_N);
    h = fnv_step(h, batches);

    double total_trace = 0.0;
    double total_frob2 = 0.0;
    double global_max_c = 0.0;
    double global_max_err = 0.0;

    for (int64_t batch = 0; batch < batches; ++batch) {
        int64_t seed_a = (2654435761LL + (batch + 1) * 104729LL + n * 31LL) & 2147483647LL;
        int64_t seed_b = (1597334677LL + (batch + 1) * 224737LL + n * 53LL) & 2147483647LL;
        fill_seeded_matrix(a, nn, seed_a);
        fill_seeded_matrix(b, nn, seed_b);

        double *c = strassen_mul(a, b, n);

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

        double err = verify_spot_max_err(a, b, c, n, batch);
        total_trace = total_trace + trace;
        total_frob2 = total_frob2 + frob2;
        if (max_c > global_max_c) {
            global_max_c = max_c;
        }
        if (err > global_max_err) {
            global_max_err = err;
        }

        h = fnv_step(h, round_i64(trace * 1.0e6));
        h = fnv_step(h, round_i64(frob2 * 1.0e4));
        h = fnv_step(h, round_i64(err * 1.0e12));

        free(c);
    }

    free(a);
    free(b);

    printf(
        "linalg_strassen_blocked_gemm scale=%" PRId64 " n=%" PRId64 " leaf=%" PRId64
        " tile=%" PRId64 " batches=%" PRId64 " trace_e6=%" PRId64 " frob2_e4=%" PRId64
        " max_c_e6=%" PRId64 " max_err_e12=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        n,
        (int64_t)LEAF_N,
        (int64_t)TILE_N,
        batches,
        round_i64(total_trace * 1.0e6),
        round_i64(total_frob2 * 1.0e4),
        round_i64(global_max_c * 1.0e6),
        round_i64(global_max_err * 1.0e12),
        h.hi,
        h.lo
    );

    return 0;
}
