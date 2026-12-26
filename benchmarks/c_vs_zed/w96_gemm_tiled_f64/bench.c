/*
 * Cache-Blocked 4x4 Microkernel DGEMM (192x192, C += A * B) over f64 (C99).
 *
 * Computes `scale * BATCHES_PER_SCALE` deterministic 192x192 dense f64 matrix
 * multiplications `C += A * B` using 32x32x32 cache blocking (`ii -> kk -> jj`)
 * and a 4x4 register-blocked microkernel (`i += 4, j += 4, k = kk..kk+31`)
 * preserving exact left-to-right `k = 0..191` IEEE-754 summation order
 * (`-ffp-contract=off`), then prints bit-exact IEEE-754 hex checksums.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAT_N 192
#define MAT_NN (MAT_N * MAT_N)
#define TILE_SZ 32
#define MR 4
#define NR 4
#define BATCHES_PER_SCALE 8
#define CHECK_SAMPLES 32

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static double abs_f64(double x) {
    return x >= 0.0 ? x : (0.0 - x);
}

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 u64_from_f64_bits(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0U;
        out.lo = 0U;
        return out;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    out.hi = (uint32_t)(bits >> 32);
    out.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64 fnv_step_u64(U64 h, U64 w) {
    uint64_t xlo = (uint64_t)(h.lo ^ w.lo);
    uint64_t xhi = (uint64_t)(h.hi ^ w.hi);
    uint64_t plo = xlo * 435ULL;
    U64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_step_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 w;
    w.hi = (uint32_t)((uv >> 32) & 0xFFFFFFFFULL);
    w.lo = (uint32_t)(uv & 0xFFFFFFFFULL);
    return fnv_step_u64(h, w);
}

static U64 fnv_f64_bits(U64 h, double x) {
    return fnv_step_u64(h, u64_from_f64_bits(x));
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

static void gemm_microkernel_4x4(
    const double *restrict a,
    const double *restrict b,
    double *restrict c,
    int64_t i,
    int64_t j,
    int64_t kk
) {
    int64_t r0 = (i + 0) * MAT_N;
    int64_t r1 = (i + 1) * MAT_N;
    int64_t r2 = (i + 2) * MAT_N;
    int64_t r3 = (i + 3) * MAT_N;

    double c00 = c[r0 + j + 0], c01 = c[r0 + j + 1], c02 = c[r0 + j + 2], c03 = c[r0 + j + 3];
    double c10 = c[r1 + j + 0], c11 = c[r1 + j + 1], c12 = c[r1 + j + 2], c13 = c[r1 + j + 3];
    double c20 = c[r2 + j + 0], c21 = c[r2 + j + 1], c22 = c[r2 + j + 2], c23 = c[r2 + j + 3];
    double c30 = c[r3 + j + 0], c31 = c[r3 + j + 1], c32 = c[r3 + j + 2], c33 = c[r3 + j + 3];

    int64_t b_idx = kk * MAT_N + j;
    for (int64_t k = kk; k < kk + TILE_SZ; ++k) {
        double a0 = a[r0 + k];
        double a1 = a[r1 + k];
        double a2 = a[r2 + k];
        double a3 = a[r3 + k];

        double b0 = b[b_idx + 0];
        double b1 = b[b_idx + 1];
        double b2 = b[b_idx + 2];
        double b3 = b[b_idx + 3];

        c00 = c00 + a0 * b0;
        c01 = c01 + a0 * b1;
        c02 = c02 + a0 * b2;
        c03 = c03 + a0 * b3;

        c10 = c10 + a1 * b0;
        c11 = c11 + a1 * b1;
        c12 = c12 + a1 * b2;
        c13 = c13 + a1 * b3;

        c20 = c20 + a2 * b0;
        c21 = c21 + a2 * b1;
        c22 = c22 + a2 * b2;
        c23 = c23 + a2 * b3;

        c30 = c30 + a3 * b0;
        c31 = c31 + a3 * b1;
        c32 = c32 + a3 * b2;
        c33 = c33 + a3 * b3;

        b_idx += MAT_N;
    }

    c[r0 + j + 0] = c00; c[r0 + j + 1] = c01; c[r0 + j + 2] = c02; c[r0 + j + 3] = c03;
    c[r1 + j + 0] = c10; c[r1 + j + 1] = c11; c[r1 + j + 2] = c12; c[r1 + j + 3] = c13;
    c[r2 + j + 0] = c20; c[r2 + j + 1] = c21; c[r2 + j + 2] = c22; c[r2 + j + 3] = c23;
    c[r3 + j + 0] = c30; c[r3 + j + 1] = c31; c[r3 + j + 2] = c32; c[r3 + j + 3] = c33;
}

static void gemm_tiled_4x4(
    const double *restrict a,
    const double *restrict b,
    double *restrict c
) {
    for (int64_t ii = 0; ii < MAT_N; ii += TILE_SZ) {
        for (int64_t kk = 0; kk < MAT_N; kk += TILE_SZ) {
            for (int64_t jj = 0; jj < MAT_N; jj += TILE_SZ) {
                for (int64_t i = ii; i < ii + TILE_SZ; i += MR) {
                    for (int64_t j = jj; j < jj + TILE_SZ; j += NR) {
                        gemm_microkernel_4x4(a, b, c, i, j, kk);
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
    int64_t batch
) {
    double max_err = 0.0;
    for (int64_t s = 0; s < CHECK_SAMPLES; ++s) {
        int64_t r = (s * 43 + batch * 17 + 7) % MAT_N;
        int64_t col = (s * 71 + batch * 29 + 13) % MAT_N;
        int64_t idx = r * MAT_N + col;
        int64_t a_row = r * MAT_N;
        double ref = c0[idx];
        for (int64_t k = 0; k < MAT_N; ++k) {
            ref = ref + a[a_row + k] * b[k * MAT_N + col];
        }
        double err = abs_f64(c[idx] - ref);
        if (err > max_err) {
            max_err = err;
        }
    }
    return max_err;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    int saw = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        saw = 1;
    }
    return (saw && acc > 0) ? acc : def_val;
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

    U64 h = fnv_init();
    h = fnv_step_i64(h, scale);
    h = fnv_step_i64(h, MAT_N);
    h = fnv_step_i64(h, TILE_SZ);
    h = fnv_step_i64(h, batches);

    double *a = alloc_f64(MAT_NN);
    double *b = alloc_f64(MAT_NN);
    double *c0 = alloc_f64(MAT_NN);
    double *c = alloc_f64(MAT_NN);

    double total_trace = 0.0;
    double total_frob2 = 0.0;
    double global_max_err = 0.0;

    for (int64_t batch = 0; batch < batches; ++batch) {
        int64_t seed_a = (2654435761LL + (batch + 1) * 104729LL + MAT_N * 31LL) & 2147483647LL;
        int64_t seed_b = (1597334677LL + (batch + 1) * 224737LL + MAT_N * 53LL) & 2147483647LL;
        int64_t seed_c = (1013904223LL + (batch + 1) * 350377LL + MAT_N * 79LL) & 2147483647LL;

        fill_seeded_matrix(a, MAT_NN, seed_a);
        fill_seeded_matrix(b, MAT_NN, seed_b);
        fill_seeded_matrix(c0, MAT_NN, seed_c);
        memcpy(c, c0, (size_t)MAT_NN * sizeof(double));

        gemm_tiled_4x4(a, b, c);

        double trace = 0.0;
        for (int64_t i = 0; i < MAT_N; ++i) {
            trace = trace + c[i * MAT_N + i];
        }

        double frob2 = 0.0;
        for (int64_t idx = 0; idx < MAT_NN; ++idx) {
            double v = c[idx];
            frob2 = frob2 + v * v;
            h = fnv_f64_bits(h, v);
        }

        double err = verify_spot_max_err(a, b, c0, c, batch);
        if (err > global_max_err) {
            global_max_err = err;
        }
        total_trace = total_trace + trace;
        total_frob2 = total_frob2 + frob2;

        h = fnv_f64_bits(h, trace);
        h = fnv_f64_bits(h, frob2);
        h = fnv_f64_bits(h, err);
    }

    U64 trace_w = u64_from_f64_bits(total_trace);
    U64 frob2_w = u64_from_f64_bits(total_frob2);

    printf(
        "w96_gemm_tiled_f64 scale=%" PRId64 " n=%d tile=%d mr=%d nr=%d"
        " batches=%" PRId64 " trace_hex=%08x%08x frob2_hex=%08x%08x"
        " max_err_e12=%" PRId64 " ieee_fnv64=%08x%08x\n",
        scale,
        MAT_N,
        TILE_SZ,
        MR,
        NR,
        batches,
        trace_w.hi,
        trace_w.lo,
        frob2_w.hi,
        frob2_w.lo,
        round_i64(global_max_err * 1.0e12),
        h.hi,
        h.lo
    );

    free(a);
    free(b);
    free(c0);
    free(c);
    return 0;
}
