/*
 * Deterministic Winograd F(2x2, 3x3) Minimal-Filtering 2D Convolution Lowered via
 * Cache-Blocked Tile GEMM over IEEE-754 f64 (C99 Reference).
 *
 * Expected complexity class: O(n) in CLI scale factor (`scale=1` -> 4 batches, `scale=8` -> 32 batches).
 *
 * Implements:
 *   1. Exact Lavin & Gray Winograd F(2x2, 3x3) filter transform U = G * g * G^T (16 spectral planes).
 *   2. Exact Winograd F(2x2, 3x3) input tile transform V = B^T * d * B over 4x4 overlapping patches.
 *   3. 16 batched cache-blocked tile GEMMs M^(s) = U^(s) * V^(s) with 8x8x8 tiling and L1-resident
 *      transposed B-panel packing (2.25x fewer multiply-adds than direct 3x3 convolution).
 *   4. Exact Winograd output inverse transform Y = A^T * M * A scattering 2x2 output tiles.
 *   5. Direct 3x3 convolution reference verification + split-limb 64-bit FNV-1a checksum with
 *      bit-exact parity against Pure Zed (`linalg_winograd_block_gemm.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    CIN = 32,
    COUT = 32,
    HOUT = 16,
    WOUT = 16,
    HIN = 18,
    WIN = 18,
    TH = 8,
    TW = 8,
    PTILES = 64,
    SPEC_PLANES = 16,
    TILE_M = 8,
    TILE_K = 8,
    TILE_N = 8,
    BATCHES_PER_SCALE = 4,
    CHECK_POINTS = 128,
    LCG_MASK = 2147483647
};

static const double ERR_TOL = 1.0e-9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static inline int64_t round_i64(double x) {
    return x >= 0.0 ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = ((uint64_t)lo) ^ byte;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 0xffffffffULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 0xffffffffULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100) return def_val;
        acc = acc * 10 + d;
    }
    return (acc >= 1 && acc <= 64) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

static int64_t fill_seeded_f64(double *buf, int n, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        buf[i] = (double)((s % 31LL) - 15LL) * 0.0625;
    }
    return s;
}

/* Stage 1: Winograd F(2x2, 3x3) filter transform U = G * g * G^T. */
static void winograd_transform_filters(const double *w, double *u) {
    const int plane_stride = COUT * CIN;
    for (int co = 0; co < COUT; co++) {
        for (int ci = 0; ci < CIN; ci++) {
            const double *g = w + (co * CIN + ci) * 9;
            double g00 = g[0], g01 = g[1], g02 = g[2];
            double g10 = g[3], g11 = g[4], g12 = g[5];
            double g20 = g[6], g21 = g[7], g22 = g[8];

            double t00 = g00;
            double t01 = g01;
            double t02 = g02;
            double t10 = 0.5 * (g00 + g10 + g20);
            double t11 = 0.5 * (g01 + g11 + g21);
            double t12 = 0.5 * (g02 + g12 + g22);
            double t20 = 0.5 * (g00 - g10 + g20);
            double t21 = 0.5 * (g01 - g11 + g21);
            double t22 = 0.5 * (g02 - g12 + g22);
            double t30 = g20;
            double t31 = g21;
            double t32 = g22;

            int dst = co * CIN + ci;
            u[0 * plane_stride + dst] = t00;
            u[1 * plane_stride + dst] = 0.5 * (t00 + t01 + t02);
            u[2 * plane_stride + dst] = 0.5 * (t00 - t01 + t02);
            u[3 * plane_stride + dst] = t02;

            u[4 * plane_stride + dst] = t10;
            u[5 * plane_stride + dst] = 0.5 * (t10 + t11 + t12);
            u[6 * plane_stride + dst] = 0.5 * (t10 - t11 + t12);
            u[7 * plane_stride + dst] = t12;

            u[8 * plane_stride + dst] = t20;
            u[9 * plane_stride + dst] = 0.5 * (t20 + t21 + t22);
            u[10 * plane_stride + dst] = 0.5 * (t20 - t21 + t22);
            u[11 * plane_stride + dst] = t22;

            u[12 * plane_stride + dst] = t30;
            u[13 * plane_stride + dst] = 0.5 * (t30 + t31 + t32);
            u[14 * plane_stride + dst] = 0.5 * (t30 - t31 + t32);
            u[15 * plane_stride + dst] = t32;
        }
    }
}

/* Stage 2: Winograd F(2x2, 3x3) input tile transform V = B^T * d * B. */
static void winograd_transform_inputs(const double *x, double *v) {
    const int plane_stride = CIN * PTILES;
    const int in_ch_stride = HIN * WIN;
    for (int ci = 0; ci < CIN; ci++) {
        const double *xc = x + ci * in_ch_stride;
        for (int th = 0; th < TH; th++) {
            int r0 = th * 2;
            for (int tw = 0; tw < TW; tw++) {
                int c0 = tw * 2;
                int p = th * TW + tw;
                const double *row0 = xc + (r0 + 0) * WIN + c0;
                const double *row1 = xc + (r0 + 1) * WIN + c0;
                const double *row2 = xc + (r0 + 2) * WIN + c0;
                const double *row3 = xc + (r0 + 3) * WIN + c0;

                double t00 = row0[0] - row2[0];
                double t01 = row0[1] - row2[1];
                double t02 = row0[2] - row2[2];
                double t03 = row0[3] - row2[3];

                double t10 = row1[0] + row2[0];
                double t11 = row1[1] + row2[1];
                double t12 = row1[2] + row2[2];
                double t13 = row1[3] + row2[3];

                double t20 = row2[0] - row1[0];
                double t21 = row2[1] - row1[1];
                double t22 = row2[2] - row1[2];
                double t23 = row2[3] - row1[3];

                double t30 = row1[0] - row3[0];
                double t31 = row1[1] - row3[1];
                double t32 = row1[2] - row3[2];
                double t33 = row1[3] - row3[3];

                int dst = ci * PTILES + p;
                v[0 * plane_stride + dst] = t00 - t02;
                v[1 * plane_stride + dst] = t01 + t02;
                v[2 * plane_stride + dst] = t02 - t01;
                v[3 * plane_stride + dst] = t01 - t03;

                v[4 * plane_stride + dst] = t10 - t12;
                v[5 * plane_stride + dst] = t11 + t12;
                v[6 * plane_stride + dst] = t12 - t11;
                v[7 * plane_stride + dst] = t11 - t13;

                v[8 * plane_stride + dst] = t20 - t22;
                v[9 * plane_stride + dst] = t21 + t22;
                v[10 * plane_stride + dst] = t22 - t21;
                v[11 * plane_stride + dst] = t21 - t23;

                v[12 * plane_stride + dst] = t30 - t32;
                v[13 * plane_stride + dst] = t31 + t32;
                v[14 * plane_stride + dst] = t32 - t31;
                v[15 * plane_stride + dst] = t31 - t33;
            }
        }
    }
}

/* Stage 3: 16 batched cache-blocked tile GEMMs M^(s) = U^(s) * V^(s) with packed B-panel. */
static void winograd_blocked_gemm(const double *u, const double *v, double *m, double *bp) {
    const int u_plane = COUT * CIN;
    const int v_plane = CIN * PTILES;
    const int m_plane = COUT * PTILES;
    memset(m, 0, (size_t)(SPEC_PLANES * m_plane) * sizeof(double));

    for (int s = 0; s < SPEC_PLANES; s++) {
        const double *us = u + s * u_plane;
        const double *vs = v + s * v_plane;
        double *ms = m + s * m_plane;

        for (int n0 = 0; n0 < PTILES; n0 += TILE_N) {
            for (int k0 = 0; k0 < CIN; k0 += TILE_K) {
                for (int dn = 0; dn < TILE_N; dn++) {
                    for (int dk = 0; dk < TILE_K; dk++) {
                        bp[dn * TILE_K + dk] = vs[(k0 + dk) * PTILES + (n0 + dn)];
                    }
                }
                for (int m0 = 0; m0 < COUT; m0 += TILE_M) {
                    for (int dm = 0; dm < TILE_M; dm++) {
                        const double *ur = us + (m0 + dm) * CIN + k0;
                        double *mr = ms + (m0 + dm) * PTILES + n0;
                        for (int dn = 0; dn < TILE_N; dn++) {
                            const double *br = bp + dn * TILE_K;
                            double acc = mr[dn];
                            for (int dk = 0; dk < TILE_K; dk++) {
                                acc += ur[dk] * br[dk];
                            }
                            mr[dn] = acc;
                        }
                    }
                }
            }
        }
    }
}

/* Stage 4: Winograd F(2x2, 3x3) output inverse transform Y = A^T * M * A. */
static void winograd_transform_outputs(const double *m, double *y) {
    const int m_plane = COUT * PTILES;
    const int out_ch_stride = HOUT * WOUT;
    for (int co = 0; co < COUT; co++) {
        double *yc = y + co * out_ch_stride;
        for (int th = 0; th < TH; th++) {
            int r0 = th * 2;
            for (int tw = 0; tw < TW; tw++) {
                int c0 = tw * 2;
                int idx = co * PTILES + (th * TW + tw);

                double m00 = m[0 * m_plane + idx];
                double m01 = m[1 * m_plane + idx];
                double m02 = m[2 * m_plane + idx];
                double m03 = m[3 * m_plane + idx];
                double m10 = m[4 * m_plane + idx];
                double m11 = m[5 * m_plane + idx];
                double m12 = m[6 * m_plane + idx];
                double m13 = m[7 * m_plane + idx];
                double m20 = m[8 * m_plane + idx];
                double m21 = m[9 * m_plane + idx];
                double m22 = m[10 * m_plane + idx];
                double m23 = m[11 * m_plane + idx];
                double m30 = m[12 * m_plane + idx];
                double m31 = m[13 * m_plane + idx];
                double m32 = m[14 * m_plane + idx];
                double m33 = m[15 * m_plane + idx];

                double t00 = m00 + m10 + m20;
                double t01 = m01 + m11 + m21;
                double t02 = m02 + m12 + m22;
                double t03 = m03 + m13 + m23;

                double t10 = m10 - m20 - m30;
                double t11 = m11 - m21 - m31;
                double t12 = m12 - m22 - m32;
                double t13 = m13 - m23 - m33;

                yc[(r0 + 0) * WOUT + (c0 + 0)] = t00 + t01 + t02;
                yc[(r0 + 0) * WOUT + (c0 + 1)] = t01 - t02 - t03;
                yc[(r0 + 1) * WOUT + (c0 + 0)] = t10 + t11 + t12;
                yc[(r0 + 1) * WOUT + (c0 + 1)] = t11 - t12 - t13;
            }
        }
    }
}

/* Direct 3x3 convolution reference for a single output coordinate (co, oh, ow). */
static double direct_conv3x3_point(const double *x, const double *w, int co, int oh, int ow) {
    double acc = 0.0;
    const int in_ch_stride = HIN * WIN;
    for (int ci = 0; ci < CIN; ci++) {
        const double *xc = x + ci * in_ch_stride;
        const double *g = w + (co * CIN + ci) * 9;
        for (int kr = 0; kr < 3; kr++) {
            const double *xr = xc + (oh + kr) * WIN + ow;
            const double *gr = g + kr * 3;
            acc += xr[0] * gr[0] + xr[1] * gr[1] + xr[2] * gr[2];
        }
    }
    return acc;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int batches = BATCHES_PER_SCALE * scale;
    const int x_len = CIN * HIN * WIN;
    const int w_len = COUT * CIN * 9;
    const int u_len = SPEC_PLANES * COUT * CIN;
    const int v_len = SPEC_PLANES * CIN * PTILES;
    const int m_len = SPEC_PLANES * COUT * PTILES;
    const int y_len = COUT * HOUT * WOUT;

    double *x = (double *)malloc((size_t)x_len * sizeof(double));
    double *w = (double *)malloc((size_t)w_len * sizeof(double));
    double *u = (double *)malloc((size_t)u_len * sizeof(double));
    double *v = (double *)malloc((size_t)v_len * sizeof(double));
    double *m = (double *)malloc((size_t)m_len * sizeof(double));
    double *y = (double *)malloc((size_t)y_len * sizeof(double));
    double *bp = (double *)malloc((size_t)(TILE_N * TILE_K) * sizeof(double));
    if (!x || !w || !u || !v || !m || !y || !bp) {
        free(x);
        free(w);
        free(u);
        free(v);
        free(m);
        free(y);
        free(bp);
        return 1;
    }

    Hash64 h = {3421674724U, 2216829733U};
    double total_sum = 0.0;
    double global_max_abs = 0.0;
    double global_max_err = 0.0;
    int64_t wino_muls = 0;
    int64_t direct_muls = 0;
    const int64_t wino_per_batch = (int64_t)SPEC_PLANES * COUT * CIN * PTILES;
    const int64_t direct_per_batch = 9LL * COUT * CIN * HOUT * WOUT;

    for (int bi = 0; bi < batches; bi++) {
        int64_t s0 = lcg_next((135792468LL + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        int64_t s1 = fill_seeded_f64(x, x_len, s0);
        (void)fill_seeded_f64(w, w_len, s1);

        winograd_transform_filters(w, u);
        winograd_transform_inputs(x, v);
        winograd_blocked_gemm(u, v, m, bp);
        winograd_transform_outputs(m, y);

        wino_muls += wino_per_batch;
        direct_muls += direct_per_batch;

        for (int ci_chk = 0; ci_chk < CHECK_POINTS; ci_chk++) {
            int idx = (bi * 97 + ci_chk * 67) % y_len;
            int co = idx / (HOUT * WOUT);
            int rem = idx % (HOUT * WOUT);
            int oh = rem / WOUT;
            int ow = rem % WOUT;
            double ref_v = direct_conv3x3_point(x, w, co, oh, ow);
            double err = fabs_d(y[idx] - ref_v);
            if (err > global_max_err) global_max_err = err;
        }

        for (int i = 0; i < y_len; i++) {
            double yv = y[i];
            total_sum += yv;
            double av = fabs_d(yv);
            if (av > global_max_abs) global_max_abs = av;
            h = fnv64_i64(h, round_i64(yv * 1024.0));
        }
    }

    int64_t sum_e6 = round_i64(total_sum * 1.0e6);
    int64_t max_abs_e6 = round_i64(global_max_abs * 1.0e6);
    int64_t max_err_e15 = round_i64(global_max_err * 1.0e15);
    h = fnv64_i64(fnv64_i64(fnv64_i64(h, sum_e6), max_abs_e6), max_err_e15);
    h = fnv64_i64(fnv64_i64(h, wino_muls), direct_muls);
    int ok = (global_max_err < ERR_TOL && wino_muls < direct_muls) ? 1 : 0;

    printf("linalg_winograd_block_gemm scale=%d batches=%d cin=%d cout=%d hout=%d wout=%d"
           " tile=%d wino_muls=%lld direct_muls=%lld sum_e6=%lld max_abs_e6=%lld"
           " max_err_e15=%lld ok=%d checksum=%08x%08x\n",
           scale, batches, CIN, COUT, HOUT, WOUT, TILE_M, (long long)wino_muls,
           (long long)direct_muls, (long long)sum_e6, (long long)max_abs_e6,
           (long long)max_err_e15, ok, h.hi, h.lo);

    free(x);
    free(w);
    free(u);
    free(v);
    free(m);
    free(y);
    free(bp);
    return ok ? 0 : 1;
}
