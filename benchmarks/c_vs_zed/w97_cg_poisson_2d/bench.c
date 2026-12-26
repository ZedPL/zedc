/*
 * Matrix-Free 2D 5-Point Stencil Conjugate Gradient Poisson Solver over f64 (C99).
 *
 * Solves the 2D discrete Poisson equation (-Delta u = b) with homogeneous Dirichlet
 * boundary conditions on a 128x128 interior grid (embedded in a 130x130 zero-halo
 * buffer for branch-free stencil sweeps) using 200 iterations of matrix-free
 * Conjugate Gradient under `-ffp-contract=off`.
 *
 * Emits a deterministic single-line summary with exact IEEE-754 binary64 hex checksums
 * (`res_l2_hex`, `x_sum_hex`, `x_l2_hex`, and `ieee_fnv64` over all interior solution
 * and residual IEEE-754 bit patterns).
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 128
#define STRIDE 130
#define TOTAL_CELLS 16900
#define N_ITERS 200
#define RHS_SEED 1357924681LL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Parts;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64Parts fnv_init(void) {
    U64Parts h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64Parts fnv_step_u32_pair(U64Parts h, uint32_t hi, uint32_t lo) {
    uint64_t xlo = (uint64_t)(h.lo ^ lo);
    uint64_t xhi = (uint64_t)(h.hi ^ hi);
    uint64_t plo = xlo * 435ULL;
    U64Parts out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64Parts fnv_step_i64(U64Parts h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv_step_u32_pair(h, (uint32_t)((uv >> 32) & 0xFFFFFFFFULL), (uint32_t)(uv & 0xFFFFFFFFULL));
}

static U64Parts f64_to_ieee_parts(double x) {
    U64Parts p;
    if (x == 0.0) {
        p.hi = 0U;
        p.lo = 0U;
        return p;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    p.hi = (uint32_t)((bits >> 32) & 0xFFFFFFFFULL);
    p.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return p;
}

static double init_rhs_and_residual(double *r, double *p) {
    const double inv_np1 = 1.0 / (double)(GRID_N + 1);
    int64_t s = RHS_SEED & 2147483647LL;
    double r_dot_r = 0.0;

    for (int64_t i = 1; i <= GRID_N; ++i) {
        double u = (double)i * inv_np1;
        double u_quad = u * (1.0 - u);
        double u_lin = 2.0 * u - 1.0;
        int64_t row_off = i * STRIDE;
        for (int64_t j = 1; j <= GRID_N; ++j) {
            double v = (double)j * inv_np1;
            double bump = 16.0 * u_quad * v * (1.0 - v);
            double wave = u_lin * (2.0 * v - 1.0);
            s = lcg_next(s);
            double noise = (double)(s - 1073741824LL) * (1.0 / 2147483648.0) * 0.25;
            double bval = bump + 0.5 * wave + noise;
            int64_t idx = row_off + j;
            r[idx] = bval;
            p[idx] = bval;
            r_dot_r = r_dot_r + bval * bval;
        }
    }
    return r_dot_r;
}

static double apply_laplacian_and_dot(const double *p, double *ap) {
    double p_ap = 0.0;
    for (int64_t i = 1; i <= GRID_N; ++i) {
        int64_t row_off = i * STRIDE;
        for (int64_t j = 1; j <= GRID_N; ++j) {
            int64_t idx = row_off + j;
            double center = p[idx];
            double neighbors = (p[idx - STRIDE] + p[idx + STRIDE]) + (p[idx - 1] + p[idx + 1]);
            double ap_val = 4.0 * center - neighbors;
            ap[idx] = ap_val;
            p_ap = p_ap + center * ap_val;
        }
    }
    return p_ap;
}

static double update_x_and_r(double *x, double *r, const double *p, const double *ap, double alpha) {
    double r_dot_r_new = 0.0;
    for (int64_t i = 1; i <= GRID_N; ++i) {
        int64_t row_off = i * STRIDE;
        for (int64_t j = 1; j <= GRID_N; ++j) {
            int64_t idx = row_off + j;
            x[idx] = x[idx] + alpha * p[idx];
            double r_new = r[idx] - alpha * ap[idx];
            r[idx] = r_new;
            r_dot_r_new = r_dot_r_new + r_new * r_new;
        }
    }
    return r_dot_r_new;
}

static void update_p(double *p, const double *r, double beta) {
    for (int64_t i = 1; i <= GRID_N; ++i) {
        int64_t row_off = i * STRIDE;
        for (int64_t j = 1; j <= GRID_N; ++j) {
            int64_t idx = row_off + j;
            p[idx] = r[idx] + beta * p[idx];
        }
    }
}

int main(void) {
    double *x = (double *)calloc((size_t)TOTAL_CELLS, sizeof(double));
    double *r = (double *)calloc((size_t)TOTAL_CELLS, sizeof(double));
    double *p = (double *)calloc((size_t)TOTAL_CELLS, sizeof(double));
    double *ap = (double *)calloc((size_t)TOTAL_CELLS, sizeof(double));

    if (!x || !r || !p || !ap) {
        fprintf(stderr, "allocation failed\n");
        free(ap);
        free(p);
        free(r);
        free(x);
        return 1;
    }

    double r_dot_r = init_rhs_and_residual(r, p);

    for (int64_t iter = 0; iter < N_ITERS; ++iter) {
        double p_ap = apply_laplacian_and_dot(p, ap);
        double alpha = r_dot_r / p_ap;
        double r_dot_r_new = update_x_and_r(x, r, p, ap, alpha);
        double beta = r_dot_r_new / r_dot_r;
        update_p(p, r, beta);
        r_dot_r = r_dot_r_new;
    }

    U64Parts h = fnv_init();
    h = fnv_step_i64(h, GRID_N);
    h = fnv_step_i64(h, N_ITERS);

    double x_sum = 0.0;
    double x_sq = 0.0;
    for (int64_t i = 1; i <= GRID_N; ++i) {
        int64_t row_off = i * STRIDE;
        for (int64_t j = 1; j <= GRID_N; ++j) {
            int64_t idx = row_off + j;
            double xv = x[idx];
            double rv = r[idx];
            x_sum = x_sum + xv;
            x_sq = x_sq + xv * xv;
            U64Parts xp = f64_to_ieee_parts(xv);
            U64Parts rp = f64_to_ieee_parts(rv);
            h = fnv_step_u32_pair(h, xp.hi, xp.lo);
            h = fnv_step_u32_pair(h, rp.hi, rp.lo);
        }
    }

    double res_l2 = sqrt(r_dot_r);
    double x_l2 = sqrt(x_sq);
    U64Parts res_p = f64_to_ieee_parts(res_l2);
    U64Parts sum_p = f64_to_ieee_parts(x_sum);
    U64Parts l2_p = f64_to_ieee_parts(x_l2);
    h = fnv_step_u32_pair(h, res_p.hi, res_p.lo);
    h = fnv_step_u32_pair(h, sum_p.hi, sum_p.lo);
    h = fnv_step_u32_pair(h, l2_p.hi, l2_p.lo);

    printf(
        "w97_cg_poisson_2d n=%d iters=%d"
        " res_l2_hex=%08" PRIx32 "%08" PRIx32
        " x_sum_hex=%08" PRIx32 "%08" PRIx32
        " x_l2_hex=%08" PRIx32 "%08" PRIx32
        " ieee_fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        GRID_N,
        N_ITERS,
        res_p.hi,
        res_p.lo,
        sum_p.hi,
        sum_p.lo,
        l2_p.hi,
        l2_p.lo,
        h.hi,
        h.lo
    );

    free(ap);
    free(p);
    free(r);
    free(x);
    return 0;
}
