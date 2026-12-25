/*
 * Deterministic 2-D Pose-Graph SLAM Gauss-Newton Nonlinear Least Squares Benchmark (C99).
 *
 * Solves a 256-pose (768-DOF) SE(2) factor graph on a 16x16 serpentine Manhattan grid
 * with an anchor prior, 255 odometry edges, and 155 variable-bandwidth cross-corridor
 * loop-closure factors. Each Gauss-Newton / Levenberg-Marquardt iteration computes
 * analytical SE(2) Jacobians (A_ij, B_ij), Huber robust weights, sparse skyline Hessian
 * assembly (H = J^T W J + lambda I), exact sparse skyline Cholesky factorization (H = L L^T),
 * and sparse forward/backward triangular solves across `scale * 24` episodes, folding
 * converged poses, chi2 costs, and factor residuals into a 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int GRID_W = 16;
static const int GRID_H = 16;
static const int N_POSES = 256;
static const int DIM = 768;
static const int MAX_EDGES = 512;
static const int GN_ITERS = 10;
static const int EPISODES_PER_SCALE = 24;

static const double CELL_STEP = 2.5;
static const double ODOM_W_XY = 40.0;
static const double ODOM_W_TH = 120.0;
static const double LOOP_W_XY = 60.0;
static const double LOOP_W_TH = 180.0;
static const double PRIOR_W = 1000000.0;
static const double HUBER_DELTA = 3.0;

static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double TWO_PI = 6.28318530717958647692;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const uint64_t U32_MASK = 0xFFFFFFFFULL;

typedef struct {
    int n_edges;
    int e_i[512];
    int e_j[512];
    int e_kind[512];
    double e_zx[512];
    double e_zy[512];
    double e_zth[512];
    double e_wxy[512];
    double e_wth[512];
    int first_col[768];
    int row_ptr[769];
    int nnz_sky;
} FactorGraph;

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = (h ^ ((u >> (k * 8)) & 0xFFULL)) * FNV64_PRIME;
    }
    return h;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t rng_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static inline double rng_tri_val(uint64_t s1, uint64_t s2, uint64_t s3) {
    int64_t u = (int64_t)(s1 >> 16) + (int64_t)(s2 >> 16) + (int64_t)(s3 >> 16);
    return ((double)u - 98302.5) / 98302.5;
}

static double wrap_angle(double a) {
    while (a > PI_VAL) {
        a -= TWO_PI;
    }
    while (a <= 0.0 - PI_VAL) {
        a += TWO_PI;
    }
    return a;
}

static double sin_det(double a) {
    double w = wrap_angle(a);
    double z = (w > HALF_PI) ? (PI_VAL - w) : ((w < 0.0 - HALF_PI) ? ((0.0 - PI_VAL) - w) : w);
    double z2 = z * z;
    double p = 1.0 / 355687428096000.0;
    p = (1.0 / 1307674368000.0) - z2 * p;
    p = (1.0 / 6227020800.0) - z2 * p;
    p = (1.0 / 39916800.0) - z2 * p;
    p = (1.0 / 362880.0) - z2 * p;
    p = (1.0 / 5040.0) - z2 * p;
    p = (1.0 / 120.0) - z2 * p;
    p = (1.0 / 6.0) - z2 * p;
    return z * (1.0 - z2 * p);
}

static double cos_det(double a) {
    return sin_det(wrap_angle(a + HALF_PI));
}

static int grid_pose_id(int r, int c) {
    if ((r & 1) == 0) {
        return r * GRID_W + c;
    }
    return r * GRID_W + (GRID_W - 1 - c);
}

static void build_truth_poses(double *gt, int episode) {
    double ep_shift = (double)(episode % 7) * 0.04;
    for (int r = 0; r < GRID_H; r++) {
        for (int c = 0; c < GRID_W; c++) {
            int id = grid_pose_id(r, c);
            double wave_x = 0.18 * sin_det((double)r * 0.45 + ep_shift);
            double wave_y = 0.18 * cos_det((double)c * 0.35 - ep_shift);
            gt[3 * id] = (double)c * CELL_STEP + wave_x;
            gt[3 * id + 1] = (double)r * CELL_STEP + wave_y;
            double th = ((r & 1) == 0) ? 0.0 : PI_VAL;
            if ((r & 1) == 0 && c == GRID_W - 1 && r + 1 < GRID_H) {
                th = HALF_PI;
            } else if ((r & 1) == 1 && c == 0 && r + 1 < GRID_H) {
                th = HALF_PI;
            }
            gt[3 * id + 2] = wrap_angle(th + 0.05 * sin_det((double)id * 0.2 + ep_shift));
        }
    }
}

static void add_edge(FactorGraph *fg, const double *gt, int i, int j, int kind,
                     double sig_xy, double sig_th, double wxy, double wth, uint64_t *seed) {
    int idx = fg->n_edges;
    if (idx >= MAX_EDGES) {
        return;
    }
    uint64_t s1 = rng_next(*seed);
    uint64_t s2 = rng_next(s1);
    uint64_t s3 = rng_next(s2);
    double nx = rng_tri_val(s1, s2, s3) * sig_xy;
    uint64_t s4 = rng_next(s3);
    uint64_t s5 = rng_next(s4);
    uint64_t s6 = rng_next(s5);
    double ny = rng_tri_val(s4, s5, s6) * sig_xy;
    uint64_t s7 = rng_next(s6);
    uint64_t s8 = rng_next(s7);
    uint64_t s9 = rng_next(s8);
    double nth = rng_tri_val(s7, s8, s9) * sig_th;
    *seed = s9;

    double xi = gt[3 * i];
    double yi = gt[3 * i + 1];
    double ti = gt[3 * i + 2];
    double dx = gt[3 * j] - xi;
    double dy = gt[3 * j + 1] - yi;
    double ci = cos_det(ti);
    double si = sin_det(ti);
    double rx = ci * dx + si * dy;
    double ry = (0.0 - si) * dx + ci * dy;
    double rth = wrap_angle(gt[3 * j + 2] - ti);

    fg->e_i[idx] = i;
    fg->e_j[idx] = j;
    fg->e_kind[idx] = kind;
    fg->e_zx[idx] = rx + nx;
    fg->e_zy[idx] = ry + ny;
    fg->e_zth[idx] = wrap_angle(rth + nth);
    fg->e_wxy[idx] = wxy;
    fg->e_wth[idx] = wth;
    fg->n_edges = idx + 1;
}

static void build_factor_graph(FactorGraph *fg, const double *gt, double *x_init,
                               uint64_t *seed) {
    fg->n_edges = 0;
    for (int i = 0; i < N_POSES - 1; i++) {
        add_edge(fg, gt, i, i + 1, 0, 0.08, 0.025, ODOM_W_XY, ODOM_W_TH, seed);
    }
    for (int r = 0; r < GRID_H - 1; r++) {
        for (int c = 0; c < GRID_W; c++) {
            int a = grid_pose_id(r, c);
            int b = grid_pose_id(r + 1, c);
            int lo = (a < b) ? a : b;
            int hi = (a < b) ? b : a;
            if (hi - lo > 1 && ((r + c) & 1) == 0) {
                add_edge(fg, gt, lo, hi, 1, 0.04, 0.012, LOOP_W_XY, LOOP_W_TH, seed);
            }
        }
    }
    for (int r = 0; r < GRID_H - 2; r += 2) {
        for (int c = 1; c < GRID_W - 1; c += 3) {
            int a = grid_pose_id(r, c);
            int b = grid_pose_id(r + 2, c);
            int lo = (a < b) ? a : b;
            int hi = (a < b) ? b : a;
            add_edge(fg, gt, lo, hi, 1, 0.05, 0.015, LOOP_W_XY, LOOP_W_TH, seed);
        }
    }

    /* Dead-reckoning initial pose chain from noisy odometry edges */
    x_init[0] = gt[0];
    x_init[1] = gt[1];
    x_init[2] = gt[2];
    for (int i = 0; i < N_POSES - 1; i++) {
        double xi = x_init[3 * i];
        double yi = x_init[3 * i + 1];
        double ti = x_init[3 * i + 2];
        double ci = cos_det(ti);
        double si = sin_det(ti);
        double zx = fg->e_zx[i];
        double zy = fg->e_zy[i];
        x_init[3 * (i + 1)] = xi + ci * zx - si * zy;
        x_init[3 * (i + 1) + 1] = yi + si * zx + ci * zy;
        x_init[3 * (i + 1) + 2] = wrap_angle(ti + fg->e_zth[i]);
    }

    /* Compute sparse skyline (variable-bandwidth) profile for lower triangle of H */
    for (int r = 0; r < DIM; r++) {
        fg->first_col[r] = (r / 3) * 3;
    }
    for (int e = 0; e < fg->n_edges; e++) {
        int i = fg->e_i[e];
        int j = fg->e_j[e];
        int lo_col = ((i < j) ? i : j) * 3;
        int hi_row = ((i < j) ? j : i) * 3;
        for (int d = 0; d < 3; d++) {
            if (lo_col < fg->first_col[hi_row + d]) {
                fg->first_col[hi_row + d] = lo_col;
            }
        }
    }
    int off = 0;
    for (int r = 0; r < DIM; r++) {
        fg->row_ptr[r] = off;
        off += (r - fg->first_col[r] + 1);
    }
    fg->row_ptr[DIM] = off;
    fg->nnz_sky = off;
}

static inline int sky_idx(const FactorGraph *fg, int r, int c) {
    return fg->row_ptr[r] + (c - fg->first_col[r]);
}

static double evaluate_cost(const FactorGraph *fg, const double *x, const double *anchor) {
    double dx0 = x[0] - anchor[0];
    double dy0 = x[1] - anchor[1];
    double dt0 = wrap_angle(x[2] - anchor[2]);
    double total = PRIOR_W * (dx0 * dx0 + dy0 * dy0 + dt0 * dt0);
    double d2 = HUBER_DELTA * HUBER_DELTA;
    for (int e = 0; e < fg->n_edges; e++) {
        int i = fg->e_i[e];
        int j = fg->e_j[e];
        double xi = x[3 * i];
        double yi = x[3 * i + 1];
        double ti = x[3 * i + 2];
        double dx = x[3 * j] - xi;
        double dy = x[3 * j + 1] - yi;
        double zx = fg->e_zx[e];
        double zy = fg->e_zy[e];
        double zt = fg->e_zth[e];
        double ci = cos_det(ti);
        double si = sin_det(ti);
        double cz = cos_det(zt);
        double sz = sin_det(zt);
        double ciz = ci * cz - si * sz;
        double siz = si * cz + ci * sz;
        double ex = ciz * dx + siz * dy - (cz * zx + sz * zy);
        double ey = (0.0 - siz) * dx + ciz * dy - ((0.0 - sz) * zx + cz * zy);
        double et = wrap_angle(x[3 * j + 2] - ti - zt);
        double c = fg->e_wxy[e] * (ex * ex + ey * ey) + fg->e_wth[e] * et * et;
        if (fg->e_kind[e] == 1 && c > d2) {
            total += 2.0 * HUBER_DELTA * sqrt(c) - d2;
        } else {
            total += c;
        }
    }
    return total;
}

static void assemble_normal_eq(const FactorGraph *fg, const double *x, const double *anchor,
                               double lambda, double *h_val, double *b_vec) {
    for (int k = 0; k < fg->nnz_sky; k++) {
        h_val[k] = 0.0;
    }
    for (int r = 0; r < DIM; r++) {
        b_vec[r] = 0.0;
    }

    /* Anchor prior on pose 0 */
    double dx0 = x[0] - anchor[0];
    double dy0 = x[1] - anchor[1];
    double dt0 = wrap_angle(x[2] - anchor[2]);
    h_val[sky_idx(fg, 0, 0)] += PRIOR_W;
    h_val[sky_idx(fg, 1, 1)] += PRIOR_W;
    h_val[sky_idx(fg, 2, 2)] += PRIOR_W;
    b_vec[0] -= PRIOR_W * dx0;
    b_vec[1] -= PRIOR_W * dy0;
    b_vec[2] -= PRIOR_W * dt0;

    double d2 = HUBER_DELTA * HUBER_DELTA;
    for (int e = 0; e < fg->n_edges; e++) {
        int i = fg->e_i[e];
        int j = fg->e_j[e];
        double xi = x[3 * i];
        double yi = x[3 * i + 1];
        double ti = x[3 * i + 2];
        double dx = x[3 * j] - xi;
        double dy = x[3 * j + 1] - yi;
        double zx = fg->e_zx[e];
        double zy = fg->e_zy[e];
        double zt = fg->e_zth[e];
        double ci = cos_det(ti);
        double si = sin_det(ti);
        double cz = cos_det(zt);
        double sz = sin_det(zt);
        double ciz = ci * cz - si * sz;
        double siz = si * cz + ci * sz;
        double ex = ciz * dx + siz * dy - (cz * zx + sz * zy);
        double ey = (0.0 - siz) * dx + ciz * dy - ((0.0 - sz) * zx + cz * zy);
        double et = wrap_angle(x[3 * j + 2] - ti - zt);

        double wxy = fg->e_wxy[e];
        double wth = fg->e_wth[e];
        double c_raw = wxy * (ex * ex + ey * ey) + wth * et * et;
        double rw = 1.0;
        if (fg->e_kind[e] == 1 && c_raw > d2) {
            rw = HUBER_DELTA / sqrt(c_raw);
        }
        wxy *= rw;
        wth *= rw;

        /* Analytical SE(2) Jacobians A_ij (3x3) and B_ij (3x3) */
        double a00 = 0.0 - ciz;
        double a01 = 0.0 - siz;
        double a02 = (0.0 - siz) * dx + ciz * dy;
        double a10 = siz;
        double a11 = 0.0 - ciz;
        double a12 = (0.0 - ciz) * dx - siz * dy;

        double b00 = ciz;
        double b01 = siz;
        double b10 = 0.0 - siz;
        double b11 = ciz;

        int bi = 3 * i;
        int bj = 3 * j;

        /* H_ii += A^T W A (lower triangle) */
        h_val[sky_idx(fg, bi, bi)] += wxy * (a00 * a00 + a10 * a10);
        h_val[sky_idx(fg, bi + 1, bi)] += wxy * (a01 * a00 + a11 * a10);
        h_val[sky_idx(fg, bi + 1, bi + 1)] += wxy * (a01 * a01 + a11 * a11);
        h_val[sky_idx(fg, bi + 2, bi)] += wxy * (a02 * a00 + a12 * a10);
        h_val[sky_idx(fg, bi + 2, bi + 1)] += wxy * (a02 * a01 + a12 * a11);
        h_val[sky_idx(fg, bi + 2, bi + 2)] += wxy * (a02 * a02 + a12 * a12) + wth;

        /* H_jj += B^T W B (lower triangle) */
        h_val[sky_idx(fg, bj, bj)] += wxy * (b00 * b00 + b10 * b10);
        h_val[sky_idx(fg, bj + 1, bj)] += wxy * (b01 * b00 + b11 * b10);
        h_val[sky_idx(fg, bj + 1, bj + 1)] += wxy * (b01 * b01 + b11 * b11);
        h_val[sky_idx(fg, bj + 2, bj + 2)] += wth;

        /* Off-diagonal block H_ji += B^T W A (since all edges have i < j) */
        h_val[sky_idx(fg, bj, bi)] += wxy * (b00 * a00 + b10 * a10);
        h_val[sky_idx(fg, bj, bi + 1)] += wxy * (b00 * a01 + b10 * a11);
        h_val[sky_idx(fg, bj, bi + 2)] += wxy * (b00 * a02 + b10 * a12);
        h_val[sky_idx(fg, bj + 1, bi)] += wxy * (b01 * a00 + b11 * a10);
        h_val[sky_idx(fg, bj + 1, bi + 1)] += wxy * (b01 * a01 + b11 * a11);
        h_val[sky_idx(fg, bj + 1, bi + 2)] += wxy * (b01 * a02 + b11 * a12);
        h_val[sky_idx(fg, bj + 2, bi + 2)] += 0.0 - wth;

        /* Gradient b -= J^T W e */
        b_vec[bi] -= wxy * (a00 * ex + a10 * ey);
        b_vec[bi + 1] -= wxy * (a01 * ex + a11 * ey);
        b_vec[bi + 2] -= wxy * (a02 * ex + a12 * ey) - wth * et;

        b_vec[bj] -= wxy * (b00 * ex + b10 * ey);
        b_vec[bj + 1] -= wxy * (b01 * ex + b11 * ey);
        b_vec[bj + 2] -= wth * et;
    }

    /* Levenberg-Marquardt diagonal damping */
    for (int r = 0; r < DIM; r++) {
        h_val[sky_idx(fg, r, r)] += lambda;
    }
}

static void sparse_cholesky_solve(const FactorGraph *fg, double *l_val, const double *b_vec,
                                  double *dx_vec) {
    /* In-place sparse skyline Cholesky factorization: H = L L^T */
    for (int r = 0; r < DIM; r++) {
        int fr = fg->first_col[r];
        int rpr = fg->row_ptr[r];
        for (int c = fr; c < r; c++) {
            int fc = fg->first_col[c];
            int rpc = fg->row_ptr[c];
            int k0 = (fr > fc) ? fr : fc;
            double s = l_val[rpr + (c - fr)];
            for (int k = k0; k < c; k++) {
                s -= l_val[rpr + (k - fr)] * l_val[rpc + (k - fc)];
            }
            double diag_c = l_val[rpc + (c - fc)];
            l_val[rpr + (c - fr)] = s / diag_c;
        }
        double diag = l_val[rpr + (r - fr)];
        for (int k = fr; k < r; k++) {
            double v = l_val[rpr + (k - fr)];
            diag -= v * v;
        }
        l_val[rpr + (r - fr)] = (diag > 1e-12) ? sqrt(diag) : 1e-6;
    }

    /* Sparse forward substitution: L y = b */
    for (int r = 0; r < DIM; r++) {
        int fr = fg->first_col[r];
        int rpr = fg->row_ptr[r];
        double s = b_vec[r];
        for (int k = fr; k < r; k++) {
            s -= l_val[rpr + (k - fr)] * dx_vec[k];
        }
        dx_vec[r] = s / l_val[rpr + (r - fr)];
    }

    /* Sparse backward substitution: L^T dx = y */
    for (int r = DIM - 1; r >= 0; r--) {
        int fr = fg->first_col[r];
        int rpr = fg->row_ptr[r];
        double v = dx_vec[r] / l_val[rpr + (r - fr)];
        dx_vec[r] = v;
        for (int k = fr; k < r; k++) {
            dx_vec[k] -= l_val[rpr + (k - fr)] * v;
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        int d = s[i] - '0';
        if (acc * 10 + d > 1000000) {
            return def_val;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int episodes = scale * EPISODES_PER_SCALE;

    FactorGraph *fg = (FactorGraph *)malloc(sizeof(FactorGraph));
    double *gt = (double *)malloc((size_t)DIM * sizeof(double));
    double *x = (double *)malloc((size_t)DIM * sizeof(double));
    double *x_try = (double *)malloc((size_t)DIM * sizeof(double));
    double *b_vec = (double *)malloc((size_t)DIM * sizeof(double));
    double *dx_vec = (double *)malloc((size_t)DIM * sizeof(double));
    double *h_val = (double *)malloc(32768U * sizeof(double));
    if (!fg || !gt || !x || !x_try || !b_vec || !dx_vec || !h_val) {
        return 1;
    }

    uint64_t seed = 0x51A42026ULL;
    uint64_t fnv = FNV64_OFFSET;
    double init_chi2_sum = 0.0;
    double final_chi2_sum = 0.0;
    double init_rmse_sum = 0.0;
    double final_rmse_sum = 0.0;
    int accepted_total = 0;
    int last_nnz = 0;
    int last_edges = 0;

    for (int ep = 0; ep < episodes; ep++) {
        build_truth_poses(gt, ep);
        build_factor_graph(fg, gt, x, &seed);
        last_nnz = fg->nnz_sky;
        last_edges = fg->n_edges;

        double sq0 = 0.0;
        for (int i = 0; i < N_POSES; i++) {
            double ex = x[3 * i] - gt[3 * i];
            double ey = x[3 * i + 1] - gt[3 * i + 1];
            sq0 += ex * ex + ey * ey;
        }
        init_rmse_sum += sqrt(sq0 / (double)N_POSES);

        double cost = evaluate_cost(fg, x, gt);
        init_chi2_sum += cost;
        double lambda = 1e-2;

        for (int it = 0; it < GN_ITERS; it++) {
            assemble_normal_eq(fg, x, gt, lambda, h_val, b_vec);
            sparse_cholesky_solve(fg, h_val, b_vec, dx_vec);
            for (int i = 0; i < N_POSES; i++) {
                x_try[3 * i] = x[3 * i] + dx_vec[3 * i];
                x_try[3 * i + 1] = x[3 * i + 1] + dx_vec[3 * i + 1];
                x_try[3 * i + 2] = wrap_angle(x[3 * i + 2] + dx_vec[3 * i + 2]);
            }
            double new_cost = evaluate_cost(fg, x_try, gt);
            if (new_cost < cost) {
                for (int r = 0; r < DIM; r++) {
                    x[r] = x_try[r];
                }
                cost = new_cost;
                lambda *= 0.35;
                if (lambda < 1e-6) {
                    lambda = 1e-6;
                }
                accepted_total++;
            } else {
                lambda *= 4.0;
                if (lambda > 10000.0) {
                    lambda = 10000.0;
                }
            }
            fnv = fnv64_i64(fnv, round_i64(cost * 10000.0));
        }

        final_chi2_sum += cost;
        double sq1 = 0.0;
        for (int i = 0; i < N_POSES; i++) {
            double ex = x[3 * i] - gt[3 * i];
            double ey = x[3 * i + 1] - gt[3 * i + 1];
            sq1 += ex * ex + ey * ey;
            fnv = fnv64_i64(fnv, round_i64(x[3 * i] * 10000.0));
            fnv = fnv64_i64(fnv, round_i64(x[3 * i + 1] * 10000.0));
            fnv = fnv64_i64(fnv, round_i64(x[3 * i + 2] * 10000.0));
        }
        final_rmse_sum += sqrt(sq1 / (double)N_POSES);
    }

    double inv_ep = 1.0 / (double)episodes;
    printf("rob_factor_graph_gn_slam scale=%d episodes=%d poses=%d edges=%d sky_nnz=%d\n",
           scale, episodes, N_POSES, last_edges, last_nnz);
    printf("result accepted=%d init_chi2=%.6f final_chi2=%.6f init_rmse=%.6f final_rmse=%.6f fnv64=%016llx\n",
           accepted_total, init_chi2_sum * inv_ep, final_chi2_sum * inv_ep,
           init_rmse_sum * inv_ep, final_rmse_sum * inv_ep, (unsigned long long)fnv);

    free(h_val);
    free(dx_vec);
    free(b_vec);
    free(x_try);
    free(x);
    free(gt);
    free(fg);
    return 0;
}
