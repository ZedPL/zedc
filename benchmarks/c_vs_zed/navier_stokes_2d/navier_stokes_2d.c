/*
 * 2D Lid-Driven Cavity Incompressible Navier-Stokes Fluid Projection Solver (C99).
 *
 * Implements on an NxN MAC staggered grid (N = 32, Re = 100, U_lid = 1.0):
 *   - Semi-Lagrangian bilinear advection with exact no-slip / moving-lid ghost BCs
 *   - Explicit viscous diffusion
 *   - Cell-centered divergence computation
 *   - Red-black Gauss-Seidel / SOR pressure Poisson projection (omega = 1.7)
 *   - Divergence-free velocity correction
 *   - Deterministic kinetic energy, max vorticity, max divergence, and 64-bit FNV-1a
 *     field digest over rounded cell-centered (u, v, p).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 32
#define U_NX (GRID_N + 1)
#define U_LEN (U_NX * GRID_N)
#define V_LEN (GRID_N * (GRID_N + 1))
#define P_LEN (GRID_N * GRID_N)
#define BASE_STEPS 12
#define SOR_ITERS 24

static const double U_LID = 1.0;
static const double INV_H = 32.0;
static const double DT_INV_H = 0.01 * 32.0;
static const double H2_INV_DT = (1.0 / 32.0) * (1.0 / 32.0) / 0.01;
static const double VISC_COEFF = 0.01 * 0.01 * 32.0 * 32.0;
static const double SOR_OMEGA = 1.7;
static const double HALF_H2 = 0.5 * (1.0 / 32.0) * (1.0 / 32.0);
static const double SCALE_E6 = 1.0e6;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int floor_int(double x) {
    int k = (int)x;
    return ((double)k > x) ? (k - 1) : k;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline double u_at(const double *u, int ix, int iy) {
    if (ix <= 0 || ix >= GRID_N) return 0.0;
    if (iy < 0) return 0.0 - u[ix];
    if (iy >= GRID_N) return 2.0 * U_LID - u[(GRID_N - 1) * U_NX + ix];
    return u[iy * U_NX + ix];
}

static inline double v_at(const double *v, int ix, int iy) {
    if (iy <= 0 || iy >= GRID_N) return 0.0;
    if (ix < 0) return 0.0 - v[iy * GRID_N];
    if (ix >= GRID_N) return 0.0 - v[iy * GRID_N + (GRID_N - 1)];
    return v[iy * GRID_N + ix];
}

static inline double sample_u(const double *u, double gx, double gy) {
    double cx = clamp_f64(gx, 0.0, (double)GRID_N);
    double cy = clamp_f64(gy, -0.5, (double)GRID_N - 0.5);
    int ix = floor_int(cx);
    int iy = floor_int(cy);
    double fx = cx - (double)ix;
    double fy = cy - (double)iy;
    double c00 = u_at(u, ix, iy);
    double c10 = u_at(u, ix + 1, iy);
    double c01 = u_at(u, ix, iy + 1);
    double c11 = u_at(u, ix + 1, iy + 1);
    double bot = c00 + fx * (c10 - c00);
    double top = c01 + fx * (c11 - c01);
    return bot + fy * (top - bot);
}

static inline double sample_v(const double *v, double gx, double gy) {
    double cx = clamp_f64(gx, -0.5, (double)GRID_N - 0.5);
    double cy = clamp_f64(gy, 0.0, (double)GRID_N);
    int ix = floor_int(cx);
    int iy = floor_int(cy);
    double fx = cx - (double)ix;
    double fy = cy - (double)iy;
    double c00 = v_at(v, ix, iy);
    double c10 = v_at(v, ix + 1, iy);
    double c01 = v_at(v, ix, iy + 1);
    double c11 = v_at(v, ix + 1, iy + 1);
    double bot = c00 + fx * (c10 - c00);
    double top = c01 + fx * (c11 - c01);
    return bot + fy * (top - bot);
}

static void advect_u(const double *u, const double *v, double *u_out) {
    for (int j = 0; j < GRID_N; j++) {
        u_out[j * U_NX] = 0.0;
        u_out[j * U_NX + GRID_N] = 0.0;
        for (int i = 1; i < GRID_N; i++) {
            double vx = u[j * U_NX + i];
            double vy = 0.25 * (v[j * GRID_N + (i - 1)] + v[j * GRID_N + i] +
                                v[(j + 1) * GRID_N + (i - 1)] + v[(j + 1) * GRID_N + i]);
            double gx = (double)i - vx * DT_INV_H;
            double gy = (double)j - vy * DT_INV_H;
            u_out[j * U_NX + i] = sample_u(u, gx, gy);
        }
    }
}

static void advect_v(const double *u, const double *v, double *v_out) {
    for (int i = 0; i < GRID_N; i++) {
        v_out[i] = 0.0;
        v_out[GRID_N * GRID_N + i] = 0.0;
    }
    for (int j = 1; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            double vx = 0.25 * (u[(j - 1) * U_NX + i] + u[(j - 1) * U_NX + (i + 1)] +
                                u[j * U_NX + i] + u[j * U_NX + (i + 1)]);
            double vy = v[j * GRID_N + i];
            double gx = (double)i - vx * DT_INV_H;
            double gy = (double)j - vy * DT_INV_H;
            v_out[j * GRID_N + i] = sample_v(v, gx, gy);
        }
    }
}

static void diffuse_u(const double *u_in, double *u_out) {
    for (int j = 0; j < GRID_N; j++) {
        u_out[j * U_NX] = 0.0;
        u_out[j * U_NX + GRID_N] = 0.0;
        for (int i = 1; i < GRID_N; i++) {
            double uc = u_in[j * U_NX + i];
            double lap = u_at(u_in, i - 1, j) + u_at(u_in, i + 1, j) +
                         u_at(u_in, i, j - 1) + u_at(u_in, i, j + 1) - 4.0 * uc;
            u_out[j * U_NX + i] = uc + VISC_COEFF * lap;
        }
    }
}

static void diffuse_v(const double *v_in, double *v_out) {
    for (int i = 0; i < GRID_N; i++) {
        v_out[i] = 0.0;
        v_out[GRID_N * GRID_N + i] = 0.0;
    }
    for (int j = 1; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            double vc = v_in[j * GRID_N + i];
            double lap = v_at(v_in, i - 1, j) + v_at(v_in, i + 1, j) +
                         v_at(v_in, i, j - 1) + v_at(v_in, i, j + 1) - 4.0 * vc;
            v_out[j * GRID_N + i] = vc + VISC_COEFF * lap;
        }
    }
}

static void compute_div(const double *u, const double *v, double *div) {
    for (int j = 0; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            double du = u[j * U_NX + (i + 1)] - u[j * U_NX + i];
            double dv = v[(j + 1) * GRID_N + i] - v[j * GRID_N + i];
            div[j * GRID_N + i] = (du + dv) * INV_H;
        }
    }
}

static void sor_sweep(double *p, const double *div, int color) {
    for (int j = 0; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            if (((i + j) & 1) != color) continue;
            int idx = j * GRID_N + i;
            if (idx == 0) {
                p[0] = 0.0;
                continue;
            }
            double sum_nb = 0.0;
            double cnt = 0.0;
            if (i > 0) {
                sum_nb += p[idx - 1];
                cnt += 1.0;
            }
            if (i + 1 < GRID_N) {
                sum_nb += p[idx + 1];
                cnt += 1.0;
            }
            if (j > 0) {
                sum_nb += p[idx - GRID_N];
                cnt += 1.0;
            }
            if (j + 1 < GRID_N) {
                sum_nb += p[idx + GRID_N];
                cnt += 1.0;
            }
            double p_old = p[idx];
            double p_gs = (sum_nb - div[idx] * H2_INV_DT) / cnt;
            p[idx] = p_old + SOR_OMEGA * (p_gs - p_old);
        }
    }
}

static void solve_pressure_sor(double *p, const double *div) {
    for (int it = 0; it < SOR_ITERS; it++) {
        sor_sweep(p, div, 0);
        sor_sweep(p, div, 1);
    }
}

static void project_u(double *u, const double *p) {
    for (int j = 0; j < GRID_N; j++) {
        for (int i = 1; i < GRID_N; i++) {
            double dp = p[j * GRID_N + i] - p[j * GRID_N + (i - 1)];
            u[j * U_NX + i] = u[j * U_NX + i] - DT_INV_H * dp;
        }
    }
}

static void project_v(double *v, const double *p) {
    for (int j = 1; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            double dp = p[j * GRID_N + i] - p[(j - 1) * GRID_N + i];
            v[j * GRID_N + i] = v[j * GRID_N + i] - DT_INV_H * dp;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int steps = BASE_STEPS * scale;
    double *u = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *u_tmp = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *v = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *v_tmp = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *p = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *div = (double *)calloc((size_t)P_LEN, sizeof(double));
    if (!u || !u_tmp || !v || !v_tmp || !p || !div) {
        free(u);
        free(u_tmp);
        free(v);
        free(v_tmp);
        free(p);
        free(div);
        return 1;
    }

    for (int step = 0; step < steps; step++) {
        advect_u(u, v, u_tmp);
        advect_v(u, v, v_tmp);
        diffuse_u(u_tmp, u);
        diffuse_v(v_tmp, v);
        compute_div(u, v, div);
        solve_pressure_sor(p, div);
        project_u(u, p);
        project_v(v, p);
    }

    double ke = 0.0;
    double max_div = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int j = 0; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            int idx = j * GRID_N + i;
            double uc = 0.5 * (u[j * U_NX + i] + u[j * U_NX + (i + 1)]);
            double vc = 0.5 * (v[j * GRID_N + i] + v[(j + 1) * GRID_N + i]);
            ke += (uc * uc + vc * vc) * HALF_H2;
            double d = abs_f64(((u[j * U_NX + (i + 1)] - u[j * U_NX + i]) +
                                (v[(j + 1) * GRID_N + i] - v[j * GRID_N + i])) * INV_H);
            if (d > max_div) max_div = d;
            h = fnv64_step(h, round_i64(uc * SCALE_E6));
            h = fnv64_step(h, round_i64(vc * SCALE_E6));
            h = fnv64_step(h, round_i64(p[idx] * SCALE_E6));
        }
    }

    double max_vort = 0.0;
    for (int j = 1; j < GRID_N; j++) {
        for (int i = 1; i < GRID_N; i++) {
            double dv_dx = (v[j * GRID_N + i] - v[j * GRID_N + (i - 1)]) * INV_H;
            double du_dy = (u[j * U_NX + i] - u[(j - 1) * U_NX + i]) * INV_H;
            double vort = abs_f64(dv_dx - du_dy);
            if (vort > max_vort) max_vort = vort;
        }
    }

    printf("bench=navier_stokes_2d scale=%d n=%d steps=%d sor_iters=%d\n",
           scale, GRID_N, steps, SOR_ITERS);
    printf("result ke_e6=%lld max_vort_e6=%lld max_div_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(ke * SCALE_E6),
           (long long)round_i64(max_vort * SCALE_E6),
           (long long)round_i64(max_div * SCALE_E6),
           (unsigned long long)h);

    free(u);
    free(u_tmp);
    free(v);
    free(v_tmp);
    free(p);
    free(div);
    return 0;
}
