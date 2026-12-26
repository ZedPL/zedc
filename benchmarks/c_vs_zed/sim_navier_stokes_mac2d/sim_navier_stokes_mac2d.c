/*
 * 2D Incompressible Lid-Driven Cavity Navier-Stokes MAC Grid Solver (Strict C99).
 *
 * Solves the 2D incompressible Navier-Stokes equations on [0, 1]^2 using a
 * Marker-and-Cell (MAC) staggered grid (48x48 pressure cells, 49x48 u-faces,
 * 48x49 v-faces; h = 1/48, Re = 100, nu = 0.01, dt = 0.005, U_lid = 1.0):
 *   1. Semi-Lagrangian velocity advection with bilinear interpolation
 *   2. Explicit 5-point viscous diffusion with ghost-cell no-slip & moving-lid BCs
 *   3. Cell-centered MAC velocity divergence
 *   4. 25 Jacobi pressure Poisson iterations with homogeneous Neumann wall BCs
 *      and zero-mean pressure gauge normalization
 *   5. Staggered pressure-gradient velocity projection
 *
 * Compiled with: gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror ... -lm
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`sim_navier_stokes_mac2d.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_N = 48,
    U_W = 49,
    U_LEN = 49 * 48,
    V_LEN = 48 * 49,
    P_LEN = 48 * 48,
    BASE_STEPS = 10,
    JACOBI_ITERS = 25
};

static const double H_CELL = 1.0 / 48.0;
static const double INV_H = 48.0;
static const double DT = 0.005;
static const double INV_DT = 200.0;
static const double NU = 0.01;
static const double U_LID = 1.0;
static const double INV_P_LEN = 1.0 / 2304.0;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static inline Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = ((uint64_t)h.lo) ^ (uv & 0xffffffffULL);
    uint64_t xhi = ((uint64_t)h.hi) ^ ((uv >> 32) & 0xffffffffULL);
    uint64_t plo = xlo * 435ULL;
    uint64_t nh = (xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xffffffffULL;
    Hash64 out;
    out.hi = (uint32_t)nh;
    out.lo = (uint32_t)(plo & 0xffffffffULL);
    return out;
}

static int parse_pos_int(const char *s, int fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    long v = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return fallback;
        }
        v = v * 10L + (long)(c - '0');
        if (v > 100000L) {
            return 100000;
        }
    }
    return v > 0 ? (int)v : fallback;
}

static double sample_u(const double *u, double x, double y) {
    double gx = clamp_f64(x, 0.0, 48.0);
    double gy = clamp_f64(y - 0.5, 0.0, 47.0);
    int i0 = (int)gx;
    if (i0 > 47) {
        i0 = 47;
    }
    int j0 = (int)gy;
    if (j0 > 46) {
        j0 = 46;
    }
    double tx = gx - (double)i0;
    double ty = gy - (double)j0;
    int r0 = j0 * U_W;
    int r1 = (j0 + 1) * U_W;
    double v00 = u[r0 + i0];
    double v10 = u[r0 + i0 + 1];
    double v01 = u[r1 + i0];
    double v11 = u[r1 + i0 + 1];
    double bot = v00 + tx * (v10 - v00);
    double top = v01 + tx * (v11 - v01);
    return bot + ty * (top - bot);
}

static double sample_v(const double *v, double x, double y) {
    double gx = clamp_f64(x - 0.5, 0.0, 47.0);
    double gy = clamp_f64(y, 0.0, 48.0);
    int i0 = (int)gx;
    if (i0 > 46) {
        i0 = 46;
    }
    int j0 = (int)gy;
    if (j0 > 47) {
        j0 = 47;
    }
    double tx = gx - (double)i0;
    double ty = gy - (double)j0;
    int r0 = j0 * GRID_N;
    int r1 = (j0 + 1) * GRID_N;
    double v00 = v[r0 + i0];
    double v10 = v[r0 + i0 + 1];
    double v01 = v[r1 + i0];
    double v11 = v[r1 + i0 + 1];
    double bot = v00 + tx * (v10 - v00);
    double top = v01 + tx * (v11 - v01);
    return bot + ty * (top - bot);
}

static void advect_u(const double *u, const double *v, double *u_out, double adv_scale) {
    for (int j = 0; j < GRID_N; j++) {
        int u_row = j * U_W;
        int v_row0 = j * GRID_N;
        int v_row1 = (j + 1) * GRID_N;
        u_out[u_row] = 0.0;
        u_out[u_row + GRID_N] = 0.0;
        for (int i = 1; i < GRID_N; i++) {
            double vx = u[u_row + i];
            double vy = 0.25 * (v[v_row0 + i - 1] + v[v_row0 + i] + v[v_row1 + i - 1] + v[v_row1 + i]);
            double xb = (double)i - adv_scale * vx;
            double yb = ((double)j + 0.5) - adv_scale * vy;
            u_out[u_row + i] = sample_u(u, xb, yb);
        }
    }
}

static void advect_v(const double *u, const double *v, double *v_out, double adv_scale) {
    for (int i = 0; i < GRID_N; i++) {
        v_out[i] = 0.0;
        v_out[GRID_N * GRID_N + i] = 0.0;
    }
    for (int j = 1; j < GRID_N; j++) {
        int v_row = j * GRID_N;
        int u_row0 = (j - 1) * U_W;
        int u_row1 = j * U_W;
        for (int i = 0; i < GRID_N; i++) {
            double vx = 0.25 * (u[u_row0 + i] + u[u_row0 + i + 1] + u[u_row1 + i] + u[u_row1 + i + 1]);
            double vy = v[v_row + i];
            double xb = ((double)i + 0.5) - adv_scale * vx;
            double yb = (double)j - adv_scale * vy;
            v_out[v_row + i] = sample_v(v, xb, yb);
        }
    }
}

static void diffuse_u(const double *u_in, double *u_out, double diff_c) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * U_W;
        u_out[row] = 0.0;
        u_out[row + GRID_N] = 0.0;
        for (int i = 1; i < GRID_N; i++) {
            double uc = u_in[row + i];
            double ul = u_in[row + i - 1];
            double ur = u_in[row + i + 1];
            double ub = (j == 0) ? (0.0 - uc) : u_in[(j - 1) * U_W + i];
            double ut = (j == GRID_N - 1) ? (2.0 * U_LID - uc) : u_in[(j + 1) * U_W + i];
            u_out[row + i] = uc + diff_c * (ul + ur + ub + ut - 4.0 * uc);
        }
    }
}

static void diffuse_v(const double *v_in, double *v_out, double diff_c) {
    for (int i = 0; i < GRID_N; i++) {
        v_out[i] = 0.0;
        v_out[GRID_N * GRID_N + i] = 0.0;
    }
    for (int j = 1; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            double vc = v_in[row + i];
            double vl = (i == 0) ? (0.0 - vc) : v_in[row + i - 1];
            double vr = (i == GRID_N - 1) ? (0.0 - vc) : v_in[row + i + 1];
            double vb = v_in[(j - 1) * GRID_N + i];
            double vt = v_in[(j + 1) * GRID_N + i];
            v_out[row + i] = vc + diff_c * (vl + vr + vb + vt - 4.0 * vc);
        }
    }
}

static void compute_rhs(const double *u, const double *v, double *rhs, double rhs_scale) {
    for (int j = 0; j < GRID_N; j++) {
        int p_row = j * GRID_N;
        int u_row = j * U_W;
        int v_row0 = j * GRID_N;
        int v_row1 = (j + 1) * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            double div = (u[u_row + i + 1] - u[u_row + i]) + (v[v_row1 + i] - v[v_row0 + i]);
            rhs[p_row + i] = div * rhs_scale;
        }
    }
}

static void jacobi_sweep(const double *p_in, const double *rhs, double *p_out) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        int jm = (j > 0) ? (j - 1) : 0;
        int jp = (j < GRID_N - 1) ? (j + 1) : (GRID_N - 1);
        int row_m = jm * GRID_N;
        int row_p = jp * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int im = (i > 0) ? (i - 1) : 0;
            int ip = (i < GRID_N - 1) ? (i + 1) : (GRID_N - 1);
            double sum_n = p_in[row + im] + p_in[row + ip] + p_in[row_m + i] + p_in[row_p + i];
            p_out[row + i] = (p_in[row + i] + sum_n - rhs[row + i]) * 0.2;
        }
    }
}

static void normalize_pressure(double *p) {
    double sum = 0.0;
    for (int idx = 0; idx < P_LEN; idx++) {
        sum += p[idx];
    }
    double mean = sum * INV_P_LEN;
    for (int idx = 0; idx < P_LEN; idx++) {
        p[idx] -= mean;
    }
}

static void project_velocity(double *u, double *v, const double *p, double proj_scale) {
    for (int j = 0; j < GRID_N; j++) {
        int u_row = j * U_W;
        int p_row = j * GRID_N;
        for (int i = 1; i < GRID_N; i++) {
            u[u_row + i] = u[u_row + i] - proj_scale * (p[p_row + i] - p[p_row + i - 1]);
        }
    }
    for (int j = 1; j < GRID_N; j++) {
        int v_row = j * GRID_N;
        int p_row0 = (j - 1) * GRID_N;
        int p_row1 = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            v[v_row + i] = v[v_row + i] - proj_scale * (p[p_row1 + i] - p[p_row0 + i]);
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * BASE_STEPS;
    double adv_scale = DT * INV_H;
    double diff_c = NU * DT * INV_H * INV_H;
    double rhs_scale = H_CELL * INV_DT;
    double proj_scale = DT * INV_H;

    double *u = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *u_tmp = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *v = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *v_tmp = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *p = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *p_tmp = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *rhs = (double *)calloc((size_t)P_LEN, sizeof(double));

    if (!u || !u_tmp || !v || !v_tmp || !p || !p_tmp || !rhs) {
        free(u);
        free(u_tmp);
        free(v);
        free(v_tmp);
        free(p);
        free(p_tmp);
        free(rhs);
        return 1;
    }

    for (int s = 0; s < steps; s++) {
        advect_u(u, v, u_tmp, adv_scale);
        advect_v(u, v, v_tmp, adv_scale);
        diffuse_u(u_tmp, u, diff_c);
        diffuse_v(v_tmp, v, diff_c);
        compute_rhs(u, v, rhs, rhs_scale);
        for (int k = 0; k < JACOBI_ITERS; k++) {
            jacobi_sweep(p, rhs, p_tmp);
            double *sw = p;
            p = p_tmp;
            p_tmp = sw;
        }
        normalize_pressure(p);
        project_velocity(u, v, p, proj_scale);
    }

    double h2 = H_CELL * H_CELL;
    double ke_sum = 0.0;
    double max_div = 0.0;
    for (int j = 0; j < GRID_N; j++) {
        int u_row = j * U_W;
        int v_row0 = j * GRID_N;
        int v_row1 = (j + 1) * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            double uc = 0.5 * (u[u_row + i] + u[u_row + i + 1]);
            double vc = 0.5 * (v[v_row0 + i] + v[v_row1 + i]);
            ke_sum += uc * uc + vc * vc;
            double du = u[u_row + i + 1] - u[u_row + i];
            double dv = v[v_row1 + i] - v[v_row0 + i];
            double div = abs_f64((du + dv) * INV_H);
            if (div > max_div) {
                max_div = div;
            }
        }
    }
    double ke = 0.5 * h2 * ke_sum;

    double ens_sum = 0.0;
    for (int j = 1; j < GRID_N; j++) {
        int u_row0 = (j - 1) * U_W;
        int u_row1 = j * U_W;
        int v_row = j * GRID_N;
        for (int i = 1; i < GRID_N; i++) {
            double dv_dx = (v[v_row + i] - v[v_row + i - 1]) * INV_H;
            double du_dy = (u[u_row1 + i] - u[u_row0 + i]) * INV_H;
            double omega = dv_dx - du_dy;
            ens_sum += omega * omega;
        }
    }
    double ens = 0.5 * h2 * ens_sum;
    double u_mid = u[(GRID_N / 2) * U_W + (GRID_N / 2)];

    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    for (int idx = 0; idx < U_LEN; idx++) {
        h = fnv_step(h, round_i64(u[idx] * SCALE_E6));
    }
    for (int idx = 0; idx < V_LEN; idx++) {
        h = fnv_step(h, round_i64(v[idx] * SCALE_E6));
    }
    for (int idx = 0; idx < P_LEN; idx++) {
        h = fnv_step(h, round_i64(p[idx] * SCALE_E6));
    }

    printf(
        "sim_navier_stokes_mac2d scale=%d grid=%dx%d steps=%d jacobi=%d "
        "ke_e9=%lld ens_e6=%lld max_div_e6=%lld umid_e6=%lld chk=%08x%08x\n",
        scale,
        GRID_N,
        GRID_N,
        steps,
        JACOBI_ITERS,
        (long long)round_i64(ke * SCALE_E9),
        (long long)round_i64(ens * SCALE_E6),
        (long long)round_i64(max_div * SCALE_E6),
        (long long)round_i64(u_mid * SCALE_E6),
        h.hi,
        h.lo
    );

    free(u);
    free(u_tmp);
    free(v);
    free(v_tmp);
    free(p);
    free(p_tmp);
    free(rhs);
    return 0;
}
