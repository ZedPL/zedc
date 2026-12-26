/*
 * 2D Incompressible Lid-Driven Cavity Navier-Stokes Chorin Projection Solver (C99).
 *
 * Solves the 2D incompressible Navier-Stokes equations on the unit square [0, 1]^2
 * using Chorin's fractional-step projection method on a 65x65 collocated grid
 * (h = 1/64, Re = 100, nu = 0.01, dt = 0.002):
 *   - Regularized lid-driven cavity Dirichlet wall BCs (U_lid(x) = 16*x^2*(1-x)^2)
 *   - Blended upwind/central advection (alpha = 0.5) + 5-point viscous Laplacian
 *   - Hybrid pressure Poisson solver: 4 damped Jacobi pre-smoothing sweeps (omega = 0.8)
 *     followed by 32 Red-Black SOR iterations (omega = 1.65) with Neumann BCs and
 *     zero-mean pressure gauge normalization
 *   - Divergence-free velocity projection and deterministic diagnostics
 *     (kinetic energy, enstrophy, max divergence, max Poisson residual, cavity center u,
 *     and 64-bit FNV-1a checksum).
 *
 * Bit-exact IEEE-754 f64 parity with Pure-Zed (`sim_navier_stokes_2d_lid_cavity.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 65
#define CELLS (GRID_N * GRID_N)
#define INTERIOR_N (GRID_N - 2)
#define BASE_STEPS 120
#define JACOBI_ITERS 4
#define SOR_ITERS 32

static const double H_CELL = 1.0 / 64.0;
static const double INV_H = 64.0;
static const double INV_2H = 32.0;
static const double H2 = 1.0 / 4096.0;
static const double INV_H2 = 4096.0;
static const double DT = 0.002;
static const double INV_DT = 500.0;
static const double NU = 0.01;
static const double U_LID = 1.0;
static const double ALPHA_UP = 0.5;
static const double ONE_MINUS_ALPHA = 0.5;
static const double OMEGA_J = 0.8;
static const double ONE_MINUS_OJ = 1.0 - 0.8;
static const double OMEGA_S = 1.65;
static const double ONE_MINUS_OS = 1.0 - 1.65;
static const double INV_INTERIOR = 1.0 / (63.0 * 63.0);
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

typedef struct {
    double ke;
    double enstrophy;
    double max_div;
    double p_res;
    double u_center;
    uint64_t h;
} CavitySummary;

static double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static uint64_t fnv_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * UINT64_C(1099511628211);
}

static void init_lid_bc(double *u) {
    int top_row = (GRID_N - 1) * GRID_N;
    for (int i = 1; i < GRID_N - 1; ++i) {
        double x = (double)i * H_CELL;
        double xm = 1.0 - x;
        u[top_row + i] = U_LID * 16.0 * (x * x) * (xm * xm);
    }
}

static void apply_pressure_neumann(double *p) {
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        p[row] = p[row + 1];
        p[row + GRID_N - 1] = p[row + GRID_N - 2];
    }
    int top = (GRID_N - 1) * GRID_N;
    int top_in = (GRID_N - 2) * GRID_N;
    for (int i = 0; i < GRID_N; ++i) {
        p[i] = p[GRID_N + i];
        p[top + i] = p[top_in + i];
    }
}

static void advect_diffuse(const double *u, const double *v, double *u_star, double *v_star) {
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; ++i) {
            int idx = row + i;
            double uc = u[idx];
            double vc = v[idx];
            double ue = u[idx + 1];
            double uw = u[idx - 1];
            double un = u[idx + GRID_N];
            double us = u[idx - GRID_N];
            double ve = v[idx + 1];
            double vw = v[idx - 1];
            double vn = v[idx + GRID_N];
            double vs = v[idx - GRID_N];

            double du_dx_c = (ue - uw) * INV_2H;
            double du_dy_c = (un - us) * INV_2H;
            double dv_dx_c = (ve - vw) * INV_2H;
            double dv_dy_c = (vn - vs) * INV_2H;

            double du_dx_u = uc >= 0.0 ? ((uc - uw) * INV_H) : ((ue - uc) * INV_H);
            double du_dy_u = vc >= 0.0 ? ((uc - us) * INV_H) : ((un - uc) * INV_H);
            double dv_dx_u = uc >= 0.0 ? ((vc - vw) * INV_H) : ((ve - vc) * INV_H);
            double dv_dy_u = vc >= 0.0 ? ((vc - vs) * INV_H) : ((vn - vc) * INV_H);

            double du_dx = ALPHA_UP * du_dx_u + ONE_MINUS_ALPHA * du_dx_c;
            double du_dy = ALPHA_UP * du_dy_u + ONE_MINUS_ALPHA * du_dy_c;
            double dv_dx = ALPHA_UP * dv_dx_u + ONE_MINUS_ALPHA * dv_dx_c;
            double dv_dy = ALPHA_UP * dv_dy_u + ONE_MINUS_ALPHA * dv_dy_c;

            double adv_u = uc * du_dx + vc * du_dy;
            double adv_v = uc * dv_dx + vc * dv_dy;

            double lap_u = (ue + uw + un + us - 4.0 * uc) * INV_H2;
            double lap_v = (ve + vw + vn + vs - 4.0 * vc) * INV_H2;

            u_star[idx] = uc + DT * (NU * lap_u - adv_u);
            v_star[idx] = vc + DT * (NU * lap_v - adv_v);
        }
    }
}

static void compute_rhs(const double *u_star, const double *v_star, double *rhs) {
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; ++i) {
            int idx = row + i;
            double du = (u_star[idx + 1] - u_star[idx - 1]) * INV_2H;
            double dv = (v_star[idx + GRID_N] - v_star[idx - GRID_N]) * INV_2H;
            rhs[idx] = (du + dv) * INV_DT;
        }
    }
}

static void jacobi_sweep(const double *p, const double *rhs, double *p_next) {
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; ++i) {
            int idx = row + i;
            double nb = p[idx + 1] + p[idx - 1] + p[idx + GRID_N] + p[idx - GRID_N];
            double p_gs = 0.25 * (nb - H2 * rhs[idx]);
            p_next[idx] = ONE_MINUS_OJ * p[idx] + OMEGA_J * p_gs;
        }
    }
    apply_pressure_neumann(p_next);
}

static void sor_color_pass(double *p, const double *rhs, int color) {
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        int start = ((j + color) & 1) == 0 ? 2 : 1;
        for (int i = start; i < GRID_N - 1; i += 2) {
            int idx = row + i;
            double nb = p[idx + 1] + p[idx - 1] + p[idx + GRID_N] + p[idx - GRID_N];
            double p_gs = 0.25 * (nb - H2 * rhs[idx]);
            p[idx] = ONE_MINUS_OS * p[idx] + OMEGA_S * p_gs;
        }
    }
}

static void normalize_pressure(double *p) {
    double sum = 0.0;
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; ++i) {
            sum += p[row + i];
        }
    }
    double mean = sum * INV_INTERIOR;
    for (int k = 0; k < CELLS; ++k) {
        p[k] -= mean;
    }
}

static void project_velocity(
    const double *u_star,
    const double *v_star,
    const double *p,
    double *u,
    double *v
) {
    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; ++i) {
            int idx = row + i;
            double dp_dx = (p[idx + 1] - p[idx - 1]) * INV_2H;
            double dp_dy = (p[idx + GRID_N] - p[idx - GRID_N]) * INV_2H;
            u[idx] = u_star[idx] - DT * dp_dx;
            v[idx] = v_star[idx] - DT * dp_dy;
        }
    }
}

static CavitySummary summarize_state(
    const double *u,
    const double *v,
    const double *p,
    const double *rhs
) {
    double ke_sum = 0.0;
    double ens_sum = 0.0;
    double max_div = 0.0;
    double max_res = 0.0;
    uint64_t h = UINT64_C(14695981039346656037);

    for (int j = 1; j < GRID_N - 1; ++j) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; ++i) {
            int idx = row + i;
            double uc = u[idx];
            double vc = v[idx];
            ke_sum += uc * uc + vc * vc;

            double dv_dx = (v[idx + 1] - v[idx - 1]) * INV_2H;
            double du_dy = (u[idx + GRID_N] - u[idx - GRID_N]) * INV_2H;
            double omega = dv_dx - du_dy;
            ens_sum += omega * omega;

            double du_dx = (u[idx + 1] - u[idx - 1]) * INV_2H;
            double dv_dy = (v[idx + GRID_N] - v[idx - GRID_N]) * INV_2H;
            double div_abs = abs_f64(du_dx + dv_dy);
            if (div_abs > max_div) {
                max_div = div_abs;
            }

            double lap_p = (p[idx + 1] + p[idx - 1] + p[idx + GRID_N] + p[idx - GRID_N]
                            - 4.0 * p[idx])
                           * INV_H2;
            double res_abs = abs_f64(lap_p - rhs[idx]);
            if (res_abs > max_res) {
                max_res = res_abs;
            }

            if ((i & 3) == 0 && (j & 3) == 0) {
                h = fnv_step(h, round_i64(uc * SCALE_E9));
                h = fnv_step(h, round_i64(vc * SCALE_E9));
                h = fnv_step(h, round_i64(p[idx] * SCALE_E9));
            }
        }
    }

    int center = (GRID_N / 2) * GRID_N + (GRID_N / 2);
    CavitySummary s;
    s.ke = 0.5 * H2 * ke_sum;
    s.enstrophy = 0.5 * H2 * ens_sum;
    s.max_div = max_div;
    s.p_res = max_res;
    s.u_center = u[center];
    s.h = h;
    return s;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p != '\0'; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    int raw = 1;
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
    if (raw > 64) {
        return 64;
    }
    return raw;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int steps = BASE_STEPS * scale;

    double *u = (double *)calloc((size_t)CELLS, sizeof(double));
    double *v = (double *)calloc((size_t)CELLS, sizeof(double));
    double *u_star = (double *)calloc((size_t)CELLS, sizeof(double));
    double *v_star = (double *)calloc((size_t)CELLS, sizeof(double));
    double *p = (double *)calloc((size_t)CELLS, sizeof(double));
    double *p_tmp = (double *)calloc((size_t)CELLS, sizeof(double));
    double *rhs = (double *)calloc((size_t)CELLS, sizeof(double));
    if (!u || !v || !u_star || !v_star || !p || !p_tmp || !rhs) {
        free(u);
        free(v);
        free(u_star);
        free(v_star);
        free(p);
        free(p_tmp);
        free(rhs);
        return 1;
    }

    init_lid_bc(u);
    init_lid_bc(u_star);

    for (int step = 0; step < steps; ++step) {
        advect_diffuse(u, v, u_star, v_star);
        compute_rhs(u_star, v_star, rhs);
        for (int jk = 0; jk < JACOBI_ITERS; ++jk) {
            jacobi_sweep(p, rhs, p_tmp);
            double *sw = p;
            p = p_tmp;
            p_tmp = sw;
        }
        for (int sk = 0; sk < SOR_ITERS; ++sk) {
            sor_color_pass(p, rhs, 0);
            sor_color_pass(p, rhs, 1);
            apply_pressure_neumann(p);
        }
        normalize_pressure(p);
        project_velocity(u_star, v_star, p, u, v);
    }

    CavitySummary s = summarize_state(u, v, p, rhs);
    int64_t ke_e9 = round_i64(s.ke * SCALE_E9);
    int64_t enstrophy_e6 = round_i64(s.enstrophy * SCALE_E6);
    int64_t max_div_e9 = round_i64(s.max_div * SCALE_E9);
    int64_t p_res_e9 = round_i64(s.p_res * SCALE_E9);
    int64_t u_center_e9 = round_i64(s.u_center * SCALE_E9);

    int ok = (s.ke > 0.0 && s.ke < 1.0 && s.enstrophy > 0.0 && s.max_div < 1.0 && s.p_res < 10.0)
                 ? 1
                 : 0;

    uint64_t h = s.h;
    h = fnv_step(h, ke_e9);
    h = fnv_step(h, enstrophy_e6);
    h = fnv_step(h, max_div_e9);
    h = fnv_step(h, p_res_e9);
    h = fnv_step(h, u_center_e9);
    h = fnv_step(h, (int64_t)ok);

    printf(
        "sim_navier_stokes_2d_lid_cavity scale=%d n=%d steps=%d jacobi=%d sor=%d"
        " ke_e9=%lld enstrophy_e6=%lld max_div_e9=%lld p_res_e9=%lld"
        " u_center_e9=%lld ok=%d checksum=%016llx\n",
        scale,
        GRID_N,
        steps,
        JACOBI_ITERS,
        SOR_ITERS,
        (long long)ke_e9,
        (long long)enstrophy_e6,
        (long long)max_div_e9,
        (long long)p_res_e9,
        (long long)u_center_e9,
        ok,
        (unsigned long long)h
    );

    free(u);
    free(v);
    free(u_star);
    free(v_star);
    free(p);
    free(p_tmp);
    free(rhs);
    return ok == 1 ? 0 : 1;
}
