/*
 * 2D Incompressible Navier-Stokes Lid-Driven Cavity Solver (C99).
 *
 * Implements Chorin's projection method on a staggered Marker-and-Cell (MAC) grid:
 *   - 64x64 interior cells (66x66 with ghost halo), h = 1/64, Re = 100 (nu = 0.01), U_lid = 1.0
 *   - Conservative donor-cell blended advection (gamma = 0.5) + explicit viscous diffusion
 *   - Pressure Poisson solve via Red-Black Successive Over-Relaxation (SOR, omega = 1.7)
 *   - Homogeneous Neumann pressure BCs with gauge pinning and divergence-free velocity projection
 *   - Deterministic kinetic energy, enstrophy, max divergence, and 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 64
#define STRIDE (GRID_N + 2)
#define CELLS (STRIDE * STRIDE)
#define BASE_STEPS 160
#define SOR_ITERS 30

static const double H_CELL = 1.0 / 64.0;
static const double INV_H = 64.0;
static const double INV_H2 = 4096.0;
static const double H2 = 1.0 / 4096.0;
static const double DT = 0.004;
static const double NU = 0.01;
static const double U_LID = 1.0;
static const double GAMMA = 0.5;
static const double OMEGA = 1.7;
static const double ONE_MINUS_OMEGA = 1.0 - 1.7;
static const double H_OVER_DT = (1.0 / 64.0) / 0.004;
static const double DT_OVER_H = 0.004 * 64.0;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static void apply_vel_bc(double *u, double *v) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        u[row] = 0.0;
        u[row + GRID_N] = 0.0;
        v[row] = 0.0 - v[row + 1];
        v[row + GRID_N + 1] = 0.0 - v[row + GRID_N];
    }
    int top_ghost = (GRID_N + 1) * STRIDE;
    int top_in = GRID_N * STRIDE;
    for (int i = 1; i <= GRID_N; i++) {
        v[i] = 0.0;
        v[top_in + i] = 0.0;
        u[i] = 0.0 - u[STRIDE + i];
        u[top_ghost + i] = 2.0 * U_LID - u[top_in + i];
    }
}

static void apply_p_bc(double *p) {
    int top_ghost = (GRID_N + 1) * STRIDE;
    int top_in = GRID_N * STRIDE;
    for (int k = 1; k <= GRID_N; k++) {
        int row = k * STRIDE;
        p[row] = p[row + 1];
        p[row + GRID_N + 1] = p[row + GRID_N];
        p[k] = p[STRIDE + k];
        p[top_ghost + k] = p[top_in + k];
    }
}

static void predict_u(const double *u, const double *v, double *u_star) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i < GRID_N; i++) {
            int idx = row + i;
            double uc = u[idx];
            double ul = u[idx - 1];
            double ur = u[idx + 1];
            double ud = u[idx - STRIDE];
            double uu = u[idx + STRIDE];
            double visc = NU * INV_H2 * (((ul + ur) + (ud + uu)) - 4.0 * uc);
            double u_r = 0.5 * (uc + ur);
            double u_l = 0.5 * (ul + uc);
            double du_r = 0.5 * (uc - ur);
            double du_l = 0.5 * (ul - uc);
            double du2_dx = INV_H * ((u_r * u_r - u_l * u_l) +
                                     GAMMA * (abs_f64(u_r) * du_r - abs_f64(u_l) * du_l));
            double v_t = 0.5 * (v[idx] + v[idx + 1]);
            double u_t = 0.5 * (uc + uu);
            double du_t = 0.5 * (uc - uu);
            double v_b = 0.5 * (v[idx - STRIDE] + v[idx - STRIDE + 1]);
            double u_b = 0.5 * (ud + uc);
            double du_b = 0.5 * (ud - uc);
            double duv_dy = INV_H * ((v_t * u_t - v_b * u_b) +
                                     GAMMA * (abs_f64(v_t) * du_t - abs_f64(v_b) * du_b));
            u_star[idx] = uc + DT * (visc - du2_dx - duv_dy);
        }
    }
}

static void predict_v(const double *u, const double *v, double *v_star) {
    for (int j = 1; j < GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double vc = v[idx];
            double vl = v[idx - 1];
            double vr = v[idx + 1];
            double vd = v[idx - STRIDE];
            double vu = v[idx + STRIDE];
            double visc = NU * INV_H2 * (((vl + vr) + (vd + vu)) - 4.0 * vc);
            double v_t = 0.5 * (vc + vu);
            double v_b = 0.5 * (vd + vc);
            double dv_t = 0.5 * (vc - vu);
            double dv_b = 0.5 * (vd - vc);
            double dv2_dy = INV_H * ((v_t * v_t - v_b * v_b) +
                                     GAMMA * (abs_f64(v_t) * dv_t - abs_f64(v_b) * dv_b));
            double u_r = 0.5 * (u[idx] + u[idx + STRIDE]);
            double v_r = 0.5 * (vc + vr);
            double dv_r = 0.5 * (vc - vr);
            double u_l = 0.5 * (u[idx - 1] + u[idx + STRIDE - 1]);
            double v_l = 0.5 * (vl + vc);
            double dv_l = 0.5 * (vl - vc);
            double duv_dx = INV_H * ((u_r * v_r - u_l * v_l) +
                                     GAMMA * (abs_f64(u_r) * dv_r - abs_f64(u_l) * dv_l));
            v_star[idx] = vc + DT * (visc - duv_dx - dv2_dy);
        }
    }
}

static void compute_rhs(const double *u_star, const double *v_star, double *rhs) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            rhs[idx] = H_OVER_DT * ((u_star[idx] - u_star[idx - 1]) +
                                    (v_star[idx] - v_star[idx - STRIDE]));
        }
    }
}

static void sor_color_sweep(double *p, const double *rhs, int color) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        int i_start = ((j + color) & 1) == 0 ? 2 : 1;
        for (int i = i_start; i <= GRID_N; i += 2) {
            int idx = row + i;
            double nb = (p[idx - 1] + p[idx + 1]) + (p[idx - STRIDE] + p[idx + STRIDE]);
            double p_gs = 0.25 * (nb - rhs[idx]);
            p[idx] = ONE_MINUS_OMEGA * p[idx] + OMEGA * p_gs;
        }
    }
}

static void solve_poisson_sor(double *p, const double *rhs) {
    for (int it = 0; it < SOR_ITERS; it++) {
        apply_p_bc(p);
        sor_color_sweep(p, rhs, 0);
        apply_p_bc(p);
        sor_color_sweep(p, rhs, 1);
    }
    double p_ref = p[STRIDE + 1];
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            p[row + i] = p[row + i] - p_ref;
        }
    }
    apply_p_bc(p);
}

static void project_velocity(
    const double *u_star,
    const double *v_star,
    const double *p,
    double *u,
    double *v
) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i < GRID_N; i++) {
            int idx = row + i;
            u[idx] = u_star[idx] - DT_OVER_H * (p[idx + 1] - p[idx]);
        }
    }
    for (int j = 1; j < GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            v[idx] = v_star[idx] - DT_OVER_H * (p[idx + STRIDE] - p[idx]);
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *u = (double *)calloc((size_t)CELLS, sizeof(double));
    double *v = (double *)calloc((size_t)CELLS, sizeof(double));
    double *u_star = (double *)calloc((size_t)CELLS, sizeof(double));
    double *v_star = (double *)calloc((size_t)CELLS, sizeof(double));
    double *p = (double *)calloc((size_t)CELLS, sizeof(double));
    double *rhs = (double *)calloc((size_t)CELLS, sizeof(double));
    if (!u || !v || !u_star || !v_star || !p || !rhs) {
        free(u);
        free(v);
        free(u_star);
        free(v_star);
        free(p);
        free(rhs);
        return 1;
    }

    (void)H_CELL;
    for (int s = 0; s < steps; s++) {
        apply_vel_bc(u, v);
        predict_u(u, v, u_star);
        predict_v(u, v, v_star);
        compute_rhs(u_star, v_star, rhs);
        solve_poisson_sor(p, rhs);
        project_velocity(u_star, v_star, p, u, v);
    }
    apply_vel_bc(u, v);

    double ke = 0.0;
    double max_div = 0.0;
    uint64_t digest = FNV64_OFFSET;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double uc = 0.5 * (u[idx - 1] + u[idx]);
            double vc = 0.5 * (v[idx - STRIDE] + v[idx]);
            ke += 0.5 * H2 * (uc * uc + vc * vc);
            double div = abs_f64(((u[idx] - u[idx - 1]) + (v[idx] - v[idx - STRIDE])) * INV_H);
            if (div > max_div) max_div = div;
            digest = fnv64_step(digest, round_i64(uc * SCALE_E6));
            digest = fnv64_step(digest, round_i64(vc * SCALE_E6));
            digest = fnv64_step(digest, round_i64(p[idx] * SCALE_E6));
        }
    }

    double enstrophy = 0.0;
    for (int j = 1; j < GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i < GRID_N; i++) {
            int idx = row + i;
            double dv_dx = (v[idx + 1] - v[idx]) * INV_H;
            double du_dy = (u[idx + STRIDE] - u[idx]) * INV_H;
            double omega_z = dv_dx - du_dy;
            enstrophy += 0.5 * H2 * (omega_z * omega_z);
        }
    }

    int64_t ke_e9 = round_i64(ke * SCALE_E9);
    int64_t enstrophy_e6 = round_i64(enstrophy * SCALE_E6);
    int64_t max_div_e9 = round_i64(max_div * SCALE_E9);
    digest = fnv64_step(digest, ke_e9);
    digest = fnv64_step(digest, enstrophy_e6);

    printf("bench=sim_navier_stokes_2d scale=%d n=%d steps=%d sor_iters=%d "
           "ke_e9=%lld enstrophy_e6=%lld max_div_e9=%lld fnv64=%016llx\n",
           scale,
           GRID_N,
           steps,
           SOR_ITERS,
           (long long)ke_e9,
           (long long)enstrophy_e6,
           (long long)max_div_e9,
           (unsigned long long)digest);

    free(u);
    free(v);
    free(u_star);
    free(v_star);
    free(p);
    free(rhs);
    return 0;
}
