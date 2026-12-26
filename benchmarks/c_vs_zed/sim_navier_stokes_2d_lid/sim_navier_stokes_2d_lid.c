/*
 * 2D Incompressible Lid-Driven Cavity Navier-Stokes Chorin Projection Solver (C99).
 *
 * Implements Chorin's fractional-step projection method on a staggered Marker-and-Cell (MAC) grid:
 *   - 64x64 interior cells (66x66 with ghost halo), h = 1/64, Re = 400 (nu = 0.0025), dt = 0.0025
 *   - Deterministic LCG-seeded initial velocity micro-perturbation + regularized lid profile
 *     U_lid(x) = 16 * x^2 * (1 - x)^2
 *   - Conservative donor-cell blended advection (gamma = 0.45) + explicit 5-point viscous diffusion
 *   - Red-Black Successive Over-Relaxation (SOR, omega = 1.72) pressure Poisson solver with
 *     homogeneous Neumann BCs and zero-mean gauge normalization
 *   - Divergence-free velocity projection and deterministic diagnostics (kinetic energy, enstrophy,
 *     max divergence, pressure Poisson residual, primary vortex streamfunction min, 64-bit FNV-1a).
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`sim_navier_stokes_2d_lid.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 64
#define STRIDE (GRID_N + 2)
#define CELLS (STRIDE * STRIDE)
#define BASE_STEPS 128
#define SOR_ITERS 36
#define INIT_SEED 1581060660LL

static const double H_CELL = 1.0 / 64.0;
static const double INV_H = 64.0;
static const double INV_H2 = 4096.0;
static const double H2 = 1.0 / 4096.0;
static const double DT = 0.0025;
static const double NU = 0.0025;
static const double GAMMA = 0.45;
static const double OMEGA = 1.72;
static const double ONE_MINUS_OMEGA = 1.0 - 1.72;
static const double H_OVER_DT = (1.0 / 64.0) / 0.0025;
static const double DT_OVER_H = 0.0025 * 64.0;
static const double PERTURB_AMP = 0.002;
static const double INV_INTERIOR = 1.0 / (64.0 * 64.0);
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static inline Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static void init_lid_profile(double *lid_u) {
    for (int i = 0; i < STRIDE; i++) {
        lid_u[i] = 0.0;
    }
    for (int i = 1; i <= GRID_N; i++) {
        double x = (double)i * H_CELL;
        double xm = 1.0 - x;
        double xx = x * x;
        double mm = xm * xm;
        lid_u[i] = 16.0 * (xx * mm);
    }
}

static void seed_initial_velocity(double *u, double *v) {
    int64_t seed = INIT_SEED;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i < GRID_N; i++) {
            seed = lcg_next(seed);
            int64_t centered = (seed & 65535LL) - 32768LL;
            u[row + i] = PERTURB_AMP * ((double)centered / 32768.0);
        }
    }
    for (int j = 1; j < GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            seed = lcg_next(seed);
            int64_t centered = (seed & 65535LL) - 32768LL;
            v[row + i] = PERTURB_AMP * ((double)centered / 32768.0);
        }
    }
}

static void apply_vel_bc(double *u, double *v, const double *lid_u) {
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
        u[top_ghost + i] = 2.0 * lid_u[i] - u[top_in + i];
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
            u_star[idx] = uc + DT * ((visc - du2_dx) - duv_dy);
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
            v_star[idx] = vc + DT * ((visc - duv_dx) - dv2_dy);
        }
    }
}

static void compute_rhs(const double *u_star, const double *v_star, double *rhs) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double div_h = (u_star[idx] - u_star[idx - 1]) + (v_star[idx] - v_star[idx - STRIDE]);
            rhs[idx] = H_OVER_DT * div_h;
        }
    }
}

static void sor_color_sweep(double *p, const double *rhs, int color) {
    int half_n = GRID_N / 2;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        int i_start = (((j + color) & 1) == 0) ? 2 : 1;
        for (int kk = 0; kk < half_n; kk++) {
            int idx = row + i_start + kk * 2;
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
    double p_sum = 0.0;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            p_sum += p[row + i];
        }
    }
    double p_mean = p_sum * INV_INTERIOR;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            p[row + i] -= p_mean;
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
    if (scale > 64) {
        scale = 64;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t steps = (int64_t)BASE_STEPS * scale;

    double *u = (double *)calloc((size_t)CELLS, sizeof(double));
    double *v = (double *)calloc((size_t)CELLS, sizeof(double));
    double *u_star = (double *)calloc((size_t)CELLS, sizeof(double));
    double *v_star = (double *)calloc((size_t)CELLS, sizeof(double));
    double *p = (double *)calloc((size_t)CELLS, sizeof(double));
    double *rhs = (double *)calloc((size_t)CELLS, sizeof(double));
    double *lid_u = (double *)calloc((size_t)STRIDE, sizeof(double));
    if (!u || !v || !u_star || !v_star || !p || !rhs || !lid_u) {
        fprintf(stderr, "allocation failed\n");
        free(u);
        free(v);
        free(u_star);
        free(v_star);
        free(p);
        free(rhs);
        free(lid_u);
        return 1;
    }

    init_lid_profile(lid_u);
    seed_initial_velocity(u, v);

    for (int64_t s = 0; s < steps; s++) {
        apply_vel_bc(u, v, lid_u);
        predict_u(u, v, u_star);
        predict_v(u, v, v_star);
        compute_rhs(u_star, v_star, rhs);
        solve_poisson_sor(p, rhs);
        project_velocity(u_star, v_star, p, u, v);
    }
    apply_vel_bc(u, v, lid_u);

    double ke = 0.0;
    double max_div = 0.0;
    double p_res = 0.0;
    Hash64 digest = fnv_init();
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double uc = 0.5 * (u[idx - 1] + u[idx]);
            double vc = 0.5 * (v[idx - STRIDE] + v[idx]);
            ke += 0.5 * H2 * (uc * uc + vc * vc);
            double div = abs_f64(((u[idx] - u[idx - 1]) + (v[idx] - v[idx - STRIDE])) * INV_H);
            if (div > max_div) {
                max_div = div;
            }
            double lap_p = ((p[idx - 1] + p[idx + 1]) + (p[idx - STRIDE] + p[idx + STRIDE])) -
                           4.0 * p[idx];
            double res = abs_f64(lap_p - rhs[idx]);
            if (res > p_res) {
                p_res = res;
            }
            digest = fnv_step(digest, round_i64(uc * SCALE_E6));
            digest = fnv_step(digest, round_i64(vc * SCALE_E6));
            digest = fnv_step(digest, round_i64(p[idx] * SCALE_E6));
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

    double psi_min = 0.0;
    for (int i = 1; i <= GRID_N; i++) {
        double psi = 0.0;
        for (int j = 1; j <= GRID_N; j++) {
            int idx = j * STRIDE + i;
            double uc = 0.5 * (u[idx - 1] + u[idx]);
            psi += H_CELL * uc;
            if (psi < psi_min) {
                psi_min = psi;
            }
        }
    }

    int64_t ke_e9 = round_i64(ke * SCALE_E9);
    int64_t enstrophy_e6 = round_i64(enstrophy * SCALE_E6);
    int64_t max_div_e9 = round_i64(max_div * SCALE_E9);
    int64_t p_res_e9 = round_i64(p_res * SCALE_E9);
    int64_t psi_min_e9 = round_i64(psi_min * SCALE_E9);
    digest = fnv_step(digest, ke_e9);
    digest = fnv_step(digest, enstrophy_e6);
    digest = fnv_step(digest, max_div_e9);
    digest = fnv_step(digest, p_res_e9);
    digest = fnv_step(digest, psi_min_e9);

    printf(
        "sim_navier_stokes_2d_lid scale=%" PRId64 " n=%d steps=%" PRId64 " sor_iters=%d"
        " ke_e9=%" PRId64 " enstrophy_e6=%" PRId64 " max_div_e9=%" PRId64
        " p_res_e9=%" PRId64 " psi_min_e9=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        GRID_N,
        steps,
        SOR_ITERS,
        ke_e9,
        enstrophy_e6,
        max_div_e9,
        p_res_e9,
        psi_min_e9,
        digest.hi,
        digest.lo
    );

    free(u);
    free(v);
    free(u_star);
    free(v_star);
    free(p);
    free(rhs);
    free(lid_u);
    return 0;
}
