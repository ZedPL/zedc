/*
 * 2D Heat Equation Crank-Nicolson Implicit Solver with Red-Black SOR (C99).
 *
 * Solves the 2D heat diffusion PDE `du/dt = alpha * (d^2u/dx^2 + d^2u/dy^2)`
 * on the unit square [0, 1]^2 with homogeneous Dirichlet boundary conditions
 * on a 128x128 grid (126x126 interior DOFs, h = 1/127, alpha = 0.05,
 * dt = 0.0025, Crank-Nicolson stiffness lambda = alpha*dt/(2*h^2) ~= 1.008)
 * for 40 * scale timesteps (40 timesteps at default scale = 1):
 *   - Smooth boundary-vanishing multi-hotspot initial thermal field
 *   - Explicit Crank-Nicolson right-hand-side assembly per timestep
 *   - Implicit Helmholtz linear solve via Red-Black SOR (omega = 1.25)
 *   - Exact IEEE-754 f64 bit-cast uint64 energy checksum & FNV-1a digest.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_N = 128,
    CELLS = GRID_N * GRID_N,
    BASE_STEPS = 40,
    MAX_SOR_ITERS = 64
};

static const double ALPHA = 0.05;
static const double DT = 0.0025;
static const double OMEGA = 1.25;
static const double SOR_TOL = 1.0e-12;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E12 = 1.0e12;

static const uint32_t FNV_INIT_HI = 3421674724U; /* 0xcbf29ce4 */
static const uint32_t FNV_INIT_LO = 2216829733U; /* 0x84222325 */
static const uint64_t U32_MASK = UINT64_C(0xffffffff);

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64HL;

typedef struct {
    double energy;
    double heat;
    double max_u;
    U64HL digest;
} HeatSummary;

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline U64HL f64_to_u64hl(double x) {
    U64HL out;
    if (x == 0.0) {
        out.hi = 0U;
        out.lo = 0U;
        return out;
    }
    uint64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    out.hi = (uint32_t)((bits >> 32) & U32_MASK);
    out.lo = (uint32_t)(bits & U32_MASK);
    return out;
}

static inline U64HL fnv64_init(void) {
    U64HL h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static inline U64HL fnv64_mix(U64HL h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * UINT64_C(435);
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * UINT64_C(435)
                    + (xlo & UINT64_C(16777215)) * UINT64_C(256)
                    + (plo >> 32)) & U32_MASK;
    U64HL out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static inline U64HL fnv64_f64(U64HL h, double x) {
    U64HL b = f64_to_u64hl(x);
    return fnv64_mix(h, b.hi, b.lo);
}

static double init_field(double *u, double h) {
    double h2 = h * h;
    double energy0 = 0.0;
    for (int idx = 0; idx < CELLS; idx++) {
        int j = idx / GRID_N;
        int i = idx % GRID_N;
        double val = 0.0;
        if (i > 0 && i < GRID_N - 1 && j > 0 && j < GRID_N - 1) {
            double x = (double)i * h;
            double y = (double)j * h;
            double env = 16.0 * x * (1.0 - x) * y * (1.0 - y);
            double dx1 = (x - 0.30) / 0.14;
            double dy1 = (y - 0.35) / 0.14;
            double w1 = 1.0 / (1.0 + dx1 * dx1 + dy1 * dy1);
            double dx2 = (x - 0.72) / 0.12;
            double dy2 = (y - 0.65) / 0.16;
            double w2 = 1.0 / (1.0 + dx2 * dx2 + dy2 * dy2);
            val = env * (0.5 + 3.0 * w1 + 2.2 * w2);
        }
        u[idx] = val;
        energy0 = energy0 + val * val * h2;
    }
    return energy0;
}

static void build_cn_rhs(const double *u, double *rhs, double lam, double rhs_diag) {
    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        int row_d = row - GRID_N;
        int row_u = row + GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            int idx = row + i;
            double nb = u[idx - 1] + u[idx + 1] + u[row_d + i] + u[row_u + i];
            rhs[idx] = rhs_diag * u[idx] + lam * nb;
        }
    }
}

static double sor_color_sweep(
    double *u,
    const double *rhs,
    int color,
    double lam,
    double inv_diag,
    double omega,
    double one_minus_omega
) {
    double max_diff = 0.0;
    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        int row_d = row - GRID_N;
        int row_u = row + GRID_N;
        int i_start = (((j + color) % 2) == 0) ? 2 : 1;
        for (int i = i_start; i < GRID_N - 1; i += 2) {
            int idx = row + i;
            double nb = u[idx - 1] + u[idx + 1] + u[row_d + i] + u[row_u + i];
            double gs = (rhs[idx] + lam * nb) * inv_diag;
            double old_u = u[idx];
            double new_u = one_minus_omega * old_u + omega * gs;
            double diff = abs_f64(new_u - old_u);
            u[idx] = new_u;
            if (diff > max_diff) {
                max_diff = diff;
            }
        }
    }
    return max_diff;
}

static int solve_step_sor(
    double *u,
    const double *rhs,
    double lam,
    double inv_diag,
    double omega,
    double one_minus_omega
) {
    int iters = 0;
    for (int k = 0; k < MAX_SOR_ITERS; k++) {
        double md_red = sor_color_sweep(u, rhs, 0, lam, inv_diag, omega, one_minus_omega);
        double md_blk = sor_color_sweep(u, rhs, 1, lam, inv_diag, omega, one_minus_omega);
        double md = md_red > md_blk ? md_red : md_blk;
        iters = iters + 1;
        if (md < SOR_TOL) {
            break;
        }
    }
    return iters;
}

static double compute_residual_linf(const double *u, const double *rhs, double lam, double diag) {
    double max_res = 0.0;
    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        int row_d = row - GRID_N;
        int row_u = row + GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            int idx = row + i;
            double nb = u[idx - 1] + u[idx + 1] + u[row_d + i] + u[row_u + i];
            double res = abs_f64(diag * u[idx] - lam * nb - rhs[idx]);
            if (res > max_res) {
                max_res = res;
            }
        }
    }
    return max_res;
}

static HeatSummary summarize_field(const double *u, double h) {
    double h2 = h * h;
    HeatSummary s;
    s.energy = 0.0;
    s.heat = 0.0;
    s.max_u = 0.0;
    s.digest = fnv64_init();
    for (int idx = 0; idx < CELLS; idx++) {
        double ui = u[idx];
        s.energy = s.energy + ui * ui * h2;
        s.heat = s.heat + ui * h2;
        if (ui > s.max_u) {
            s.max_u = ui;
        }
        s.digest = fnv64_f64(s.digest, ui);
    }
    s.digest = fnv64_f64(fnv64_f64(s.digest, s.energy), s.heat);
    return s;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double h = 1.0 / (double)(GRID_N - 1);
    double lam = (ALPHA * DT) / (2.0 * h * h);
    double diag = 1.0 + 4.0 * lam;
    double rhs_diag = 1.0 - 4.0 * lam;
    double inv_diag = 1.0 / diag;
    double one_minus_omega = 1.0 - OMEGA;

    double *u = (double *)calloc((size_t)CELLS, sizeof(double));
    double *rhs = (double *)calloc((size_t)CELLS, sizeof(double));
    if (!u || !rhs) {
        free(u);
        free(rhs);
        return 1;
    }

    double energy0 = init_field(u, h);
    int total_sor_iters = 0;
    for (int step = 0; step < steps; step++) {
        build_cn_rhs(u, rhs, lam, rhs_diag);
        total_sor_iters = total_sor_iters + solve_step_sor(u, rhs, lam, inv_diag, OMEGA, one_minus_omega);
    }

    double final_res = compute_residual_linf(u, rhs, lam, diag);
    HeatSummary s = summarize_field(u, h);
    U64HL energy0_bits = f64_to_u64hl(energy0);
    U64HL energy_bits = f64_to_u64hl(s.energy);

    int64_t e0_e6 = round_i64(energy0 * SCALE_E6);
    int64_t e_e6 = round_i64(s.energy * SCALE_E6);
    int64_t heat_e6 = round_i64(s.heat * SCALE_E6);
    int64_t maxu_e6 = round_i64(s.max_u * SCALE_E6);
    int64_t res_e12 = round_i64(final_res * SCALE_E12);

    printf(
        "bench=sim_heat_2d_crank_nicolson_sor scale=%d n=%d steps=%d sor_iters=%d\n"
        "result energy0_e6=%" PRId64 " energy_e6=%" PRId64 " heat_e6=%" PRId64
        " max_u_e6=%" PRId64 " res_linf_e12=%" PRId64
        " energy0_u64=%08x%08x energy_u64=%08x%08x fnv64=%08x%08x\n",
        scale, (int)GRID_N, steps, total_sor_iters,
        e0_e6, e_e6, heat_e6, maxu_e6, res_e12,
        energy0_bits.hi, energy0_bits.lo,
        energy_bits.hi, energy_bits.lo,
        s.digest.hi, s.digest.lo
    );

    free(u);
    free(rhs);
    return 0;
}
