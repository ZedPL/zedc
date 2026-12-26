/*
 * 2D Incompressible Navier-Stokes Chorin Projection + Gauss-Seidel Pressure
 * Poisson Solver Benchmark (Strict C99).
 *
 * Deterministic workload (zero external inputs, strict IEEE-754 f64):
 *   - 96x96 collocated grid (N = 96, CELLS = 9216, h = 1/96, dt = 0.001,
 *     nu = 0.01, Re = 100) for 20 Chorin fractional-step iterations.
 *   - Regularized lid-driven cavity Dirichlet wall BCs:
 *       U_lid(x) = 16 * x^2 * (1 - x)^2 on top boundary (j = N - 1),
 *       no-slip u = v = 0 on bottom, left, and right boundaries.
 *   - Smooth polynomial interior vortex initial velocity field.
 *   - Step 1: Tentative velocity (u*, v*) via blended upwind/central advection
 *     (alpha = 0.5) and 5-point viscous Laplacian diffusion.
 *   - Step 2: Divergence RHS scaled by 1/dt on interior cells.
 *   - Step 3: In-place lexicographic Gauss-Seidel pressure Poisson solver
 *     (150 sweeps per step) with homogeneous Neumann wall BCs and zero-mean
 *     gauge normalization.
 *   - Step 4: Divergence-free velocity projection u = u* - dt * grad(p).
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum over (u, v, p) and
 *     diagnostics (kinetic energy, enstrophy, max divergence).
 *
 * Bit-exact parity with Pure Zed (`sim_navier_stokes_2d_proj.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_N = 96,
    CELLS = GRID_N * GRID_N,
    STEPS = 20,
    GS_ITERS = 150
};

static const double INV_H = 96.0;
static const double INV_2H = 48.0;
static const double H2 = 1.0 / 9216.0;
static const double INV_H2 = 9216.0;
static const double DT = 0.001;
static const double INV_DT = 1000.0;
static const double NU = 0.01;
static const double ALPHA_UP = 0.5;
static const double ONE_MINUS_ALPHA = 0.5;
static const double INV_INTERIOR = 1.0 / (94.0 * 94.0);
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    double *u;
    double *v;
    double *u_star;
    double *v_star;
    double *p;
    double *rhs;
} FluidState;

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static double lid_velocity(int i) {
    double x = (double)i / (double)(GRID_N - 1);
    double xm = 1.0 - x;
    return 16.0 * (x * x) * (xm * xm);
}

static void apply_velocity_bc(double *u, double *v) {
    int top_off = (GRID_N - 1) * GRID_N;
    for (int i = 0; i < GRID_N; i++) {
        u[i] = 0.0;
        v[i] = 0.0;
        u[top_off + i] = lid_velocity(i);
        v[top_off + i] = 0.0;
    }
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        u[row] = 0.0;
        v[row] = 0.0;
        u[row + GRID_N - 1] = 0.0;
        v[row + GRID_N - 1] = 0.0;
    }
}

static void init_fields(FluidState *st) {
    double inv_nm1 = 1.0 / (double)(GRID_N - 1);
    for (int j = 1; j < GRID_N - 1; j++) {
        double y = (double)j * inv_nm1;
        double ym = 1.0 - y;
        double wy = 4.0 * y * ym;
        double dwy = 4.0 * (1.0 - 2.0 * y);
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            double x = (double)i * inv_nm1;
            double xm = 1.0 - x;
            double wx = 4.0 * x * xm;
            double dwx = 4.0 * (1.0 - 2.0 * x);
            st->u[row + i] = 0.25 * wx * dwy;
            st->v[row + i] = -0.25 * dwx * wy;
        }
    }
    apply_velocity_bc(st->u, st->v);
}

static void compute_tentative_velocity(FluidState *st) {
    const double *u = st->u;
    const double *v = st->v;
    double *us = st->u_star;
    double *vs = st->v_star;

    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            int idx = row + i;
            double uc = u[idx];
            double vc = v[idx];
            double ul = u[idx - 1];
            double ur = u[idx + 1];
            double ud = u[idx - GRID_N];
            double uu = u[idx + GRID_N];
            double vl = v[idx - 1];
            double vr = v[idx + 1];
            double vd = v[idx - GRID_N];
            double vu = v[idx + GRID_N];

            double dux_c = (ur - ul) * INV_2H;
            double duy_c = (uu - ud) * INV_2H;
            double dvx_c = (vr - vl) * INV_2H;
            double dvy_c = (vu - vd) * INV_2H;

            double dux_u = uc >= 0.0 ? (uc - ul) * INV_H : (ur - uc) * INV_H;
            double duy_u = vc >= 0.0 ? (uc - ud) * INV_H : (uu - uc) * INV_H;
            double dvx_u = uc >= 0.0 ? (vc - vl) * INV_H : (vr - vc) * INV_H;
            double dvy_u = vc >= 0.0 ? (vc - vd) * INV_H : (vu - vc) * INV_H;

            double adv_u = uc * (ALPHA_UP * dux_u + ONE_MINUS_ALPHA * dux_c)
                           + vc * (ALPHA_UP * duy_u + ONE_MINUS_ALPHA * duy_c);
            double adv_v = uc * (ALPHA_UP * dvx_u + ONE_MINUS_ALPHA * dvx_c)
                           + vc * (ALPHA_UP * dvy_u + ONE_MINUS_ALPHA * dvy_c);

            double lap_u = (ul + ur + ud + uu - 4.0 * uc) * INV_H2;
            double lap_v = (vl + vr + vd + vu - 4.0 * vc) * INV_H2;

            us[idx] = uc + DT * (NU * lap_u - adv_u);
            vs[idx] = vc + DT * (NU * lap_v - adv_v);
        }
    }
    apply_velocity_bc(us, vs);
}

static void compute_divergence_rhs(FluidState *st) {
    const double *us = st->u_star;
    const double *vs = st->v_star;
    double *rhs = st->rhs;

    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            int idx = row + i;
            double dudx = (us[idx + 1] - us[idx - 1]) * INV_2H;
            double dvdy = (vs[idx + GRID_N] - vs[idx - GRID_N]) * INV_2H;
            rhs[idx] = (dudx + dvdy) * INV_DT;
        }
    }
}

static void apply_pressure_bc(double *p) {
    int top_off = (GRID_N - 1) * GRID_N;
    int top_in = (GRID_N - 2) * GRID_N;
    for (int i = 0; i < GRID_N; i++) {
        p[i] = p[GRID_N + i];
        p[top_off + i] = p[top_in + i];
    }
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        p[row] = p[row + 1];
        p[row + GRID_N - 1] = p[row + GRID_N - 2];
    }
}

static void solve_pressure_gauss_seidel(FluidState *st) {
    double *p = st->p;
    const double *rhs = st->rhs;

    for (int iter = 0; iter < GS_ITERS; iter++) {
        for (int j = 1; j < GRID_N - 1; j++) {
            int row = j * GRID_N;
            for (int i = 1; i < GRID_N - 1; i++) {
                int idx = row + i;
                double sum_nb = p[idx - 1] + p[idx + 1] + p[idx - GRID_N] + p[idx + GRID_N];
                p[idx] = 0.25 * (sum_nb - H2 * rhs[idx]);
            }
        }
        apply_pressure_bc(p);
    }

    double p_sum = 0.0;
    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            p_sum = p_sum + p[row + i];
        }
    }
    double p_mean = p_sum * INV_INTERIOR;
    for (int k = 0; k < CELLS; k++) {
        p[k] = p[k] - p_mean;
    }
}

static void project_velocity(FluidState *st) {
    double *u = st->u;
    double *v = st->v;
    const double *us = st->u_star;
    const double *vs = st->v_star;
    const double *p = st->p;

    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            int idx = row + i;
            double dpdx = (p[idx + 1] - p[idx - 1]) * INV_2H;
            double dpdy = (p[idx + GRID_N] - p[idx - GRID_N]) * INV_2H;
            u[idx] = us[idx] - DT * dpdx;
            v[idx] = vs[idx] - DT * dpdy;
        }
    }
    apply_velocity_bc(u, v);
}

int main(void) {
    FluidState st;
    st.u = (double *)calloc((size_t)CELLS, sizeof(double));
    st.v = (double *)calloc((size_t)CELLS, sizeof(double));
    st.u_star = (double *)calloc((size_t)CELLS, sizeof(double));
    st.v_star = (double *)calloc((size_t)CELLS, sizeof(double));
    st.p = (double *)calloc((size_t)CELLS, sizeof(double));
    st.rhs = (double *)calloc((size_t)CELLS, sizeof(double));

    if (!st.u || !st.v || !st.u_star || !st.v_star || !st.p || !st.rhs) {
        return 1;
    }

    init_fields(&st);

    for (int step = 0; step < STEPS; step++) {
        compute_tentative_velocity(&st);
        compute_divergence_rhs(&st);
        solve_pressure_gauss_seidel(&st);
        project_velocity(&st);
    }

    double ke_acc = 0.0;
    double ens_acc = 0.0;
    double max_div = 0.0;
    for (int j = 1; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        for (int i = 1; i < GRID_N - 1; i++) {
            int idx = row + i;
            double uc = st.u[idx];
            double vc = st.v[idx];
            ke_acc = ke_acc + uc * uc + vc * vc;
            double dvdx = (st.v[idx + 1] - st.v[idx - 1]) * INV_2H;
            double dudy = (st.u[idx + GRID_N] - st.u[idx - GRID_N]) * INV_2H;
            double vort = dvdx - dudy;
            ens_acc = ens_acc + vort * vort;
            double div_val = fabs_d(
                (st.u[idx + 1] - st.u[idx - 1]) * INV_2H
                + (st.v[idx + GRID_N] - st.v[idx - GRID_N]) * INV_2H
            );
            if (div_val > max_div) {
                max_div = div_val;
            }
        }
    }

    double ke = 0.5 * H2 * ke_acc;
    double ens = 0.5 * H2 * ens_acc;

    uint64_t fnv = FNV64_OFFSET;
    fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(ke));
    fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(ens));
    fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(max_div));
    fnv = fnv64_f64_slice(fnv, st.u, CELLS);
    fnv = fnv64_f64_slice(fnv, st.v, CELLS);
    fnv = fnv64_f64_slice(fnv, st.p, CELLS);

    printf("sim_navier_stokes_2d_proj grid=%dx%d steps=%d gs_iters=%d "
           "ke_bits=%016llx ens_bits=%016llx max_div_bits=%016llx "
           "checksum=%016llx\n",
           GRID_N, GRID_N, STEPS, GS_ITERS,
           (unsigned long long)f64_to_u64_bits(ke),
           (unsigned long long)f64_to_u64_bits(ens),
           (unsigned long long)f64_to_u64_bits(max_div),
           (unsigned long long)fnv);

    free(st.u);
    free(st.v);
    free(st.u_star);
    free(st.v_star);
    free(st.p);
    free(st.rhs);
    return 0;
}
