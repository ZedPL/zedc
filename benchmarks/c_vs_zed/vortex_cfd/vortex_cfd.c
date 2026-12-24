/*
 * 2D Incompressible Navier-Stokes Chorin Projection Fluid Solver (C99 Reference).
 *
 * Simulates an algebraic 3-vortex system on a periodic 32x32 MAC staggered
 * velocity/pressure grid using semi-Lagrangian advection with explicit viscous
 * diffusion, a 12-iteration Jacobi pressure Poisson solver, divergence-free
 * velocity projection, and vorticity/enstrophy diagnostics over N*12 timesteps
 * (1x: N=1 -> 12 steps, 8x: N=8 -> 96 steps). Uses strict IEEE-754 arithmetic
 * (-ffp-contract=off), zero libm trig, and 64-bit FNV-1a verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int GRID_N = 32;
static const int GRID_MASK = 31;
static const int GRID_CELLS = 1024;
static const int BASE_STEPS = 12;
static const int JACOBI_ITERS = 12;
static const int MAX_SCALE = 1000000;

static const double DX = 1.0 / 32.0;
static const double INV_DX = 32.0;
static const double DT_INV_DX = 0.01 * 32.0;
static const double DX_INV_DT = (1.0 / 32.0) / 0.01;
static const double VISC_COEFF = 0.0005 * 0.01 * 32.0 * 32.0;
static const double HALF_DX2 = 0.5 * (1.0 / 32.0) * (1.0 / 32.0);
static const double SCALE_E6 = 1.0e6;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int floor_int(double x) {
    int k = (int)x;
    return ((double)k > x) ? (k - 1) : k;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline double abs_f64(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static inline double wrap_delta(double d) {
    if (d > 0.5) {
        return d - 1.0;
    }
    if (d < -0.5) {
        return d + 1.0;
    }
    return d;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline double sample_bilinear(const double *field, double xb, double yb) {
    int ix = floor_int(xb);
    int iy = floor_int(yb);
    double fx = xb - (double)ix;
    double fy = yb - (double)iy;
    int x0 = ix & GRID_MASK;
    int x1 = (x0 + 1) & GRID_MASK;
    int y0 = iy & GRID_MASK;
    int y1 = (y0 + 1) & GRID_MASK;
    int r0 = y0 * GRID_N;
    int r1 = y1 * GRID_N;
    double c00 = field[r0 + x0];
    double c10 = field[r0 + x1];
    double c01 = field[r1 + x0];
    double c11 = field[r1 + x1];
    double top = c00 + fx * (c10 - c00);
    double bot = c01 + fx * (c11 - c01);
    return top + fy * (bot - top);
}

static double vortex_u_at(double x, double y) {
    double rc2 = 0.015;
    double dx1 = wrap_delta(x - 0.35);
    double dy1 = wrap_delta(y - 0.50);
    double u1 = (0.0 - 0.25 * dy1) / (dx1 * dx1 + dy1 * dy1 + rc2);

    double dx2 = wrap_delta(x - 0.65);
    double dy2 = wrap_delta(y - 0.50);
    double u2 = (0.0 - 0.22 * dy2) / (dx2 * dx2 + dy2 * dy2 + rc2);

    double dx3 = wrap_delta(x - 0.50);
    double dy3 = wrap_delta(y - 0.25);
    double u3 = (0.18 * dy3) / (dx3 * dx3 + dy3 * dy3 + rc2);
    return u1 + u2 + u3;
}

static double vortex_v_at(double x, double y) {
    double rc2 = 0.015;
    double dx1 = wrap_delta(x - 0.35);
    double dy1 = wrap_delta(y - 0.50);
    double v1 = (0.25 * dx1) / (dx1 * dx1 + dy1 * dy1 + rc2);

    double dx2 = wrap_delta(x - 0.65);
    double dy2 = wrap_delta(y - 0.50);
    double v2 = (0.22 * dx2) / (dx2 * dx2 + dy2 * dy2 + rc2);

    double dx3 = wrap_delta(x - 0.50);
    double dy3 = wrap_delta(y - 0.25);
    double v3 = (0.0 - 0.18 * dx3) / (dx3 * dx3 + dy3 * dy3 + rc2);
    return v1 + v2 + v3;
}

static void init_fields(double *u, double *v, double *p) {
    for (int j = 0; j < GRID_N; j++) {
        double y_u = ((double)j + 0.5) * DX;
        double y_v = (double)j * DX;
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            double x_u = (double)i * DX;
            double x_v = ((double)i + 0.5) * DX;
            u[row + i] = vortex_u_at(x_u, y_u);
            v[row + i] = vortex_v_at(x_v, y_v);
            p[row + i] = 0.0;
        }
    }
}

static void advect_u(const double *u, const double *v, double *u_out) {
    for (int j = 0; j < GRID_N; j++) {
        int jp = (j + 1) & GRID_MASK;
        int jm = (j - 1) & GRID_MASK;
        int row = j * GRID_N;
        int row_p = jp * GRID_N;
        int row_m = jm * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int ip = (i + 1) & GRID_MASK;
            int im = (i - 1) & GRID_MASK;
            double uc = u[row + i];
            double vc = 0.25 * (v[row + i] + v[row + im] + v[row_p + i] + v[row_p + im]);
            double xb = (double)i - DT_INV_DX * uc;
            double yb = (double)j - DT_INV_DX * vc;
            double adv = sample_bilinear(u, xb, yb);
            double lap = u[row + ip] + u[row + im] + u[row_p + i] + u[row_m + i] - 4.0 * uc;
            u_out[row + i] = adv + VISC_COEFF * lap;
        }
    }
}

static void advect_v(const double *u, const double *v, double *v_out) {
    for (int j = 0; j < GRID_N; j++) {
        int jp = (j + 1) & GRID_MASK;
        int jm = (j - 1) & GRID_MASK;
        int row = j * GRID_N;
        int row_p = jp * GRID_N;
        int row_m = jm * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int ip = (i + 1) & GRID_MASK;
            int im = (i - 1) & GRID_MASK;
            double vc = v[row + i];
            double uc = 0.25 * (u[row + i] + u[row + ip] + u[row_m + i] + u[row_m + ip]);
            double xb = (double)i - DT_INV_DX * uc;
            double yb = (double)j - DT_INV_DX * vc;
            double adv = sample_bilinear(v, xb, yb);
            double lap = v[row + ip] + v[row + im] + v[row_p + i] + v[row_m + i] - 4.0 * vc;
            v_out[row + i] = adv + VISC_COEFF * lap;
        }
    }
}

static void compute_rhs(const double *u, const double *v, double *rhs) {
    for (int j = 0; j < GRID_N; j++) {
        int jp = (j + 1) & GRID_MASK;
        int row = j * GRID_N;
        int row_p = jp * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int ip = (i + 1) & GRID_MASK;
            double du = u[row + ip] - u[row + i];
            double dv = v[row_p + i] - v[row + i];
            rhs[row + i] = DX_INV_DT * (du + dv);
        }
    }
}

static void jacobi_step(const double *p, const double *rhs, double *p_out) {
    for (int j = 0; j < GRID_N; j++) {
        int jp = (j + 1) & GRID_MASK;
        int jm = (j - 1) & GRID_MASK;
        int row = j * GRID_N;
        int row_p = jp * GRID_N;
        int row_m = jm * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int ip = (i + 1) & GRID_MASK;
            int im = (i - 1) & GRID_MASK;
            double sum = p[row + ip] + p[row + im] + p[row_p + i] + p[row_m + i] - rhs[row + i];
            p_out[row + i] = 0.25 * sum;
        }
    }
}

static void project_u(const double *u_in, const double *p, double *u_out) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int im = (i - 1) & GRID_MASK;
            u_out[row + i] = u_in[row + i] - DT_INV_DX * (p[row + i] - p[row + im]);
        }
    }
}

static void project_v(const double *v_in, const double *p, double *v_out) {
    for (int j = 0; j < GRID_N; j++) {
        int jm = (j - 1) & GRID_MASK;
        int row = j * GRID_N;
        int row_m = jm * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            v_out[row + i] = v_in[row + i] - DT_INV_DX * (p[row + i] - p[row_m + i]);
        }
    }
}

typedef struct {
    double ke;
    double enstrophy;
    double max_vort;
    double max_div;
    uint64_t digest;
} CfdSummary;

static CfdSummary summarize_flow(const double *u, const double *v, const double *p) {
    double ke_sum = 0.0;
    double ens_sum = 0.0;
    double max_vort = 0.0;
    double max_div = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int j = 0; j < GRID_N; j++) {
        int jp = (j + 1) & GRID_MASK;
        int jm = (j - 1) & GRID_MASK;
        int row = j * GRID_N;
        int row_p = jp * GRID_N;
        int row_m = jm * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int ip = (i + 1) & GRID_MASK;
            int im = (i - 1) & GRID_MASK;
            int idx = row + i;
            double uc = u[idx];
            double vc = v[idx];
            double pc = p[idx];
            ke_sum += uc * uc + vc * vc;

            double vort = (vc - v[row + im] - (uc - u[row_m + i])) * INV_DX;
            double av = abs_f64(vort);
            if (av > max_vort) {
                max_vort = av;
            }
            ens_sum += vort * vort;

            double div = ((u[row + ip] - uc) + (v[row_p + i] - vc)) * INV_DX;
            double ad = abs_f64(div);
            if (ad > max_div) {
                max_div = ad;
            }

            h = fnv64_step(h, round_i64(uc * SCALE_E6));
            h = fnv64_step(h, round_i64(vc * SCALE_E6));
            h = fnv64_step(h, round_i64(pc * SCALE_E6));
            h = fnv64_step(h, round_i64(vort * SCALE_E6));
        }
    }

    CfdSummary sm;
    sm.ke = HALF_DX2 * ke_sum;
    sm.enstrophy = HALF_DX2 * ens_sum;
    sm.max_vort = max_vort;
    sm.max_div = max_div;
    sm.digest = h;
    return sm;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > MAX_SCALE) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *u = (double *)malloc((size_t)GRID_CELLS * sizeof(double));
    double *v = (double *)malloc((size_t)GRID_CELLS * sizeof(double));
    double *u_tmp = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *v_tmp = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *p = (double *)malloc((size_t)GRID_CELLS * sizeof(double));
    double *p_tmp = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *rhs = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    if (!u || !v || !u_tmp || !v_tmp || !p || !p_tmp || !rhs) {
        free(u);
        free(v);
        free(u_tmp);
        free(v_tmp);
        free(p);
        free(p_tmp);
        free(rhs);
        return 1;
    }

    init_fields(u, v, p);

    for (int step = 0; step < steps; step++) {
        advect_u(u, v, u_tmp);
        advect_v(u, v, v_tmp);
        compute_rhs(u_tmp, v_tmp, rhs);
        for (int it = 0; it < JACOBI_ITERS; it++) {
            jacobi_step(p, rhs, p_tmp);
            double *sw = p;
            p = p_tmp;
            p_tmp = sw;
        }
        project_u(u_tmp, p, u);
        project_v(v_tmp, p, v);
    }

    CfdSummary sm = summarize_flow(u, v, p);
    free(u);
    free(v);
    free(u_tmp);
    free(v_tmp);
    free(p);
    free(p_tmp);
    free(rhs);

    printf("vortex_cfd scale=%d nx=%d ny=%d steps=%d jacobi=%d\n",
           scale, GRID_N, GRID_N, steps, JACOBI_ITERS);
    printf("result ke_e6=%lld enstrophy_e6=%lld max_vort_e6=%lld max_div_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(sm.ke * SCALE_E6),
           (long long)round_i64(sm.enstrophy * SCALE_E6),
           (long long)round_i64(sm.max_vort * SCALE_E6),
           (long long)round_i64(sm.max_div * SCALE_E6),
           (unsigned long long)sm.digest);
    return 0;
}
