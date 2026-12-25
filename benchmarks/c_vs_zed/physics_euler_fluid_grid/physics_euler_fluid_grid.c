/* 2D Incompressible Euler / Stam Stable-Fluids Grid Solver Benchmark (C99). */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 64
#define STRIDE (GRID_N + 2)
#define CELLS (STRIDE * STRIDE)
#define BASE_STEPS 12
#define GS_ITERS 20

static const double DT = 0.025;
static const double H_CELL = 1.0 / 64.0;
static const double INV_2H = 0.5 * 64.0;
static const double VORT_EPS = 2.5;
static const double VORT_TINY = 1.0e-12;

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline double dabs(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static uint64_t fnv_fold_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void fmt_fixed6(double v, char *buf, size_t n) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(buf, n, "0.000000");
        return;
    }
    int neg = q < 0;
    uint64_t aq = neg ? (uint64_t)(0 - q) : (uint64_t)q;
    snprintf(buf, n, "%s%llu.%06llu",
             neg ? "-" : "",
             (unsigned long long)(aq / 1000000ULL),
             (unsigned long long)(aq % 1000000ULL));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        int d = *p - '0';
        if (acc > 1000000 || acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return (acc > 0) ? acc : def_val;
}

static void set_bnd(int b, double *x) {
    for (int k = 1; k <= GRID_N; k++) {
        int row = k * STRIDE;
        x[row] = (b == 1) ? (0.0 - x[row + 1]) : x[row + 1];
        x[row + GRID_N + 1] = (b == 1) ? (0.0 - x[row + GRID_N]) : x[row + GRID_N];
        x[k] = (b == 2) ? (0.0 - x[STRIDE + k]) : x[STRIDE + k];
        x[(GRID_N + 1) * STRIDE + k] =
            (b == 2) ? (0.0 - x[GRID_N * STRIDE + k]) : x[GRID_N * STRIDE + k];
    }
    x[0] = 0.5 * (x[1] + x[STRIDE]);
    x[GRID_N + 1] = 0.5 * (x[GRID_N] + x[STRIDE + GRID_N + 1]);
    x[(GRID_N + 1) * STRIDE] = 0.5 * (x[GRID_N * STRIDE] + x[(GRID_N + 1) * STRIDE + 1]);
    x[(GRID_N + 1) * STRIDE + GRID_N + 1] =
        0.5 * (x[GRID_N * STRIDE + GRID_N + 1] + x[(GRID_N + 1) * STRIDE + GRID_N]);
}

static void add_forcing(double *u, double *v, int step) {
    double phase = (double)((step % 16) - 8) * 0.125;
    double du_jet = DT * 4.0;
    double dv_jet = DT * (0.6 * phase);
    for (int j = 22; j <= 28; j++) {
        int row = j * STRIDE;
        for (int i = 8; i <= 16; i++) {
            u[row + i] = u[row + i] + du_jet;
            v[row + i] = v[row + i] + dv_jet;
        }
    }
    for (int j = 37; j <= 43; j++) {
        int row = j * STRIDE;
        for (int i = 49; i <= 57; i++) {
            u[row + i] = u[row + i] - du_jet;
            v[row + i] = v[row + i] - dv_jet;
        }
    }
    if (step < 6) {
        for (int j = 29; j <= 36; j++) {
            int row = j * STRIDE;
            double dy = (double)j - 32.5;
            for (int i = 29; i <= 36; i++) {
                double dx = (double)i - 32.5;
                u[row + i] = u[row + i] + DT * (-0.35 * dy);
                v[row + i] = v[row + i] + DT * (0.35 * dx);
            }
        }
    }
}

static void vorticity_confinement(double *u, double *v, double *curl, double *absc) {
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double dv_dx = (v[idx + 1] - v[idx - 1]) * INV_2H;
            double du_dy = (u[idx + STRIDE] - u[idx - STRIDE]) * INV_2H;
            double w = dv_dx - du_dy;
            curl[idx] = w;
            absc[idx] = dabs(w);
        }
    }
    double coeff = DT * VORT_EPS * H_CELL;
    for (int j = 2; j <= GRID_N - 1; j++) {
        int row = j * STRIDE;
        for (int i = 2; i <= GRID_N - 1; i++) {
            int idx = row + i;
            double nx = (absc[idx + 1] - absc[idx - 1]) * INV_2H;
            double ny = (absc[idx + STRIDE] - absc[idx - STRIDE]) * INV_2H;
            double mag = sqrt(nx * nx + ny * ny) + VORT_TINY;
            double sf = coeff / mag;
            double w = curl[idx];
            u[idx] = u[idx] + sf * (ny * w);
            v[idx] = v[idx] - sf * (nx * w);
        }
    }
    set_bnd(1, u);
    set_bnd(2, v);
}

static void advect(int b, double *dst, const double *src, const double *ux, const double *uy) {
    double dt0 = DT * (double)GRID_N;
    double lim = (double)GRID_N + 0.5;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double x = (double)i - dt0 * ux[idx];
            double y = (double)j - dt0 * uy[idx];
            if (x < 0.5) x = 0.5;
            if (x > lim) x = lim;
            if (y < 0.5) y = 0.5;
            if (y > lim) y = lim;
            int i0 = (int)x;
            int i1 = i0 + 1;
            int j0 = (int)y;
            int j1 = j0 + 1;
            double s1 = x - (double)i0;
            double s0 = 1.0 - s1;
            double t1 = y - (double)j0;
            double t0 = 1.0 - t1;
            int r0 = j0 * STRIDE;
            int r1 = j1 * STRIDE;
            double v0 = t0 * src[r0 + i0] + t1 * src[r1 + i0];
            double v1 = t0 * src[r0 + i1] + t1 * src[r1 + i1];
            dst[idx] = s0 * v0 + s1 * v1;
        }
    }
    set_bnd(b, dst);
}

static void project(double *u, double *v, double *p, double *div) {
    double neg_half_h = 0.0 - 0.5 * H_CELL;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            div[idx] = neg_half_h * ((u[idx + 1] - u[idx - 1]) +
                                     (v[idx + STRIDE] - v[idx - STRIDE]));
            p[idx] = 0.0;
        }
    }
    set_bnd(0, div);
    set_bnd(0, p);
    for (int it = 0; it < GS_ITERS; it++) {
        for (int j = 1; j <= GRID_N; j++) {
            int row = j * STRIDE;
            for (int i = 1; i <= GRID_N; i++) {
                int idx = row + i;
                p[idx] = (div[idx] + p[idx - 1] + p[idx + 1] +
                          p[idx - STRIDE] + p[idx + STRIDE]) * 0.25;
            }
        }
        set_bnd(0, p);
    }
    double half_n = 0.5 * (double)GRID_N;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            u[idx] = u[idx] - half_n * (p[idx + 1] - p[idx - 1]);
            v[idx] = v[idx] - half_n * (p[idx + STRIDE] - p[idx - STRIDE]);
        }
    }
    set_bnd(1, u);
    set_bnd(2, v);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *u = (double *)calloc(CELLS, sizeof(double));
    double *v = (double *)calloc(CELLS, sizeof(double));
    double *u0 = (double *)calloc(CELLS, sizeof(double));
    double *v0 = (double *)calloc(CELLS, sizeof(double));
    double *p = (double *)calloc(CELLS, sizeof(double));
    double *div = (double *)calloc(CELLS, sizeof(double));
    double *curl = (double *)calloc(CELLS, sizeof(double));
    double *absc = (double *)calloc(CELLS, sizeof(double));

    for (int s = 0; s < steps; s++) {
        add_forcing(u, v, s);
        vorticity_confinement(u, v, curl, absc);
        double *tu = u0; u0 = u; u = tu;
        double *tv = v0; v0 = v; v = tv;
        advect(1, u, u0, u0, v0);
        advect(2, v, v0, u0, v0);
        project(u, v, p, div);
    }

    double sum_vort = 0.0;
    double sum_v2 = 0.0;
    double max_div = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int j = 1; j <= GRID_N; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= GRID_N; i++) {
            int idx = row + i;
            double ui = u[idx];
            double vi = v[idx];
            double w = ((v[idx + 1] - v[idx - 1]) - (u[idx + STRIDE] - u[idx - STRIDE])) * INV_2H;
            double d = dabs(((u[idx + 1] - u[idx - 1]) + (v[idx + STRIDE] - v[idx - STRIDE])) * INV_2H);
            sum_vort = sum_vort + dabs(w);
            sum_v2 = sum_v2 + (ui * ui + vi * vi);
            if (d > max_div) max_div = d;
            h = fnv_fold_i64(h, round_i64(ui * 1000000.0));
            h = fnv_fold_i64(h, round_i64(vi * 1000000.0));
        }
    }

    double total_vort = sum_vort * (H_CELL * H_CELL);
    double kinetic_energy = 0.5 * sum_v2 * (H_CELL * H_CELL);

    char tv_buf[64], ke_buf[64], md_buf[64];
    fmt_fixed6(total_vort, tv_buf, sizeof(tv_buf));
    fmt_fixed6(kinetic_energy, ke_buf, sizeof(ke_buf));
    fmt_fixed6(max_div, md_buf, sizeof(md_buf));

    printf("physics_euler_fluid_grid scale=%d n=%d steps=%d gs_iters=%d\n",
           scale, GRID_N, steps, GS_ITERS);
    printf("result total_vort=%s kinetic_energy=%s max_div=%s fnv64=%016llx\n",
           tv_buf, ke_buf, md_buf, (unsigned long long)h);

    free(u); free(v); free(u0); free(v0);
    free(p); free(div); free(curl); free(absc);
    return 0;
}
