/*
 * 2D D2Q9 Lattice-Boltzmann Method (LBM) Lid-Driven Cavity CFD Benchmark (C99).
 *
 * Implements:
 *   - Flat SoA double[9 * nx * ny] double-buffered population arrays
 *   - BGK single-relaxation-time collision operator (Re = 100, U_lid = 0.1)
 *   - Push streaming step with half-way bounce-back on stationary walls
 *   - Zou-He moving-lid velocity boundary condition on top wall (y = ny - 1)
 *   - Deterministic macroscopic metrics (kinetic energy, center velocity, max density)
 *     and exact 64-bit FNV-1a checksum over rounded macroscopic (rho, ux, uy) field.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 48
#define GRID_NY 48
#define BASE_STEPS 40

static const double U_LID = 0.1;
static const double REYNOLDS = 100.0;
static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline double feq(double w, double rho, double cu, double u2) {
    return w * rho * (1.0 + 3.0 * cu + 4.5 * cu * cu - 1.5 * u2);
}

static inline void stream_dir(
    double *dst,
    int nx,
    int ny,
    int n,
    int x,
    int y,
    int idx,
    int q,
    int cx,
    int cy,
    int opp,
    double fp
) {
    int tx = x + cx;
    int ty = y + cy;
    int pos = (tx >= 0 && tx < nx && ty >= 0 && ty < ny)
                  ? (q * n + ty * nx + tx)
                  : (opp * n + idx);
    dst[pos] = fp;
}

static void init_lattice(double *f, int n) {
    double w0 = 4.0 / 9.0;
    double w1 = 1.0 / 9.0;
    double w2 = 1.0 / 36.0;
    for (int i = 0; i < n; i++) {
        f[0 * n + i] = w0;
        f[1 * n + i] = w1;
        f[2 * n + i] = w1;
        f[3 * n + i] = w1;
        f[4 * n + i] = w1;
        f[5 * n + i] = w2;
        f[6 * n + i] = w2;
        f[7 * n + i] = w2;
        f[8 * n + i] = w2;
    }
}

static void collide_and_stream(
    const double *src,
    double *dst,
    int nx,
    int ny,
    double omega,
    double om_omega
) {
    int n = nx * ny;
    double w0 = 4.0 / 9.0;
    double w1 = 1.0 / 9.0;
    double w2 = 1.0 / 36.0;

    for (int y = 0; y < ny; y++) {
        for (int x = 0; x < nx; x++) {
            int idx = y * nx + x;
            double f0 = src[0 * n + idx];
            double f1 = src[1 * n + idx];
            double f2 = src[2 * n + idx];
            double f3 = src[3 * n + idx];
            double f4 = src[4 * n + idx];
            double f5 = src[5 * n + idx];
            double f6 = src[6 * n + idx];
            double f7 = src[7 * n + idx];
            double f8 = src[8 * n + idx];

            double rho = f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8;
            double inv_rho = 1.0 / rho;
            double ux = ((f1 + f5 + f8) - (f3 + f6 + f7)) * inv_rho;
            double uy = ((f2 + f5 + f6) - (f4 + f7 + f8)) * inv_rho;
            double u2 = ux * ux + uy * uy;

            double fp0 = f0 * om_omega + feq(w0, rho, 0.0, u2) * omega;
            double fp1 = f1 * om_omega + feq(w1, rho, ux, u2) * omega;
            double fp2 = f2 * om_omega + feq(w1, rho, uy, u2) * omega;
            double fp3 = f3 * om_omega + feq(w1, rho, 0.0 - ux, u2) * omega;
            double fp4 = f4 * om_omega + feq(w1, rho, 0.0 - uy, u2) * omega;
            double fp5 = f5 * om_omega + feq(w2, rho, ux + uy, u2) * omega;
            double fp6 = f6 * om_omega + feq(w2, rho, uy - ux, u2) * omega;
            double fp7 = f7 * om_omega + feq(w2, rho, 0.0 - ux - uy, u2) * omega;
            double fp8 = f8 * om_omega + feq(w2, rho, ux - uy, u2) * omega;

            dst[idx] = fp0;
            stream_dir(dst, nx, ny, n, x, y, idx, 1, 1, 0, 3, fp1);
            stream_dir(dst, nx, ny, n, x, y, idx, 2, 0, 1, 4, fp2);
            stream_dir(dst, nx, ny, n, x, y, idx, 3, -1, 0, 1, fp3);
            stream_dir(dst, nx, ny, n, x, y, idx, 4, 0, -1, 2, fp4);
            stream_dir(dst, nx, ny, n, x, y, idx, 5, 1, 1, 7, fp5);
            stream_dir(dst, nx, ny, n, x, y, idx, 6, -1, 1, 8, fp6);
            stream_dir(dst, nx, ny, n, x, y, idx, 7, -1, -1, 5, fp7);
            stream_dir(dst, nx, ny, n, x, y, idx, 8, 1, -1, 6, fp8);
        }
    }
}

static void apply_zou_he_lid(double *f, int nx, int ny) {
    int n = nx * ny;
    int y = ny - 1;
    for (int x = 1; x < nx - 1; x++) {
        int idx = y * nx + x;
        double f0 = f[0 * n + idx];
        double f1 = f[1 * n + idx];
        double f2 = f[2 * n + idx];
        double f3 = f[3 * n + idx];
        double f5 = f[5 * n + idx];
        double f6 = f[6 * n + idx];

        double rho_w = f0 + f1 + f3 + 2.0 * (f2 + f5 + f6);
        double diff13 = 0.5 * (f1 - f3);
        double ru = 0.5 * rho_w * U_LID;

        f[4 * n + idx] = f2;
        f[7 * n + idx] = f5 + diff13 - ru;
        f[8 * n + idx] = f6 - diff13 + ru;
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int nx = GRID_NX;
    int ny = GRID_NY;
    int n = nx * ny;
    int steps = BASE_STEPS * scale;

    double nu = U_LID * (double)nx / REYNOLDS;
    double tau = 3.0 * nu + 0.5;
    double omega = 1.0 / tau;
    double om_omega = 1.0 - omega;

    double *f_cur = (double *)calloc((size_t)(9 * n), sizeof(double));
    double *f_nxt = (double *)calloc((size_t)(9 * n), sizeof(double));
    if (!f_cur || !f_nxt) {
        free(f_cur);
        free(f_nxt);
        return 1;
    }

    init_lattice(f_cur, n);

    for (int step = 0; step < steps; step++) {
        collide_and_stream(f_cur, f_nxt, nx, ny, omega, om_omega);
        apply_zou_he_lid(f_nxt, nx, ny);
        double *tmp = f_cur;
        f_cur = f_nxt;
        f_nxt = tmp;
    }

    double ke_sum = 0.0;
    double max_rho = 0.0;
    double center_ux = 0.0;
    double center_uy = 0.0;
    int center_idx = (ny / 2) * nx + (nx / 2);
    uint64_t h = FNV64_OFFSET;

    for (int idx = 0; idx < n; idx++) {
        double f0 = f_cur[0 * n + idx];
        double f1 = f_cur[1 * n + idx];
        double f2 = f_cur[2 * n + idx];
        double f3 = f_cur[3 * n + idx];
        double f4 = f_cur[4 * n + idx];
        double f5 = f_cur[5 * n + idx];
        double f6 = f_cur[6 * n + idx];
        double f7 = f_cur[7 * n + idx];
        double f8 = f_cur[8 * n + idx];

        double rho = f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8;
        double inv_rho = 1.0 / rho;
        double ux = ((f1 + f5 + f8) - (f3 + f6 + f7)) * inv_rho;
        double uy = ((f2 + f5 + f6) - (f4 + f7 + f8)) * inv_rho;

        ke_sum += 0.5 * rho * (ux * ux + uy * uy);
        if (rho > max_rho) {
            max_rho = rho;
        }
        if (idx == center_idx) {
            center_ux = ux;
            center_uy = uy;
        }

        h = fnv64_step(h, round_i64(rho * 1.0e6));
        h = fnv64_step(h, round_i64(ux * 1.0e6));
        h = fnv64_step(h, round_i64(uy * 1.0e6));
    }

    printf("bench=fluid_lbm scale=%d nx=%d ny=%d steps=%d\n", scale, nx, ny, steps);
    printf("result ke_e6=%lld center_ux_e6=%lld center_uy_e6=%lld max_rho_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(ke_sum * 1.0e6),
           (long long)round_i64(center_ux * 1.0e6),
           (long long)round_i64(center_uy * 1.0e6),
           (long long)round_i64(max_rho * 1.0e6),
           (unsigned long long)h);

    free(f_cur);
    free(f_nxt);
    return 0;
}
