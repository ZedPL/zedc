/*
 * 2D D2Q9 BGK Lattice-Boltzmann Lid-Driven Cavity CFD Benchmark (C99).
 *
 * Implements:
 *   - 96x96 D2Q9 lattice (flat SoA double[9 * nx * ny] double-buffered arrays)
 *   - BGK single-relaxation-time collision operator (Re = 100, U_lid = 0.1)
 *   - Branchless interior push-streaming + half-way bounce-back boundary walls
 *   - Zou-He moving-lid velocity boundary condition on top wall (y = ny - 1)
 *   - 200 base timesteps (scalable via CLI arg `scale`, e.g. `1` or `8`)
 *   - Deterministic macroscopic diagnostics (kinetic energy, max velocity,
 *     center velocity, total mass, max density) and exact 64-bit FNV-1a
 *     checksum over rounded (rho, ux, uy) fields.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 96
#define GRID_NY 96
#define BASE_STEPS 200

static const double U_LID = 0.1;
static const double REYNOLDS = 100.0;
static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline int round_i64_checked(double x, int64_t *out) {
    if (!isfinite(x)) {
        return 0;
    }
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    if (!isfinite(adj)) {
        return 0;
    }
    *out = (int64_t)adj;
    return 1;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline double feq(double w, double rho, double cu, double u2) {
    return w * rho * (1.0 + 3.0 * cu + 4.5 * cu * cu - 1.5 * u2);
}

static inline void stream_boundary_dir(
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

static inline void collide_cell_interior(
    const double *src,
    double *dst,
    int nx,
    int n,
    int idx,
    double omega,
    double om_omega
) {
    double w0 = 4.0 / 9.0;
    double w1 = 1.0 / 9.0;
    double w2 = 1.0 / 36.0;

    double f0 = src[idx];
    double f1 = src[n + idx];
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
    dst[n + idx + 1] = fp1;
    dst[2 * n + idx + nx] = fp2;
    dst[3 * n + idx - 1] = fp3;
    dst[4 * n + idx - nx] = fp4;
    dst[5 * n + idx + nx + 1] = fp5;
    dst[6 * n + idx + nx - 1] = fp6;
    dst[7 * n + idx - nx - 1] = fp7;
    dst[8 * n + idx - nx + 1] = fp8;
}

static inline void collide_cell_boundary(
    const double *src,
    double *dst,
    int nx,
    int ny,
    int n,
    int x,
    int y,
    double omega,
    double om_omega
) {
    int idx = y * nx + x;
    double w0 = 4.0 / 9.0;
    double w1 = 1.0 / 9.0;
    double w2 = 1.0 / 36.0;

    double f0 = src[idx];
    double f1 = src[n + idx];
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
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 1, 1, 0, 3, fp1);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 2, 0, 1, 4, fp2);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 3, -1, 0, 1, fp3);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 4, 0, -1, 2, fp4);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 5, 1, 1, 7, fp5);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 6, -1, 1, 8, fp6);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 7, -1, -1, 5, fp7);
    stream_boundary_dir(dst, nx, ny, n, x, y, idx, 8, 1, -1, 6, fp8);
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

    for (int y = 1; y < ny - 1; y++) {
        int row = y * nx;
        for (int x = 1; x < nx - 1; x++) {
            collide_cell_interior(src, dst, nx, n, row + x, omega, om_omega);
        }
    }

    for (int x = 0; x < nx; x++) {
        collide_cell_boundary(src, dst, nx, ny, n, x, 0, omega, om_omega);
        collide_cell_boundary(src, dst, nx, ny, n, x, ny - 1, omega, om_omega);
    }

    for (int y = 1; y < ny - 1; y++) {
        collide_cell_boundary(src, dst, nx, ny, n, 0, y, omega, om_omega);
        collide_cell_boundary(src, dst, nx, ny, n, nx - 1, y, omega, om_omega);
    }
}

static void apply_zou_he_lid(double *f, int nx, int ny) {
    int n = nx * ny;
    int y = ny - 1;
    for (int x = 1; x < nx - 1; x++) {
        int idx = y * nx + x;
        double f0 = f[idx];
        double f1 = f[n + idx];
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

static int parse_pos_int(const char *s, int *out) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return 0;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return 0;
        }
    }
    if (acc <= 0) {
        return 0;
    }
    *out = (int)acc;
    return 1;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        if (!parse_pos_int(argv[1], &scale)) {
            fprintf(stderr, "error: invalid scale argument\n");
            return 1;
        }
    }

    int nx = GRID_NX;
    int ny = GRID_NY;
    int steps = BASE_STEPS * scale;
    if (nx < 4 || ny < 4 || steps < 1) {
        fprintf(stderr, "error: invalid grid or step configuration\n");
        return 1;
    }

    int n = nx * ny;
    double nu = U_LID * (double)nx / REYNOLDS;
    double tau = 3.0 * nu + 0.5;
    double omega = 1.0 / tau;
    double om_omega = 1.0 - omega;

    double *f_cur = (double *)calloc((size_t)(9 * n), sizeof(double));
    double *f_nxt = (double *)calloc((size_t)(9 * n), sizeof(double));
    if (!f_cur || !f_nxt) {
        free(f_cur);
        free(f_nxt);
        fprintf(stderr, "error: allocation failed\n");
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
    double max_u2 = 0.0;
    double mass_sum = 0.0;
    double max_rho = 0.0;
    double center_ux = 0.0;
    double center_uy = 0.0;
    int center_idx = (ny / 2) * nx + (nx / 2);
    uint64_t h = FNV64_OFFSET;

    for (int idx = 0; idx < n; idx++) {
        double f0 = f_cur[idx];
        double f1 = f_cur[n + idx];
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
        double u2 = ux * ux + uy * uy;

        ke_sum += 0.5 * rho * u2;
        if (u2 > max_u2) {
            max_u2 = u2;
        }
        mass_sum += rho;
        if (rho > max_rho) {
            max_rho = rho;
        }
        if (idx == center_idx) {
            center_ux = ux;
            center_uy = uy;
        }

        int64_t q_rho = 0;
        int64_t q_ux = 0;
        int64_t q_uy = 0;
        if (!round_i64_checked(rho * 1.0e6, &q_rho) ||
            !round_i64_checked(ux * 1.0e6, &q_ux) ||
            !round_i64_checked(uy * 1.0e6, &q_uy)) {
            free(f_cur);
            free(f_nxt);
            fprintf(stderr, "error: non-finite field value\n");
            return 1;
        }
        h = fnv64_step(h, q_rho);
        h = fnv64_step(h, q_ux);
        h = fnv64_step(h, q_uy);
    }

    int64_t ke_e6 = 0;
    int64_t max_vel_e6 = 0;
    int64_t cux_e6 = 0;
    int64_t cuy_e6 = 0;
    int64_t mass_e6 = 0;
    int64_t mrho_e6 = 0;
    if (!round_i64_checked(ke_sum * 1.0e6, &ke_e6) ||
        !round_i64_checked(sqrt(max_u2) * 1.0e6, &max_vel_e6) ||
        !round_i64_checked(center_ux * 1.0e6, &cux_e6) ||
        !round_i64_checked(center_uy * 1.0e6, &cuy_e6) ||
        !round_i64_checked(mass_sum * 1.0e6, &mass_e6) ||
        !round_i64_checked(max_rho * 1.0e6, &mrho_e6)) {
        free(f_cur);
        free(f_nxt);
        fprintf(stderr, "error: non-finite summary value\n");
        return 1;
    }

    printf("bench=lbm_cfd_2d scale=%d nx=%d ny=%d steps=%d\n", scale, nx, ny, steps);
    printf("result ke_e6=%lld max_vel_e6=%lld center_ux_e6=%lld center_uy_e6=%lld "
           "mass_e6=%lld max_rho_e6=%lld fnv64=%016llx\n",
           (long long)ke_e6,
           (long long)max_vel_e6,
           (long long)cux_e6,
           (long long)cuy_e6,
           (long long)mass_e6,
           (long long)mrho_e6,
           (unsigned long long)h);

    free(f_cur);
    free(f_nxt);
    return 0;
}
