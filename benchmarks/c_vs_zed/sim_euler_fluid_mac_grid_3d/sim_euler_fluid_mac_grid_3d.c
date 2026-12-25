/*
 * 3D MAC-Grid Eulerian Incompressible Fluid Solver Benchmark (C99).
 *
 * Solves `6 * scale` steps on a 20x20x20 staggered Marker-and-Cell (MAC) grid using
 * deterministic 3D opposing-jet swirl forcing, semi-Lagrangian trilinear advection,
 * and 20-iteration in-place Gauss-Seidel pressure projection with Neumann wall BCs.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_N = 20,
    GRID_N1 = 21,
    GRID_N2 = 400,
    CELLS = 8000,
    FACE_LEN = 8400,
    BASE_STEPS = 6,
    GS_ITERS = 20
};

static const double DT = 0.025;
static const double H_CELL = 1.0 / 20.0;
static const double DT_INV_H = 0.025 * 20.0;

static inline int idx_c(int i, int j, int k) {
    return (k * GRID_N + j) * GRID_N + i;
}

static inline int idx_u(int i, int j, int k) {
    return (k * GRID_N + j) * GRID_N1 + i;
}

static inline int idx_v(int i, int j, int k) {
    return (k * GRID_N1 + j) * GRID_N + i;
}

static inline int idx_w(int i, int j, int k) {
    return (k * GRID_N + j) * GRID_N + i;
}

static inline double dabs(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline double dclamp(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int64_t round_i64(double x) {
    double adj = x >= 0.0 ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv_fold_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        h = (h ^ b) * 1099511628211ULL;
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
    int64_t aq = neg ? -q : q;
    snprintf(buf, n, "%s%lld.%06lld",
             neg ? "-" : "",
             (long long)(aq / 1000000),
             (long long)(aq % 1000000));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static void add_forcing(double *u, double *v, double *w, int step) {
    double phase = (double)((step % 16) - 8) * 0.125;
    double du1 = DT * 4.5;
    double du2 = DT * 3.8;
    double dv2 = DT * (0.7 * phase);
    double dw2 = DT * (0.8 * phase);
    for (int k = 7; k < 13; k++) {
        for (int j = 7; j < 13; j++) {
            double dv1 = DT * (0.9 * phase + 0.35 * (double)(k - 10));
            double dw1 = DT * (0.35 * (double)(10 - j) - 0.6 * phase);
            for (int i = 3; i < 7; i++) {
                int ui = idx_u(i, j, k);
                int vi = idx_v(i, j, k);
                int wi = idx_w(i, j, k);
                u[ui] = u[ui] + du1;
                v[vi] = v[vi] + dv1;
                w[wi] = w[wi] + dw1;
            }
        }
    }
    for (int k = 8; k < 14; k++) {
        for (int j = 8; j < 14; j++) {
            for (int i = 13; i < 17; i++) {
                int ui = idx_u(i, j, k);
                int vi = idx_v(i, j, k);
                int wi = idx_w(i, j, k);
                u[ui] = u[ui] - du2;
                v[vi] = v[vi] - dv2;
                w[wi] = w[wi] + dw2;
            }
        }
    }
}

static double trilinear(const double *f, double sx, double sy, double sz, int nx, int ny, int nz) {
    double x = dclamp(sx, 0.0, (double)(nx - 1) - 1.0e-6);
    double y = dclamp(sy, 0.0, (double)(ny - 1) - 1.0e-6);
    double z = dclamp(sz, 0.0, (double)(nz - 1) - 1.0e-6);
    int i0 = (int)x;
    int j0 = (int)y;
    int k0 = (int)z;
    double tx = x - (double)i0;
    double ty = y - (double)j0;
    double tz = z - (double)k0;
    double ox = 1.0 - tx;
    double oy = 1.0 - ty;
    double oz = 1.0 - tz;
    int stride_z = nx * ny;
    int b0 = (k0 * ny + j0) * nx + i0;
    int b1 = b0 + nx;
    int b2 = b0 + stride_z;
    int b3 = b2 + nx;
    double c00 = ox * f[b0] + tx * f[b0 + 1];
    double c10 = ox * f[b1] + tx * f[b1 + 1];
    double c01 = ox * f[b2] + tx * f[b2 + 1];
    double c11 = ox * f[b3] + tx * f[b3 + 1];
    double c0 = oy * c00 + ty * c10;
    double c1 = oy * c01 + ty * c11;
    return oz * c0 + tz * c1;
}

static void advect_u(const double *u0, const double *v0, const double *w0, double *dst) {
    for (int k = 0; k < GRID_N; k++) {
        for (int j = 0; j < GRID_N; j++) {
            for (int i = 1; i < GRID_N; i++) {
                int ui = idx_u(i, j, k);
                double ux = u0[ui];
                double uy = 0.25 * (
                    (v0[idx_v(i - 1, j, k)] + v0[idx_v(i, j, k)])
                    + (v0[idx_v(i - 1, j + 1, k)] + v0[idx_v(i, j + 1, k)])
                );
                double uz = 0.25 * (
                    (w0[idx_w(i - 1, j, k)] + w0[idx_w(i, j, k)])
                    + (w0[idx_w(i - 1, j, k + 1)] + w0[idx_w(i, j, k + 1)])
                );
                double bx = (double)i - DT_INV_H * ux;
                double by = (double)j - DT_INV_H * uy;
                double bz = (double)k - DT_INV_H * uz;
                dst[ui] = trilinear(u0, bx, by, bz, GRID_N1, GRID_N, GRID_N);
            }
        }
    }
}

static void advect_v(const double *u0, const double *v0, const double *w0, double *dst) {
    for (int k = 0; k < GRID_N; k++) {
        for (int j = 1; j < GRID_N; j++) {
            for (int i = 0; i < GRID_N; i++) {
                int vi = idx_v(i, j, k);
                double ux = 0.25 * (
                    (u0[idx_u(i, j - 1, k)] + u0[idx_u(i + 1, j - 1, k)])
                    + (u0[idx_u(i, j, k)] + u0[idx_u(i + 1, j, k)])
                );
                double uy = v0[vi];
                double uz = 0.25 * (
                    (w0[idx_w(i, j - 1, k)] + w0[idx_w(i, j, k)])
                    + (w0[idx_w(i, j - 1, k + 1)] + w0[idx_w(i, j, k + 1)])
                );
                double bx = (double)i - DT_INV_H * ux;
                double by = (double)j - DT_INV_H * uy;
                double bz = (double)k - DT_INV_H * uz;
                dst[vi] = trilinear(v0, bx, by, bz, GRID_N, GRID_N1, GRID_N);
            }
        }
    }
}

static void advect_w(const double *u0, const double *v0, const double *w0, double *dst) {
    for (int k = 1; k < GRID_N; k++) {
        for (int j = 0; j < GRID_N; j++) {
            for (int i = 0; i < GRID_N; i++) {
                int wi = idx_w(i, j, k);
                double ux = 0.25 * (
                    (u0[idx_u(i, j, k - 1)] + u0[idx_u(i + 1, j, k - 1)])
                    + (u0[idx_u(i, j, k)] + u0[idx_u(i + 1, j, k)])
                );
                double uy = 0.25 * (
                    (v0[idx_v(i, j, k - 1)] + v0[idx_v(i, j + 1, k - 1)])
                    + (v0[idx_v(i, j, k)] + v0[idx_v(i, j + 1, k)])
                );
                double uz = w0[wi];
                double bx = (double)i - DT_INV_H * ux;
                double by = (double)j - DT_INV_H * uy;
                double bz = (double)k - DT_INV_H * uz;
                dst[wi] = trilinear(w0, bx, by, bz, GRID_N, GRID_N, GRID_N1);
            }
        }
    }
}

static void project(double *u, double *v, double *w, double *p, double *divf) {
    for (int k = 0; k < GRID_N; k++) {
        for (int j = 0; j < GRID_N; j++) {
            for (int i = 0; i < GRID_N; i++) {
                int ci = idx_c(i, j, k);
                double du = u[idx_u(i + 1, j, k)] - u[idx_u(i, j, k)];
                double dv = v[idx_v(i, j + 1, k)] - v[idx_v(i, j, k)];
                double dw = w[idx_w(i, j, k + 1)] - w[idx_w(i, j, k)];
                divf[ci] = (du + dv) + dw;
                p[ci] = 0.0;
            }
        }
    }
    for (int it = 0; it < GS_ITERS; it++) {
        for (int k = 0; k < GRID_N; k++) {
            for (int j = 0; j < GRID_N; j++) {
                for (int i = 0; i < GRID_N; i++) {
                    int ci = idx_c(i, j, k);
                    double sx = (i > 0 ? p[ci - 1] : 0.0) + (i + 1 < GRID_N ? p[ci + 1] : 0.0);
                    double sy = (j > 0 ? p[ci - GRID_N] : 0.0) + (j + 1 < GRID_N ? p[ci + GRID_N] : 0.0);
                    double sz = (k > 0 ? p[ci - GRID_N2] : 0.0) + (k + 1 < GRID_N ? p[ci + GRID_N2] : 0.0);
                    int cnt = (i > 0 ? 1 : 0) + (i + 1 < GRID_N ? 1 : 0)
                        + (j > 0 ? 1 : 0) + (j + 1 < GRID_N ? 1 : 0)
                        + (k > 0 ? 1 : 0) + (k + 1 < GRID_N ? 1 : 0);
                    p[ci] = (((sx + sy) + sz) - divf[ci]) / (double)cnt;
                }
            }
        }
    }
    for (int k = 0; k < GRID_N; k++) {
        for (int j = 0; j < GRID_N; j++) {
            for (int i = 1; i < GRID_N; i++) {
                int ui = idx_u(i, j, k);
                u[ui] = u[ui] - (p[idx_c(i, j, k)] - p[idx_c(i - 1, j, k)]);
            }
        }
    }
    for (int k = 0; k < GRID_N; k++) {
        for (int j = 1; j < GRID_N; j++) {
            for (int i = 0; i < GRID_N; i++) {
                int vi = idx_v(i, j, k);
                v[vi] = v[vi] - (p[idx_c(i, j, k)] - p[idx_c(i, j - 1, k)]);
            }
        }
    }
    for (int k = 1; k < GRID_N; k++) {
        for (int j = 0; j < GRID_N; j++) {
            for (int i = 0; i < GRID_N; i++) {
                int wi = idx_w(i, j, k);
                w[wi] = w[wi] - (p[idx_c(i, j, k)] - p[idx_c(i, j, k - 1)]);
            }
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *u = (double *)calloc(FACE_LEN, sizeof(double));
    double *v = (double *)calloc(FACE_LEN, sizeof(double));
    double *w = (double *)calloc(FACE_LEN, sizeof(double));
    double *u0 = (double *)calloc(FACE_LEN, sizeof(double));
    double *v0 = (double *)calloc(FACE_LEN, sizeof(double));
    double *w0 = (double *)calloc(FACE_LEN, sizeof(double));
    double *p = (double *)calloc(CELLS, sizeof(double));
    double *divf = (double *)calloc(CELLS, sizeof(double));

    for (int s = 0; s < steps; s++) {
        add_forcing(u, v, w, s);
        double *tu = u0; u0 = u; u = tu;
        double *tv = v0; v0 = v; v = tv;
        double *tw = w0; w0 = w; w = tw;
        advect_u(u0, v0, w0, u);
        advect_v(u0, v0, w0, v);
        advect_w(u0, v0, w0, w);
        project(u, v, w, p, divf);
    }

    double sum_ke = 0.0;
    double max_div = 0.0;
    double sum_p = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int k = 0; k < GRID_N; k++) {
        for (int j = 0; j < GRID_N; j++) {
            for (int i = 0; i < GRID_N; i++) {
                int ci = idx_c(i, j, k);
                double uc = 0.5 * (u[idx_u(i, j, k)] + u[idx_u(i + 1, j, k)]);
                double vc = 0.5 * (v[idx_v(i, j, k)] + v[idx_v(i, j + 1, k)]);
                double wc = 0.5 * (w[idx_w(i, j, k)] + w[idx_w(i, j, k + 1)]);
                double du = u[idx_u(i + 1, j, k)] - u[idx_u(i, j, k)];
                double dv = v[idx_v(i, j + 1, k)] - v[idx_v(i, j, k)];
                double dw = w[idx_w(i, j, k + 1)] - w[idx_w(i, j, k)];
                double d = dabs(((du + dv) + dw) * (double)GRID_N);
                double pi = p[ci];
                sum_ke = sum_ke + ((uc * uc + vc * vc) + wc * wc);
                if (d > max_div) max_div = d;
                sum_p = sum_p + dabs(pi);
                h = fnv_fold_i64(h, round_i64(uc * 1000000.0));
                h = fnv_fold_i64(h, round_i64(vc * 1000000.0));
                h = fnv_fold_i64(h, round_i64(wc * 1000000.0));
                h = fnv_fold_i64(h, round_i64(pi * 1000000.0));
            }
        }
    }

    double vol = (H_CELL * H_CELL) * H_CELL;
    double ke = (0.5 * sum_ke) * vol;
    double p_l1 = sum_p * vol;

    char ke_buf[64], md_buf[64], pl_buf[64];
    fmt_fixed6(ke, ke_buf, sizeof(ke_buf));
    fmt_fixed6(max_div, md_buf, sizeof(md_buf));
    fmt_fixed6(p_l1, pl_buf, sizeof(pl_buf));

    printf("sim_euler_fluid_mac_grid_3d scale=%d n=%d steps=%d gs_iters=%d\n",
           scale, GRID_N, steps, GS_ITERS);
    printf("result ke=%s max_div=%s p_l1=%s fnv64=%016llx\n",
           ke_buf, md_buf, pl_buf, (unsigned long long)h);

    free(u); free(v); free(w);
    free(u0); free(v0); free(w0);
    free(p); free(divf);
    return 0;
}
