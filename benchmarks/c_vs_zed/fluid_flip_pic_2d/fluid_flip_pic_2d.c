/*
 * 2D FLIP/PIC Particle-in-Cell Incompressible Fluid Simulation Benchmark (C99).
 *
 * Implements a 32x32 MAC staggered grid dam-break simulation with 1024 fluid
 * particles:
 *   - Cell classification (SOLID border ring, AIR free surface, FLUID interior)
 *   - Bilinear Particle-to-Grid (P2G) velocity scatter onto staggered u/v faces
 *   - Grid velocity normalization, pre-force snapshot, gravity, solid-wall BCs
 *   - Cell-centered divergence computation & Red-Black SOR pressure projection
 *   - Divergence-free velocity projection with free-surface Dirichlet p=0 BCs
 *   - Bilinear Grid-to-Particle (G2P) 90% FLIP / 10% PIC blend & advection
 *   - Deterministic fluid diagnostics and 64-bit FNV-1a particle/pressure hash.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 32
#define U_NX 33
#define U_LEN (U_NX * GRID_N)
#define V_LEN (GRID_N * U_NX)
#define P_LEN (GRID_N * GRID_N)
#define N_PART 1024
#define BASE_STEPS 12
#define SOR_ITERS 24

#define CELL_SOLID 0
#define CELL_AIR 1
#define CELL_FLUID 2

static const double H = 1.0 / 32.0;
static const double INV_H = 32.0;
static const double DT = 0.004;
static const double GRAVITY = -9.8;
static const double DT_INV_H = 0.004 * 32.0;
static const double H2_INV_DT = (1.0 / 32.0) * (1.0 / 32.0) / 0.004;
static const double SOR_OMEGA = 1.65;
static const double FLIP_RATIO = 0.90;
static const double PIC_RATIO = 0.10;
static const double POS_MIN = 1.01 * (1.0 / 32.0);
static const double POS_MAX = 30.99 * (1.0 / 32.0);
static const double SCALE_E6 = 1.0e6;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int clamp_int(int x, int lo, int hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int floor_int(double x) {
    int k = (int)x;
    return ((double)k > x) ? (k - 1) : k;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static void init_particles(double *px, double *py, double *vx, double *vy) {
    for (int p = 0; p < N_PART; p++) {
        int iy = p / 32;
        int ix = p % 32;
        px[p] = (1.25 + ((double)ix + 0.5) * (12.0 / 32.0)) * H;
        py[p] = (1.25 + ((double)iy + 0.5) * (20.0 / 32.0)) * H;
        vx[p] = 0.0;
        vy[p] = 0.0;
    }
}

static void reset_grid_and_cells(
    double *u,
    double *v,
    double *wu,
    double *wv,
    double *p_arr,
    double *div_f,
    int *ctype,
    const double *px,
    const double *py
) {
    for (int idx = 0; idx < U_LEN; idx++) {
        u[idx] = 0.0;
        wu[idx] = 0.0;
        v[idx] = 0.0;
        wv[idx] = 0.0;
    }
    for (int idx = 0; idx < P_LEN; idx++) {
        int j = idx / GRID_N;
        int i = idx % GRID_N;
        ctype[idx] = (i == 0 || i == GRID_N - 1 || j == 0 || j == GRID_N - 1)
                         ? CELL_SOLID
                         : CELL_AIR;
        div_f[idx] = 0.0;
    }
    for (int k = 0; k < N_PART; k++) {
        int ci = clamp_int(floor_int(px[k] * INV_H), 1, GRID_N - 2);
        int cj = clamp_int(floor_int(py[k] * INV_H), 1, GRID_N - 2);
        ctype[cj * GRID_N + ci] = CELL_FLUID;
    }
    for (int idx = 0; idx < P_LEN; idx++) {
        if (ctype[idx] != CELL_FLUID) {
            p_arr[idx] = 0.0;
        }
    }
}

static void p2g_transfer(
    const double *px,
    const double *py,
    const double *vx,
    const double *vy,
    double *u,
    double *wu,
    double *v,
    double *wv
) {
    for (int k = 0; k < N_PART; k++) {
        double ux = clamp_f64(px[k] * INV_H, 1.0, 30.999999);
        double uy = clamp_f64(py[k] * INV_H - 0.5, 0.0, 30.999999);
        int ui = floor_int(ux);
        int uj = floor_int(uy);
        double ufx = ux - (double)ui;
        double ufy = uy - (double)uj;
        double uw00 = (1.0 - ufx) * (1.0 - ufy);
        double uw10 = ufx * (1.0 - ufy);
        double uw01 = (1.0 - ufx) * ufy;
        double uw11 = ufx * ufy;
        int u00 = uj * U_NX + ui;
        int u10 = u00 + 1;
        int u01 = u00 + U_NX;
        int u11 = u01 + 1;
        double pvx = vx[k];
        u[u00] = u[u00] + pvx * uw00;
        wu[u00] = wu[u00] + uw00;
        u[u10] = u[u10] + pvx * uw10;
        wu[u10] = wu[u10] + uw10;
        u[u01] = u[u01] + pvx * uw01;
        wu[u01] = wu[u01] + uw01;
        u[u11] = u[u11] + pvx * uw11;
        wu[u11] = wu[u11] + uw11;

        double vx_c = clamp_f64(px[k] * INV_H - 0.5, 0.0, 30.999999);
        double vy_c = clamp_f64(py[k] * INV_H, 1.0, 30.999999);
        int vi = floor_int(vx_c);
        int vj = floor_int(vy_c);
        double vfx = vx_c - (double)vi;
        double vfy = vy_c - (double)vj;
        double vw00 = (1.0 - vfx) * (1.0 - vfy);
        double vw10 = vfx * (1.0 - vfy);
        double vw01 = (1.0 - vfx) * vfy;
        double vw11 = vfx * vfy;
        int v00 = vj * GRID_N + vi;
        int v10 = v00 + 1;
        int v01 = v00 + GRID_N;
        int v11 = v01 + 1;
        double pvy = vy[k];
        v[v00] = v[v00] + pvy * vw00;
        wv[v00] = wv[v00] + vw00;
        v[v10] = v[v10] + pvy * vw10;
        wv[v10] = wv[v10] + vw10;
        v[v01] = v[v01] + pvy * vw01;
        wv[v01] = wv[v01] + vw01;
        v[v11] = v[v11] + pvy * vw11;
        wv[v11] = wv[v11] + vw11;
    }
}

static void normalize_and_apply_forces(
    double *u,
    const double *wu,
    double *u_old,
    double *v,
    const double *wv,
    double *v_old,
    const int *ctype
) {
    for (int idx = 0; idx < U_LEN; idx++) {
        int j = idx / U_NX;
        int i = idx % U_NX;
        double val = (wu[idx] > 0.0) ? (u[idx] / wu[idx]) : 0.0;
        double bc_val = (i <= 1 || i >= GRID_N - 1 || j == 0 || j == GRID_N - 1) ? 0.0 : val;
        u[idx] = bc_val;
        u_old[idx] = bc_val;
    }
    for (int idx = 0; idx < V_LEN; idx++) {
        int j = idx / GRID_N;
        int i = idx % GRID_N;
        double val = (wv[idx] > 0.0) ? (v[idx] / wv[idx]) : 0.0;
        int solid_face = (j <= 1 || j >= GRID_N - 1 || i == 0 || i == GRID_N - 1);
        double bc_val = solid_face ? 0.0 : val;
        v_old[idx] = bc_val;
        if (!solid_face && (wv[idx] > 0.0 || ctype[j * GRID_N + i] == CELL_FLUID ||
                            ctype[(j - 1) * GRID_N + i] == CELL_FLUID)) {
            v[idx] = bc_val + DT * GRAVITY;
        } else {
            v[idx] = bc_val;
        }
    }
}

static void compute_div(const double *u, const double *v, const int *ctype, double *div_f) {
    for (int idx = 0; idx < P_LEN; idx++) {
        if (ctype[idx] == CELL_FLUID) {
            int j = idx / GRID_N;
            int i = idx % GRID_N;
            double du = u[j * U_NX + (i + 1)] - u[j * U_NX + i];
            double dv = v[(j + 1) * GRID_N + i] - v[j * GRID_N + i];
            div_f[idx] = (du + dv) * INV_H;
        } else {
            div_f[idx] = 0.0;
        }
    }
}

static void sor_sweep(double *p_arr, const double *div_f, const int *ctype, int color) {
    for (int idx = 0; idx < P_LEN; idx++) {
        int j = idx / GRID_N;
        int i = idx % GRID_N;
        if (((i + j) & 1) != color || ctype[idx] != CELL_FLUID) {
            continue;
        }
        double sum_nb = 0.0;
        double cnt = 0.0;
        if (ctype[idx - 1] != CELL_SOLID) {
            sum_nb = sum_nb + p_arr[idx - 1];
            cnt = cnt + 1.0;
        }
        if (ctype[idx + 1] != CELL_SOLID) {
            sum_nb = sum_nb + p_arr[idx + 1];
            cnt = cnt + 1.0;
        }
        if (ctype[idx - GRID_N] != CELL_SOLID) {
            sum_nb = sum_nb + p_arr[idx - GRID_N];
            cnt = cnt + 1.0;
        }
        if (ctype[idx + GRID_N] != CELL_SOLID) {
            sum_nb = sum_nb + p_arr[idx + GRID_N];
            cnt = cnt + 1.0;
        }
        if (cnt > 0.0) {
            double p_old = p_arr[idx];
            double p_gs = (sum_nb - div_f[idx] * H2_INV_DT) / cnt;
            p_arr[idx] = p_old + SOR_OMEGA * (p_gs - p_old);
        }
    }
}

static void project_uv(double *u, double *v, const double *p_arr, const int *ctype) {
    for (int idx = 0; idx < U_LEN; idx++) {
        int j = idx / U_NX;
        int i = idx % U_NX;
        if (i <= 1 || i >= GRID_N - 1 || j == 0 || j == GRID_N - 1) {
            u[idx] = 0.0;
        } else if (ctype[j * GRID_N + i] == CELL_FLUID ||
                   ctype[j * GRID_N + (i - 1)] == CELL_FLUID) {
            double dp = p_arr[j * GRID_N + i] - p_arr[j * GRID_N + (i - 1)];
            u[idx] = u[idx] - DT_INV_H * dp;
        }
    }
    for (int idx = 0; idx < V_LEN; idx++) {
        int j = idx / GRID_N;
        int i = idx % GRID_N;
        if (j <= 1 || j >= GRID_N - 1 || i == 0 || i == GRID_N - 1) {
            v[idx] = 0.0;
        } else if (ctype[j * GRID_N + i] == CELL_FLUID ||
                   ctype[(j - 1) * GRID_N + i] == CELL_FLUID) {
            double dp = p_arr[j * GRID_N + i] - p_arr[(j - 1) * GRID_N + i];
            v[idx] = v[idx] - DT_INV_H * dp;
        }
    }
}

static void g2p_and_advect(
    const double *u,
    const double *u_old,
    const double *v,
    const double *v_old,
    double *px,
    double *py,
    double *vx,
    double *vy
) {
    for (int k = 0; k < N_PART; k++) {
        double ux = clamp_f64(px[k] * INV_H, 1.0, 30.999999);
        double uy = clamp_f64(py[k] * INV_H - 0.5, 0.0, 30.999999);
        int ui = floor_int(ux);
        int uj = floor_int(uy);
        double ufx = ux - (double)ui;
        double ufy = uy - (double)uj;
        double uw00 = (1.0 - ufx) * (1.0 - ufy);
        double uw10 = ufx * (1.0 - ufy);
        double uw01 = (1.0 - ufx) * ufy;
        double uw11 = ufx * ufy;
        int u00 = uj * U_NX + ui;
        int u10 = u00 + 1;
        int u01 = u00 + U_NX;
        int u11 = u01 + 1;
        double u_pic = u[u00] * uw00 + u[u10] * uw10 + u[u01] * uw01 + u[u11] * uw11;
        double u_prv = u_old[u00] * uw00 + u_old[u10] * uw10 +
                       u_old[u01] * uw01 + u_old[u11] * uw11;

        double vx_c = clamp_f64(px[k] * INV_H - 0.5, 0.0, 30.999999);
        double vy_c = clamp_f64(py[k] * INV_H, 1.0, 30.999999);
        int vi = floor_int(vx_c);
        int vj = floor_int(vy_c);
        double vfx = vx_c - (double)vi;
        double vfy = vy_c - (double)vj;
        double vw00 = (1.0 - vfx) * (1.0 - vfy);
        double vw10 = vfx * (1.0 - vfy);
        double vw01 = (1.0 - vfx) * vfy;
        double vw11 = vfx * vfy;
        int v00 = vj * GRID_N + vi;
        int v10 = v00 + 1;
        int v01 = v00 + GRID_N;
        int v11 = v01 + 1;
        double v_pic = v[v00] * vw00 + v[v10] * vw10 + v[v01] * vw01 + v[v11] * vw11;
        double v_prv = v_old[v00] * vw00 + v_old[v10] * vw10 +
                       v_old[v01] * vw01 + v_old[v11] * vw11;

        double nvx = FLIP_RATIO * (vx[k] + (u_pic - u_prv)) + PIC_RATIO * u_pic;
        double nvy = FLIP_RATIO * (vy[k] + (v_pic - v_prv)) + PIC_RATIO * v_pic;
        double nx = px[k] + DT * nvx;
        double ny = py[k] + DT * nvy;
        if (nx < POS_MIN) {
            nx = POS_MIN;
            if (nvx < 0.0) nvx = 0.0;
        } else if (nx > POS_MAX) {
            nx = POS_MAX;
            if (nvx > 0.0) nvx = 0.0;
        }
        if (ny < POS_MIN) {
            ny = POS_MIN;
            if (nvy < 0.0) nvy = 0.0;
        } else if (ny > POS_MAX) {
            ny = POS_MAX;
            if (nvy > 0.0) nvy = 0.0;
        }
        px[k] = nx;
        py[k] = ny;
        vx[k] = nvx;
        vy[k] = nvy;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *px = (double *)calloc((size_t)N_PART, sizeof(double));
    double *py = (double *)calloc((size_t)N_PART, sizeof(double));
    double *vx = (double *)calloc((size_t)N_PART, sizeof(double));
    double *vy = (double *)calloc((size_t)N_PART, sizeof(double));
    double *u = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *u_old = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *wu = (double *)calloc((size_t)U_LEN, sizeof(double));
    double *v = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *v_old = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *wv = (double *)calloc((size_t)V_LEN, sizeof(double));
    double *p_arr = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *div_f = (double *)calloc((size_t)P_LEN, sizeof(double));
    int *ctype = (int *)calloc((size_t)P_LEN, sizeof(int));

    if (!px || !py || !vx || !vy || !u || !u_old || !wu ||
        !v || !v_old || !wv || !p_arr || !div_f || !ctype) {
        free(px); free(py); free(vx); free(vy);
        free(u); free(u_old); free(wu);
        free(v); free(v_old); free(wv);
        free(p_arr); free(div_f); free(ctype);
        return 1;
    }

    init_particles(px, py, vx, vy);
    for (int step = 0; step < steps; step++) {
        reset_grid_and_cells(u, v, wu, wv, p_arr, div_f, ctype, px, py);
        p2g_transfer(px, py, vx, vy, u, wu, v, wv);
        normalize_and_apply_forces(u, wu, u_old, v, wv, v_old, ctype);
        compute_div(u, v, ctype, div_f);
        for (int it = 0; it < SOR_ITERS; it++) {
            sor_sweep(p_arr, div_f, ctype, 0);
            sor_sweep(p_arr, div_f, ctype, 1);
        }
        project_uv(u, v, p_arr, ctype);
        g2p_and_advect(u, u_old, v, v_old, px, py, vx, vy);
    }

    int fluid_cells = 0;
    double max_div = 0.0;
    for (int idx = 0; idx < P_LEN; idx++) {
        if (ctype[idx] == CELL_FLUID) {
            fluid_cells = fluid_cells + 1;
            int j = idx / GRID_N;
            int i = idx % GRID_N;
            double du = u[j * U_NX + (i + 1)] - u[j * U_NX + i];
            double dv = v[(j + 1) * GRID_N + i] - v[j * GRID_N + i];
            double d = abs_f64((du + dv) * INV_H);
            if (d > max_div) max_div = d;
        }
    }

    double ke = 0.0;
    double com_x = 0.0;
    double com_y = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int k = 0; k < N_PART; k++) {
        ke = ke + 0.5 * (vx[k] * vx[k] + vy[k] * vy[k]);
        com_x = com_x + px[k];
        com_y = com_y + py[k];
        h = fnv64_step(h, round_i64(px[k] * SCALE_E6));
        h = fnv64_step(h, round_i64(py[k] * SCALE_E6));
        h = fnv64_step(h, round_i64(vx[k] * SCALE_E6));
        h = fnv64_step(h, round_i64(vy[k] * SCALE_E6));
    }
    for (int idx = 0; idx < P_LEN; idx++) {
        h = fnv64_step(h, round_i64(p_arr[idx] * SCALE_E6));
    }
    ke = ke / (double)N_PART;
    com_x = com_x / (double)N_PART;
    com_y = com_y / (double)N_PART;

    printf("bench=fluid_flip_pic_2d scale=%d n=%d particles=%d steps=%d\n",
           scale, GRID_N, N_PART, steps);
    printf("result fluid_cells=%d ke_e6=%lld com_x_e6=%lld com_y_e6=%lld max_div_e6=%lld fnv64=%016llx\n",
           fluid_cells,
           (long long)round_i64(ke * SCALE_E6),
           (long long)round_i64(com_x * SCALE_E6),
           (long long)round_i64(com_y * SCALE_E6),
           (long long)round_i64(max_div * SCALE_E6),
           (unsigned long long)h);

    free(px); free(py); free(vx); free(vy);
    free(u); free(u_old); free(wu);
    free(v); free(v_old); free(wv);
    free(p_arr); free(div_f); free(ctype);
    return 0;
}
