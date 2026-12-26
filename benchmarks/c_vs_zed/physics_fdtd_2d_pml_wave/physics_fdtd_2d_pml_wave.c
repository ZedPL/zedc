/*
 * 2D Acoustic FDTD Wave Propagation Stencil with 4th-Order Spatial Differences & CPML Boundary.
 *
 * Clean C99 reference implementation (`gcc -O3 -ffp-contract=off -Wall -Wextra -lm`).
 * Bit-exact parity with `physics_fdtd_2d_pml_wave.zed`.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NX 192
#define NY 192
#define CELLS (NX * NY)
#define PML_W 16
#define BASE_STEPS 180
#define N_RECV 8

static const double C1 = 1.125;
static const double C2 = -0.041666666666666664;
static const double DT = 0.10;
static const double C_MAX = 4.2;
static const double LN_INV_R0 = 11.512925464970229;
static const double KAPPA_MAX = 4.0;
static const double F0 = 0.65;
static const double PI_V = 3.14159265358979323846;

typedef struct {
    double inv_kx[NX];
    double ax[NX];
    double bx[NX];
    double inv_kxh[NX];
    double axh[NX];
    double bxh[NX];
    double inv_ky[NY];
    double ay[NY];
    double by[NY];
    double inv_kyh[NY];
    double ayh[NY];
    double byh[NY];
} Cpml1D;

typedef struct {
    double bulk_dt[CELLS];
    double buoy_x[CELLS];
    double buoy_y[CELLS];
    double inv_bulk[CELLS];
    double rho[CELLS];
} Medium;

typedef struct {
    double p[CELLS];
    double vx[CELLS];
    double vy[CELLS];
    double psi_px[CELLS];
    double psi_py[CELLS];
    double psi_vx[CELLS];
    double psi_vy[CELLS];
} Fields;

static inline double dabs(double x) { return x < 0.0 ? -x : x; }

static inline int64_t ri64(double x) {
    double adj = x >= 0.0 ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

/* Deterministic range-reduced exp(x) for x <= 0, bit-exact with Zed. */
static double det_exp(double x) {
    if (x < -40.0) return 0.0;
    double z = x * 0.00390625; /* x / 256.0 */
    double t = 1.0 + z * 0.1;
    t = 1.0 + z * (t / 9.0);
    t = 1.0 + z * (t / 8.0);
    t = 1.0 + z * (t / 7.0);
    t = 1.0 + z * (t / 6.0);
    t = 1.0 + z * (t / 5.0);
    t = 1.0 + z * (t / 4.0);
    t = 1.0 + z * (t / 3.0);
    t = 1.0 + z * (t * 0.5);
    t = 1.0 + z * t;
    for (int i = 0; i < 8; i++) {
        t = t * t;
    }
    return t;
}

static double pml_depth(double pos, int n) {
    double w = (double)PML_W;
    double hi = (double)(n - 1 - PML_W);
    double u = 0.0;
    if (pos < w) {
        u = (w - pos) / w;
    } else if (pos > hi) {
        u = (pos - hi) / w;
    }
    if (u < 0.0) u = 0.0;
    if (u > 1.0) u = 1.0;
    return u;
}

static void init_cpml_axis(int n, double *inv_k, double *a, double *b, double offset) {
    double d_max = 3.0 * C_MAX * LN_INV_R0 / (2.0 * (double)PML_W);
    double alpha_max = PI_V * F0;
    for (int i = 0; i < n; i++) {
        double u = pml_depth((double)i + offset, n);
        if (u <= 0.0) {
            inv_k[i] = 1.0;
            a[i] = 0.0;
            b[i] = 0.0;
        } else {
            double u2 = u * u;
            double d = d_max * u2;
            double kap = 1.0 + (KAPPA_MAX - 1.0) * u2;
            double alp = alpha_max * (1.0 - u);
            double bv = det_exp(-((d / kap) + alp) * DT);
            double denom = kap * (d + kap * alp);
            inv_k[i] = 1.0 / kap;
            b[i] = bv;
            a[i] = denom > 1.0e-15 ? (d / denom) * (bv - 1.0) : 0.0;
        }
    }
}

static void init_cpml(Cpml1D *cp) {
    init_cpml_axis(NX, cp->inv_kx, cp->ax, cp->bx, 0.0);
    init_cpml_axis(NX, cp->inv_kxh, cp->axh, cp->bxh, 0.5);
    init_cpml_axis(NY, cp->inv_ky, cp->ay, cp->by, 0.0);
    init_cpml_axis(NY, cp->inv_kyh, cp->ayh, cp->byh, 0.5);
}

static void init_medium(Medium *med) {
    double *c_grid = (double *)malloc((size_t)CELLS * sizeof(double));
    int64_t rng = 135792468;
    for (int y = 0; y < NY; y++) {
        for (int x = 0; x < NX; x++) {
            int ci = y * NX + x;
            double c_base = 1.8;
            double r_base = 1.9;
            if (y >= 128) {
                c_base = 3.4;
                r_base = 2.6;
            } else if (y >= 64) {
                c_base = 2.5;
                r_base = 2.2;
            }
            int dxs = x - 116;
            int dys = y - 108;
            if (dxs * dxs + dys * dys <= 484) {
                c_base = 4.2;
                r_base = 2.15;
            }
            int dxg = x - 72;
            int dyg = y - 82;
            if (dxg * dxg + dyg * dyg <= 196) {
                c_base = 1.45;
                r_base = 1.65;
            }
            rng = (rng * 1103515245LL + 12345LL) & 2147483647LL;
            double u = ((double)rng / 2147483647.0) * 2.0 - 1.0;
            c_grid[ci] = c_base * (1.0 + 0.03 * u);
            med->rho[ci] = r_base;
        }
    }
    for (int y = 0; y < NY; y++) {
        for (int x = 0; x < NX; x++) {
            int ci = y * NX + x;
            double k_mod = med->rho[ci] * c_grid[ci] * c_grid[ci];
            med->bulk_dt[ci] = DT * k_mod;
            med->inv_bulk[ci] = 1.0 / k_mod;
            if (x < NX - 1) {
                med->buoy_x[ci] = DT / (0.5 * (med->rho[ci] + med->rho[ci + 1]));
            } else {
                med->buoy_x[ci] = 0.0;
            }
            if (y < NY - 1) {
                med->buoy_y[ci] = DT / (0.5 * (med->rho[ci] + med->rho[ci + NX]));
            } else {
                med->buoy_y[ci] = 0.0;
            }
        }
    }
    free(c_grid);
}

static double ricker(double t, double t0, double amp) {
    double tau = t - t0;
    double arg = PI_V * F0 * tau;
    double a2 = arg * arg;
    return amp * (1.0 - 2.0 * a2) * det_exp(-a2);
}

static void step_vx(Fields *f, const Medium *med, const Cpml1D *cp) {
    for (int y = 2; y < NY - 2; y++) {
        int row = y * NX;
        for (int x = 2; x < NX - 2; x++) {
            int ci = row + x;
            double dpdx = C1 * (f->p[ci + 1] - f->p[ci]) + C2 * (f->p[ci + 2] - f->p[ci - 1]);
            double px = cp->bxh[x] * f->psi_px[ci] + cp->axh[x] * dpdx;
            f->psi_px[ci] = px;
            f->vx[ci] = f->vx[ci] - med->buoy_x[ci] * (dpdx * cp->inv_kxh[x] + px);
        }
    }
}

static void step_vy(Fields *f, const Medium *med, const Cpml1D *cp) {
    for (int y = 2; y < NY - 2; y++) {
        int row = y * NX;
        double byh = cp->byh[y];
        double ayh = cp->ayh[y];
        double ikyh = cp->inv_kyh[y];
        for (int x = 2; x < NX - 2; x++) {
            int ci = row + x;
            double dpdy = C1 * (f->p[ci + NX] - f->p[ci]) + C2 * (f->p[ci + 2 * NX] - f->p[ci - NX]);
            double py = byh * f->psi_py[ci] + ayh * dpdy;
            f->psi_py[ci] = py;
            f->vy[ci] = f->vy[ci] - med->buoy_y[ci] * (dpdy * ikyh + py);
        }
    }
}

static void step_p(Fields *f, const Medium *med, const Cpml1D *cp) {
    for (int y = 2; y < NY - 2; y++) {
        int row = y * NX;
        double by = cp->by[y];
        double ay = cp->ay[y];
        double iky = cp->inv_ky[y];
        for (int x = 2; x < NX - 2; x++) {
            int ci = row + x;
            double dvxdx = C1 * (f->vx[ci] - f->vx[ci - 1]) + C2 * (f->vx[ci + 1] - f->vx[ci - 2]);
            double dvydy = C1 * (f->vy[ci] - f->vy[ci - NX]) + C2 * (f->vy[ci + NX] - f->vy[ci - 2 * NX]);
            double pvx = cp->bx[x] * f->psi_vx[ci] + cp->ax[x] * dvxdx;
            double pvy = by * f->psi_vy[ci] + ay * dvydy;
            f->psi_vx[ci] = pvx;
            f->psi_vy[ci] = pvy;
            double div_v = (dvxdx * cp->inv_kx[x] + pvx) + (dvydy * iky + pvy);
            f->p[ci] = f->p[ci] - med->bulk_dt[ci] * div_v;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int steps = BASE_STEPS * scale;

    Cpml1D *cp = (Cpml1D *)calloc(1, sizeof(Cpml1D));
    Medium *med = (Medium *)calloc(1, sizeof(Medium));
    Fields *f = (Fields *)calloc(1, sizeof(Fields));
    init_cpml(cp);
    init_medium(med);

    double t0 = 1.8 / F0;
    double rec_energy = 0.0;
    uint64_t trace_h = 14695981039346656037ULL;

    for (int s = 0; s < steps; s++) {
        step_vx(f, med, cp);
        step_vy(f, med, cp);
        step_p(f, med, cp);

        double t = (double)s * DT;
        int s1 = 40 * NX + 64;
        int s2 = 36 * NX + 96;
        int s3 = 40 * NX + 128;
        f->p[s1] = f->p[s1] + ricker(t, t0, 2.5);
        f->p[s2] = f->p[s2] + ricker(t, t0 + 0.35, 3.0);
        f->p[s3] = f->p[s3] + ricker(t, t0 + 0.70, 2.5);

        for (int r = 0; r < N_RECV; r++) {
            int ri = 28 * NX + (32 + r * 16);
            double pr = f->p[ri];
            rec_energy += pr * pr;
            trace_h = fnv64_step(trace_h, ri64(pr * 1000000.0));
        }
    }

    double int_energy = 0.0;
    double pml_energy = 0.0;
    double max_p = 0.0;
    uint64_t field_h = 14695981039346656037ULL;

    for (int y = 0; y < NY; y++) {
        int row = y * NX;
        int y_int = (y >= PML_W && y < NY - PML_W);
        for (int x = 0; x < NX; x++) {
            int ci = row + x;
            double pv = f->p[ci];
            double vxv = f->vx[ci];
            double vyv = f->vy[ci];
            double ap = dabs(pv);
            if (ap > max_p) max_p = ap;
            double ep = 0.5 * pv * pv * med->inv_bulk[ci];
            double ek = 0.5 * med->rho[ci] * (vxv * vxv + vyv * vyv);
            if (y_int && x >= PML_W && x < NX - PML_W) {
                int_energy += ep + ek;
            } else {
                pml_energy += ep + ek;
            }
            field_h = fnv64_step(field_h, ri64(pv * 1000000.0));
            field_h = fnv64_step(field_h, ri64(vxv * 1000000.0));
            field_h = fnv64_step(field_h, ri64(vyv * 1000000.0));
        }
    }

    printf("physics_fdtd_2d_pml_wave scale=%d grid=%dx%d pml=%d order=4 steps=%d sources=3 receivers=%d\n",
           scale, NX, NY, PML_W, steps, N_RECV);
    printf("energy int_e6=%lld pml_e6=%lld rec_e6=%lld max_p_e6=%lld\n",
           (long long)ri64(int_energy * 1000000.0),
           (long long)ri64(pml_energy * 1000000.0),
           (long long)ri64(rec_energy * 1000000.0),
           (long long)ri64(max_p * 1000000.0));
    printf("result field_fnv64=%016llx trace_fnv64=%016llx\n",
           (unsigned long long)field_h, (unsigned long long)trace_h);

    free(cp);
    free(med);
    free(f);
    return 0;
}
