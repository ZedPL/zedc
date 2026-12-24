/* 2D Smoothed Particle Hydrodynamics (SPH) Dam-Break Fluid Simulation.
 *
 * Implements:
 *   1. Deterministic 2D dam-break particle lattice initialization
 *   2. Uniform spatial-hash grid neighbor search (flat cell_head / next_p)
 *   3. 2D Poly6 density kernel and linear equation of state
 *   4. 2D Spiky pressure gradient and Laplacian viscosity forces
 *   5. Kick-drift-kick leapfrog integration with damped wall boundaries
 *   6. Bit-exact 64-bit FNV-1a checksum of final (x, y, vx, vy) IEEE-754 bits
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const double PI = 3.14159265358979323846;
static const double SPACING = 0.04;
static const double H = 0.08;
static const double H2 = 0.0064;
static const double MASS = 1.6;
static const double REST_DENS = 1000.0;
static const double GAS_CONST = 2000.0;
static const double VISC = 250.0;
static const double GRAV_Y = -9.81;
static const double DT = 0.002;
static const double DAMP = -0.5;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int n;
    int grid_w;
    int grid_h;
    int n_cells;
    double x_max;
    double y_max;
    double poly6_c;
    double spiky_c;
    double visc_c;
    double *x;
    double *y;
    double *vx;
    double *vy;
    double *ax;
    double *ay;
    double *rho;
    double *pres;
    int *cell_head;
    int *next_p;
} SphState;

static int isqrt_int(int n) {
    int r = 1;
    while ((r + 1) * (r + 1) <= n) {
        r++;
    }
    return r;
}

static int clamp_int(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv64_u32_le(uint64_t h, uint32_t w) {
    for (int b = 0; b < 4; b++) {
        uint64_t byte = (uint64_t)((w >> (b * 8)) & 0xFFu);
        h = (h ^ byte) * FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint32_t lo = (uint32_t)(bits & 0xFFFFFFFFu);
    uint32_t hi = (uint32_t)(bits >> 32);
    h = fnv64_u32_le(h, lo);
    h = fnv64_u32_le(h, hi);
    return h;
}

static int sph_init(SphState *s, int n) {
    int cols = isqrt_int(n);
    int rows = (n + cols - 1) / cols;
    s->n = n;
    s->x_max = (double)(cols * 2 + 2) * SPACING;
    s->y_max = (double)(rows + 8) * SPACING;
    s->grid_w = (int)(s->x_max / H) + 1;
    s->grid_h = (int)(s->y_max / H) + 1;
    s->n_cells = s->grid_w * s->grid_h;

    double h4 = H2 * H2;
    double h5 = h4 * H;
    double h8 = h4 * h4;
    s->poly6_c = 4.0 / (PI * h8);
    s->spiky_c = 30.0 / (PI * h5);
    s->visc_c = 40.0 / (PI * h5);

    s->x = (double *)malloc((size_t)n * sizeof(double));
    s->y = (double *)malloc((size_t)n * sizeof(double));
    s->vx = (double *)malloc((size_t)n * sizeof(double));
    s->vy = (double *)malloc((size_t)n * sizeof(double));
    s->ax = (double *)malloc((size_t)n * sizeof(double));
    s->ay = (double *)malloc((size_t)n * sizeof(double));
    s->rho = (double *)malloc((size_t)n * sizeof(double));
    s->pres = (double *)malloc((size_t)n * sizeof(double));
    s->cell_head = (int *)malloc((size_t)s->n_cells * sizeof(int));
    s->next_p = (int *)malloc((size_t)n * sizeof(int));

    if (!s->x || !s->y || !s->vx || !s->vy || !s->ax || !s->ay ||
        !s->rho || !s->pres || !s->cell_head || !s->next_p) {
        return 0;
    }

    for (int i = 0; i < n; i++) {
        int r = i / cols;
        int c = i % cols;
        double jitter = ((r % 2) == 1) ? 0.002 : 0.0;
        s->x[i] = SPACING + (double)c * SPACING + jitter;
        s->y[i] = SPACING + (double)r * SPACING;
        s->vx[i] = 0.0;
        s->vy[i] = 0.0;
        s->ax[i] = 0.0;
        s->ay[i] = 0.0;
        s->rho[i] = REST_DENS;
        s->pres[i] = 0.0;
        s->next_p[i] = -1;
    }
    for (int c = 0; c < s->n_cells; c++) {
        s->cell_head[c] = -1;
    }
    return 1;
}

static void sph_free(SphState *s) {
    free(s->x);
    free(s->y);
    free(s->vx);
    free(s->vy);
    free(s->ax);
    free(s->ay);
    free(s->rho);
    free(s->pres);
    free(s->cell_head);
    free(s->next_p);
}

static void build_grid(SphState *s) {
    int n_cells = s->n_cells;
    int gw = s->grid_w;
    int gh = s->grid_h;
    for (int c = 0; c < n_cells; c++) {
        s->cell_head[c] = -1;
    }
    for (int i = 0; i < s->n; i++) {
        int cx = clamp_int((int)(s->x[i] / H), 0, gw - 1);
        int cy = clamp_int((int)(s->y[i] / H), 0, gh - 1);
        int cell = cy * gw + cx;
        s->next_p[i] = s->cell_head[cell];
        s->cell_head[cell] = i;
    }
}

static void compute_density_pressure(SphState *s) {
    int n = s->n;
    int gw = s->grid_w;
    int gh = s->grid_h;
    double mp6 = MASS * s->poly6_c;
    for (int i = 0; i < n; i++) {
        double xi = s->x[i];
        double yi = s->y[i];
        int cx = clamp_int((int)(xi / H), 0, gw - 1);
        int cy = clamp_int((int)(yi / H), 0, gh - 1);
        double rho_acc = 0.0;
        for (int dy = -1; dy <= 1; dy++) {
            int ny = cy + dy;
            if (ny < 0 || ny >= gh) continue;
            int row_off = ny * gw;
            for (int dx = -1; dx <= 1; dx++) {
                int nx = cx + dx;
                if (nx < 0 || nx >= gw) continue;
                int j = s->cell_head[row_off + nx];
                while (j >= 0) {
                    double rx = xi - s->x[j];
                    double ry = yi - s->y[j];
                    double r2 = rx * rx + ry * ry;
                    if (r2 < H2) {
                        double diff = H2 - r2;
                        rho_acc = rho_acc + mp6 * diff * diff * diff;
                    }
                    j = s->next_p[j];
                }
            }
        }
        s->rho[i] = rho_acc;
        double p = GAS_CONST * (rho_acc - REST_DENS);
        s->pres[i] = (p > 0.0) ? p : 0.0;
    }
}

static void compute_forces(SphState *s) {
    int n = s->n;
    int gw = s->grid_w;
    int gh = s->grid_h;
    double m_spiky = MASS * s->spiky_c;
    double vm_visc = VISC * MASS * s->visc_c;
    for (int i = 0; i < n; i++) {
        double xi = s->x[i];
        double yi = s->y[i];
        double vxi = s->vx[i];
        double vyi = s->vy[i];
        double pi = s->pres[i];
        int cx = clamp_int((int)(xi / H), 0, gw - 1);
        int cy = clamp_int((int)(yi / H), 0, gh - 1);
        double fx = 0.0;
        double fy = 0.0;
        for (int dy = -1; dy <= 1; dy++) {
            int ny = cy + dy;
            if (ny < 0 || ny >= gh) continue;
            int row_off = ny * gw;
            for (int dx = -1; dx <= 1; dx++) {
                int nx = cx + dx;
                if (nx < 0 || nx >= gw) continue;
                int j = s->cell_head[row_off + nx];
                while (j >= 0) {
                    if (j != i) {
                        double rx = xi - s->x[j];
                        double ry = yi - s->y[j];
                        double r2 = rx * rx + ry * ry;
                        if (r2 > 0.0 && r2 < H2) {
                            double r = sqrt(r2);
                            double hmr = H - r;
                            double rhoj = s->rho[j];
                            double p_term = m_spiky * (pi + s->pres[j]) / (2.0 * rhoj);
                            double p_mag = p_term * hmr * hmr / r;
                            fx = fx + p_mag * rx;
                            fy = fy + p_mag * ry;
                            double v_mag = vm_visc * hmr / rhoj;
                            fx = fx + v_mag * (s->vx[j] - vxi);
                            fy = fy + v_mag * (s->vy[j] - vyi);
                        }
                    }
                    j = s->next_p[j];
                }
            }
        }
        double inv_rho = 1.0 / s->rho[i];
        s->ax[i] = fx * inv_rho;
        s->ay[i] = fy * inv_rho + GRAV_Y;
    }
}

static void leapfrog_half_kick_drift(SphState *s) {
    double half_dt = 0.5 * DT;
    double xmax = s->x_max;
    double ymax = s->y_max;
    for (int i = 0; i < s->n; i++) {
        double vxh = s->vx[i] + half_dt * s->ax[i];
        double vyh = s->vy[i] + half_dt * s->ay[i];
        double xn = s->x[i] + DT * vxh;
        double yn = s->y[i] + DT * vyh;
        if (xn < 0.0) {
            xn = 0.0;
            vxh = vxh * DAMP;
        } else if (xn > xmax) {
            xn = xmax;
            vxh = vxh * DAMP;
        }
        if (yn < 0.0) {
            yn = 0.0;
            vyh = vyh * DAMP;
        } else if (yn > ymax) {
            yn = ymax;
            vyh = vyh * DAMP;
        }
        s->x[i] = xn;
        s->y[i] = yn;
        s->vx[i] = vxh;
        s->vy[i] = vyh;
    }
}

static void leapfrog_second_kick(SphState *s) {
    double half_dt = 0.5 * DT;
    for (int i = 0; i < s->n; i++) {
        s->vx[i] = s->vx[i] + half_dt * s->ax[i];
        s->vy[i] = s->vy[i] + half_dt * s->ay[i];
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int arg1 = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n = (arg1 < 32) ? (256 * arg1) : arg1;
    int steps = (argc > 2) ? parse_pos_int(argv[2], 20) : 20;

    SphState s;
    if (!sph_init(&s, n)) {
        return 1;
    }

    build_grid(&s);
    compute_density_pressure(&s);
    compute_forces(&s);

    for (int st = 0; st < steps; st++) {
        leapfrog_half_kick_drift(&s);
        build_grid(&s);
        compute_density_pressure(&s);
        compute_forces(&s);
        leapfrog_second_kick(&s);
    }

    uint64_t h = FNV64_OFFSET;
    double ke = 0.0;
    for (int i = 0; i < n; i++) {
        h = fnv64_f64(h, s.x[i]);
        h = fnv64_f64(h, s.y[i]);
        h = fnv64_f64(h, s.vx[i]);
        h = fnv64_f64(h, s.vy[i]);
        ke = ke + 0.5 * MASS * (s.vx[i] * s.vx[i] + s.vy[i] * s.vy[i]);
    }

    printf("bench=sph_fluid n=%d steps=%d grid=%dx%d\n",
           n, steps, s.grid_w, s.grid_h);
    printf("result fnv1a_64=%016llx ke_e6=%lld\n",
           (unsigned long long)h, (long long)round_i64(ke * 1.0e6));

    sph_free(&s);
    return 0;
}
