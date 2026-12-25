/* 2D Smoothed Particle Hydrodynamics (SPH) Dam-Break Simulation (C99 Reference).
 *
 * Simulates 384 fluid particles (16x24 dam column) in a [0, 2.0] x [0, 1.0] tank
 * using a flat-array spatial hash grid (32x16 cells, 9-neighbor 3x3 stencil),
 * 2D Poly6 density kernel, Spiky pressure gradient kernel, Viscosity Laplacian
 * kernel, and Kick-Drift-Kick leapfrog integration with wall restitution.
 * Parity: Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DAM_NX = 16,
    DAM_NY = 24,
    N_PARTICLES = 384,
    GRID_W = 32,
    GRID_H = 16,
    N_CELLS = 512,
    BASE_STEPS = 40
};

static const double DOMAIN_W = 2.0;
static const double DOMAIN_H = 1.0;
static const double WALL_EPS = 0.015625;
static const double H_RAD = 0.0625;
static const double H2_RAD = 0.00390625;
static const double INV_H = 16.0;
static const double MASS = 1.0;
static const double RHO0 = 1000.0;
static const double K_GAS = 250.0;
static const double VISC = 2.0;
static const double GRAV_Y = -9.81;
static const double DT = 0.001;
static const double HALF_DT = 0.0005;
static const double RESTITUTION = 0.5;
static const double PI_VAL = 3.14159265358979323846;

typedef struct {
    double mass_poly6;
    double half_mass_spiky;
    double mass_visc;
} Kernels;

typedef struct {
    double x[N_PARTICLES];
    double y[N_PARTICLES];
    double vx[N_PARTICLES];
    double vy[N_PARTICLES];
    double ax[N_PARTICLES];
    double ay[N_PARTICLES];
    double rho[N_PARTICLES];
    double prs[N_PARTICLES];
    int head[N_CELLS];
    int next[N_PARTICLES];
    int64_t interactions;
} SphState;

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static int cell_x(double coord) {
    int c = (int)(coord * INV_H);
    if (c < 0) {
        return 0;
    }
    if (c >= GRID_W) {
        return GRID_W - 1;
    }
    return c;
}

static int cell_y(double coord) {
    int c = (int)(coord * INV_H);
    if (c < 0) {
        return 0;
    }
    if (c >= GRID_H) {
        return GRID_H - 1;
    }
    return c;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (u >> (k * 8)) & 255ULL;
        h = (h ^ b) * 1099511628211ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= '0' && b <= '9' && acc * 10 + (int64_t)(b - '0') <= 1000000) {
            acc = acc * 10 + (int64_t)(b - '0');
        } else {
            return def_val;
        }
    }
    return (acc > 0) ? acc : def_val;
}

static void init_dam_break(SphState *st) {
    double sp = 0.03125;
    for (int idx = 0; idx < N_PARTICLES; idx++) {
        int ix = idx % DAM_NX;
        int iy = idx / DAM_NX;
        int jx = ((idx * 7 + 3) % 5) - 2;
        st->x[idx] = 0.03125 + (double)ix * sp + (double)jx * 0.0008;
        st->y[idx] = 0.03125 + (double)iy * sp;
        st->vx[idx] = 0.0;
        st->vy[idx] = 0.0;
        st->ax[idx] = 0.0;
        st->ay[idx] = 0.0;
        st->rho[idx] = RHO0;
        st->prs[idx] = 0.0;
        st->next[idx] = -1;
    }
    for (int c = 0; c < N_CELLS; c++) {
        st->head[c] = -1;
    }
    st->interactions = 0;
}

static void build_grid(SphState *st) {
    for (int c = 0; c < N_CELLS; c++) {
        st->head[c] = -1;
    }
    for (int i = 0; i < N_PARTICLES; i++) {
        int h = cell_y(st->y[i]) * GRID_W + cell_x(st->x[i]);
        st->next[i] = st->head[h];
        st->head[h] = i;
    }
}

static int64_t compute_density_pressure(SphState *st, double mass_poly6) {
    int64_t total_inter = 0;
    for (int i = 0; i < N_PARTICLES; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        int cx = cell_x(xi);
        int cy = cell_y(yi);
        int x0 = (cx > 0) ? (cx - 1) : 0;
        int x1 = (cx + 1 < GRID_W) ? (cx + 1) : (GRID_W - 1);
        int y0 = (cy > 0) ? (cy - 1) : 0;
        int y1 = (cy + 1 < GRID_H) ? (cy + 1) : (GRID_H - 1);
        double sw = 0.0;
        int64_t ic = 0;
        for (int ny = y0; ny <= y1; ny++) {
            for (int nx = x0; nx <= x1; nx++) {
                int j = st->head[ny * GRID_W + nx];
                while (j >= 0) {
                    double dx = xi - st->x[j];
                    double dy = yi - st->y[j];
                    double r2 = dx * dx + dy * dy;
                    if (r2 < H2_RAD) {
                        double diff = H2_RAD - r2;
                        sw = sw + diff * diff * diff;
                        if (j != i) {
                            ic = ic + 1;
                        }
                    }
                    j = st->next[j];
                }
            }
        }
        double rho_i = sw * mass_poly6;
        double p_raw = K_GAS * (rho_i - RHO0);
        st->rho[i] = rho_i;
        st->prs[i] = (p_raw > 0.0) ? p_raw : 0.0;
        total_inter = total_inter + ic;
    }
    return total_inter;
}

static void compute_forces(SphState *st, Kernels krn) {
    double hms = krn.half_mass_spiky;
    double mv = krn.mass_visc;
    for (int i = 0; i < N_PARTICLES; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        double vxi = st->vx[i];
        double vyi = st->vy[i];
        double pi = st->prs[i];
        int cx = cell_x(xi);
        int cy = cell_y(yi);
        int x0 = (cx > 0) ? (cx - 1) : 0;
        int x1 = (cx + 1 < GRID_W) ? (cx + 1) : (GRID_W - 1);
        int y0 = (cy > 0) ? (cy - 1) : 0;
        int y1 = (cy + 1 < GRID_H) ? (cy + 1) : (GRID_H - 1);
        double fx = 0.0;
        double fy = 0.0;
        for (int ny = y0; ny <= y1; ny++) {
            for (int nx = x0; nx <= x1; nx++) {
                int j = st->head[ny * GRID_W + nx];
                while (j >= 0) {
                    double dx = xi - st->x[j];
                    double dy = yi - st->y[j];
                    double r2 = dx * dx + dy * dy;
                    if (r2 < H2_RAD && r2 > 1.0e-18) {
                        double dist = sqrt(r2);
                        double hr = H_RAD - dist;
                        double inv_rhoj = 1.0 / st->rho[j];
                        double p_s = hms * (pi + st->prs[j]) * inv_rhoj * (hr * hr) / dist;
                        double v_s = mv * inv_rhoj * hr;
                        fx = fx + (dx * p_s + (st->vx[j] - vxi) * v_s);
                        fy = fy + (dy * p_s + (st->vy[j] - vyi) * v_s);
                    }
                    j = st->next[j];
                }
            }
        }
        double inv_rhoi = 1.0 / st->rho[i];
        st->ax[i] = fx * inv_rhoi;
        st->ay[i] = fy * inv_rhoi + GRAV_Y;
    }
}

static double clamp_lo_hi(double p, double hi) {
    if (p < WALL_EPS) {
        return WALL_EPS;
    }
    if (p > hi) {
        return hi;
    }
    return p;
}

static double bounce_vel(double p, double v, double hi) {
    if (p < WALL_EPS && v < 0.0) {
        return (0.0 - RESTITUTION) * v;
    }
    if (p > hi && v > 0.0) {
        return (0.0 - RESTITUTION) * v;
    }
    return v;
}

static void leapfrog_drift(SphState *st) {
    double max_x = DOMAIN_W - WALL_EPS;
    double max_y = DOMAIN_H - WALL_EPS;
    for (int i = 0; i < N_PARTICLES; i++) {
        double vhx = st->vx[i] + HALF_DT * st->ax[i];
        double vhy = st->vy[i] + HALF_DT * st->ay[i];
        double nx = st->x[i] + DT * vhx;
        double ny = st->y[i] + DT * vhy;
        st->x[i] = clamp_lo_hi(nx, max_x);
        st->y[i] = clamp_lo_hi(ny, max_y);
        st->vx[i] = bounce_vel(nx, vhx, max_x);
        st->vy[i] = bounce_vel(ny, vhy, max_y);
    }
}

static void leapfrog_kick(SphState *st) {
    for (int i = 0; i < N_PARTICLES; i++) {
        st->vx[i] = st->vx[i] + HALF_DT * st->ax[i];
        st->vy[i] = st->vy[i] + HALF_DT * st->ay[i];
    }
}

static void run_sim(SphState *st, int64_t steps) {
    double h2 = H2_RAD;
    double h5 = h2 * h2 * H_RAD;
    double h8 = h2 * h2 * h2 * h2;
    double poly6 = 4.0 / (PI_VAL * h8);
    double spiky = 30.0 / (PI_VAL * h5);
    double visc_k = 40.0 / (PI_VAL * h5);
    Kernels krn;
    krn.mass_poly6 = MASS * poly6;
    krn.half_mass_spiky = 0.5 * MASS * spiky;
    krn.mass_visc = VISC * MASS * visc_k;

    build_grid(st);
    (void)compute_density_pressure(st, krn.mass_poly6);
    compute_forces(st, krn);

    for (int64_t s = 0; s < steps; s++) {
        leapfrog_drift(st);
        build_grid(st);
        st->interactions += compute_density_pressure(st, krn.mass_poly6);
        compute_forces(st, krn);
        leapfrog_kick(st);
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = scale * BASE_STEPS;
    SphState st;
    init_dam_break(&st);
    run_sim(&st, steps);

    double ke = 0.0;
    double sum_rho = 0.0;
    uint64_t pos_h = 14695981039346656037ULL;
    for (int i = 0; i < N_PARTICLES; i++) {
        double v2 = st.vx[i] * st.vx[i] + st.vy[i] * st.vy[i];
        ke = ke + 0.5 * MASS * v2;
        sum_rho = sum_rho + st.rho[i];
        pos_h = fnv64_i64(pos_h, round_i64(st.x[i] * 1.0e6));
        pos_h = fnv64_i64(pos_h, round_i64(st.y[i] * 1.0e6));
    }
    double mean_rho = sum_rho / (double)N_PARTICLES;

    printf("sim_sph_fluid_2d scale=%lld particles=%d steps=%lld grid=%dx%d\n",
           (long long)scale, N_PARTICLES, (long long)steps, GRID_W, GRID_H);
    printf("result mean_rho_e6=%lld ke_e6=%lld interactions=%lld pos_checksum=%016llx\n",
           (long long)round_i64(mean_rho * 1.0e6),
           (long long)round_i64(ke * 1.0e6),
           (long long)st.interactions,
           (unsigned long long)pos_h);
    return 0;
}
