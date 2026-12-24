/*
 * 3D Smoothed-Particle Hydrodynamics (SPH) Dam-Break Fluid Simulation Benchmark (C99 Reference).
 *
 * Simulates 384 fluid particles (6x8x8 dam column) inside a [0, 1]^3 tank using:
 *   - Flat-array spatial hash grid (head[512], next[384]) with 27-neighbor cell stencil
 *   - Poly6 density kernel, linear Tait-like equation of state (non-negative pressure)
 *   - Spiky pressure gradient kernel & Viscosity Laplacian kernel (hardware sqrt, zero libm transcendentals)
 *   - Symplectic Euler time integration (N * 16 steps) with wall collision restitution
 *   - Deterministic total kinetic energy, mean density, max speed, neighbor interaction count,
 *     and split-32 64-bit FNV-1a checksum over final particle state.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_PARTICLES 384
#define INIT_NX 6
#define INIT_NY 8
#define INIT_NZ 8
#define BASE_STEPS 16
#define GRID_DIM 8
#define GRID_CELLS 512

static const double PI_VAL = 3.14159265358979323846;
static const double H_RAD = 0.125;
static const double H2_RAD = 0.015625;
static const double INV_H = 8.0;
static const double MASS = 0.35;
static const double RHO0 = 1000.0;
static const double GAS_K = 40.0;
static const double VISC_MU = 5.0;
static const double GRAV_Y = -9.81;
static const double DT = 0.0025;
static const double BOUND_MIN = 0.005;
static const double BOUND_MAX = 0.995;
static const double RESTITUTION = 0.5;
static const double EPS_R2 = 1.0e-18;

static const uint64_t FNV64_OFFSET = UINT64_C(14695981039346656037);
static const uint64_t FNV64_PRIME = UINT64_C(1099511628211);

typedef struct {
    double x[N_PARTICLES];
    double y[N_PARTICLES];
    double z[N_PARTICLES];
    double vx[N_PARTICLES];
    double vy[N_PARTICLES];
    double vz[N_PARTICLES];
    double rho[N_PARTICLES];
    double prs[N_PARTICLES];
    double fx[N_PARTICLES];
    double fy[N_PARTICLES];
    double fz[N_PARTICLES];
    int head[GRID_CELLS];
    int next[N_PARTICLES];
} SphState;

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline int clamp_cell(int c) {
    if (c < 0) {
        return 0;
    }
    if (c >= GRID_DIM) {
        return GRID_DIM - 1;
    }
    return c;
}

static inline int floor_cell(double coord) {
    int c = (int)(coord * INV_H);
    return clamp_cell(c);
}

static inline int cell_hash(int cx, int cy, int cz) {
    return (cz * GRID_DIM + cy) * GRID_DIM + cx;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint32_t)((u >> (k * 8)) & 0xFFu));
    }
    return h;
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
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void init_dam_break(SphState *st) {
    double sp = 0.07;
    int idx = 0;
    for (int iz = 0; iz < INIT_NZ; iz++) {
        for (int iy = 0; iy < INIT_NY; iy++) {
            for (int ix = 0; ix < INIT_NX; ix++) {
                int jx = ((idx * 7 + 3) % 5) - 2;
                int jz = ((idx * 11 + 1) % 5) - 2;
                st->x[idx] = 0.05 + (double)ix * sp + (double)jx * 0.0015;
                st->y[idx] = 0.05 + (double)iy * sp;
                st->z[idx] = 0.25 + (double)iz * sp + (double)jz * 0.0015;
                st->vx[idx] = 0.0;
                st->vy[idx] = 0.0;
                st->vz[idx] = 0.0;
                st->rho[idx] = RHO0;
                st->prs[idx] = 0.0;
                st->fx[idx] = 0.0;
                st->fy[idx] = 0.0;
                st->fz[idx] = 0.0;
                st->next[idx] = -1;
                idx++;
            }
        }
    }
    for (int c = 0; c < GRID_CELLS; c++) {
        st->head[c] = -1;
    }
}

static void build_grid(SphState *st) {
    for (int c = 0; c < GRID_CELLS; c++) {
        st->head[c] = -1;
    }
    for (int i = 0; i < N_PARTICLES; i++) {
        int cx = floor_cell(st->x[i]);
        int cy = floor_cell(st->y[i]);
        int cz = floor_cell(st->z[i]);
        int h = cell_hash(cx, cy, cz);
        st->next[i] = st->head[h];
        st->head[h] = i;
    }
}

static int64_t compute_density_pressure(SphState *st, double mass_poly6) {
    int64_t interactions = 0;
    for (int i = 0; i < N_PARTICLES; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        double zi = st->z[i];
        int cx = floor_cell(xi);
        int cy = floor_cell(yi);
        int cz = floor_cell(zi);
        int x0 = cx > 0 ? cx - 1 : 0;
        int x1 = cx + 1 < GRID_DIM ? cx + 1 : GRID_DIM - 1;
        int y0 = cy > 0 ? cy - 1 : 0;
        int y1 = cy + 1 < GRID_DIM ? cy + 1 : GRID_DIM - 1;
        int z0 = cz > 0 ? cz - 1 : 0;
        int z1 = cz + 1 < GRID_DIM ? cz + 1 : GRID_DIM - 1;

        double sum_w = 0.0;
        for (int nz = z0; nz <= z1; nz++) {
            for (int ny = y0; ny <= y1; ny++) {
                int base = (nz * GRID_DIM + ny) * GRID_DIM;
                for (int nx = x0; nx <= x1; nx++) {
                    int j = st->head[base + nx];
                    while (j >= 0) {
                        double dx = xi - st->x[j];
                        double dy = yi - st->y[j];
                        double dz = zi - st->z[j];
                        double r2 = dx * dx + dy * dy + dz * dz;
                        if (r2 < H2_RAD) {
                            double diff = H2_RAD - r2;
                            sum_w += diff * diff * diff;
                            if (j != i) {
                                interactions++;
                            }
                        }
                        j = st->next[j];
                    }
                }
            }
        }
        double rho_i = sum_w * mass_poly6;
        double p_raw = GAS_K * (rho_i - RHO0);
        st->rho[i] = rho_i;
        st->prs[i] = p_raw > 0.0 ? p_raw : 0.0;
    }
    return interactions;
}

static void compute_forces(SphState *st, double half_mass_spiky, double mass_visc) {
    for (int i = 0; i < N_PARTICLES; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        double zi = st->z[i];
        double vxi = st->vx[i];
        double vyi = st->vy[i];
        double vzi = st->vz[i];
        double rhoi = st->rho[i];
        double pi = st->prs[i];
        int cx = floor_cell(xi);
        int cy = floor_cell(yi);
        int cz = floor_cell(zi);
        int x0 = cx > 0 ? cx - 1 : 0;
        int x1 = cx + 1 < GRID_DIM ? cx + 1 : GRID_DIM - 1;
        int y0 = cy > 0 ? cy - 1 : 0;
        int y1 = cy + 1 < GRID_DIM ? cy + 1 : GRID_DIM - 1;
        int z0 = cz > 0 ? cz - 1 : 0;
        int z1 = cz + 1 < GRID_DIM ? cz + 1 : GRID_DIM - 1;

        double ax = 0.0;
        double ay = 0.0;
        double az = 0.0;
        for (int nz = z0; nz <= z1; nz++) {
            for (int ny = y0; ny <= y1; ny++) {
                int base = (nz * GRID_DIM + ny) * GRID_DIM;
                for (int nx = x0; nx <= x1; nx++) {
                    int j = st->head[base + nx];
                    while (j >= 0) {
                        double dx = xi - st->x[j];
                        double dy = yi - st->y[j];
                        double dz = zi - st->z[j];
                        double r2 = dx * dx + dy * dy + dz * dz;
                        if (r2 < H2_RAD && r2 > EPS_R2) {
                            double r = sqrt(r2);
                            double hr = H_RAD - r;
                            double inv_rhoj = 1.0 / st->rho[j];
                            double p_s = half_mass_spiky * (pi + st->prs[j]) * inv_rhoj
                                         * (hr * hr) / r;
                            double v_s = mass_visc * inv_rhoj * hr;
                            double fx_ij = dx * p_s + (st->vx[j] - vxi) * v_s;
                            double fy_ij = dy * p_s + (st->vy[j] - vyi) * v_s;
                            double fz_ij = dz * p_s + (st->vz[j] - vzi) * v_s;
                            ax = ax + fx_ij;
                            ay = ay + fy_ij;
                            az = az + fz_ij;
                        }
                        j = st->next[j];
                    }
                }
            }
        }
        double inv_rhoi = 1.0 / rhoi;
        st->fx[i] = ax * inv_rhoi;
        st->fy[i] = ay * inv_rhoi + GRAV_Y;
        st->fz[i] = az * inv_rhoi;
    }
}

static void integrate_and_collide(SphState *st) {
    for (int i = 0; i < N_PARTICLES; i++) {
        double nvx = st->vx[i] + DT * st->fx[i];
        double nvy = st->vy[i] + DT * st->fy[i];
        double nvz = st->vz[i] + DT * st->fz[i];
        double nx = st->x[i] + DT * nvx;
        double ny = st->y[i] + DT * nvy;
        double nz = st->z[i] + DT * nvz;

        if (nx < BOUND_MIN) {
            nx = BOUND_MIN;
            if (nvx < 0.0) nvx = (0.0 - RESTITUTION) * nvx;
        } else if (nx > BOUND_MAX) {
            nx = BOUND_MAX;
            if (nvx > 0.0) nvx = (0.0 - RESTITUTION) * nvx;
        }
        if (ny < BOUND_MIN) {
            ny = BOUND_MIN;
            if (nvy < 0.0) nvy = (0.0 - RESTITUTION) * nvy;
        } else if (ny > BOUND_MAX) {
            ny = BOUND_MAX;
            if (nvy > 0.0) nvy = (0.0 - RESTITUTION) * nvy;
        }
        if (nz < BOUND_MIN) {
            nz = BOUND_MIN;
            if (nvz < 0.0) nvz = (0.0 - RESTITUTION) * nvz;
        } else if (nz > BOUND_MAX) {
            nz = BOUND_MAX;
            if (nvz > 0.0) nvz = (0.0 - RESTITUTION) * nvz;
        }

        st->x[i] = nx;
        st->y[i] = ny;
        st->z[i] = nz;
        st->vx[i] = nvx;
        st->vy[i] = nvy;
        st->vz[i] = nvz;
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * BASE_STEPS;

    double h3 = H_RAD * H_RAD * H_RAD;
    double h6 = h3 * h3;
    double h9 = h6 * h3;
    double poly6 = 315.0 / (64.0 * PI_VAL * h9);
    double spiky = 45.0 / (PI_VAL * h6);
    double mass_poly6 = MASS * poly6;
    double half_mass_spiky = 0.5 * MASS * spiky;
    double mass_visc = VISC_MU * MASS * spiky;

    SphState *st = (SphState *)malloc(sizeof(SphState));
    if (!st) {
        return 1;
    }
    init_dam_break(st);

    int64_t total_interactions = 0;
    for (int s = 0; s < steps; s++) {
        build_grid(st);
        total_interactions += compute_density_pressure(st, mass_poly6);
        compute_forces(st, half_mass_spiky, mass_visc);
        integrate_and_collide(st);
    }

    double total_ke = 0.0;
    double sum_rho = 0.0;
    double max_speed2 = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < N_PARTICLES; i++) {
        double v2 = st->vx[i] * st->vx[i] + st->vy[i] * st->vy[i] + st->vz[i] * st->vz[i];
        total_ke += 0.5 * MASS * v2;
        sum_rho += st->rho[i];
        if (v2 > max_speed2) {
            max_speed2 = v2;
        }
        h = fnv64_i64(h, round_i64(st->x[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->y[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->z[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->vx[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->vy[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->vz[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->rho[i] * 1.0e3));
    }
    double mean_rho = sum_rho / (double)N_PARTICLES;
    double max_speed = sqrt(max_speed2);

    printf("sph_fluid_3d scale=%d particles=%d steps=%d grid=%dx%dx%d\n",
           scale, N_PARTICLES, steps, GRID_DIM, GRID_DIM, GRID_DIM);
    printf("result ke_e6=%lld mean_rho_e6=%lld max_speed_e6=%lld interactions=%lld fnv64=%016llx\n",
           (long long)round_i64(total_ke * 1.0e6),
           (long long)round_i64(mean_rho * 1.0e6),
           (long long)round_i64(max_speed * 1.0e6),
           (long long)total_interactions,
           (unsigned long long)h);

    free(st);
    return 0;
}
