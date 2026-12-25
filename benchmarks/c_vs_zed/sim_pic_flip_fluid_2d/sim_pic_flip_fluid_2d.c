#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/*
 * 2D PIC/FLIP Particle-in-Cell Incompressible Fluid Simulation Benchmark
 *
 * 40x40 MAC staggered grid with 2,400 fluid particles (dam column + falling droplet):
 *   1. Cell classification (SOLID boundary ring, AIR free surface, FLUID interior)
 *   2. Bilinear Particle-to-Grid (P2G) velocity scatter onto staggered u/v faces
 *   3. Gravity forcing and solid-wall no-penetration boundary conditions
 *   4. In-place Gauss-Seidel SOR pressure projection (Dirichlet p=0 in AIR, Neumann on SOLID)
 *   5. Bilinear Grid-to-Particle (G2P) 92% FLIP / 8% PIC velocity transfer
 *   6. RK2 (midpoint) particle advection with domain clamping and wall restitution
 */

#define NX 40
#define NY 40
#define CELLS (NX * NY)
#define U_STRIDE (NX + 1)
#define U_LEN ((NX + 1) * NY)
#define V_LEN (NX * (NY + 1))
#define N_PART 2400
#define BASE_STEPS 320
#define GS_ITERS 30

#define CELL_AIR 0
#define CELL_FLUID 1
#define CELL_SOLID 2

static const double H_CELL = 1.0 / 40.0;
static const double INV_H = 40.0;
static const double DT = 0.008;
static const double HALF_DT = 0.004;
static const double GRAV_Y = -9.81;
static const double FLIP_ALPHA = 0.92;
static const double PIC_ALPHA = 0.08;
static const double SOR_OMEGA = 1.65;
static const double RESTITUTION = 0.25;
static const double WALL_MIN = 1.001 / 40.0;
static const double WALL_MAX = 38.999 / 40.0;

typedef struct {
    double px[N_PART];
    double py[N_PART];
    double vx[N_PART];
    double vy[N_PART];
    double u[U_LEN];
    double u_prev[U_LEN];
    double u_w[U_LEN];
    double v[V_LEN];
    double v_prev[V_LEN];
    double v_w[V_LEN];
    double p[CELLS];
    double rhs[CELLS];
    int ctype[CELLS];
} FluidSim;

static inline int idx_c(int i, int j) { return j * NX + i; }
static inline int idx_u(int i, int j) { return j * U_STRIDE + i; }
static inline int idx_v(int i, int j) { return j * NX + i; }

static inline double dabs(double x) { return x < 0.0 ? -x : x; }

static inline double dclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline int iclamp(int x, int lo, int hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static uint32_t lcg_next(uint32_t *state) {
    uint64_t s = (uint64_t)(*state) * 1664525ULL + 1013904223ULL;
    *state = (uint32_t)(s & 0xffffffffULL);
    return *state;
}

static double rand_unit(uint32_t *state) {
    uint32_t r = lcg_next(state);
    return (double)(r >> 8) * (1.0 / 16777216.0);
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 0xffULL;
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') return def_val;
        int64_t nxt = acc * 10 + (int64_t)(c - '0');
        if (nxt > 1000000) return def_val;
        acc = nxt;
    }
    return acc > 0 ? acc : def_val;
}

static void init_sim(FluidSim *sim) {
    uint32_t rng = 0x51a7beefU;
    /* 2000 particles in left dam column (40 x 50), 400 in suspended droplet (20 x 20) */
    for (int p = 0; p < 2000; p++) {
        int gx = p % 40;
        int gy = p / 40;
        double jx = (rand_unit(&rng) - 0.5) * 0.15 * H_CELL;
        double jy = (rand_unit(&rng) - 0.5) * 0.15 * H_CELL;
        double x = (1.5 + ((double)gx + 0.5) * 0.375) * H_CELL + jx;
        double y = (1.5 + ((double)gy + 0.5) * 0.50) * H_CELL + jy;
        sim->px[p] = dclamp(x, WALL_MIN, WALL_MAX);
        sim->py[p] = dclamp(y, WALL_MIN, WALL_MAX);
        sim->vx[p] = 0.15 * (y - 0.35);
        sim->vy[p] = -0.05 * (x - 0.2);
    }
    for (int k = 0; k < 400; k++) {
        int p = 2000 + k;
        int gx = k % 20;
        int gy = k / 20;
        double jx = (rand_unit(&rng) - 0.5) * 0.15 * H_CELL;
        double jy = (rand_unit(&rng) - 0.5) * 0.15 * H_CELL;
        double x = (22.0 + ((double)gx + 0.5) * 0.45) * H_CELL + jx;
        double y = (24.0 + ((double)gy + 0.5) * 0.40) * H_CELL + jy;
        sim->px[p] = dclamp(x, WALL_MIN, WALL_MAX);
        sim->py[p] = dclamp(y, WALL_MIN, WALL_MAX);
        sim->vx[p] = -0.35;
        sim->vy[p] = -0.60;
    }
    for (int i = 0; i < U_LEN; i++) {
        sim->u[i] = 0.0;
        sim->u_prev[i] = 0.0;
        sim->u_w[i] = 0.0;
    }
    for (int i = 0; i < V_LEN; i++) {
        sim->v[i] = 0.0;
        sim->v_prev[i] = 0.0;
        sim->v_w[i] = 0.0;
    }
    for (int c = 0; c < CELLS; c++) {
        sim->p[c] = 0.0;
        sim->rhs[c] = 0.0;
        sim->ctype[c] = CELL_AIR;
    }
}

static void classify_cells(FluidSim *sim) {
    for (int j = 0; j < NY; j++) {
        for (int i = 0; i < NX; i++) {
            int is_wall = (i == 0 || i == NX - 1 || j == 0 || j == NY - 1);
            sim->ctype[idx_c(i, j)] = is_wall ? CELL_SOLID : CELL_AIR;
        }
    }
    for (int p = 0; p < N_PART; p++) {
        int ci = iclamp((int)(sim->px[p] * INV_H), 1, NX - 2);
        int cj = iclamp((int)(sim->py[p] * INV_H), 1, NY - 2);
        sim->ctype[idx_c(ci, cj)] = CELL_FLUID;
    }
}

static void particles_to_grid(FluidSim *sim) {
    for (int i = 0; i < U_LEN; i++) {
        sim->u[i] = 0.0;
        sim->u_w[i] = 0.0;
    }
    for (int i = 0; i < V_LEN; i++) {
        sim->v[i] = 0.0;
        sim->v_w[i] = 0.0;
    }
    for (int p = 0; p < N_PART; p++) {
        double ux = dclamp(sim->px[p] * INV_H, 0.0, (double)(NX - 1) - 1.0e-6);
        double uy = dclamp(sim->py[p] * INV_H - 0.5, 0.0, (double)(NY - 2) + 0.999999);
        int ui = (int)ux;
        int uj = (int)uy;
        double fx = ux - (double)ui;
        double fy = uy - (double)uj;
        double w00 = (1.0 - fx) * (1.0 - fy);
        double w10 = fx * (1.0 - fy);
        double w01 = (1.0 - fx) * fy;
        double w11 = fx * fy;
        double vx = sim->vx[p];
        int i00 = idx_u(ui, uj);
        int i10 = idx_u(ui + 1, uj);
        int i01 = idx_u(ui, uj + 1);
        int i11 = idx_u(ui + 1, uj + 1);
        sim->u[i00] = sim->u[i00] + w00 * vx;
        sim->u_w[i00] = sim->u_w[i00] + w00;
        sim->u[i10] = sim->u[i10] + w10 * vx;
        sim->u_w[i10] = sim->u_w[i10] + w10;
        sim->u[i01] = sim->u[i01] + w01 * vx;
        sim->u_w[i01] = sim->u_w[i01] + w01;
        sim->u[i11] = sim->u[i11] + w11 * vx;
        sim->u_w[i11] = sim->u_w[i11] + w11;

        double vx_c = dclamp(sim->px[p] * INV_H - 0.5, 0.0, (double)(NX - 2) + 0.999999);
        double vy_c = dclamp(sim->py[p] * INV_H, 0.0, (double)(NY - 1) - 1.0e-6);
        int vi = (int)vx_c;
        int vj = (int)vy_c;
        double gx = vx_c - (double)vi;
        double gy = vy_c - (double)vj;
        double v00 = (1.0 - gx) * (1.0 - gy);
        double v10 = gx * (1.0 - gy);
        double v01 = (1.0 - gx) * gy;
        double v11 = gx * gy;
        double vy = sim->vy[p];
        int j00 = idx_v(vi, vj);
        int j10 = idx_v(vi + 1, vj);
        int j01 = idx_v(vi, vj + 1);
        int j11 = idx_v(vi + 1, vj + 1);
        sim->v[j00] = sim->v[j00] + v00 * vy;
        sim->v_w[j00] = sim->v_w[j00] + v00;
        sim->v[j10] = sim->v[j10] + v10 * vy;
        sim->v_w[j10] = sim->v_w[j10] + v10;
        sim->v[j01] = sim->v[j01] + v01 * vy;
        sim->v_w[j01] = sim->v_w[j01] + v01;
        sim->v[j11] = sim->v[j11] + v11 * vy;
        sim->v_w[j11] = sim->v_w[j11] + v11;
    }
    for (int i = 0; i < U_LEN; i++) {
        double val = (sim->u_w[i] > 1.0e-12) ? (sim->u[i] / sim->u_w[i]) : 0.0;
        sim->u[i] = val;
        sim->u_prev[i] = val;
    }
    for (int i = 0; i < V_LEN; i++) {
        double val = (sim->v_w[i] > 1.0e-12) ? (sim->v[i] / sim->v_w[i]) : 0.0;
        sim->v[i] = val;
        sim->v_prev[i] = val;
    }
}

static void enforce_wall_bc(FluidSim *sim) {
    for (int j = 0; j < NY; j++) {
        sim->u[idx_u(0, j)] = 0.0;
        sim->u[idx_u(1, j)] = 0.0;
        sim->u[idx_u(NX - 1, j)] = 0.0;
        sim->u[idx_u(NX, j)] = 0.0;
    }
    for (int i = 0; i < NX; i++) {
        sim->v[idx_v(i, 0)] = 0.0;
        sim->v[idx_v(i, 1)] = 0.0;
        sim->v[idx_v(i, NY - 1)] = 0.0;
        sim->v[idx_v(i, NY)] = 0.0;
    }
}

static void apply_gravity(FluidSim *sim) {
    double dv = DT * GRAV_Y;
    for (int j = 1; j < NY; j++) {
        for (int i = 1; i < NX - 1; i++) {
            int c_bot = sim->ctype[idx_c(i, j - 1)];
            int c_top = sim->ctype[idx_c(i, j)];
            if (c_bot == CELL_FLUID || c_top == CELL_FLUID) {
                int idx = idx_v(i, j);
                sim->v[idx] = sim->v[idx] + dv;
            }
        }
    }
}

static void project_pressure(FluidSim *sim) {
    for (int c = 0; c < CELLS; c++) {
        sim->p[c] = 0.0;
        sim->rhs[c] = 0.0;
    }
    for (int j = 1; j < NY - 1; j++) {
        for (int i = 1; i < NX - 1; i++) {
            int c = idx_c(i, j);
            if (sim->ctype[c] == CELL_FLUID) {
                double div = sim->u[idx_u(i + 1, j)] - sim->u[idx_u(i, j)]
                             + sim->v[idx_v(i, j + 1)] - sim->v[idx_v(i, j)];
                sim->rhs[c] = -div;
            }
        }
    }
    for (int it = 0; it < GS_ITERS; it++) {
        for (int j = 1; j < NY - 1; j++) {
            for (int i = 1; i < NX - 1; i++) {
                int c = idx_c(i, j);
                if (sim->ctype[c] != CELL_FLUID) continue;
                double sum_p = 0.0;
                double diag = 0.0;
                int c_l = idx_c(i - 1, j);
                int c_r = idx_c(i + 1, j);
                int c_b = idx_c(i, j - 1);
                int c_t = idx_c(i, j + 1);
                if (sim->ctype[c_l] != CELL_SOLID) {
                    diag = diag + 1.0;
                    if (sim->ctype[c_l] == CELL_FLUID) sum_p = sum_p + sim->p[c_l];
                }
                if (sim->ctype[c_r] != CELL_SOLID) {
                    diag = diag + 1.0;
                    if (sim->ctype[c_r] == CELL_FLUID) sum_p = sum_p + sim->p[c_r];
                }
                if (sim->ctype[c_b] != CELL_SOLID) {
                    diag = diag + 1.0;
                    if (sim->ctype[c_b] == CELL_FLUID) sum_p = sum_p + sim->p[c_b];
                }
                if (sim->ctype[c_t] != CELL_SOLID) {
                    diag = diag + 1.0;
                    if (sim->ctype[c_t] == CELL_FLUID) sum_p = sum_p + sim->p[c_t];
                }
                if (diag > 0.0) {
                    double p_gs = (sum_p + sim->rhs[c]) / diag;
                    sim->p[c] = sim->p[c] + SOR_OMEGA * (p_gs - sim->p[c]);
                }
            }
        }
    }
    for (int j = 1; j < NY - 1; j++) {
        for (int i = 2; i < NX - 1; i++) {
            int c_l = idx_c(i - 1, j);
            int c_r = idx_c(i, j);
            if (sim->ctype[c_l] == CELL_FLUID || sim->ctype[c_r] == CELL_FLUID) {
                double pl = (sim->ctype[c_l] == CELL_FLUID) ? sim->p[c_l] : 0.0;
                double pr = (sim->ctype[c_r] == CELL_FLUID) ? sim->p[c_r] : 0.0;
                int ui = idx_u(i, j);
                sim->u[ui] = sim->u[ui] - (pr - pl);
            }
        }
    }
    for (int j = 2; j < NY - 1; j++) {
        for (int i = 1; i < NX - 1; i++) {
            int c_b = idx_c(i, j - 1);
            int c_t = idx_c(i, j);
            if (sim->ctype[c_b] == CELL_FLUID || sim->ctype[c_t] == CELL_FLUID) {
                double pb = (sim->ctype[c_b] == CELL_FLUID) ? sim->p[c_b] : 0.0;
                double pt = (sim->ctype[c_t] == CELL_FLUID) ? sim->p[c_t] : 0.0;
                int vi = idx_v(i, j);
                sim->v[vi] = sim->v[vi] - (pt - pb);
            }
        }
    }
}

static double sample_u(const double *u, double x, double y) {
    double ux = dclamp(x * INV_H, 0.0, (double)(NX - 1) - 1.0e-6);
    double uy = dclamp(y * INV_H - 0.5, 0.0, (double)(NY - 2) + 0.999999);
    int ui = (int)ux;
    int uj = (int)uy;
    double fx = ux - (double)ui;
    double fy = uy - (double)uj;
    double a = u[idx_u(ui, uj)] * (1.0 - fx) + u[idx_u(ui + 1, uj)] * fx;
    double b = u[idx_u(ui, uj + 1)] * (1.0 - fx) + u[idx_u(ui + 1, uj + 1)] * fx;
    return a * (1.0 - fy) + b * fy;
}

static double sample_v(const double *v, double x, double y) {
    double vx = dclamp(x * INV_H - 0.5, 0.0, (double)(NX - 2) + 0.999999);
    double vy = dclamp(y * INV_H, 0.0, (double)(NY - 1) - 1.0e-6);
    int vi = (int)vx;
    int vj = (int)vy;
    double gx = vx - (double)vi;
    double gy = vy - (double)vj;
    double a = v[idx_v(vi, vj)] * (1.0 - gx) + v[idx_v(vi + 1, vj)] * gx;
    double b = v[idx_v(vi, vj + 1)] * (1.0 - gx) + v[idx_v(vi + 1, vj + 1)] * gx;
    return a * (1.0 - gy) + b * gy;
}

static void grid_to_particles_and_advect_rk2(FluidSim *sim) {
    for (int p = 0; p < N_PART; p++) {
        double x = sim->px[p];
        double y = sim->py[p];
        double u_pic = sample_u(sim->u, x, y);
        double v_pic = sample_v(sim->v, x, y);
        double u_old = sample_u(sim->u_prev, x, y);
        double v_old = sample_v(sim->v_prev, x, y);
        double nvx = FLIP_ALPHA * (sim->vx[p] + (u_pic - u_old)) + PIC_ALPHA * u_pic;
        double nvy = FLIP_ALPHA * (sim->vy[p] + (v_pic - v_old)) + PIC_ALPHA * v_pic;

        /* RK2 midpoint advection using the divergence-free grid velocity field */
        double mx = dclamp(x + HALF_DT * u_pic, WALL_MIN, WALL_MAX);
        double my = dclamp(y + HALF_DT * v_pic, WALL_MIN, WALL_MAX);
        double u_mid = sample_u(sim->u, mx, my);
        double v_mid = sample_v(sim->v, mx, my);
        double nx = x + DT * u_mid;
        double ny = y + DT * v_mid;

        if (nx < WALL_MIN) {
            nx = WALL_MIN;
            if (nvx < 0.0) nvx = -RESTITUTION * nvx;
        } else if (nx > WALL_MAX) {
            nx = WALL_MAX;
            if (nvx > 0.0) nvx = -RESTITUTION * nvx;
        }
        if (ny < WALL_MIN) {
            ny = WALL_MIN;
            if (nvy < 0.0) nvy = -RESTITUTION * nvy;
        } else if (ny > WALL_MAX) {
            ny = WALL_MAX;
            if (nvy > 0.0) nvy = -RESTITUTION * nvy;
        }
        sim->px[p] = nx;
        sim->py[p] = ny;
        sim->vx[p] = nvx;
        sim->vy[p] = nvy;
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = scale * BASE_STEPS;
    FluidSim *sim = (FluidSim *)calloc(1, sizeof(FluidSim));
    if (!sim) return 1;

    init_sim(sim);
    for (int64_t s = 0; s < steps; s++) {
        classify_cells(sim);
        particles_to_grid(sim);
        apply_gravity(sim);
        enforce_wall_bc(sim);
        project_pressure(sim);
        enforce_wall_bc(sim);
        grid_to_particles_and_advect_rk2(sim);
    }

    int fluid_cells = 0;
    double max_div = 0.0;
    for (int j = 1; j < NY - 1; j++) {
        for (int i = 1; i < NX - 1; i++) {
            int c = idx_c(i, j);
            if (sim->ctype[c] == CELL_FLUID) {
                fluid_cells++;
                double div = dabs(sim->u[idx_u(i + 1, j)] - sim->u[idx_u(i, j)]
                                  + sim->v[idx_v(i, j + 1)] - sim->v[idx_v(i, j)]);
                if (div > max_div) max_div = div;
            }
        }
    }

    double ke = 0.0;
    double sum_x = 0.0;
    double sum_y = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int p = 0; p < N_PART; p++) {
        double vx = sim->vx[p];
        double vy = sim->vy[p];
        ke = ke + 0.5 * (vx * vx + vy * vy);
        sum_x = sum_x + sim->px[p];
        sum_y = sum_y + sim->py[p];
        h = fnv64_i64(h, round_i64(sim->px[p] * 1.0e6));
        h = fnv64_i64(h, round_i64(sim->py[p] * 1.0e6));
        h = fnv64_i64(h, round_i64(vx * 1.0e6));
        h = fnv64_i64(h, round_i64(vy * 1.0e6));
    }
    for (int c = 0; c < CELLS; c++) {
        h = fnv64_i64(h, round_i64(sim->p[c] * 1.0e6));
    }
    double com_x = sum_x / (double)N_PART;
    double com_y = sum_y / (double)N_PART;

    printf("sim_pic_flip_fluid_2d scale=%lld grid=%dx%d particles=%d steps=%lld gs_iters=%d\n",
           (long long)scale, NX, NY, N_PART, (long long)steps, GS_ITERS);
    printf("result fluid_cells=%d max_div_e6=%lld ke_e6=%lld com_x_e6=%lld com_y_e6=%lld checksum=%016llx\n",
           fluid_cells,
           (long long)round_i64(max_div * 1.0e6),
           (long long)round_i64(ke * 1.0e6),
           (long long)round_i64(com_x * 1.0e6),
           (long long)round_i64(com_y * 1.0e6),
           (unsigned long long)h);

    free(sim);
    return 0;
}
