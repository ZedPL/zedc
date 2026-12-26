/*
 * 2D FLIP/PIC Hybrid Particle-in-Cell Incompressible Fluid Solver & Field Renderer.
 *
 * Simulates a deterministic 2D dam-break with an interior solid baffle on a 64x48 staggered MAC
 * grid using 4096 particles, bilinear P2G transfer with density drift compensation, 36-iteration
 * over-relaxed Gauss-Seidel (SOR) pressure projection, hybrid 90% FLIP / 10% PIC G2P velocity
 * update, and a final 2D fluid density/speed/pressure RGB8 rasterization pass.
 *
 * Uses strict IEEE-754 double arithmetic, zero libm calls, fixed-seed xorshift32 PRNG, and
 * 64-bit FNV-1a checksum verification for bit-exact C99 vs Pure-Zed parity.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 64
#define GRID_NY 48
#define GRID_CELLS (GRID_NX * GRID_NY)
#define NUM_PARTICLES 4096
#define BASE_STEPS 160
#define GS_ITERS 36
#define MAX_SCALE 1000000

#define CELL_AIR 0
#define CELL_FLUID 1
#define CELL_SOLID 2

#define CELL_H (1.0 / 64.0)
#define INV_H 64.0
#define HALF_H (0.5 / 64.0)
#define DT 0.008
#define GRAVITY (-9.81)
#define FLIP_RATIO 0.90
#define PIC_RATIO 0.10
#define SOR_OMEGA 1.70
#define REST_DENSITY 4.0
#define DRIFT_STIFFNESS 0.85
#define PRESSURE_SCALE (1000.0 * CELL_H / DT)
#define EPS_WEIGHT 1.0e-12
#define SCALE_E6 1.0e6

#define BAFFLE_X0 34
#define BAFFLE_X1 38
#define BAFFLE_Y0 1
#define BAFFLE_Y1 18

#define PRNG_SEED 0x9e3779b9u
#define U32_MASK 0xffffffffu
#define FNV64_OFF_HI 0xcbf29ce4u
#define FNV64_OFF_LO 0x84222325u
#define FNV64_PRIME_LO 435u
#define FNV64_PRIME_HI_SHIFT 256u

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double ke;
    double mean_y;
    double max_v2;
    double mean_p;
    int fluid_cells;
    int lum_sum;
    Hash64 digest;
} FluidSummary;

static inline int floor_int(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (int)(k - 1) : (int)k;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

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

static inline int clamp_u8(int x) {
    return clamp_int(x, 0, 255);
}

static inline uint32_t xorshift32(uint32_t s) {
    uint32_t x = s;
    x ^= (x << 13) & U32_MASK;
    x ^= (x >> 17) & U32_MASK;
    x ^= (x << 5) & U32_MASK;
    return x & U32_MASK;
}

static inline Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint32_t v_lo = (uint32_t)(uv & 0xffffffffULL);
    uint32_t v_hi = (uint32_t)((uv >> 32) & 0xffffffffULL);
    uint32_t xlo = h.lo ^ v_lo;
    uint32_t xhi = h.hi ^ v_hi;
    uint64_t plo = (uint64_t)xlo * (uint64_t)FNV64_PRIME_LO;
    uint32_t nlo = (uint32_t)(plo & 0xffffffffULL);
    uint64_t nhi64 = (uint64_t)xhi * (uint64_t)FNV64_PRIME_LO
        + (uint64_t)xlo * (uint64_t)FNV64_PRIME_HI_SHIFT
        + (plo >> 32);
    Hash64 out;
    out.hi = (uint32_t)(nhi64 & 0xffffffffULL);
    out.lo = nlo;
    return out;
}

static int is_solid_cell(int i, int j) {
    if (i == 0 || i == GRID_NX - 1 || j == 0 || j == GRID_NY - 1) return 1;
    if (i >= BAFFLE_X0 && i < BAFFLE_X1 && j >= BAFFLE_Y0 && j < BAFFLE_Y1) return 1;
    return 0;
}

static void init_solid_mask(double *solid) {
    for (int j = 0; j < GRID_NY; j++) {
        for (int i = 0; i < GRID_NX; i++) {
            solid[j * GRID_NX + i] = is_solid_cell(i, j) ? 0.0 : 1.0;
        }
    }
}

static void init_particles(double *px, double *py, double *vx, double *vy) {
    uint32_t rng = PRNG_SEED;
    int idx = 0;
    for (int gy = 0; gy < 64; gy++) {
        for (int gx = 0; gx < 64; gx++) {
            rng = xorshift32(rng);
            double jx = ((double)(rng & 1023u) / 1024.0 - 0.5) * 0.35 * CELL_H;
            rng = xorshift32(rng);
            double jy = ((double)(rng & 1023u) / 1024.0 - 0.5) * 0.35 * CELL_H;
            double x = (1.5 + (double)gx * 0.44) * CELL_H + jx;
            double y = (1.5 + (double)gy * 0.62) * CELL_H + jy;
            px[idx] = clamp_f64(x, 1.05 * CELL_H, (double)(GRID_NX - 2) * CELL_H);
            py[idx] = clamp_f64(y, 1.05 * CELL_H, (double)(GRID_NY - 2) * CELL_H);
            vx[idx] = 0.15;
            vy[idx] = 0.0;
            idx++;
        }
    }
}

static void integrate_particles(double *px, double *py, double *vx, double *vy) {
    double min_x = 1.02 * CELL_H;
    double max_x = ((double)(GRID_NX - 1) - 0.02) * CELL_H;
    double min_y = 1.02 * CELL_H;
    double max_y = ((double)(GRID_NY - 1) - 0.02) * CELL_H;
    double bx0 = (double)BAFFLE_X0 * CELL_H;
    double bx1 = (double)BAFFLE_X1 * CELL_H;
    double by1 = (double)BAFFLE_Y1 * CELL_H;
    double bmid_x = 0.5 * (bx0 + bx1);

    for (int k = 0; k < NUM_PARTICLES; k++) {
        double nvx = vx[k];
        double nvy = vy[k] + DT * GRAVITY;
        double npx = px[k] + DT * nvx;
        double npy = py[k] + DT * nvy;

        if (npx < min_x) {
            npx = min_x;
            nvx = 0.0;
        }
        if (npx > max_x) {
            npx = max_x;
            nvx = 0.0;
        }
        if (npy < min_y) {
            npy = min_y;
            nvy = 0.0;
        }
        if (npy > max_y) {
            npy = max_y;
            nvy = 0.0;
        }

        if (npx > bx0 && npx < bx1 && npy < by1) {
            double dl = npx - bx0;
            double dr = bx1 - npx;
            double dt_top = by1 - npy;
            if (dt_top <= dl && dt_top <= dr) {
                npy = by1 + 0.02 * CELL_H;
                if (nvy < 0.0) nvy = 0.0;
            } else if (npx < bmid_x) {
                npx = bx0 - 0.02 * CELL_H;
                if (nvx > 0.0) nvx = 0.0;
            } else {
                npx = bx1 + 0.02 * CELL_H;
                if (nvx < 0.0) nvx = 0.0;
            }
        }

        px[k] = npx;
        py[k] = npy;
        vx[k] = nvx;
        vy[k] = nvy;
    }
}

static void p2g_transfer(
    const double *px,
    const double *py,
    const double *vx,
    const double *vy,
    const double *solid,
    double *u,
    double *v,
    double *u_prev,
    double *v_prev,
    double *du_w,
    double *dv_w,
    double *density,
    int *cell_type
) {
    for (int c = 0; c < GRID_CELLS; c++) {
        u[c] = 0.0;
        v[c] = 0.0;
        du_w[c] = 0.0;
        dv_w[c] = 0.0;
        density[c] = 0.0;
        cell_type[c] = (solid[c] == 0.0) ? CELL_SOLID : CELL_AIR;
    }

    for (int k = 0; k < NUM_PARTICLES; k++) {
        double x = px[k];
        double y = py[k];
        int ci = clamp_int(floor_int(x * INV_H), 1, GRID_NX - 2);
        int cj = clamp_int(floor_int(y * INV_H), 1, GRID_NY - 2);
        int cidx = cj * GRID_NX + ci;
        if (cell_type[cidx] == CELL_AIR) {
            cell_type[cidx] = CELL_FLUID;
        }

        /* Splat density onto cell centers (shifted by HALF_H, HALF_H) */
        double dx_c = clamp_f64((x - HALF_H) * INV_H, 0.0, (double)(GRID_NX - 2));
        double dy_c = clamp_f64((y - HALF_H) * INV_H, 0.0, (double)(GRID_NY - 2));
        int xi_c = floor_int(dx_c);
        int yi_c = floor_int(dy_c);
        double fx_c = dx_c - (double)xi_c;
        double fy_c = dy_c - (double)yi_c;
        double sx_c = 1.0 - fx_c;
        double sy_c = 1.0 - fy_c;
        int d0 = yi_c * GRID_NX + xi_c;
        int d1 = d0 + 1;
        int d2 = d0 + GRID_NX;
        int d3 = d2 + 1;
        density[d0] += sx_c * sy_c;
        density[d1] += fx_c * sy_c;
        density[d2] += sx_c * fy_c;
        density[d3] += fx_c * fy_c;

        /* Splat u velocity (staggered at (0, HALF_H)) */
        double ux = clamp_f64(x * INV_H, 0.0, (double)(GRID_NX - 2));
        double uy = clamp_f64((y - HALF_H) * INV_H, 0.0, (double)(GRID_NY - 2));
        int u0i = floor_int(ux);
        int u0j = floor_int(uy);
        double ufx = ux - (double)u0i;
        double ufy = uy - (double)u0j;
        double usx = 1.0 - ufx;
        double usy = 1.0 - ufy;
        double uw0 = usx * usy;
        double uw1 = ufx * usy;
        double uw2 = usx * ufy;
        double uw3 = ufx * ufy;
        int ui0 = u0j * GRID_NX + u0i;
        int ui1 = ui0 + 1;
        int ui2 = ui0 + GRID_NX;
        int ui3 = ui2 + 1;
        double pvx = vx[k];
        u[ui0] += pvx * uw0;
        u[ui1] += pvx * uw1;
        u[ui2] += pvx * uw2;
        u[ui3] += pvx * uw3;
        du_w[ui0] += uw0;
        du_w[ui1] += uw1;
        du_w[ui2] += uw2;
        du_w[ui3] += uw3;

        /* Splat v velocity (staggered at (HALF_H, 0)) */
        double vx_g = clamp_f64((x - HALF_H) * INV_H, 0.0, (double)(GRID_NX - 2));
        double vy_g = clamp_f64(y * INV_H, 0.0, (double)(GRID_NY - 2));
        int v0i = floor_int(vx_g);
        int v0j = floor_int(vy_g);
        double vfx = vx_g - (double)v0i;
        double vfy = vy_g - (double)v0j;
        double vsx = 1.0 - vfx;
        double vsy = 1.0 - vfy;
        double vw0 = vsx * vsy;
        double vw1 = vfx * vsy;
        double vw2 = vsx * vfy;
        double vw3 = vfx * vfy;
        int vi0 = v0j * GRID_NX + v0i;
        int vi1 = vi0 + 1;
        int vi2 = vi0 + GRID_NX;
        int vi3 = vi2 + 1;
        double pvy = vy[k];
        v[vi0] += pvy * vw0;
        v[vi1] += pvy * vw1;
        v[vi2] += pvy * vw2;
        v[vi3] += pvy * vw3;
        dv_w[vi0] += vw0;
        dv_w[vi1] += vw1;
        dv_w[vi2] += vw2;
        dv_w[vi3] += vw3;
    }

    for (int c = 0; c < GRID_CELLS; c++) {
        if (du_w[c] > EPS_WEIGHT) u[c] = u[c] / du_w[c];
        if (dv_w[c] > EPS_WEIGHT) v[c] = v[c] / dv_w[c];
    }

    /* Enforce zero normal velocity on solid faces */
    for (int j = 0; j < GRID_NY; j++) {
        for (int i = 0; i < GRID_NX; i++) {
            int c = j * GRID_NX + i;
            int solid_c = (cell_type[c] == CELL_SOLID);
            if (solid_c || (i > 0 && cell_type[c - 1] == CELL_SOLID)) {
                u[c] = 0.0;
            }
            if (solid_c || (j > 0 && cell_type[c - GRID_NX] == CELL_SOLID)) {
                v[c] = 0.0;
            }
        }
    }

    for (int c = 0; c < GRID_CELLS; c++) {
        u_prev[c] = u[c];
        v_prev[c] = v[c];
    }
}

static void solve_incompressibility(
    double *u,
    double *v,
    double *p,
    const double *solid,
    const double *density,
    const int *cell_type
) {
    for (int c = 0; c < GRID_CELLS; c++) {
        p[c] = 0.0;
    }

    for (int it = 0; it < GS_ITERS; it++) {
        for (int j = 1; j < GRID_NY - 1; j++) {
            int row = j * GRID_NX;
            for (int i = 1; i < GRID_NX - 1; i++) {
                int c = row + i;
                if (cell_type[c] != CELL_FLUID) continue;

                double sx0 = solid[c - 1];
                double sx1 = solid[c + 1];
                double sy0 = solid[c - GRID_NX];
                double sy1 = solid[c + GRID_NX];
                double s_sum = sx0 + sx1 + sy0 + sy1;
                if (s_sum <= 0.0) continue;

                double div = (u[c + 1] - u[c]) + (v[c + GRID_NX] - v[c]);
                double comp = density[c] - REST_DENSITY;
                if (comp > 0.0) {
                    div = div - DRIFT_STIFFNESS * comp;
                }

                double dp = (0.0 - SOR_OMEGA * div) / s_sum;
                p[c] += dp * PRESSURE_SCALE;
                u[c] -= sx0 * dp;
                u[c + 1] += sx1 * dp;
                v[c] -= sy0 * dp;
                v[c + GRID_NX] += sy1 * dp;
            }
        }
    }
}

static void g2p_transfer(
    const double *px,
    const double *py,
    double *vx,
    double *vy,
    const double *u,
    const double *v,
    const double *u_prev,
    const double *v_prev,
    const int *cell_type
) {
    for (int k = 0; k < NUM_PARTICLES; k++) {
        double x = px[k];
        double y = py[k];

        /* Sample u */
        double ux = clamp_f64(x * INV_H, 0.0, (double)(GRID_NX - 2));
        double uy = clamp_f64((y - HALF_H) * INV_H, 0.0, (double)(GRID_NY - 2));
        int u0i = floor_int(ux);
        int u0j = floor_int(uy);
        double ufx = ux - (double)u0i;
        double ufy = uy - (double)u0j;
        double usx = 1.0 - ufx;
        double usy = 1.0 - ufy;
        int ui0 = u0j * GRID_NX + u0i;
        int ui1 = ui0 + 1;
        int ui2 = ui0 + GRID_NX;
        int ui3 = ui2 + 1;
        double vu0 = (cell_type[ui0] != CELL_AIR || (u0i > 0 && cell_type[ui0 - 1] != CELL_AIR)) ? 1.0 : 0.0;
        double vu1 = (cell_type[ui1] != CELL_AIR || cell_type[ui0] != CELL_AIR) ? 1.0 : 0.0;
        double vu2 = (cell_type[ui2] != CELL_AIR || (u0i > 0 && cell_type[ui2 - 1] != CELL_AIR)) ? 1.0 : 0.0;
        double vu3 = (cell_type[ui3] != CELL_AIR || cell_type[ui2] != CELL_AIR) ? 1.0 : 0.0;
        double uw0 = vu0 * usx * usy;
        double uw1 = vu1 * ufx * usy;
        double uw2 = vu2 * usx * ufy;
        double uw3 = vu3 * ufx * ufy;
        double uw_sum = uw0 + uw1 + uw2 + uw3;
        if (uw_sum > EPS_WEIGHT) {
            double inv_uw = 1.0 / uw_sum;
            double pic_u = (uw0 * u[ui0] + uw1 * u[ui1] + uw2 * u[ui2] + uw3 * u[ui3]) * inv_uw;
            double corr_u = (uw0 * (u[ui0] - u_prev[ui0])
                + uw1 * (u[ui1] - u_prev[ui1])
                + uw2 * (u[ui2] - u_prev[ui2])
                + uw3 * (u[ui3] - u_prev[ui3])) * inv_uw;
            double flip_u = vx[k] + corr_u;
            vx[k] = FLIP_RATIO * flip_u + PIC_RATIO * pic_u;
        }

        /* Sample v */
        double vx_g = clamp_f64((x - HALF_H) * INV_H, 0.0, (double)(GRID_NX - 2));
        double vy_g = clamp_f64(y * INV_H, 0.0, (double)(GRID_NY - 2));
        int v0i = floor_int(vx_g);
        int v0j = floor_int(vy_g);
        double vfx = vx_g - (double)v0i;
        double vfy = vy_g - (double)v0j;
        double vsx = 1.0 - vfx;
        double vsy = 1.0 - vfy;
        int vi0 = v0j * GRID_NX + v0i;
        int vi1 = vi0 + 1;
        int vi2 = vi0 + GRID_NX;
        int vi3 = vi2 + 1;
        double vv0 = (cell_type[vi0] != CELL_AIR || (v0j > 0 && cell_type[vi0 - GRID_NX] != CELL_AIR)) ? 1.0 : 0.0;
        double vv1 = (cell_type[vi1] != CELL_AIR || (v0j > 0 && cell_type[vi1 - GRID_NX] != CELL_AIR)) ? 1.0 : 0.0;
        double vv2 = (cell_type[vi2] != CELL_AIR || cell_type[vi0] != CELL_AIR) ? 1.0 : 0.0;
        double vv3 = (cell_type[vi3] != CELL_AIR || cell_type[vi1] != CELL_AIR) ? 1.0 : 0.0;
        double vw0 = vv0 * vsx * vsy;
        double vw1 = vv1 * vfx * vsy;
        double vw2 = vv2 * vsx * vfy;
        double vw3 = vv3 * vfx * vfy;
        double vw_sum = vw0 + vw1 + vw2 + vw3;
        if (vw_sum > EPS_WEIGHT) {
            double inv_vw = 1.0 / vw_sum;
            double pic_v = (vw0 * v[vi0] + vw1 * v[vi1] + vw2 * v[vi2] + vw3 * v[vi3]) * inv_vw;
            double corr_v = (vw0 * (v[vi0] - v_prev[vi0])
                + vw1 * (v[vi1] - v_prev[vi1])
                + vw2 * (v[vi2] - v_prev[vi2])
                + vw3 * (v[vi3] - v_prev[vi3])) * inv_vw;
            double flip_v = vy[k] + corr_v;
            vy[k] = FLIP_RATIO * flip_v + PIC_RATIO * pic_v;
        }
    }
}

static FluidSummary summarize_and_render(
    const double *px,
    const double *py,
    const double *vx,
    const double *vy,
    const double *u,
    const double *v,
    const double *p,
    const double *density,
    const int *cell_type
) {
    Hash64 h = {FNV64_OFF_HI, FNV64_OFF_LO};
    double ke = 0.0;
    double sum_y = 0.0;
    double max_v2 = 0.0;

    for (int k = 0; k < NUM_PARTICLES; k++) {
        double v2 = vx[k] * vx[k] + vy[k] * vy[k];
        ke += 0.5 * v2;
        sum_y += py[k];
        if (v2 > max_v2) max_v2 = v2;
        if ((k & 7) == 0) {
            h = fnv64_step(h, round_i64(px[k] * SCALE_E6));
            h = fnv64_step(h, round_i64(py[k] * SCALE_E6));
            h = fnv64_step(h, round_i64(vx[k] * SCALE_E6));
            h = fnv64_step(h, round_i64(vy[k] * SCALE_E6));
        }
    }

    int fluid_cells = 0;
    double sum_p = 0.0;
    int lum_sum = 0;

    for (int j = 0; j < GRID_NY; j++) {
        for (int i = 0; i < GRID_NX; i++) {
            int c = j * GRID_NX + i;
            int ct = cell_type[c];
            int r8 = 12;
            int g8 = 16;
            int b8 = 24;
            if (ct == CELL_SOLID) {
                r8 = 72;
                g8 = 78;
                b8 = 88;
            } else if (ct == CELL_FLUID) {
                fluid_cells++;
                sum_p += p[c];
                double uc = (i + 1 < GRID_NX) ? 0.5 * (u[c] + u[c + 1]) : u[c];
                double vc = (j + 1 < GRID_NY) ? 0.5 * (v[c] + v[c + GRID_NX]) : v[c];
                double spd2 = uc * uc + vc * vc;
                double dnorm = clamp_f64(density[c] / REST_DENSITY, 0.0, 2.0);
                double foam = clamp_f64(spd2 * 0.25, 0.0, 1.0);
                r8 = clamp_u8((int)round_i64(28.0 + 180.0 * foam));
                g8 = clamp_u8((int)round_i64(90.0 + 85.0 * dnorm * 0.5 + 70.0 * foam));
                b8 = clamp_u8((int)round_i64(165.0 + 45.0 * dnorm));
            }
            int lum = (54 * r8 + 183 * g8 + 19 * b8) / 256;
            lum_sum += lum;
            h = fnv64_step(h, (int64_t)((r8 << 16) | (g8 << 8) | b8));
        }
    }

    FluidSummary sm;
    sm.ke = ke;
    sm.mean_y = sum_y / (double)NUM_PARTICLES;
    sm.max_v2 = max_v2;
    sm.mean_p = (fluid_cells > 0) ? (sum_p / (double)fluid_cells) : 0.0;
    sm.fluid_cells = fluid_cells;
    sm.lum_sum = lum_sum;
    sm.digest = h;
    return sm;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > MAX_SCALE) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *px = (double *)malloc((size_t)NUM_PARTICLES * sizeof(double));
    double *py = (double *)malloc((size_t)NUM_PARTICLES * sizeof(double));
    double *vx = (double *)malloc((size_t)NUM_PARTICLES * sizeof(double));
    double *vy = (double *)malloc((size_t)NUM_PARTICLES * sizeof(double));
    double *u = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *v = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *u_prev = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *v_prev = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *du_w = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *dv_w = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *p = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *density = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    double *solid = (double *)calloc((size_t)GRID_CELLS, sizeof(double));
    int *cell_type = (int *)calloc((size_t)GRID_CELLS, sizeof(int));

    if (!px || !py || !vx || !vy || !u || !v || !u_prev || !v_prev || !du_w || !dv_w || !p || !density
        || !solid || !cell_type) {
        free(px);
        free(py);
        free(vx);
        free(vy);
        free(u);
        free(v);
        free(u_prev);
        free(v_prev);
        free(du_w);
        free(dv_w);
        free(p);
        free(density);
        free(solid);
        free(cell_type);
        return 1;
    }

    init_solid_mask(solid);
    init_particles(px, py, vx, vy);

    for (int step = 0; step < steps; step++) {
        integrate_particles(px, py, vx, vy);
        p2g_transfer(px, py, vx, vy, solid, u, v, u_prev, v_prev, du_w, dv_w, density, cell_type);
        solve_incompressibility(u, v, p, solid, density, cell_type);
        g2p_transfer(px, py, vx, vy, u, v, u_prev, v_prev, cell_type);
    }

    FluidSummary sm = summarize_and_render(px, py, vx, vy, u, v, p, density, cell_type);

    free(px);
    free(py);
    free(vx);
    free(vy);
    free(u);
    free(v);
    free(u_prev);
    free(v_prev);
    free(du_w);
    free(dv_w);
    free(p);
    free(density);
    free(solid);
    free(cell_type);

    printf("render_fluid_flip_pic_2d scale=%d nx=%d ny=%d particles=%d steps=%d gs_iters=%d\n",
           scale, GRID_NX, GRID_NY, NUM_PARTICLES, steps, GS_ITERS);
    printf("result fluid_cells=%d ke_e6=%lld mean_y_e6=%lld max_v2_e6=%lld mean_p_e6=%lld lum_sum=%d fnv64=%08x%08x\n",
           sm.fluid_cells,
           (long long)round_i64(sm.ke * SCALE_E6),
           (long long)round_i64(sm.mean_y * SCALE_E6),
           (long long)round_i64(sm.max_v2 * SCALE_E6),
           (long long)round_i64(sm.mean_p * SCALE_E6),
           sm.lum_sum,
           sm.digest.hi,
           sm.digest.lo);
    return 0;
}
