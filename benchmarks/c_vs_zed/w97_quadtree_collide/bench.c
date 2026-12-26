/*
 * 2D Spatial Grid / Quadtree Broad-Phase Circle Collision Benchmark (C99).
 *
 * Simulates N = 8,192 moving circular bodies over 32 ticks in a [0, 256]^2
 * domain using a uniform 128x128 spatial grid (depth-7 quadtree leaf level,
 * cell size 2.0) with intrusive linked lists for O(N) broad-phase neighbor
 * culling and strict IEEE-754 f64 elastic impulse + overlap resolution
 * (-ffp-contract=off).
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 8192
#define N_TICKS 32
#define GRID_DIM 128
#define N_CELLS 16384

#define WORLD_SIZE 256.0
#define CELL_SIZE 2.0
#define INV_CELL_SIZE 0.5
#define DT 0.05
#define RAD_MIN 0.45
#define RAD_SPAN 0.50
#define VEL_SCALE 12.0
#define RESTITUTION 0.85
#define WALL_RESTITUTION 0.90
#define SEP_SLOP 0.5
#define EPS_DIST 1.0e-12
#define HALF_VAL 0.5
#define IMPULSE_PRINT_SCALE 1.0e4

#define LCG_SEED 1337LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define LCG_MASK 2147483647LL
#define LCG_HALF_DIV 1073741824.0
#define LCG_FULL_DIV 2147483648.0

#define FNV_INIT_HI 3421674724U
#define FNV_INIT_LO 2216829733U
#define FNV_PRIME_LO 435ULL
#define FNV_PRIME_HI_SHIFT 256ULL
#define MASK_U32 0xFFFFFFFFULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + HALF_VAL) : (x - HALF_VAL));
}

static double abs_f64(double x) {
    return x >= 0.0 ? x : (0.0 - x);
}

static int clamp_cell(int c) {
    if (c < 0) {
        return 0;
    }
    if (c >= GRID_DIM) {
        return GRID_DIM - 1;
    }
    return c;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 f64_ieee_words(double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    U64 out;
    out.hi = (uint32_t)((bits >> 32) & MASK_U32);
    out.lo = (uint32_t)(bits & MASK_U32);
    return out;
}

static U64 fnv_step_words(U64 h, U64 w) {
    uint64_t xlo = (uint64_t)(h.lo ^ w.lo);
    uint64_t xhi = (uint64_t)(h.hi ^ w.hi);
    uint64_t plo = xlo * FNV_PRIME_LO;
    U64 out;
    out.hi = (uint32_t)((xhi * FNV_PRIME_LO + xlo * FNV_PRIME_HI_SHIFT + (plo >> 32)) & MASK_U32);
    out.lo = (uint32_t)(plo & MASK_U32);
    return out;
}

static U64 fnv_step_int(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 w;
    w.hi = (uint32_t)((uv >> 32) & MASK_U32);
    w.lo = (uint32_t)(uv & MASK_U32);
    return fnv_step_words(h, w);
}

static U64 fnv_f64_bits(U64 h, double x) {
    return fnv_step_words(h, f64_ieee_words(x));
}

static void init_bodies(double *px, double *py, double *vx, double *vy, double *rad, double *inv_m) {
    int64_t s = LCG_SEED;
    for (int i = 0; i < N_BODIES; ++i) {
        s = lcg_next(s);
        double u_r = (double)s / LCG_FULL_DIV;
        double r = RAD_MIN + RAD_SPAN * u_r;

        s = lcg_next(s);
        double u_x = (double)s / LCG_FULL_DIV;
        s = lcg_next(s);
        double u_y = (double)s / LCG_FULL_DIV;
        double span = WORLD_SIZE - 2.0 * r;
        double x = r + span * u_x;
        double y = r + span * u_y;

        s = lcg_next(s);
        double u_vx = (double)s / LCG_HALF_DIV - 1.0;
        s = lcg_next(s);
        double u_vy = (double)s / LCG_HALF_DIV - 1.0;

        px[i] = x;
        py[i] = y;
        vx[i] = VEL_SCALE * u_vx;
        vy[i] = VEL_SCALE * u_vy;
        rad[i] = r;
        inv_m[i] = 1.0 / (r * r);
    }
}

static void integrate_and_bounce(double *px, double *py, double *vx, double *vy, const double *rad) {
    for (int i = 0; i < N_BODIES; ++i) {
        double r = rad[i];
        double hi = WORLD_SIZE - r;
        double nvx = vx[i];
        double nvy = vy[i];
        double nx = px[i] + nvx * DT;
        double ny = py[i] + nvy * DT;

        if (nx < r) {
            nx = r;
            nvx = abs_f64(nvx) * WALL_RESTITUTION;
        } else if (nx > hi) {
            nx = hi;
            nvx = 0.0 - abs_f64(nvx) * WALL_RESTITUTION;
        }

        if (ny < r) {
            ny = r;
            nvy = abs_f64(nvy) * WALL_RESTITUTION;
        } else if (ny > hi) {
            ny = hi;
            nvy = 0.0 - abs_f64(nvy) * WALL_RESTITUTION;
        }

        px[i] = nx;
        py[i] = ny;
        vx[i] = nvx;
        vy[i] = nvy;
    }
}

static void build_grid(const double *px, const double *py, int *head, int *next) {
    for (int c = 0; c < N_CELLS; ++c) {
        head[c] = -1;
    }
    for (int i = 0; i < N_BODIES; ++i) {
        int cx = clamp_cell((int)(px[i] * INV_CELL_SIZE));
        int cy = clamp_cell((int)(py[i] * INV_CELL_SIZE));
        int cell = cy * GRID_DIM + cx;
        next[i] = head[cell];
        head[cell] = i;
    }
}

typedef struct {
    int64_t collisions;
    double impulse;
} TickStats;

static TickStats resolve_collisions(
    double *px,
    double *py,
    double *vx,
    double *vy,
    const double *rad,
    const double *inv_m,
    const int *head,
    const int *next
) {
    int64_t col_count = 0;
    double imp_sum = 0.0;

    for (int i = 0; i < N_BODIES; ++i) {
        int cx = clamp_cell((int)(px[i] * INV_CELL_SIZE));
        int cy = clamp_cell((int)(py[i] * INV_CELL_SIZE));
        int y0 = cy > 0 ? (cy - 1) : 0;
        int y1 = cy < (GRID_DIM - 1) ? (cy + 1) : (GRID_DIM - 1);
        int x0 = cx > 0 ? (cx - 1) : 0;
        int x1 = cx < (GRID_DIM - 1) ? (cx + 1) : (GRID_DIM - 1);

        for (int ny = y0; ny <= y1; ++ny) {
            int row_off = ny * GRID_DIM;
            for (int nx = x0; nx <= x1; ++nx) {
                int j = head[row_off + nx];
                while (j >= 0) {
                    if (j > i) {
                        double dx = px[j] - px[i];
                        double dy = py[j] - py[i];
                        double r_sum = rad[i] + rad[j];
                        double dist2 = dx * dx + dy * dy;
                        if (dist2 < r_sum * r_sum) {
                            col_count = col_count + 1;
                            double dist = sqrt(dist2);
                            double nx_v = 1.0;
                            double ny_v = 0.0;
                            if (dist > EPS_DIST) {
                                double inv_d = 1.0 / dist;
                                nx_v = dx * inv_d;
                                ny_v = dy * inv_d;
                            }
                            double rvx = vx[j] - vx[i];
                            double rvy = vy[j] - vy[i];
                            double vn = rvx * nx_v + rvy * ny_v;
                            double inv_sum = inv_m[i] + inv_m[j];
                            if (vn < 0.0) {
                                double j_imp = (0.0 - (1.0 + RESTITUTION) * vn) / inv_sum;
                                imp_sum = imp_sum + j_imp;
                                double ix = j_imp * nx_v;
                                double iy = j_imp * ny_v;
                                vx[i] = vx[i] - ix * inv_m[i];
                                vy[i] = vy[i] - iy * inv_m[i];
                                vx[j] = vx[j] + ix * inv_m[j];
                                vy[j] = vy[j] + iy * inv_m[j];
                            }
                            double pen = r_sum - dist;
                            double corr = (pen * SEP_SLOP) / inv_sum;
                            double cx_c = corr * nx_v;
                            double cy_c = corr * ny_v;
                            px[i] = px[i] - cx_c * inv_m[i];
                            py[i] = py[i] - cy_c * inv_m[i];
                            px[j] = px[j] + cx_c * inv_m[j];
                            py[j] = py[j] + cy_c * inv_m[j];
                        }
                    }
                    j = next[j];
                }
            }
        }
    }

    TickStats st;
    st.collisions = col_count;
    st.impulse = imp_sum;
    return st;
}

int main(void) {
    double *px = (double *)malloc((size_t)N_BODIES * sizeof(double));
    double *py = (double *)malloc((size_t)N_BODIES * sizeof(double));
    double *vx = (double *)malloc((size_t)N_BODIES * sizeof(double));
    double *vy = (double *)malloc((size_t)N_BODIES * sizeof(double));
    double *rad = (double *)malloc((size_t)N_BODIES * sizeof(double));
    double *inv_m = (double *)malloc((size_t)N_BODIES * sizeof(double));
    int *head = (int *)malloc((size_t)N_CELLS * sizeof(int));
    int *next = (int *)malloc((size_t)N_BODIES * sizeof(int));
    if (!px || !py || !vx || !vy || !rad || !inv_m || !head || !next) {
        free(px);
        free(py);
        free(vx);
        free(vy);
        free(rad);
        free(inv_m);
        free(head);
        free(next);
        return 1;
    }

    init_bodies(px, py, vx, vy, rad, inv_m);

    int64_t total_collisions = 0;
    double total_impulse = 0.0;

    for (int t = 0; t < N_TICKS; ++t) {
        integrate_and_bounce(px, py, vx, vy, rad);
        build_grid(px, py, head, next);
        TickStats st = resolve_collisions(px, py, vx, vy, rad, inv_m, head, next);
        total_collisions = total_collisions + st.collisions;
        total_impulse = total_impulse + st.impulse;
    }

    U64 imp_w = f64_ieee_words(total_impulse);
    U64 h_seed = fnv_step_int(fnv_step_int(fnv_init(), N_BODIES), N_TICKS);
    U64 h_col = fnv_f64_bits(fnv_step_int(h_seed, total_collisions), total_impulse);
    U64 h_state = h_col;
    for (int i = 0; i < N_BODIES; ++i) {
        h_state = fnv_f64_bits(h_state, px[i]);
        h_state = fnv_f64_bits(h_state, py[i]);
        h_state = fnv_f64_bits(h_state, vx[i]);
        h_state = fnv_f64_bits(h_state, vy[i]);
    }

    printf(
        "w97_quadtree_collide bodies=%d ticks=%d collisions=%" PRId64
        " impulse_e4=%" PRId64 " impulse_hex=%08x%08x state_fnv64=%08x%08x\n",
        N_BODIES,
        N_TICKS,
        total_collisions,
        round_i64(total_impulse * IMPULSE_PRINT_SCALE),
        imp_w.hi,
        imp_w.lo,
        h_state.hi,
        h_state.lo
    );

    free(px);
    free(py);
    free(vx);
    free(vy);
    free(rad);
    free(inv_m);
    free(head);
    free(next);
    return 0;
}
