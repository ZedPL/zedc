/*
 * Red-Black Gauss-Seidel / SOR 2D Heat-Equation Relaxation (256x256, 120 sweeps) (C99).
 *
 * Solves the 2D steady-state heat equation `-laplacian(u) = f(x, y)` on `[0, 1]^2`
 * with Dirichlet boundary conditions and smooth rational source/sink terms on a
 * 256x256 grid (`h = 1/255`) using `120 * scale` Red-Black SOR relaxation sweeps
 * (`omega = 1.85`, `-ffp-contract=off`), then prints bit-exact IEEE-754 hex checksums.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 256
#define GRID_NN (GRID_N * GRID_N)
#define BASE_SWEEPS 120
#define OMEGA 1.85
#define ONE_MINUS_OMEGA (1.0 - OMEGA)
#define OMEGA_E3 1850

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static double abs_f64(double x) {
    return x >= 0.0 ? x : (0.0 - x);
}

static U64 u64_from_f64_bits(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0U;
        out.lo = 0U;
        return out;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    out.hi = (uint32_t)(bits >> 32);
    out.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64 fnv_step_u64(U64 h, U64 w) {
    uint64_t xlo = (uint64_t)(h.lo ^ w.lo);
    uint64_t xhi = (uint64_t)(h.hi ^ w.hi);
    uint64_t plo = xlo * 435ULL;
    U64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_step_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 w;
    w.hi = (uint32_t)((uv >> 32) & 0xFFFFFFFFULL);
    w.lo = (uint32_t)(uv & 0xFFFFFFFFULL);
    return fnv_step_u64(h, w);
}

static U64 fnv_f64_bits(U64 h, double x) {
    return fnv_step_u64(h, u64_from_f64_bits(x));
}

static double *alloc_f64(int64_t count) {
    double *p = (double *)malloc((size_t)count * sizeof(double));
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static void init_problem(double *restrict u, double *restrict rhs) {
    double inv_nm1 = 1.0 / (double)(GRID_N - 1);
    double h2 = inv_nm1 * inv_nm1;
    for (int64_t j = 0; j < GRID_N; ++j) {
        double y = (double)j * inv_nm1;
        int64_t row = j * GRID_N;
        for (int64_t i = 0; i < GRID_N; ++i) {
            double x = (double)i * inv_nm1;
            int64_t idx = row + i;
            if (j == 0) {
                u[idx] = 100.0 * 4.0 * x * (1.0 - x);
                rhs[idx] = 0.0;
            } else if (j == GRID_N - 1) {
                u[idx] = 25.0 * (1.0 - x);
                rhs[idx] = 0.0;
            } else if (i == 0) {
                u[idx] = 25.0 * y;
                rhs[idx] = 0.0;
            } else if (i == GRID_N - 1) {
                u[idx] = 10.0 * 4.0 * y * (1.0 - y);
                rhs[idx] = 0.0;
            } else {
                u[idx] = 15.0 + 10.0 * x * (1.0 - x) * y * (1.0 - y);
                double dx1 = (x - 0.32) / 0.12;
                double dy1 = (y - 0.38) / 0.12;
                double w1 = 400.0 / (1.0 + dx1 * dx1 + dy1 * dy1);
                double dx2 = (x - 0.68) / 0.14;
                double dy2 = (y - 0.64) / 0.14;
                double w2 = 180.0 / (1.0 + dx2 * dx2 + dy2 * dy2);
                rhs[idx] = h2 * (w1 - w2);
            }
        }
    }
}

static void sor_color_sweep(
    double *restrict u,
    const double *restrict rhs,
    int64_t color
) {
    for (int64_t j = 1; j < GRID_N - 1; ++j) {
        int64_t row = j * GRID_N;
        int64_t row_d = row - GRID_N;
        int64_t row_u = row + GRID_N;
        int64_t i_start = (((j + color) & 1) == 0) ? 2 : 1;
        for (int64_t i = i_start; i < GRID_N - 1; i += 2) {
            int64_t idx = row + i;
            double nb = u[idx - 1] + u[idx + 1] + u[row_d + i] + u[row_u + i];
            double gs = 0.25 * (nb + rhs[idx]);
            u[idx] = ONE_MINUS_OMEGA * u[idx] + OMEGA * gs;
        }
    }
}

static double compute_max_residual(
    const double *restrict u,
    const double *restrict rhs
) {
    double max_res = 0.0;
    for (int64_t j = 1; j < GRID_N - 1; ++j) {
        int64_t row = j * GRID_N;
        int64_t row_d = row - GRID_N;
        int64_t row_u = row + GRID_N;
        for (int64_t i = 1; i < GRID_N - 1; ++i) {
            int64_t idx = row + i;
            double nb = u[idx - 1] + u[idx + 1] + u[row_d + i] + u[row_u + i];
            double res = abs_f64(4.0 * u[idx] - nb - rhs[idx]);
            if (res > max_res) {
                max_res = res;
            }
        }
    }
    return max_res;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    int saw = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        saw = 1;
    }
    return (saw && acc > 0) ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t raw = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            raw = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            raw = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (raw < 1) {
        return 1;
    }
    if (raw > 8) {
        return 8;
    }
    return raw;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t sweeps = scale * BASE_SWEEPS;

    double *u = alloc_f64(GRID_NN);
    double *rhs = alloc_f64(GRID_NN);
    init_problem(u, rhs);

    for (int64_t s = 0; s < sweeps; ++s) {
        sor_color_sweep(u, rhs, 0);
        sor_color_sweep(u, rhs, 1);
    }

    double max_res = compute_max_residual(u, rhs);

    U64 h = fnv_init();
    h = fnv_step_i64(h, scale);
    h = fnv_step_i64(h, GRID_N);
    h = fnv_step_i64(h, sweeps);

    double sum_u = 0.0;
    double energy = 0.0;
    for (int64_t idx = 0; idx < GRID_NN; ++idx) {
        double v = u[idx];
        sum_u = sum_u + v;
        energy = energy + v * v;
        h = fnv_f64_bits(h, v);
    }

    h = fnv_f64_bits(h, sum_u);
    h = fnv_f64_bits(h, energy);
    h = fnv_f64_bits(h, max_res);

    U64 sum_w = u64_from_f64_bits(sum_u);
    U64 energy_w = u64_from_f64_bits(energy);
    U64 res_w = u64_from_f64_bits(max_res);

    printf(
        "w97_sor_heat_2d scale=%" PRId64 " n=%d sweeps=%" PRId64 " omega_e3=%d"
        " sum_hex=%08x%08x energy_hex=%08x%08x max_res_hex=%08x%08x"
        " ieee_fnv64=%08x%08x\n",
        scale,
        GRID_N,
        sweeps,
        OMEGA_E3,
        sum_w.hi,
        sum_w.lo,
        energy_w.hi,
        energy_w.lo,
        res_w.hi,
        res_w.lo,
        h.hi,
        h.lo
    );

    free(u);
    free(rhs);
    return 0;
}
