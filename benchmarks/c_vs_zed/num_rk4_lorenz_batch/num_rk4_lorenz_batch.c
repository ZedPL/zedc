/*
 * Coupled Lorenz-63 Chaotic Trajectories RK4 Batch Integration Benchmark (C99).
 *
 * Integrates `scale * BATCHES_PER_SCALE` deterministic ensembles of 512 coupled
 * Lorenz-63 chaotic oscillators on a periodic 1D ring for 1,000 timesteps each
 * using classical 4th-order Runge-Kutta (RK4) in IEEE-754 f64 arithmetic, with
 * bit-exact 64-bit FNV-1a checksum over all final state bits.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`num_rk4_lorenz_batch.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_TRAJ 512
#define RING_MASK 511
#define N_STEPS 1000
#define BATCHES_PER_SCALE 8
#define MAX_SCALE 8

#define SIGMA 10.0
#define RHO 28.0
#define BETA (8.0 / 3.0)
#define KAPPA_X 0.05
#define KAPPA_Y 0.02
#define DT 0.005
#define HALF_DT 0.0025
#define DT_SIXTH (0.005 / 6.0)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64 fnv_step(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    U64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_f64_bits(U64 h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return fnv_step(h, (int64_t)bits);
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (!s || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    for (const char *p = s; *p != '\0'; ++p) {
        if (*p < '0' || *p > '9') {
            return fallback;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000LL) {
            return fallback;
        }
    }
    return acc > 0 ? acc : fallback;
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
    if (raw > MAX_SCALE) {
        return MAX_SCALE;
    }
    return raw;
}

static double *alloc_f64(int64_t count) {
    double *p = (double *)calloc((size_t)count, sizeof(double));
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static void init_ensemble(double *state, int64_t batch_idx) {
    const double sx = 20.0 / 65536.0;
    const double sy = 24.0 / 65536.0;
    const double sz = 25.0 / 65536.0;
    int64_t rng = (135792468LL + (batch_idx + 1) * 104729LL) & 2147483647LL;
    for (int64_t i = 0; i < N_TRAJ; ++i) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t r3 = lcg_next(r2);
        state[i] = -10.0 + (double)(r1 & 65535LL) * sx;
        state[i + N_TRAJ] = -12.0 + (double)(r2 & 65535LL) * sy;
        state[i + 2 * N_TRAJ] = 10.0 + (double)(r3 & 65535LL) * sz;
        rng = r3;
    }
}

static void rk4_stage1(const double *state, double *tmp_a, double *acc) {
    for (int64_t i = 0; i < N_TRAJ; ++i) {
        int64_t left = (i + RING_MASK) & RING_MASK;
        int64_t right = (i + 1) & RING_MASK;
        double x = state[i];
        double y = state[i + N_TRAJ];
        double z = state[i + 2 * N_TRAJ];
        double xl = state[left];
        double xr = state[right];
        double yl = state[left + N_TRAJ];
        double yr = state[right + N_TRAJ];
        double dx = SIGMA * (y - x) + KAPPA_X * ((xl + xr) - 2.0 * x);
        double dy = x * (RHO - z) - y + KAPPA_Y * ((yl + yr) - 2.0 * y);
        double dz = x * y - BETA * z;
        acc[i] = dx;
        acc[i + N_TRAJ] = dy;
        acc[i + 2 * N_TRAJ] = dz;
        tmp_a[i] = x + HALF_DT * dx;
        tmp_a[i + N_TRAJ] = y + HALF_DT * dy;
        tmp_a[i + 2 * N_TRAJ] = z + HALF_DT * dz;
    }
}

static void rk4_stage2(const double *state, const double *tmp_a, double *tmp_b, double *acc) {
    for (int64_t i = 0; i < N_TRAJ; ++i) {
        int64_t left = (i + RING_MASK) & RING_MASK;
        int64_t right = (i + 1) & RING_MASK;
        double x = tmp_a[i];
        double y = tmp_a[i + N_TRAJ];
        double z = tmp_a[i + 2 * N_TRAJ];
        double xl = tmp_a[left];
        double xr = tmp_a[right];
        double yl = tmp_a[left + N_TRAJ];
        double yr = tmp_a[right + N_TRAJ];
        double dx = SIGMA * (y - x) + KAPPA_X * ((xl + xr) - 2.0 * x);
        double dy = x * (RHO - z) - y + KAPPA_Y * ((yl + yr) - 2.0 * y);
        double dz = x * y - BETA * z;
        acc[i] = acc[i] + 2.0 * dx;
        acc[i + N_TRAJ] = acc[i + N_TRAJ] + 2.0 * dy;
        acc[i + 2 * N_TRAJ] = acc[i + 2 * N_TRAJ] + 2.0 * dz;
        tmp_b[i] = state[i] + HALF_DT * dx;
        tmp_b[i + N_TRAJ] = state[i + N_TRAJ] + HALF_DT * dy;
        tmp_b[i + 2 * N_TRAJ] = state[i + 2 * N_TRAJ] + HALF_DT * dz;
    }
}

static void rk4_stage3(const double *state, const double *tmp_b, double *tmp_a, double *acc) {
    for (int64_t i = 0; i < N_TRAJ; ++i) {
        int64_t left = (i + RING_MASK) & RING_MASK;
        int64_t right = (i + 1) & RING_MASK;
        double x = tmp_b[i];
        double y = tmp_b[i + N_TRAJ];
        double z = tmp_b[i + 2 * N_TRAJ];
        double xl = tmp_b[left];
        double xr = tmp_b[right];
        double yl = tmp_b[left + N_TRAJ];
        double yr = tmp_b[right + N_TRAJ];
        double dx = SIGMA * (y - x) + KAPPA_X * ((xl + xr) - 2.0 * x);
        double dy = x * (RHO - z) - y + KAPPA_Y * ((yl + yr) - 2.0 * y);
        double dz = x * y - BETA * z;
        acc[i] = acc[i] + 2.0 * dx;
        acc[i + N_TRAJ] = acc[i + N_TRAJ] + 2.0 * dy;
        acc[i + 2 * N_TRAJ] = acc[i + 2 * N_TRAJ] + 2.0 * dz;
        tmp_a[i] = state[i] + DT * dx;
        tmp_a[i + N_TRAJ] = state[i + N_TRAJ] + DT * dy;
        tmp_a[i + 2 * N_TRAJ] = state[i + 2 * N_TRAJ] + DT * dz;
    }
}

static void rk4_stage4(double *state, const double *tmp_a, const double *acc) {
    for (int64_t i = 0; i < N_TRAJ; ++i) {
        int64_t left = (i + RING_MASK) & RING_MASK;
        int64_t right = (i + 1) & RING_MASK;
        double x = tmp_a[i];
        double y = tmp_a[i + N_TRAJ];
        double z = tmp_a[i + 2 * N_TRAJ];
        double xl = tmp_a[left];
        double xr = tmp_a[right];
        double yl = tmp_a[left + N_TRAJ];
        double yr = tmp_a[right + N_TRAJ];
        double dx = SIGMA * (y - x) + KAPPA_X * ((xl + xr) - 2.0 * x);
        double dy = x * (RHO - z) - y + KAPPA_Y * ((yl + yr) - 2.0 * y);
        double dz = x * y - BETA * z;
        state[i] = state[i] + DT_SIXTH * (acc[i] + dx);
        state[i + N_TRAJ] = state[i + N_TRAJ] + DT_SIXTH * (acc[i + N_TRAJ] + dy);
        state[i + 2 * N_TRAJ] = state[i + 2 * N_TRAJ] + DT_SIXTH * (acc[i + 2 * N_TRAJ] + dz);
    }
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t batches = scale * BATCHES_PER_SCALE;
    int64_t buf_len = 3 * N_TRAJ;

    double *state = alloc_f64(buf_len);
    double *tmp_a = alloc_f64(buf_len);
    double *tmp_b = alloc_f64(buf_len);
    double *acc = alloc_f64(buf_len);

    U64 h = fnv_init();
    h = fnv_step(h, scale);
    h = fnv_step(h, N_TRAJ);
    h = fnv_step(h, N_STEPS);
    h = fnv_step(h, batches);

    double total_sum_x = 0.0;
    double total_sum_z = 0.0;
    double max_r2 = 0.0;

    for (int64_t b = 0; b < batches; ++b) {
        init_ensemble(state, b);
        for (int64_t step = 0; step < N_STEPS; ++step) {
            rk4_stage1(state, tmp_a, acc);
            rk4_stage2(state, tmp_a, tmp_b, acc);
            rk4_stage3(state, tmp_b, tmp_a, acc);
            rk4_stage4(state, tmp_a, acc);
        }
        for (int64_t i = 0; i < N_TRAJ; ++i) {
            double x = state[i];
            double y = state[i + N_TRAJ];
            double z = state[i + 2 * N_TRAJ];
            double r2 = x * x + y * y + z * z;
            total_sum_x = total_sum_x + x;
            total_sum_z = total_sum_z + z;
            if (r2 > max_r2) {
                max_r2 = r2;
            }
            h = fnv_f64_bits(h, x);
            h = fnv_f64_bits(h, y);
            h = fnv_f64_bits(h, z);
        }
    }

    printf(
        "num_rk4_lorenz_batch scale=%" PRId64 " traj=%d steps=%d batches=%" PRId64
        " sum_x_e6=%" PRId64 " sum_z_e6=%" PRId64 " max_r2_e6=%" PRId64
        " fnv64=%08x%08x\n",
        scale,
        N_TRAJ,
        N_STEPS,
        batches,
        round_i64(total_sum_x * 1.0e6),
        round_i64(total_sum_z * 1.0e6),
        round_i64(max_r2 * 1.0e6),
        h.hi,
        h.lo
    );

    free(state);
    free(tmp_a);
    free(tmp_b);
    free(acc);
    return 0;
}
