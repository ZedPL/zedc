/*
 * 3D Gravitational N-Body Velocity-Verlet Symplectic Integrator Benchmark (C99).
 *
 * Integrates N = 256 mutually gravitating bodies in 3D with Plummer softening
 * for 200 timesteps using the Kick-Drift-Kick velocity-Verlet symplectic
 * integrator in strict IEEE-754 f64 arithmetic (-ffp-contract=off), printing
 * total energy conservation metrics and bit-exact IEEE-754 hex checksums.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 256
#define N_BODIES_2 512
#define BUF_LEN 768
#define N_STEPS 200

#define DT 0.002
#define HALF_DT 0.001
#define EPS2 0.04
#define HALF_VAL 0.5
#define POS_SCALE 2.0
#define VEL_SWIRL 0.25
#define VEL_NOISE 0.05
#define MASS_BASE 0.5
#define ENERGY_PRINT_SCALE 1.0e6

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

static void init_system(double *pos, double *vel, double *mass) {
    int64_t s = LCG_SEED;
    double px = 0.0;
    double py = 0.0;
    double pz = 0.0;
    double total_mass = 0.0;

    for (int i = 0; i < N_BODIES; ++i) {
        s = lcg_next(s);
        double ux = (double)s / LCG_HALF_DIV - 1.0;
        s = lcg_next(s);
        double uy = (double)s / LCG_HALF_DIV - 1.0;
        s = lcg_next(s);
        double uz = (double)s / LCG_HALF_DIV - 1.0;
        s = lcg_next(s);
        double m = MASS_BASE + (double)s / LCG_FULL_DIV;
        s = lcg_next(s);
        double rx = (double)s / LCG_HALF_DIV - 1.0;
        s = lcg_next(s);
        double ry = (double)s / LCG_HALF_DIV - 1.0;
        s = lcg_next(s);
        double rz = (double)s / LCG_HALF_DIV - 1.0;

        double x = POS_SCALE * ux;
        double y = POS_SCALE * uy;
        double z = POS_SCALE * uz;
        double vx = (0.0 - VEL_SWIRL * y) + VEL_NOISE * rx;
        double vy = VEL_SWIRL * x + VEL_NOISE * ry;
        double vz = VEL_NOISE * rz;

        pos[i] = x;
        pos[i + N_BODIES] = y;
        pos[i + N_BODIES_2] = z;
        vel[i] = vx;
        vel[i + N_BODIES] = vy;
        vel[i + N_BODIES_2] = vz;
        mass[i] = m;

        px = px + m * vx;
        py = py + m * vy;
        pz = pz + m * vz;
        total_mass = total_mass + m;
    }

    double inv_m = 1.0 / total_mass;
    double cm_vx = px * inv_m;
    double cm_vy = py * inv_m;
    double cm_vz = pz * inv_m;

    for (int i = 0; i < N_BODIES; ++i) {
        vel[i] = vel[i] - cm_vx;
        vel[i + N_BODIES] = vel[i + N_BODIES] - cm_vy;
        vel[i + N_BODIES_2] = vel[i + N_BODIES_2] - cm_vz;
    }
}

static void compute_accel(const double *pos, const double *mass, double *acc) {
    for (int i = 0; i < N_BODIES; ++i) {
        double xi = pos[i];
        double yi = pos[i + N_BODIES];
        double zi = pos[i + N_BODIES_2];
        double axi = 0.0;
        double ayi = 0.0;
        double azi = 0.0;

        for (int j = 0; j < N_BODIES; ++j) {
            if (j != i) {
                double dx = pos[j] - xi;
                double dy = pos[j + N_BODIES] - yi;
                double dz = pos[j + N_BODIES_2] - zi;
                double r2 = dx * dx + dy * dy + dz * dz + EPS2;
                double inv_r = 1.0 / sqrt(r2);
                double inv_r3 = inv_r * inv_r * inv_r;
                double f = mass[j] * inv_r3;
                axi = axi + dx * f;
                ayi = ayi + dy * f;
                azi = azi + dz * f;
            }
        }

        acc[i] = axi;
        acc[i + N_BODIES] = ayi;
        acc[i + N_BODIES_2] = azi;
    }
}

static double total_energy(const double *pos, const double *vel, const double *mass) {
    double ke = 0.0;
    for (int i = 0; i < N_BODIES; ++i) {
        double vx = vel[i];
        double vy = vel[i + N_BODIES];
        double vz = vel[i + N_BODIES_2];
        ke = ke + HALF_VAL * mass[i] * (vx * vx + vy * vy + vz * vz);
    }

    double pe = 0.0;
    for (int i = 0; i < N_BODIES; ++i) {
        double xi = pos[i];
        double yi = pos[i + N_BODIES];
        double zi = pos[i + N_BODIES_2];
        double mi = mass[i];
        for (int j = i + 1; j < N_BODIES; ++j) {
            double dx = pos[j] - xi;
            double dy = pos[j + N_BODIES] - yi;
            double dz = pos[j + N_BODIES_2] - zi;
            double r = sqrt(dx * dx + dy * dy + dz * dz + EPS2);
            pe = pe - (mi * mass[j]) / r;
        }
    }

    return ke + pe;
}

static void kick_and_drift(double *pos, double *vel, const double *acc) {
    for (int i = 0; i < N_BODIES; ++i) {
        double vx = vel[i] + HALF_DT * acc[i];
        double vy = vel[i + N_BODIES] + HALF_DT * acc[i + N_BODIES];
        double vz = vel[i + N_BODIES_2] + HALF_DT * acc[i + N_BODIES_2];
        vel[i] = vx;
        vel[i + N_BODIES] = vy;
        vel[i + N_BODIES_2] = vz;
        pos[i] = pos[i] + DT * vx;
        pos[i + N_BODIES] = pos[i + N_BODIES] + DT * vy;
        pos[i + N_BODIES_2] = pos[i + N_BODIES_2] + DT * vz;
    }
}

static void kick_half(double *vel, const double *acc) {
    for (int i = 0; i < N_BODIES; ++i) {
        vel[i] = vel[i] + HALF_DT * acc[i];
        vel[i + N_BODIES] = vel[i + N_BODIES] + HALF_DT * acc[i + N_BODIES];
        vel[i + N_BODIES_2] = vel[i + N_BODIES_2] + HALF_DT * acc[i + N_BODIES_2];
    }
}

int main(void) {
    double pos[BUF_LEN];
    double vel[BUF_LEN];
    double acc[BUF_LEN];
    double mass[N_BODIES];

    init_system(pos, vel, mass);
    compute_accel(pos, mass, acc);
    double e0 = total_energy(pos, vel, mass);

    for (int step = 0; step < N_STEPS; ++step) {
        kick_and_drift(pos, vel, acc);
        compute_accel(pos, mass, acc);
        kick_half(vel, acc);
    }

    double e1 = total_energy(pos, vel, mass);
    double de = e1 - e0;

    U64 e0w = f64_ieee_words(e0);
    U64 e1w = f64_ieee_words(e1);
    U64 h_pos = fnv_step_int(fnv_step_int(fnv_init(), N_BODIES), N_STEPS);
    for (int i = 0; i < BUF_LEN; ++i) {
        h_pos = fnv_f64_bits(h_pos, pos[i]);
    }

    U64 h_all = fnv_f64_bits(fnv_f64_bits(h_pos, e0), e1);
    for (int i = 0; i < BUF_LEN; ++i) {
        h_all = fnv_f64_bits(h_all, vel[i]);
    }

    printf(
        "w96_nbody_symplectic bodies=%d steps=%d e0_e6=%" PRId64 " e1_e6=%" PRId64
        " de_e6=%" PRId64 " e0_hex=%08x%08x e1_hex=%08x%08x"
        " pos_fnv64=%08x%08x all_fnv64=%08x%08x\n",
        N_BODIES,
        N_STEPS,
        round_i64(e0 * ENERGY_PRINT_SCALE),
        round_i64(e1 * ENERGY_PRINT_SCALE),
        round_i64(de * ENERGY_PRINT_SCALE),
        e0w.hi,
        e0w.lo,
        e1w.hi,
        e1w.lo,
        h_pos.hi,
        h_pos.lo,
        h_all.hi,
        h_all.lo
    );
    return 0;
}
