/*
 * 2D Shallow-Water PDE Lax-Wendroff Conservative Finite-Volume Solver (C99).
 *
 * Implements the two-step Richtmyer Lax-Wendroff conservative finite-volume
 * scheme for the 2D Saint-Venant shallow-water equations on a periodic 96x96
 * grid (dx = dy = 1.0 m, g = 9.81 m/s^2) for 80 macro steps x 8 CFL-bounded
 * substeps (640 total Lax-Wendroff time steps at default scale=1):
 *   - Smooth periodic multi-mound depth profile + counter-rotating eddy pair
 *   - Adaptive CFL time-stepping (CFL = 0.25, strictly inside 2D LW stability)
 *   - Staggered X/Y half-step predictor states and conservative face fluxes
 *   - Full-step conservative flux-divergence corrector (exact mass conservation)
 *   - Exact IEEE-754 f64 bit-cast uint64 mass/energy checksums & FNV-1a digest.
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_N = 96,
    CELLS = GRID_N * GRID_N,
    BASE_STEPS = 80,
    SUBSTEPS = 8
};

static const double GRAV = 9.81;
static const double HALF_G = 0.5 * 9.81;
static const double DX = 1.0;
static const double CFL = 0.25;
static const double DT_MAX = 0.08;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E12 = 1.0e12;

static const uint32_t FNV_INIT_HI = 3421674724U; /* 0xcbf29ce4 */
static const uint32_t FNV_INIT_LO = 2216829733U; /* 0x84222325 */
static const uint64_t U32_MASK = UINT64_C(0xffffffff);

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64HL;

typedef struct {
    double mass;
    double energy;
    double max_h;
    double max_spd;
    U64HL digest;
} SweSummary;

static inline double fmin2(double a, double b) {
    return a < b ? a : b;
}

static inline double fmax2(double a, double b) {
    return a > b ? a : b;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline U64HL f64_to_u64hl(double x) {
    U64HL out;
    if (x == 0.0) {
        out.hi = 0U;
        out.lo = 0U;
        return out;
    }
    uint64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    out.hi = (uint32_t)((bits >> 32) & U32_MASK);
    out.lo = (uint32_t)(bits & U32_MASK);
    return out;
}

static inline U64HL fnv64_init(void) {
    U64HL h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static inline U64HL fnv64_mix(U64HL h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * UINT64_C(435);
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * UINT64_C(435)
                    + (xlo & UINT64_C(16777215)) * UINT64_C(256)
                    + (plo >> 32)) & U32_MASK;
    U64HL out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static inline U64HL fnv64_f64(U64HL h, double x) {
    U64HL b = f64_to_u64hl(x);
    return fnv64_mix(h, b.hi, b.lo);
}

static double wrap_delta(double a, double b) {
    double d = a - b;
    double half_n = 0.5 * (double)GRID_N;
    if (d > half_n) {
        d = d - (double)GRID_N;
    } else if (d < (0.0 - half_n)) {
        d = d + (double)GRID_N;
    }
    return d;
}

static void init_fields(double *h, double *hu, double *hv, double *mass0_out, double *energy0_out) {
    double mass0 = 0.0;
    double energy0 = 0.0;
    for (int idx = 0; idx < CELLS; idx++) {
        int j = idx / GRID_N;
        int i = idx % GRID_N;
        double x = (double)i + 0.5;
        double y = (double)j + 0.5;

        double dx1 = wrap_delta(x, 28.0) / 9.0;
        double dy1 = wrap_delta(y, 44.0) / 11.0;
        double w1 = 1.0 / (1.0 + dx1 * dx1 + dy1 * dy1);

        double dx2 = wrap_delta(x, 68.0) / 12.0;
        double dy2 = wrap_delta(y, 56.0) / 8.5;
        double w2 = 1.0 / (1.0 + dx2 * dx2 + dy2 * dy2);

        double dx3 = wrap_delta(x, 50.0) / 10.0;
        double dy3 = wrap_delta(y, 24.0) / 10.0;
        double w3 = 1.0 / (1.0 + dx3 * dx3 + dy3 * dy3);

        double hi = 2.5 + 0.45 * w1 + 0.30 * w2 - 0.22 * w3;
        double ui = (0.0 - 0.35) * dy1 * w1 + 0.28 * dy2 * w2;
        double vi = 0.35 * dx1 * w1 - 0.28 * dx2 * w2;
        double hui = hi * ui;
        double hvi = hi * vi;

        h[idx] = hi;
        hu[idx] = hui;
        hv[idx] = hvi;

        mass0 = mass0 + hi * DX * DX;
        energy0 = energy0 + (HALF_G * hi * hi + 0.5 * (hui * hui + hvi * hvi) / hi) * DX * DX;
    }
    *mass0_out = mass0;
    *energy0_out = energy0;
}

static double compute_dt(const double *h, const double *hu, const double *hv) {
    double max_spd = 1.0e-6;
    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        double ui = hu[idx] / hi;
        double vi = hv[idx] / hi;
        double c = sqrt(GRAV * hi);
        double sx = abs_f64(ui) + c;
        double sy = abs_f64(vi) + c;
        double s = fmax2(sx, sy);
        if (s > max_spd) {
            max_spd = s;
        }
    }
    return fmin2(DT_MAX, CFL * DX / max_spd);
}

static void predictor_x(
    const double *h, const double *hu, const double *hv,
    double half_lam,
    double *fx_h, double *fx_hu, double *fx_hv
) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int idx = row + i;
            int ir = (i + 1 == GRID_N) ? 0 : (i + 1);
            int idx_r = row + ir;

            double hl = h[idx];
            double hul = hu[idx];
            double hvl = hv[idx];
            double ul = hul / hl;
            double vl = hvl / hl;
            double fl_h = hul;
            double fl_hu = hul * ul + HALF_G * hl * hl;
            double fl_hv = hul * vl;

            double hr = h[idx_r];
            double hur = hu[idx_r];
            double hvr = hv[idx_r];
            double ur = hur / hr;
            double vr = hvr / hr;
            double fr_h = hur;
            double fr_hu = hur * ur + HALF_G * hr * hr;
            double fr_hv = hur * vr;

            double hm = 0.5 * (hl + hr) - half_lam * (fr_h - fl_h);
            double hum = 0.5 * (hul + hur) - half_lam * (fr_hu - fl_hu);
            double hvm = 0.5 * (hvl + hvr) - half_lam * (fr_hv - fl_hv);

            double um = hum / hm;
            double vm = hvm / hm;
            fx_h[idx] = hum;
            fx_hu[idx] = hum * um + HALF_G * hm * hm;
            fx_hv[idx] = hum * vm;
        }
    }
}

static void predictor_y(
    const double *h, const double *hu, const double *hv,
    double half_lam,
    double *fy_h, double *fy_hu, double *fy_hv
) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        int jt = (j + 1 == GRID_N) ? 0 : (j + 1);
        int row_t = jt * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int idx = row + i;
            int idx_t = row_t + i;

            double hb = h[idx];
            double hub = hu[idx];
            double hvb = hv[idx];
            double ub = hub / hb;
            double vb = hvb / hb;
            double gb_h = hvb;
            double gb_hu = hvb * ub;
            double gb_hv = hvb * vb + HALF_G * hb * hb;

            double ht = h[idx_t];
            double hut = hu[idx_t];
            double hvt = hv[idx_t];
            double ut = hut / ht;
            double vt = hvt / ht;
            double gt_h = hvt;
            double gt_hu = hvt * ut;
            double gt_hv = hvt * vt + HALF_G * ht * ht;

            double hm = 0.5 * (hb + ht) - half_lam * (gt_h - gb_h);
            double hum = 0.5 * (hub + hut) - half_lam * (gt_hu - gb_hu);
            double hvm = 0.5 * (hvb + hvt) - half_lam * (gt_hv - gb_hv);

            double um = hum / hm;
            double vm = hvm / hm;
            fy_h[idx] = hvm;
            fy_hu[idx] = hvm * um;
            fy_hv[idx] = hvm * vm + HALF_G * hm * hm;
        }
    }
}

static void corrector_step(
    double *h, double *hu, double *hv,
    const double *fx_h, const double *fx_hu, const double *fx_hv,
    const double *fy_h, const double *fy_hu, const double *fy_hv,
    double lam
) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        int jb = (j == 0) ? (GRID_N - 1) : (j - 1);
        int row_b = jb * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int idx = row + i;
            int il = (i == 0) ? (GRID_N - 1) : (i - 1);
            int idx_l = row + il;
            int idx_b = row_b + i;

            h[idx] = h[idx]
                - lam * (fx_h[idx] - fx_h[idx_l])
                - lam * (fy_h[idx] - fy_h[idx_b]);
            hu[idx] = hu[idx]
                - lam * (fx_hu[idx] - fx_hu[idx_l])
                - lam * (fy_hu[idx] - fy_hu[idx_b]);
            hv[idx] = hv[idx]
                - lam * (fx_hv[idx] - fx_hv[idx_l])
                - lam * (fy_hv[idx] - fy_hv[idx_b]);
        }
    }
}

static SweSummary summarize_field(const double *h, const double *hu, const double *hv) {
    SweSummary s;
    s.mass = 0.0;
    s.energy = 0.0;
    s.max_h = 0.0;
    s.max_spd = 0.0;
    s.digest = fnv64_init();

    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        double hui = hu[idx];
        double hvi = hv[idx];
        double ui = hui / hi;
        double vi = hvi / hi;
        double spd = sqrt(ui * ui + vi * vi);

        s.mass = s.mass + hi * DX * DX;
        s.energy = s.energy + (HALF_G * hi * hi + 0.5 * (hui * hui + hvi * hvi) / hi) * DX * DX;
        if (hi > s.max_h) {
            s.max_h = hi;
        }
        if (spd > s.max_spd) {
            s.max_spd = spd;
        }
        s.digest = fnv64_f64(fnv64_f64(fnv64_f64(s.digest, hi), hui), hvi);
    }
    s.digest = fnv64_f64(fnv64_f64(s.digest, s.mass), s.energy);
    return s;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;
    int total_substeps = steps * SUBSTEPS;

    double *h = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hu = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hv = (double *)calloc((size_t)CELLS, sizeof(double));
    double *fx_h = (double *)calloc((size_t)CELLS, sizeof(double));
    double *fx_hu = (double *)calloc((size_t)CELLS, sizeof(double));
    double *fx_hv = (double *)calloc((size_t)CELLS, sizeof(double));
    double *fy_h = (double *)calloc((size_t)CELLS, sizeof(double));
    double *fy_hu = (double *)calloc((size_t)CELLS, sizeof(double));
    double *fy_hv = (double *)calloc((size_t)CELLS, sizeof(double));
    if (!h || !hu || !hv || !fx_h || !fx_hu || !fx_hv || !fy_h || !fy_hu || !fy_hv) {
        free(h);
        free(hu);
        free(hv);
        free(fx_h);
        free(fx_hu);
        free(fx_hv);
        free(fy_h);
        free(fy_hu);
        free(fy_hv);
        return 1;
    }

    double mass0 = 0.0;
    double energy0 = 0.0;
    init_fields(h, hu, hv, &mass0, &energy0);

    double sim_time = 0.0;
    for (int step = 0; step < total_substeps; step++) {
        double dt = compute_dt(h, hu, hv);
        double half_lam = 0.5 * dt / DX;
        double lam = dt / DX;
        predictor_x(h, hu, hv, half_lam, fx_h, fx_hu, fx_hv);
        predictor_y(h, hu, hv, half_lam, fy_h, fy_hu, fy_hv);
        corrector_step(h, hu, hv, fx_h, fx_hu, fx_hv, fy_h, fy_hu, fy_hv, lam);
        sim_time = sim_time + dt;
    }

    SweSummary s = summarize_field(h, hu, hv);
    U64HL mass_bits = f64_to_u64hl(s.mass);
    U64HL energy_bits = f64_to_u64hl(s.energy);

    int64_t sim_t_e6 = round_i64(sim_time * SCALE_E6);
    int64_t m0_e6 = round_i64(mass0 * SCALE_E6);
    int64_t m_e6 = round_i64(s.mass * SCALE_E6);
    int64_t merr_e12 = round_i64(abs_f64(s.mass - mass0) * SCALE_E12);
    int64_t e0_e6 = round_i64(energy0 * SCALE_E6);
    int64_t e_e6 = round_i64(s.energy * SCALE_E6);
    int64_t mh_e6 = round_i64(s.max_h * SCALE_E6);
    int64_t mspd_e6 = round_i64(s.max_spd * SCALE_E6);

    printf(
        "bench=sim_shallow_water_2d_lax scale=%d n=%d steps=%d substeps=%d sim_time_e6=%" PRId64 "\n"
        "result mass0_e6=%" PRId64 " mass_e6=%" PRId64 " mass_err_e12=%" PRId64
        " energy0_e6=%" PRId64 " energy_e6=%" PRId64 " max_h_e6=%" PRId64
        " max_spd_e6=%" PRId64 " mass_u64=%08x%08x energy_u64=%08x%08x fnv64=%08x%08x\n",
        scale, (int)GRID_N, steps, (int)SUBSTEPS, sim_t_e6,
        m0_e6, m_e6, merr_e12,
        e0_e6, e_e6, mh_e6,
        mspd_e6,
        mass_bits.hi, mass_bits.lo,
        energy_bits.hi, energy_bits.lo,
        s.digest.hi, s.digest.lo
    );

    free(h);
    free(hu);
    free(hv);
    free(fx_h);
    free(fx_hu);
    free(fx_hv);
    free(fy_h);
    free(fy_hu);
    free(fy_hv);
    return 0;
}
