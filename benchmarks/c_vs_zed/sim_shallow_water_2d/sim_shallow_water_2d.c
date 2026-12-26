/*
 * 2D Shallow-Water Saint-Venant PDE Lax-Wendroff Finite-Volume Solver (Strict C99).
 *
 * Domain: 64x64 interior cells (padded with 1-cell reflective wall ghost halo -> 66x66).
 * Scheme: Two-step Richtmyer / Lax-Wendroff finite-volume conservation solver
 *         for the 2D inviscid shallow-water equations:
 *           dU/dt + dF(U)/dx + dG(U)/dy = 0
 *         where U = (h, hu, hv)^T, with flat bottom and slip-wall boundaries.
 * Default run: 40 timesteps (--scale N runs 40 * N timesteps).
 *
 * Compile:
 *   gcc -std=c99 -O3 -ffp-contract=off sim_shallow_water_2d.c -o sim_shallow_water_2d_c -lm
 *
 * Bit-exact IEEE-754 f64 parity with pure Zed (sim_shallow_water_2d.zed).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NX 64
#define NY 64
#define STRIDE 66
#define GRID_CELLS (STRIDE * STRIDE)
#define BASE_STEPS 40
#define MAX_SCALE 64

#define GRAVITY 9.81
#define HALF_G 4.905
#define DT 0.05
#define DX 1.0
#define DY 1.0
#define LAMBDA_X (0.5 * DT / DX)
#define LAMBDA_Y (0.5 * DT / DY)
#define ALPHA_X (DT / DX)
#define ALPHA_Y (DT / DY)

#define FNV_HI_INIT 3421674724ULL
#define FNV_LO_INIT 2216829733ULL
#define U32_MASK 4294967295ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static Hash64 fnv64_mix_f64(Hash64 h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint64_t whi = (bits >> 32) & U32_MASK;
    uint64_t wlo = bits & U32_MASK;
    uint64_t xlo = h.lo ^ wlo;
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & U32_MASK;
    return out;
}

static int parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int val = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return 0;
        }
        val = val * 10 + (c - '0');
        if (val > MAX_SCALE) {
            val = MAX_SCALE;
        }
    }
    return val >= 1 ? val : 0;
}

static int parse_scale(int argc, char **argv) {
    int s = 1;
    int i = 1;
    while (i < argc) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int p = parse_pos_int(argv[i + 1]);
            if (p >= 1) {
                s = p;
            }
            i += 2;
        } else {
            int p = parse_pos_int(argv[i]);
            if (p >= 1) {
                s = p;
            }
            i += 1;
        }
    }
    return s;
}

static void init_grid(double *h, double *hu, double *hv) {
    for (int idx = 0; idx < GRID_CELLS; idx++) {
        h[idx] = 1.0;
        hu[idx] = 0.0;
        hv[idx] = 0.0;
    }
    for (int j = 1; j <= NY; j++) {
        double y = (double)j;
        double dy1 = y - 28.5;
        double dy2 = y - 38.5;
        int row = j * STRIDE;
        for (int i = 1; i <= NX; i++) {
            double x = (double)i;
            double dx1 = x - 24.5;
            double dx2 = x - 42.5;
            double r1_sq = dx1 * dx1 + dy1 * dy1;
            double r2_sq = dx2 * dx2 + dy2 * dy2;
            double d1 = 1.0 + r1_sq / 18.0;
            double d2 = 1.0 + r2_sq / 12.0;
            double bump1 = 0.5 / (d1 * d1);
            double bump2 = 0.25 / (d2 * d2);
            h[row + i] = 1.0 + bump1 + bump2;
        }
    }
}

static void apply_reflective_bc(double *h, double *hu, double *hv) {
    for (int j = 1; j <= NY; j++) {
        int row = j * STRIDE;
        h[row] = h[row + 1];
        hu[row] = 0.0 - hu[row + 1];
        hv[row] = hv[row + 1];

        h[row + NX + 1] = h[row + NX];
        hu[row + NX + 1] = 0.0 - hu[row + NX];
        hv[row + NX + 1] = hv[row + NX];
    }
    int top_in = NY * STRIDE;
    int top_gh = (NY + 1) * STRIDE;
    for (int i = 1; i <= NX; i++) {
        h[i] = h[STRIDE + i];
        hu[i] = hu[STRIDE + i];
        hv[i] = 0.0 - hv[STRIDE + i];

        h[top_gh + i] = h[top_in + i];
        hu[top_gh + i] = hu[top_in + i];
        hv[top_gh + i] = 0.0 - hv[top_in + i];
    }
}

static void lax_wendroff_step(
    double *h,
    double *hu,
    double *hv,
    double *hx,
    double *hux,
    double *hvx,
    double *hy,
    double *huy,
    double *hvy,
    double *h_next,
    double *hu_next,
    double *hv_next
) {
    apply_reflective_bc(h, hu, hv);

    /* Predictor step on x-interfaces (i + 1/2, j), i in 0..NX, j in 1..NY */
    for (int j = 1; j <= NY; j++) {
        int row = j * STRIDE;
        for (int i = 0; i <= NX; i++) {
            int l = row + i;
            int r = l + 1;

            double hl = h[l];
            double hul = hu[l];
            double hvl = hv[l];

            double hr = h[r];
            double hur = hu[r];
            double hvr = hv[r];

            double fx_h_l = hul;
            double fx_hu_l = (hul * hul) / hl + HALF_G * (hl * hl);
            double fx_hv_l = (hul * hvl) / hl;

            double fx_h_r = hur;
            double fx_hu_r = (hur * hur) / hr + HALF_G * (hr * hr);
            double fx_hv_r = (hur * hvr) / hr;

            hx[l] = 0.5 * (hl + hr) - LAMBDA_X * (fx_h_r - fx_h_l);
            hux[l] = 0.5 * (hul + hur) - LAMBDA_X * (fx_hu_r - fx_hu_l);
            hvx[l] = 0.5 * (hvl + hvr) - LAMBDA_X * (fx_hv_r - fx_hv_l);
        }
    }

    /* Predictor step on y-interfaces (i, j + 1/2), i in 1..NX, j in 0..NY */
    for (int j = 0; j <= NY; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= NX; i++) {
            int b = row + i;
            int t = b + STRIDE;

            double hb = h[b];
            double hub = hu[b];
            double hvb = hv[b];

            double ht = h[t];
            double hut = hu[t];
            double hvt = hv[t];

            double gy_h_b = hvb;
            double gy_hu_b = (hub * hvb) / hb;
            double gy_hv_b = (hvb * hvb) / hb + HALF_G * (hb * hb);

            double gy_h_t = hvt;
            double gy_hu_t = (hut * hvt) / ht;
            double gy_hv_t = (hvt * hvt) / ht + HALF_G * (ht * ht);

            hy[b] = 0.5 * (hb + ht) - LAMBDA_Y * (gy_h_t - gy_h_b);
            huy[b] = 0.5 * (hub + hut) - LAMBDA_Y * (gy_hu_t - gy_hu_b);
            hvy[b] = 0.5 * (hvb + hvt) - LAMBDA_Y * (gy_hv_t - gy_hv_b);
        }
    }

    /* Corrector step on interior cells (i, j), i in 1..NX, j in 1..NY */
    for (int j = 1; j <= NY; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= NX; i++) {
            int c = row + i;
            int xl = c - 1;
            int xr = c;
            int yb = c - STRIDE;
            int yt = c;

            double h_xl = hx[xl];
            double hu_xl = hux[xl];
            double hv_xl = hvx[xl];

            double h_xr = hx[xr];
            double hu_xr = hux[xr];
            double hv_xr = hvx[xr];

            double h_yb = hy[yb];
            double hu_yb = huy[yb];
            double hv_yb = hvy[yb];

            double h_yt = hy[yt];
            double hu_yt = huy[yt];
            double hv_yt = hvy[yt];

            double fx_h_l = hu_xl;
            double fx_hu_l = (hu_xl * hu_xl) / h_xl + HALF_G * (h_xl * h_xl);
            double fx_hv_l = (hu_xl * hv_xl) / h_xl;

            double fx_h_r = hu_xr;
            double fx_hu_r = (hu_xr * hu_xr) / h_xr + HALF_G * (h_xr * h_xr);
            double fx_hv_r = (hu_xr * hv_xr) / h_xr;

            double gy_h_b = hv_yb;
            double gy_hu_b = (hu_yb * hv_yb) / h_yb;
            double gy_hv_b = (hv_yb * hv_yb) / h_yb + HALF_G * (h_yb * h_yb);

            double gy_h_t = hv_yt;
            double gy_hu_t = (hu_yt * hv_yt) / h_yt;
            double gy_hv_t = (hv_yt * hv_yt) / h_yt + HALF_G * (h_yt * h_yt);

            h_next[c] = h[c] - ALPHA_X * (fx_h_r - fx_h_l) - ALPHA_Y * (gy_h_t - gy_h_b);
            hu_next[c] = hu[c] - ALPHA_X * (fx_hu_r - fx_hu_l) - ALPHA_Y * (gy_hu_t - gy_hu_b);
            hv_next[c] = hv[c] - ALPHA_X * (fx_hv_r - fx_hv_l) - ALPHA_Y * (gy_hv_t - gy_hv_b);
        }
    }
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_steps = BASE_STEPS * scale;

    double *h = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hu = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hv = (double *)calloc(GRID_CELLS, sizeof(double));
    double *h_next = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hu_next = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hv_next = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hx = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hux = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hvx = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hy = (double *)calloc(GRID_CELLS, sizeof(double));
    double *huy = (double *)calloc(GRID_CELLS, sizeof(double));
    double *hvy = (double *)calloc(GRID_CELLS, sizeof(double));

    if (!h || !hu || !hv || !h_next || !hu_next || !hv_next || !hx || !hux || !hvx || !hy ||
        !huy || !hvy) {
        return 1;
    }

    init_grid(h, hu, hv);

    for (int step = 0; step < total_steps; step++) {
        lax_wendroff_step(h, hu, hv, hx, hux, hvx, hy, huy, hvy, h_next, hu_next, hv_next);
        double *tmp = h;
        h = h_next;
        h_next = tmp;
        tmp = hu;
        hu = hu_next;
        hu_next = tmp;
        tmp = hv;
        hv = hv_next;
        hv_next = tmp;
    }

    double total_mass = 0.0;
    double total_energy = 0.0;
    double h_min = 1.0e9;
    double h_max = -1.0e9;
    double max_ke = 0.0;
    Hash64 fnv;
    fnv.hi = FNV_HI_INIT;
    fnv.lo = FNV_LO_INIT;

    for (int j = 1; j <= NY; j++) {
        int row = j * STRIDE;
        for (int i = 1; i <= NX; i++) {
            int c = row + i;
            double hc = h[c];
            double huc = hu[c];
            double hvc = hv[c];
            double ke = 0.5 * (huc * huc + hvc * hvc) / hc;
            double pe = HALF_G * (hc * hc);
            total_mass = total_mass + hc;
            total_energy = total_energy + pe + ke;
            if (hc < h_min) {
                h_min = hc;
            }
            if (hc > h_max) {
                h_max = hc;
            }
            if (ke > max_ke) {
                max_ke = ke;
            }
            fnv = fnv64_mix_f64(fnv, hc);
        }
    }

    printf("sim_shallow_water_2d scale=%d nx=%d ny=%d steps=%d\n", scale, NX, NY, total_steps);
    printf(
        "result mass_e6=%lld energy_e6=%lld h_min_e6=%lld h_max_e6=%lld max_ke_e6=%lld fnv64=%08llx%08llx\n",
        (long long)round_i64(total_mass * 1.0e6),
        (long long)round_i64(total_energy * 1.0e6),
        (long long)round_i64(h_min * 1.0e6),
        (long long)round_i64(h_max * 1.0e6),
        (long long)round_i64(max_ke * 1.0e6),
        (unsigned long long)fnv.hi,
        (unsigned long long)fnv.lo
    );

    free(h);
    free(hu);
    free(hv);
    free(h_next);
    free(hu_next);
    free(hv_next);
    free(hx);
    free(hux);
    free(hvx);
    free(hy);
    free(huy);
    free(hvy);

    return (h_min > 0.0 && h_max < 10.0) ? 0 : 1;
}
