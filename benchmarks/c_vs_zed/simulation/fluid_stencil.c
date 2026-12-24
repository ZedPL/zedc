/* 2D Incompressible Fluid / Poisson Jacobi-SOR 5-Point Stencil PDE Solver.
 *
 * Lid-driven cavity + deterministic multi-source forcing on a 64x64 grid:
 *   1. Viscosity 5-point Jacobi diffusion on (u, v)
 *   2. Semi-Lagrangian bilinear advection of (u, v)
 *   3. Divergence RHS + 4 sweeps of Jacobi-SOR 5-point Poisson pressure relaxation
 *   4. Divergence-free velocity projection + boundary conditions
 *   5. Exact IEEE-754 64-bit bit-pattern FNV-1a checksum of final (p, u, v) fields
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    G = 64,
    N_CELLS = 4096,
    SOR_SWEEPS = 4
};

static const double DT = 0.05;
static const double NU = 0.02;
static const double OMEGA = 0.8;
static const uint32_t FNV_OFFSET = 2166136261u;
static const uint32_t FNV_PRIME = 16777619u;

static inline uint32_t fnv_step(uint32_t h, uint32_t v) {
    return (h ^ v) * FNV_PRIME;
}

static uint32_t field_bits_fnv(const double *a) {
    uint32_t h = FNV_OFFSET;
    for (int i = 0; i < N_CELLS; i++) {
        double x = a[i];
        uint64_t bits = 0;
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        uint32_t hi = (uint32_t)(bits >> 32);
        uint32_t lo = (uint32_t)(bits & 0xFFFFFFFFu);
        h = fnv_step(h, hi);
        h = fnv_step(h, lo);
    }
    return h;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static void apply_bc(double *u, double *v) {
    for (int x = 0; x < G; x++) {
        u[x] = 0.0;
        v[x] = 0.0;
        u[(G - 1) * G + x] = (x > 0 && x < G - 1) ? 1.0 : 0.0;
        v[(G - 1) * G + x] = 0.0;
    }
    for (int y = 0; y < G; y++) {
        u[y * G] = 0.0;
        v[y * G] = 0.0;
        u[y * G + (G - 1)] = 0.0;
        v[y * G + (G - 1)] = 0.0;
    }
}

static void init_fields(double *u, double *v, double *p) {
    for (int y = 0; y < G; y++) {
        for (int x = 0; x < G; x++) {
            int idx = y * G + x;
            p[idx] = 0.0;
            if (x > 0 && x < G - 1 && y > 0 && y < G - 1) {
                double xf = (double)x / (double)(G - 1);
                double yf = (double)y / (double)(G - 1);
                double dx1 = xf - 0.35;
                double dy1 = yf - 0.55;
                double dx2 = xf - 0.68;
                double dy2 = yf - 0.42;
                double w1 = 1.0 / (1.0 + 25.0 * (dx1 * dx1 + dy1 * dy1));
                double w2 = 1.0 / (1.0 + 25.0 * (dx2 * dx2 + dy2 * dy2));
                u[idx] = 0.25 * (dy1 * w1 - dy2 * w2);
                v[idx] = 0.25 * (dx2 * w2 - dx1 * w1);
            } else {
                u[idx] = 0.0;
                v[idx] = 0.0;
            }
        }
    }
    apply_bc(u, v);
}

static void diffuse_step(const double *src, double *dst) {
    double alpha = DT * NU;
    double inv_denom = 1.0 / (1.0 + 4.0 * alpha);
    for (int i = 0; i < N_CELLS; i++) {
        dst[i] = src[i];
    }
    for (int y = 1; y < G - 1; y++) {
        int row = y * G;
        for (int x = 1; x < G - 1; x++) {
            int i = row + x;
            double nb = src[i - 1] + src[i + 1] + src[i - G] + src[i + G];
            dst[i] = (src[i] + alpha * nb) * inv_denom;
        }
    }
}

static void advect_step(const double *u, const double *v, const double *src, double *dst) {
    double lo = 1.0;
    double hi = (double)(G - 2);
    for (int i = 0; i < N_CELLS; i++) {
        dst[i] = src[i];
    }
    for (int y = 1; y < G - 1; y++) {
        int row = y * G;
        for (int x = 1; x < G - 1; x++) {
            int i = row + x;
            double px = (double)x - DT * u[i] * 8.0;
            double py = (double)y - DT * v[i] * 8.0;
            if (px < lo) px = lo;
            if (px > hi) px = hi;
            if (py < lo) py = lo;
            if (py > hi) py = hi;
            int ix = (int)px;
            int iy = (int)py;
            double sx = px - (double)ix;
            double sy = py - (double)iy;
            int i00 = iy * G + ix;
            double v00 = src[i00];
            double v10 = src[i00 + 1];
            double v01 = src[i00 + G];
            double v11 = src[i00 + G + 1];
            double b0 = v00 + sx * (v10 - v00);
            double b1 = v01 + sx * (v11 - v01);
            dst[i] = b0 + sy * (b1 - b0);
        }
    }
}

static void compute_divergence(const double *u, const double *v, double *div) {
    for (int i = 0; i < N_CELLS; i++) {
        div[i] = 0.0;
    }
    for (int y = 1; y < G - 1; y++) {
        int row = y * G;
        for (int x = 1; x < G - 1; x++) {
            int i = row + x;
            div[i] = -0.5 * ((u[i + 1] - u[i - 1]) + (v[i + G] - v[i - G]));
        }
    }
}

static void sor_poisson_sweep(const double *p_in, const double *div, double *p_out) {
    double one_m_w = 1.0 - OMEGA;
    double w_qtr = OMEGA * 0.25;
    for (int i = 0; i < N_CELLS; i++) {
        p_out[i] = p_in[i];
    }
    for (int y = 1; y < G - 1; y++) {
        int row = y * G;
        for (int x = 1; x < G - 1; x++) {
            int i = row + x;
            double nb = p_in[i - 1] + p_in[i + 1] + p_in[i - G] + p_in[i + G];
            p_out[i] = one_m_w * p_in[i] + w_qtr * (nb + div[i]);
        }
    }
}

static void project_velocity(double *u, double *v, const double *p) {
    for (int y = 1; y < G - 1; y++) {
        int row = y * G;
        for (int x = 1; x < G - 1; x++) {
            int i = row + x;
            u[i] = u[i] - 0.5 * (p[i + 1] - p[i - 1]);
            v[i] = v[i] - 0.5 * (p[i + G] - p[i - G]);
        }
    }
    apply_bc(u, v);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int steps = (argc > 1) ? parse_pos_int(argv[1], 12) : 12;

    double *u = (double *)malloc((size_t)N_CELLS * sizeof(double));
    double *v = (double *)malloc((size_t)N_CELLS * sizeof(double));
    double *u_tmp = (double *)malloc((size_t)N_CELLS * sizeof(double));
    double *v_tmp = (double *)malloc((size_t)N_CELLS * sizeof(double));
    double *p = (double *)malloc((size_t)N_CELLS * sizeof(double));
    double *p_tmp = (double *)malloc((size_t)N_CELLS * sizeof(double));
    double *div = (double *)malloc((size_t)N_CELLS * sizeof(double));

    if (!u || !v || !u_tmp || !v_tmp || !p || !p_tmp || !div) {
        return 1;
    }

    init_fields(u, v, p);

    for (int st = 0; st < steps; st++) {
        diffuse_step(u, u_tmp);
        diffuse_step(v, v_tmp);
        apply_bc(u_tmp, v_tmp);
        advect_step(u_tmp, v_tmp, u_tmp, u);
        advect_step(u_tmp, v_tmp, v_tmp, v);
        apply_bc(u, v);
        compute_divergence(u, v, div);
        for (int sw = 0; sw < SOR_SWEEPS; sw++) {
            sor_poisson_sweep(p, div, p_tmp);
            double *swap_p = p;
            p = p_tmp;
            p_tmp = swap_p;
        }
        project_velocity(u, v, p);
    }

    double ke = 0.0;
    for (int i = 0; i < N_CELLS; i++) {
        ke = ke + 0.5 * (u[i] * u[i] + v[i] * v[i]);
    }
    uint32_t p_fnv = field_bits_fnv(p);
    uint32_t u_fnv = field_bits_fnv(u);
    uint32_t v_fnv = field_bits_fnv(v);
    int64_t ke_e6 = round_i64(ke * 1.0e6);

    printf("bench=fluid_stencil grid=%dx%d steps=%d sor_sweeps=%d\n",
           G, G, steps, steps * SOR_SWEEPS);
    printf("result p_bits_fnv=%08x u_bits_fnv=%08x v_bits_fnv=%08x ke_e6=%lld\n",
           p_fnv, u_fnv, v_fnv, (long long)ke_e6);

    free(u);
    free(v);
    free(u_tmp);
    free(v_tmp);
    free(p);
    free(p_tmp);
    free(div);
    return 0;
}
