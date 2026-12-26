/*
 * 3D 7-Point Finite-Difference Poisson PDE Solver via Jacobi-Preconditioned Conjugate Gradient (C99).
 *
 * Discretizes the variable-coefficient 3D elliptic Poisson equation -div(kappa * grad(u)) = f on a
 * 48x48x48 grid (110,592 total nodes, 97,336 interior DOFs) with homogeneous Dirichlet boundary
 * conditions and face-averaged SPD 7-point stencil weights. Solves A x = b across `2 * scale`
 * deterministic right-hand sides (`scale=1`: 2 solves, `scale=8`: 16 solves) using Jacobi-PCG with
 * sliding-window 3D stencil sweeps, dot products, fused Jacobi preconditioning, and AXPY/XPAY updates.
 * Verifies true residual L2 norm, relative residual, solution energy x^T A x, and a split-32 64-bit
 * FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`sim_fem_cg_precond_poisson_3d.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_NX = 48,
    GRID_NY = 48,
    GRID_NZ = 48,
    GRID_PLANE = GRID_NX * GRID_NY,
    GRID_TOTAL = GRID_NX * GRID_NY * GRID_NZ,
    GRID_INTERIOR = (GRID_NX - 2) * (GRID_NY - 2) * (GRID_NZ - 2),
    BASE_SOLVES = 2,
    MAX_CG_ITERS = 200
};

static const double CG_REL_TOL2 = 1.0e-14;
static const double PAP_EPS = 1.0e-30;
static const double CONV_TOL = 1.0e-6;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static void fmt_fixed(double v, int64_t mult, int prec, char *buf, size_t buf_sz) {
    int64_t q = round_i64(v * (double)mult);
    if (q == 0) {
        if (prec == 9) {
            snprintf(buf, buf_sz, "0.000000000");
        } else {
            snprintf(buf, buf_sz, "0.000000");
        }
        return;
    }
    int neg = q < 0;
    int64_t aq = neg ? -q : q;
    int64_t whole = aq / mult;
    int64_t frac = aq % mult;
    if (prec == 9) {
        snprintf(buf, buf_sz, "%s%" PRId64 ".%09" PRId64, neg ? "-" : "", whole, frac);
    } else {
        snprintf(buf, buf_sz, "%s%" PRId64 ".%06" PRId64, neg ? "-" : "", whole, frac);
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

static void init_grid_operator(double *kappa, double *diag, double *inv_diag) {
    const double inv_nm1 = 1.0 / (double)(GRID_NX - 1);
    for (int64_t k = 0; k < GRID_NZ; k++) {
        double zi = (double)k * inv_nm1;
        for (int64_t j = 0; j < GRID_NY; j++) {
            double yi = (double)j * inv_nm1;
            int64_t base = (k * GRID_NY + j) * GRID_NX;
            for (int64_t i = 0; i < GRID_NX; i++) {
                double xi = (double)i * inv_nm1;
                kappa[base + i] = 1.0 + 0.45 * xi + 0.35 * yi + 0.25 * zi + 0.30 * xi * yi * zi;
                diag[base + i] = 0.0;
                inv_diag[base + i] = 0.0;
            }
        }
    }
    for (int64_t k = 1; k < GRID_NZ - 1; k++) {
        for (int64_t j = 1; j < GRID_NY - 1; j++) {
            int64_t base = (k * GRID_NY + j) * GRID_NX;
            for (int64_t i = 1; i < GRID_NX - 1; i++) {
                int64_t c = base + i;
                double kc = kappa[c];
                double k_xm = 0.5 * (kc + kappa[c - 1]);
                double k_xp = 0.5 * (kc + kappa[c + 1]);
                double k_ym = 0.5 * (kc + kappa[c - GRID_NX]);
                double k_yp = 0.5 * (kc + kappa[c + GRID_NX]);
                double k_zm = 0.5 * (kc + kappa[c - GRID_PLANE]);
                double k_zp = 0.5 * (kc + kappa[c + GRID_PLANE]);
                double d = k_xm + k_xp + k_ym + k_yp + k_zm + k_zp;
                diag[c] = d;
                inv_diag[c] = 1.0 / d;
            }
        }
    }
}

static void init_rhs(double *b, int64_t solve_idx) {
    const double inv_nm1 = 1.0 / (double)(GRID_NX - 1);
    int64_t rng = lcg_next((135792468LL + solve_idx * 2654435LL) & 2147483647LL);
    double mode_a = 1.0 + 0.15 * (double)(solve_idx % 5);
    double mode_b = 0.8 + 0.10 * (double)(solve_idx % 7);
    for (int64_t c = 0; c < GRID_TOTAL; c++) {
        b[c] = 0.0;
    }
    for (int64_t k = 1; k < GRID_NZ - 1; k++) {
        double z = (double)k * inv_nm1;
        double sz = z * (1.0 - z);
        for (int64_t j = 1; j < GRID_NY - 1; j++) {
            double y = (double)j * inv_nm1;
            double sy = y * (1.0 - y);
            int64_t base = (k * GRID_NY + j) * GRID_NX;
            for (int64_t i = 1; i < GRID_NX - 1; i++) {
                double x = (double)i * inv_nm1;
                double sx = x * (1.0 - x);
                rng = lcg_next(rng);
                double noise = (double)(((rng >> 10) & 2047LL) - 1024LL) * (1.0 / 2048.0);
                double smooth = 16.0 * sx * sy * sz * (mode_a * (x - 0.5) + mode_b * (y - z) + 0.5);
                b[base + i] = smooth + 0.05 * noise;
            }
        }
    }
}

static void apply_stencil_7pt(
    const double *kappa,
    const double *diag,
    const double *p,
    double *ap
) {
    for (int64_t k = 1; k < GRID_NZ - 1; k++) {
        for (int64_t j = 1; j < GRID_NY - 1; j++) {
            int64_t base = (k * GRID_NY + j) * GRID_NX;
            for (int64_t i = 1; i < GRID_NX - 1; i++) {
                int64_t c = base + i;
                double kc = kappa[c];
                double k_xm = 0.5 * (kc + kappa[c - 1]);
                double k_xp = 0.5 * (kc + kappa[c + 1]);
                double k_ym = 0.5 * (kc + kappa[c - GRID_NX]);
                double k_yp = 0.5 * (kc + kappa[c + GRID_NX]);
                double k_zm = 0.5 * (kc + kappa[c - GRID_PLANE]);
                double k_zp = 0.5 * (kc + kappa[c + GRID_PLANE]);
                double v = diag[c] * p[c]
                    - k_xm * p[c - 1]
                    - k_xp * p[c + 1]
                    - k_ym * p[c - GRID_NX]
                    - k_yp * p[c + GRID_NX]
                    - k_zm * p[c - GRID_PLANE]
                    - k_zp * p[c + GRID_PLANE];
                ap[c] = v;
            }
        }
    }
}

static double dot_prod(const double *a, const double *b) {
    double acc = 0.0;
    for (int64_t c = 0; c < GRID_TOTAL; c++) {
        acc += a[c] * b[c];
    }
    return acc;
}

static void axpy_add(double *y, const double *x, double alpha) {
    for (int64_t c = 0; c < GRID_TOTAL; c++) {
        y[c] = y[c] + alpha * x[c];
    }
}

static double jacobi_precond_dot(const double *inv_diag, const double *r, double *z) {
    double acc = 0.0;
    for (int64_t c = 0; c < GRID_TOTAL; c++) {
        double zv = inv_diag[c] * r[c];
        z[c] = zv;
        acc += r[c] * zv;
    }
    return acc;
}

static void xpay_update(double *p, const double *z, double beta) {
    for (int64_t c = 0; c < GRID_TOTAL; c++) {
        p[c] = z[c] + beta * p[c];
    }
}

static double true_residual_norm2(const double *b, const double *ax) {
    double acc = 0.0;
    for (int64_t c = 0; c < GRID_TOTAL; c++) {
        double d = b[c] - ax[c];
        acc += d * d;
    }
    return acc;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_solves = scale * BASE_SOLVES;

    double *kappa = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *diag = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *inv_diag = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *b = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *x = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *r = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *z = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *p = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    double *ap = (double *)calloc((size_t)GRID_TOTAL, sizeof(double));
    if (!kappa || !diag || !inv_diag || !b || !x || !r || !z || !p || !ap) {
        free(kappa);
        free(diag);
        free(inv_diag);
        free(b);
        free(x);
        free(r);
        free(z);
        free(p);
        free(ap);
        return 1;
    }

    init_grid_operator(kappa, diag, inv_diag);

    int64_t total_iters = 0;
    int64_t stencil_evals = 0;
    int64_t converged = 0;
    double res_l2_sum = 0.0;
    double max_rel_res = 0.0;
    double energy_sum = 0.0;
    Hash64 h = fnv_init();

    for (int64_t s_idx = 0; s_idx < n_solves; s_idx++) {
        init_rhs(b, s_idx);
        for (int64_t c = 0; c < GRID_TOTAL; c++) {
            x[c] = 0.0;
            r[c] = b[c];
            ap[c] = 0.0;
        }
        double rr0 = dot_prod(r, r);
        double tol2 = CG_REL_TOL2 * rr0;
        double rz = jacobi_precond_dot(inv_diag, r, z);
        for (int64_t c = 0; c < GRID_TOTAL; c++) {
            p[c] = z[c];
        }

        int64_t iters = 0;
        for (int64_t it = 0; it < MAX_CG_ITERS; it++) {
            apply_stencil_7pt(kappa, diag, p, ap);
            stencil_evals++;
            double pap = dot_prod(p, ap);
            if (pap <= PAP_EPS) {
                break;
            }
            double alpha = rz / pap;
            axpy_add(x, p, alpha);
            axpy_add(r, ap, -alpha);
            iters++;
            double rr_new = dot_prod(r, r);
            if (rr_new <= tol2) {
                break;
            }
            double rz_new = jacobi_precond_dot(inv_diag, r, z);
            if (rz <= PAP_EPS) {
                break;
            }
            double beta = rz_new / rz;
            xpay_update(p, z, beta);
            rz = rz_new;
        }

        apply_stencil_7pt(kappa, diag, x, ap);
        stencil_evals++;
        double res_l2 = sqrt(true_residual_norm2(b, ap));
        double rhs_l2 = sqrt(rr0);
        double rel_res = rhs_l2 > 0.0 ? res_l2 / rhs_l2 : 0.0;
        double energy = dot_prod(x, ap);

        total_iters += iters;
        res_l2_sum += res_l2;
        if (rel_res > max_rel_res) {
            max_rel_res = rel_res;
        }
        energy_sum += energy;
        if (rel_res < CONV_TOL) {
            converged++;
        }

        h = fnv_step(h, iters);
        h = fnv_step(h, round_i64(res_l2 * 1.0e9));
        h = fnv_step(h, round_i64(energy * 1.0e6));
        for (int64_t c = 0; c < GRID_TOTAL; c += 64) {
            h = fnv_step(h, round_i64(x[c] * 1.0e6));
        }
    }

    char res_buf[64];
    char rel_buf[64];
    char eng_buf[64];
    fmt_fixed(res_l2_sum, 1000000000LL, 9, res_buf, sizeof(res_buf));
    fmt_fixed(max_rel_res, 1000000000LL, 9, rel_buf, sizeof(rel_buf));
    fmt_fixed(energy_sum, 1000000LL, 6, eng_buf, sizeof(eng_buf));

    printf(
        "sim_fem_cg_precond_poisson_3d scale=%" PRId64 " grid=48x48x48 interior=%d"
        " solves=%" PRId64 " total_iters=%" PRId64 " stencil_evals=%" PRId64
        " res_l2_sum=%s max_rel_res=%s energy_sum=%s"
        " converged=%" PRId64 "/%" PRId64 " fnv64=%08x%08x\n",
        scale,
        GRID_INTERIOR,
        n_solves,
        total_iters,
        stencil_evals,
        res_buf,
        rel_buf,
        eng_buf,
        converged,
        n_solves,
        h.hi,
        h.lo
    );

    free(kappa);
    free(diag);
    free(inv_diag);
    free(b);
    free(x);
    free(r);
    free(z);
    free(p);
    free(ap);
    return converged == n_solves ? 0 : 1;
}
