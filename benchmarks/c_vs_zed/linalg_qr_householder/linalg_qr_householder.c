/*
 * Dense Householder QR Factorization & Least-Squares Back-Substitution Benchmark (C99).
 *
 * Runs `scale * SYSTEMS_PER_SCALE` deterministic 160x120 dense f64 overdetermined linear
 * systems (column-major storage) using Householder QR factorization, backward thin-Q
 * accumulation, full Q^T Q - I_N orthogonality verification, multi-RHS least-squares
 * upper-triangular back-substitution, A x - b residual and A^T(A x - b) normal-equation
 * verification, and bit-exact IEEE-754 64-bit FNV-1a checksums.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`linalg_qr_householder.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAT_M = 160,
    MAT_N = 120,
    SYSTEMS_PER_SCALE = 8,
    RHS_PER_SYS = 4,
    MAX_SCALE = 8
};

#define M31 2147483647ULL
#define M16 65535ULL
#define FNV_OFFSET 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

static inline uint64_t lcg_next(uint64_t s) {
    return ((s & M31) * 1103515245ULL + 12345ULL) & M31;
}

static inline uint64_t fnv_step(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV_PRIME;
}

static inline uint64_t fnv_f64_bits(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return (h ^ bits) * FNV_PRIME;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    int raw = 1;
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

static void build_matrix(double *a, double *r, int m, int n, uint64_t seed) {
    const double inv = 1.0 / 32768.0;
    uint64_t rng = seed;
    for (int j = 0; j < n; ++j) {
        int col = j * m;
        for (int i = 0; i < m; ++i) {
            rng = lcg_next(rng);
            double v = ((double)(rng & M16) - 32767.5) * inv;
            if (i == j) {
                v = v + 3.5;
            }
            a[col + i] = v;
            r[col + i] = v;
        }
    }
}

static void householder_qr(double *r, double *tau, int m, int n) {
    for (int k = 0; k < n; ++k) {
        int col_k = k * m;
        double x0 = r[col_k + k];
        double sigma = 0.0;
        int i = k + 1;
        while (i + 4 <= m) {
            double v0 = r[col_k + i];
            double v1 = r[col_k + i + 1];
            double v2 = r[col_k + i + 2];
            double v3 = r[col_k + i + 3];
            sigma = sigma + v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3;
            i += 4;
        }
        while (i < m) {
            double vi = r[col_k + i];
            sigma = sigma + vi * vi;
            i += 1;
        }
        if (sigma == 0.0) {
            tau[k] = 0.0;
            continue;
        }
        double norm = sqrt(x0 * x0 + sigma);
        double alpha = (x0 <= 0.0) ? norm : (0.0 - norm);
        double v0 = x0 - alpha;
        double inv_v0 = 1.0 / v0;
        double tau_k = (alpha - x0) / alpha;
        r[col_k + k] = alpha;
        tau[k] = tau_k;

        i = k + 1;
        while (i + 4 <= m) {
            r[col_k + i] = r[col_k + i] * inv_v0;
            r[col_k + i + 1] = r[col_k + i + 1] * inv_v0;
            r[col_k + i + 2] = r[col_k + i + 2] * inv_v0;
            r[col_k + i + 3] = r[col_k + i + 3] * inv_v0;
            i += 4;
        }
        while (i < m) {
            r[col_k + i] = r[col_k + i] * inv_v0;
            i += 1;
        }

        for (int j = k + 1; j < n; ++j) {
            int col_j = j * m;
            double dot = r[col_j + k];
            i = k + 1;
            while (i + 4 <= m) {
                double t0 = r[col_k + i] * r[col_j + i];
                double t1 = r[col_k + i + 1] * r[col_j + i + 1];
                double t2 = r[col_k + i + 2] * r[col_j + i + 2];
                double t3 = r[col_k + i + 3] * r[col_j + i + 3];
                dot = dot + t0 + t1 + t2 + t3;
                i += 4;
            }
            while (i < m) {
                dot = dot + r[col_k + i] * r[col_j + i];
                i += 1;
            }
            double s = tau_k * dot;
            r[col_j + k] = r[col_j + k] - s;
            i = k + 1;
            while (i + 4 <= m) {
                r[col_j + i] = r[col_j + i] - s * r[col_k + i];
                r[col_j + i + 1] = r[col_j + i + 1] - s * r[col_k + i + 1];
                r[col_j + i + 2] = r[col_j + i + 2] - s * r[col_k + i + 2];
                r[col_j + i + 3] = r[col_j + i + 3] - s * r[col_k + i + 3];
                i += 4;
            }
            while (i < m) {
                r[col_j + i] = r[col_j + i] - s * r[col_k + i];
                i += 1;
            }
        }
    }
}

static void build_thin_q(const double *r, const double *tau, double *q, int m, int n) {
    for (int j = 0; j < n; ++j) {
        int col = j * m;
        for (int i = 0; i < m; ++i) {
            q[col + i] = (i == j) ? 1.0 : 0.0;
        }
    }
    for (int step = 0; step < n; ++step) {
        int k = n - 1 - step;
        double tau_k = tau[k];
        if (tau_k == 0.0) {
            continue;
        }
        int col_k = k * m;
        for (int j = k; j < n; ++j) {
            int col_j = j * m;
            double dot = q[col_j + k];
            int i = k + 1;
            while (i + 4 <= m) {
                double t0 = r[col_k + i] * q[col_j + i];
                double t1 = r[col_k + i + 1] * q[col_j + i + 1];
                double t2 = r[col_k + i + 2] * q[col_j + i + 2];
                double t3 = r[col_k + i + 3] * q[col_j + i + 3];
                dot = dot + t0 + t1 + t2 + t3;
                i += 4;
            }
            while (i < m) {
                dot = dot + r[col_k + i] * q[col_j + i];
                i += 1;
            }
            double s = tau_k * dot;
            q[col_j + k] = q[col_j + k] - s;
            i = k + 1;
            while (i + 4 <= m) {
                q[col_j + i] = q[col_j + i] - s * r[col_k + i];
                q[col_j + i + 1] = q[col_j + i + 1] - s * r[col_k + i + 1];
                q[col_j + i + 2] = q[col_j + i + 2] - s * r[col_k + i + 2];
                q[col_j + i + 3] = q[col_j + i + 3] - s * r[col_k + i + 3];
                i += 4;
            }
            while (i < m) {
                q[col_j + i] = q[col_j + i] - s * r[col_k + i];
                i += 1;
            }
        }
    }
}

static void check_orthogonality(
    const double *q,
    int m,
    int n,
    uint64_t *h_orth,
    double *max_orth_out,
    double *max_frob_out
) {
    uint64_t h = *h_orth;
    double max_e = *max_orth_out;
    double frob_sq = 0.0;
    for (int p = 0; p < n; ++p) {
        int col_p = p * m;
        for (int qc = p; qc < n; ++qc) {
            int col_q = qc * m;
            double dot = 0.0;
            for (int i = 0; i < m; i += 4) {
                double t0 = q[col_p + i] * q[col_q + i];
                double t1 = q[col_p + i + 1] * q[col_q + i + 1];
                double t2 = q[col_p + i + 2] * q[col_q + i + 2];
                double t3 = q[col_p + i + 3] * q[col_q + i + 3];
                dot = dot + t0 + t1 + t2 + t3;
            }
            double err = (p == qc) ? (dot - 1.0) : dot;
            double aerr = (err >= 0.0) ? err : (0.0 - err);
            if (aerr > max_e) {
                max_e = aerr;
            }
            frob_sq = frob_sq + ((p == qc) ? (err * err) : (2.0 * err * err));
            h = fnv_f64_bits(h, dot);
        }
    }
    double frob = sqrt(frob_sq);
    if (frob > *max_frob_out) {
        *max_frob_out = frob;
    }
    *max_orth_out = max_e;
    *h_orth = h;
}

static void solve_least_squares(
    const double *q,
    const double *r,
    const double *b,
    double *x,
    int m,
    int n
) {
    for (int j = 0; j < n; ++j) {
        int col_j = j * m;
        double dot = 0.0;
        for (int i = 0; i < m; i += 4) {
            double t0 = q[col_j + i] * b[i];
            double t1 = q[col_j + i + 1] * b[i + 1];
            double t2 = q[col_j + i + 2] * b[i + 2];
            double t3 = q[col_j + i + 3] * b[i + 3];
            dot = dot + t0 + t1 + t2 + t3;
        }
        x[j] = dot;
    }
    for (int step = 0; step < n; ++step) {
        int j = n - 1 - step;
        int col_j = j * m;
        double xj = x[j] / r[col_j + j];
        x[j] = xj;
        int i = 0;
        while (i + 4 <= j) {
            x[i] = x[i] - r[col_j + i] * xj;
            x[i + 1] = x[i + 1] - r[col_j + i + 1] * xj;
            x[i + 2] = x[i + 2] - r[col_j + i + 2] * xj;
            x[i + 3] = x[i + 3] - r[col_j + i + 3] * xj;
            i += 4;
        }
        while (i < j) {
            x[i] = x[i] - r[col_j + i] * xj;
            i += 1;
        }
    }
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int systems = scale * SYSTEMS_PER_SCALE;
    int m = MAT_M;
    int n = MAT_N;
    int mn = m * n;

    double *a = (double *)calloc((size_t)mn, sizeof(double));
    double *r = (double *)calloc((size_t)mn, sizeof(double));
    double *q = (double *)calloc((size_t)mn, sizeof(double));
    double *tau = (double *)calloc((size_t)n, sizeof(double));
    double *b = (double *)calloc((size_t)m, sizeof(double));
    double *x = (double *)calloc((size_t)n, sizeof(double));
    double *res = (double *)calloc((size_t)m, sizeof(double));
    if (!a || !r || !q || !tau || !b || !x || !res) {
        return 1;
    }

    uint64_t h_orth = FNV_OFFSET;
    h_orth = fnv_step(h_orth, (uint64_t)scale);
    h_orth = fnv_step(h_orth, (uint64_t)m);
    h_orth = fnv_step(h_orth, (uint64_t)n);
    h_orth = fnv_step(h_orth, (uint64_t)systems);
    uint64_t h_sol = fnv_step(h_orth, (uint64_t)RHS_PER_SYS);

    double total_r_diag_abs = 0.0;
    double total_x_norm = 0.0;
    double total_ls_res = 0.0;
    double max_orth = 0.0;
    double max_orth_frob = 0.0;
    double max_norm_eq = 0.0;

    const double inv = 1.0 / 32768.0;

    for (int sys = 0; sys < systems; ++sys) {
        uint64_t seed_a = (197654321ULL + (uint64_t)(sys + 1) * 104729ULL + (uint64_t)m * 37ULL + (uint64_t)n * 13ULL) & M31;
        build_matrix(a, r, m, n, seed_a);
        householder_qr(r, tau, m, n);
        build_thin_q(r, tau, q, m, n);

        for (int k = 0; k < n; ++k) {
            double d = r[k * m + k];
            double ad = (d >= 0.0) ? d : (0.0 - d);
            total_r_diag_abs = total_r_diag_abs + ad;
            h_orth = fnv_f64_bits(h_orth, d);
        }
        check_orthogonality(q, m, n, &h_orth, &max_orth, &max_orth_frob);

        for (int rhs = 0; rhs < RHS_PER_SYS; ++rhs) {
            uint64_t rng = (918273645ULL + (uint64_t)(sys + 1) * 7919ULL + (uint64_t)(rhs + 1) * 3571ULL) & M31;
            double b_sq = 0.0;
            for (int i = 0; i < m; ++i) {
                rng = lcg_next(rng);
                double bi = ((double)(rng & M16) - 32767.5) * inv;
                b[i] = bi;
                res[i] = 0.0 - bi;
                b_sq = b_sq + bi * bi;
            }
            solve_least_squares(q, r, b, x, m, n);

            for (int j = 0; j < n; ++j) {
                int col_j = j * m;
                double xj = x[j];
                for (int i = 0; i < m; i += 4) {
                    res[i] = res[i] + a[col_j + i] * xj;
                    res[i + 1] = res[i + 1] + a[col_j + i + 1] * xj;
                    res[i + 2] = res[i + 2] + a[col_j + i + 2] * xj;
                    res[i + 3] = res[i + 3] + a[col_j + i + 3] * xj;
                }
            }

            double x_sq = 0.0;
            double atr_sq = 0.0;
            for (int j = 0; j < n; ++j) {
                int col_j = j * m;
                double xj = x[j];
                x_sq = x_sq + xj * xj;
                double atr = 0.0;
                for (int i = 0; i < m; i += 4) {
                    double t0 = a[col_j + i] * res[i];
                    double t1 = a[col_j + i + 1] * res[i + 1];
                    double t2 = a[col_j + i + 2] * res[i + 2];
                    double t3 = a[col_j + i + 3] * res[i + 3];
                    atr = atr + t0 + t1 + t2 + t3;
                }
                atr_sq = atr_sq + atr * atr;
                h_sol = fnv_f64_bits(fnv_f64_bits(h_sol, xj), atr);
            }

            double res_sq = 0.0;
            for (int i = 0; i < m; ++i) {
                double ri = res[i];
                res_sq = res_sq + ri * ri;
                h_sol = fnv_f64_bits(h_sol, ri);
            }

            total_x_norm = total_x_norm + sqrt(x_sq);
            total_ls_res = total_ls_res + sqrt(res_sq);
            double rel_norm_eq = sqrt(atr_sq) / sqrt(b_sq);
            if (rel_norm_eq > max_norm_eq) {
                max_norm_eq = rel_norm_eq;
            }
        }
    }

    printf(
        "linalg_qr_householder scale=%d m=%d n=%d systems=%d rhs=%d"
        " r_diag_abs_e6=%lld x_norm_e6=%lld ls_res_e6=%lld"
        " max_orth_e15=%lld max_orth_frob_e15=%lld max_norm_eq_e15=%lld"
        " orth_fnv64=%016llx sol_fnv64=%016llx\n",
        scale,
        m,
        n,
        systems,
        RHS_PER_SYS,
        (long long)round_i64(total_r_diag_abs * 1.0e6),
        (long long)round_i64(total_x_norm * 1.0e6),
        (long long)round_i64(total_ls_res * 1.0e6),
        (long long)round_i64(max_orth * 1.0e15),
        (long long)round_i64(max_orth_frob * 1.0e15),
        (long long)round_i64(max_norm_eq * 1.0e15),
        (unsigned long long)h_orth,
        (unsigned long long)h_sol
    );

    free(a);
    free(r);
    free(q);
    free(tau);
    free(b);
    free(x);
    free(res);
    return 0;
}
