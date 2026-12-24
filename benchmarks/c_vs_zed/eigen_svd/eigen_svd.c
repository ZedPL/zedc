/*
 * Deterministic Dense Linear Algebra Benchmark: Householder QR + Cyclic Jacobi Eigenvalue & SVD
 * (C99 Reference).
 *
 * Runs N * 4 deterministic 32 x 32 dense non-symmetric matrices (1x: N=1 -> 4 matrices,
 * 8x: N=8 -> 32 matrices — exact O(N) scaling):
 *   1. Householder QR factorization A = Q R with exact reconstruction residual ||Q R - A||_F
 *      and orthogonality residual ||Q^T Q - I||_F.
 *   2. Symmetric Gram formation S = A^T A and upper-triangular Cyclic Jacobi symmetric
 *      eigenvalue / singular-value decomposition S = V Lambda V^T using exact hardware sqrt
 *      Rutishauser Givens rotations (ZERO libm trig calls), verified against untouched S_orig
 *      via ||S_orig V - V Lambda||_F and ||V^T V - I||_F.
 *   3. Exact IEEE-754 64-bit FNV-1a checksum over sorted eigenvalues, QR/Jacobi factors,
 *      residuals, and rotation counts — 100% bit-identical to Pure-Zed eigen_svd.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    DIM = 32,
    DIM2 = 1024,
    MATS_PER_SCALE = 4,
    MAX_SWEEPS = 40
};

static const double JACOBI_SKIP = 1.0e-14;
static const double JACOBI_STOP = 1.0e-13;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline double abs_f64(double x) { return x < 0.0 ? 0.0 - x : x; }
static inline double max_f64(double a, double b) { return a > b ? a : b; }
static inline double min_f64(double a, double b) { return a < b ? a : b; }

static inline int64_t quant_round(double x, double sc) {
    double s = x * sc;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void fill_matrix(double *a, double *r, double *q, double *vt, int m) {
    int64_t mm = (int64_t)(m & 65535);
    int64_t seed = (13371337LL + mm * 2654435LL) & 2147483647LL;
    double m_bias = 0.03125 * (double)(mm & 7);
    for (int i = 0; i < DIM; i++) {
        int row = i * DIM;
        double diag_add = 4.0 + 0.125 * (double)i + m_bias;
        for (int j = 0; j < DIM; j++) {
            seed = lcg_next(seed);
            int64_t u_int = ((seed >> 15) & 65535LL) - 32768LL;
            double u = (double)u_int / 32768.0;
            double pat = (double)(((i * 3 + j * 5 + (int)mm + 1) & 7) - 4);
            double val = 0.3 * u + 0.05 * pat;
            if (i == j) {
                val = val + diag_add;
            }
            int idx = row + j;
            a[idx] = val;
            r[idx] = val;
            double idv = (i == j) ? 1.0 : 0.0;
            q[idx] = idv;
            vt[idx] = idv;
        }
    }
}

static void householder_qr(double *r, double *q, double *vec) {
    for (int k = 0; k < DIM - 1; k++) {
        double x0 = r[k * DIM + k];
        vec[k] = x0;
        double sigma = 0.0;
        for (int i = k + 1; i < DIM; i++) {
            double vi = r[i * DIM + k];
            vec[i] = vi;
            sigma = sigma + vi * vi;
        }
        if (sigma > 0.0) {
            double norm = sqrt(x0 * x0 + sigma);
            double v0 = (x0 <= 0.0) ? (x0 - norm) : (x0 + norm);
            double diag = (x0 <= 0.0) ? norm : (0.0 - norm);
            vec[k] = v0;
            double beta = 2.0 / (v0 * v0 + sigma);
            r[k * DIM + k] = diag;
            for (int i = k + 1; i < DIM; i++) {
                r[i * DIM + k] = 0.0;
            }
            for (int j = k + 1; j < DIM; j++) {
                double dot = 0.0;
                for (int i = k; i < DIM; i++) {
                    dot = dot + vec[i] * r[i * DIM + j];
                }
                double sc = beta * dot;
                for (int i = k; i < DIM; i++) {
                    r[i * DIM + j] = r[i * DIM + j] - sc * vec[i];
                }
            }
            for (int i = 0; i < DIM; i++) {
                int row = i * DIM;
                double dot = 0.0;
                for (int j = k; j < DIM; j++) {
                    dot = dot + q[row + j] * vec[j];
                }
                double sc = beta * dot;
                for (int j = k; j < DIM; j++) {
                    q[row + j] = q[row + j] - sc * vec[j];
                }
            }
        }
    }
}

static void qr_residuals(const double *a, const double *q, const double *r,
                         double *out_qr, double *out_orth) {
    double qr_sq = 0.0;
    double orth_sq = 0.0;
    for (int i = 0; i < DIM; i++) {
        int irow = i * DIM;
        for (int j = 0; j < DIM; j++) {
            double prod = 0.0;
            double qtq = 0.0;
            for (int k = 0; k < DIM; k += 4) {
                int k0 = k * DIM;
                int k1 = (k + 1) * DIM;
                int k2 = (k + 2) * DIM;
                int k3 = (k + 3) * DIM;
                double p0 = prod + q[irow + k] * r[k0 + j];
                double p1 = p0 + q[irow + k + 1] * r[k1 + j];
                double p2 = p1 + q[irow + k + 2] * r[k2 + j];
                prod = p2 + q[irow + k + 3] * r[k3 + j];
                double o0 = qtq + q[k0 + i] * q[k0 + j];
                double o1 = o0 + q[k1 + i] * q[k1 + j];
                double o2 = o1 + q[k2 + i] * q[k2 + j];
                qtq = o2 + q[k3 + i] * q[k3 + j];
            }
            double dq = prod - a[irow + j];
            double do_v = qtq - ((i == j) ? 1.0 : 0.0);
            qr_sq = qr_sq + dq * dq;
            orth_sq = orth_sq + do_v * do_v;
        }
    }
    *out_qr = sqrt(qr_sq);
    *out_orth = sqrt(orth_sq);
}

static void build_ata(const double *a, double *s, double *s_orig) {
    for (int i = 0; i < DIM; i++) {
        int irow = i * DIM;
        for (int j = i; j < DIM; j++) {
            double acc = 0.0;
            for (int k = 0; k < DIM; k += 4) {
                int k0 = k * DIM;
                int k1 = (k + 1) * DIM;
                int k2 = (k + 2) * DIM;
                int k3 = (k + 3) * DIM;
                double a0 = acc + a[k0 + i] * a[k0 + j];
                double a1 = a0 + a[k1 + i] * a[k1 + j];
                double a2 = a1 + a[k2 + i] * a[k2 + j];
                acc = a2 + a[k3 + i] * a[k3 + j];
            }
            s[irow + j] = acc;
            s_orig[irow + j] = acc;
            if (j > i) {
                int jrow = j * DIM;
                s[jrow + i] = acc;
                s_orig[jrow + i] = acc;
            }
        }
    }
}

static void rot_s_upper(double *s, int p, int q, double sr, double rho) {
    int prow = p * DIM;
    int qrow = q * DIM;
    for (int r = 0; r < p; r++) {
        int rrow = r * DIM;
        double sp = s[rrow + p];
        double sq = s[rrow + q];
        s[rrow + p] = sp - sr * (sq + rho * sp);
        s[rrow + q] = sq + sr * (sp - rho * sq);
    }
    for (int r = p + 1; r < q; r++) {
        int rrow = r * DIM;
        double sp = s[prow + r];
        double sq = s[rrow + q];
        s[prow + r] = sp - sr * (sq + rho * sp);
        s[rrow + q] = sq + sr * (sp - rho * sq);
    }
    for (int r = q + 1; r < DIM; r++) {
        double sp = s[prow + r];
        double sq = s[qrow + r];
        s[prow + r] = sp - sr * (sq + rho * sp);
        s[qrow + r] = sq + sr * (sp - rho * sq);
    }
}

static void rot_vt_pair(double *vt, int p, int q, double sr, double rho) {
    int prow = p * DIM;
    int qrow = q * DIM;
    for (int r = 0; r < DIM; r += 4) {
        double vp0 = vt[prow + r];
        double vq0 = vt[qrow + r];
        vt[prow + r] = vp0 - sr * (vq0 + rho * vp0);
        vt[qrow + r] = vq0 + sr * (vp0 - rho * vq0);

        double vp1 = vt[prow + r + 1];
        double vq1 = vt[qrow + r + 1];
        vt[prow + r + 1] = vp1 - sr * (vq1 + rho * vp1);
        vt[qrow + r + 1] = vq1 + sr * (vp1 - rho * vq1);

        double vp2 = vt[prow + r + 2];
        double vq2 = vt[qrow + r + 2];
        vt[prow + r + 2] = vp2 - sr * (vq2 + rho * vp2);
        vt[qrow + r + 2] = vq2 + sr * (vp2 - rho * vq2);

        double vp3 = vt[prow + r + 3];
        double vq3 = vt[qrow + r + 3];
        vt[prow + r + 3] = vp3 - sr * (vq3 + rho * vp3);
        vt[qrow + r + 3] = vq3 + sr * (vp3 - rho * vq3);
    }
}

static void jacobi_eigen(double *s, double *vt, int64_t *out_sweeps, int64_t *out_rots) {
    int64_t sweeps = 0;
    int64_t total_rots = 0;
    int active = 1;
    while (sweeps < MAX_SWEEPS && active) {
        double max_off = 0.0;
        int64_t sweep_rots = 0;
        for (int p = 0; p < DIM - 1; p++) {
            int prow = p * DIM;
            for (int q = p + 1; q < DIM; q++) {
                double apq = s[prow + q];
                double abs_apq = abs_f64(apq);
                if (abs_apq > max_off) {
                    max_off = abs_apq;
                }
                if (abs_apq > JACOBI_SKIP) {
                    int qrow = q * DIM;
                    double app = s[prow + p];
                    double aqq = s[qrow + q];
                    double tau = (aqq - app) / (2.0 * apq);
                    double root = sqrt(1.0 + tau * tau);
                    double t = (tau >= 0.0) ? (1.0 / (tau + root))
                                            : (0.0 - 1.0 / ((0.0 - tau) + root));
                    double c = 1.0 / sqrt(1.0 + t * t);
                    double sr = t * c;
                    double rho = sr / (1.0 + c);
                    s[prow + p] = app - t * apq;
                    s[qrow + q] = aqq + t * apq;
                    s[prow + q] = 0.0;
                    rot_s_upper(s, p, q, sr, rho);
                    rot_vt_pair(vt, p, q, sr, rho);
                    sweep_rots++;
                }
            }
        }
        sweeps++;
        total_rots += sweep_rots;
        if (sweep_rots == 0 || max_off <= JACOBI_STOP) {
            active = 0;
        }
    }
    *out_sweeps = sweeps;
    *out_rots = total_rots;
}

static void eigen_residuals(const double *s_orig, const double *vt, const double *evals,
                            double *out_eig, double *out_vorth) {
    double eig_sq = 0.0;
    double vo_sq = 0.0;
    for (int j = 0; j < DIM; j++) {
        int jrow = j * DIM;
        double lam = evals[j];
        for (int i = 0; i < DIM; i++) {
            int irow = i * DIM;
            double sv = 0.0;
            double vv = 0.0;
            for (int k = 0; k < DIM; k += 4) {
                double s0 = sv + s_orig[irow + k] * vt[jrow + k];
                double s1 = s0 + s_orig[irow + k + 1] * vt[jrow + k + 1];
                double s2 = s1 + s_orig[irow + k + 2] * vt[jrow + k + 2];
                sv = s2 + s_orig[irow + k + 3] * vt[jrow + k + 3];
                double v0 = vv + vt[irow + k] * vt[jrow + k];
                double v1 = v0 + vt[irow + k + 1] * vt[jrow + k + 1];
                double v2 = v1 + vt[irow + k + 2] * vt[jrow + k + 2];
                vv = v2 + vt[irow + k + 3] * vt[jrow + k + 3];
            }
            double de = sv - lam * vt[jrow + i];
            double dv = vv - ((i == j) ? 1.0 : 0.0);
            eig_sq = eig_sq + de * de;
            vo_sq = vo_sq + dv * dv;
        }
    }
    *out_eig = sqrt(eig_sq);
    *out_vorth = sqrt(vo_sq);
}

static void sort_desc(double *v) {
    for (int i = 0; i < DIM - 1; i++) {
        int best = i;
        double bv = v[i];
        for (int j = i + 1; j < DIM; j++) {
            if (v[j] > bv) {
                bv = v[j];
                best = j;
            }
        }
        if (best != i) {
            double tmp = v[i];
            v[i] = bv;
            v[best] = tmp;
        }
    }
}

static uint64_t hash_matrix(uint64_t h, const double *evals, const double *r,
                            const double *q, const double *vt, int64_t rots) {
    for (int i = 0; i < DIM; i++) {
        h = fnv64_f64(h, evals[i]);
        h = fnv64_f64(h, r[i * DIM + i]);
        h = fnv64_f64(h, q[i * DIM + ((i + 1) % DIM)]);
        h = fnv64_f64(h, vt[i * DIM + i]);
    }
    h = fnv64_u32(h, (uint32_t)(rots & 0xFFFFFFFFLL));
    return h;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_mats = scale * MATS_PER_SCALE;

    double *a = (double *)malloc(DIM2 * sizeof(double));
    double *r = (double *)malloc(DIM2 * sizeof(double));
    double *q = (double *)malloc(DIM2 * sizeof(double));
    double *s = (double *)malloc(DIM2 * sizeof(double));
    double *s_orig = (double *)malloc(DIM2 * sizeof(double));
    double *vt = (double *)malloc(DIM2 * sizeof(double));
    double *vec = (double *)malloc(DIM * sizeof(double));
    if (!a || !r || !q || !s || !s_orig || !vt || !vec) {
        free(a); free(r); free(q); free(s); free(s_orig); free(vt); free(vec);
        return 1;
    }

    double eig_sum = 0.0;
    double global_smax = 0.0;
    double global_smin = 1.0e300;
    double max_qr = 0.0;
    double max_orth = 0.0;
    double max_eig = 0.0;
    double max_vorth = 0.0;
    int64_t total_sweeps = 0;
    int64_t total_rots = 0;
    uint64_t h = FNV64_OFFSET;

    for (int m = 0; m < total_mats; m++) {
        fill_matrix(a, r, q, vt, m);
        householder_qr(r, q, vec);
        double qr_err = 0.0;
        double orth_err = 0.0;
        qr_residuals(a, q, r, &qr_err, &orth_err);

        build_ata(a, s, s_orig);
        int64_t sw = 0;
        int64_t rots = 0;
        jacobi_eigen(s, vt, &sw, &rots);
        for (int i = 0; i < DIM; i++) {
            vec[i] = s[i * DIM + i];
        }
        double eig_err = 0.0;
        double vorth_err = 0.0;
        eigen_residuals(s_orig, vt, vec, &eig_err, &vorth_err);
        sort_desc(vec);

        double es_m = 0.0;
        for (int i = 0; i < DIM; i++) {
            es_m = es_m + vec[i];
        }
        eig_sum = eig_sum + es_m;
        double smax = sqrt(max_f64(vec[0], 0.0));
        double smin = sqrt(max_f64(vec[DIM - 1], 0.0));
        global_smax = max_f64(global_smax, smax);
        global_smin = min_f64(global_smin, smin);
        max_qr = max_f64(max_qr, qr_err);
        max_orth = max_f64(max_orth, orth_err);
        max_eig = max_f64(max_eig, eig_err);
        max_vorth = max_f64(max_vorth, vorth_err);
        total_sweeps += sw;
        total_rots += rots;
        h = hash_matrix(h, vec, r, q, vt, rots);
    }

    double max_res = max_f64(max_f64(max_qr, max_orth), max_f64(max_eig, max_vorth));
    h = fnv64_f64(fnv64_f64(fnv64_f64(h, eig_sum), global_smax), global_smin);
    h = fnv64_f64(h, max_res);

    free(a); free(r); free(q); free(s); free(s_orig); free(vt); free(vec);

    printf("eigen_svd scale=%d mats=%d dim=%d sweeps=%lld rots=%lld\n",
           scale, total_mats, DIM, (long long)total_sweeps, (long long)total_rots);
    printf("result eig_sum_e9=%lld smax_e9=%lld smin_e9=%lld max_res_e9=%lld "
           "qr_e15=%lld orth_e15=%lld eig_e15=%lld fnv64=%016llx\n",
           (long long)quant_round(eig_sum, 1.0e9),
           (long long)quant_round(global_smax, 1.0e9),
           (long long)quant_round(global_smin, 1.0e9),
           (long long)quant_round(max_res, 1.0e9),
           (long long)quant_round(max_qr, 1.0e15),
           (long long)quant_round(max_orth, 1.0e15),
           (long long)quant_round(max_eig, 1.0e15),
           (unsigned long long)h);
    return 0;
}
