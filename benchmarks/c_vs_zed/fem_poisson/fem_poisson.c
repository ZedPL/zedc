/*
 * 2D Bilinear Q1 Finite-Element Poisson PDE Solver Benchmark (C99 Reference).
 *
 * Assembles a 9-point symmetric positive-definite (SPD) bilinear Q1 FEM stiffness
 * matrix on a 32x32 interior grid (1,024 DOFs, 8,836 CSR nonzeros) with spatially
 * varying positive conductivity and homogeneous Dirichlet boundary conditions.
 * Solves A x = b via Jacobi-preconditioned Conjugate Gradient across 8 * scale
 * deterministic right-hand sides (1x: 8 solves, 8x: 64 solves -> O(N) scaling),
 * then verifies true residual L2 norm (sqrt), solution energy x^T A x, and a
 * split-32 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int GRID_NX = 32;
static const int GRID_NY = 32;
static const int BASE_SOLVES = 8;
static const int MAX_CG_ITERS = 200;
static const double CG_TOL2 = 1.0e-20;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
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

static inline double elem_kappa(int ex, int ey, double h) {
    double xc = ((double)ex + 0.5) * h;
    double yc = ((double)ey + 0.5) * h;
    return 1.0 + 0.35 * xc + 0.25 * yc + 0.20 * xc * yc;
}

typedef struct {
    int n_dof;
    int nnz;
    int *row_ptr;
    int *col_idx;
    double *vals;
    double *inv_diag;
} CsrMatrix;

static CsrMatrix assemble_fem_csr(int nx, int ny) {
    int n_dof = nx * ny;
    double h = 1.0 / (double)(nx + 1);
    int max_nnz = n_dof * 9;

    CsrMatrix m;
    m.n_dof = n_dof;
    m.nnz = 0;
    m.row_ptr = (int *)malloc((size_t)(n_dof + 1) * sizeof(int));
    m.col_idx = (int *)malloc((size_t)max_nnz * sizeof(int));
    m.vals = (double *)malloc((size_t)max_nnz * sizeof(double));
    m.inv_diag = (double *)malloc((size_t)n_dof * sizeof(double));

    int pos = 0;
    for (int j = 0; j < ny; j++) {
        for (int i = 0; i < nx; i++) {
            int row = j * nx + i;
            m.row_ptr[row] = pos;

            double k_sw = elem_kappa(i, j, h);
            double k_se = elem_kappa(i + 1, j, h);
            double k_nw = elem_kappa(i, j + 1, h);
            double k_ne = elem_kappa(i + 1, j + 1, h);

            if (j > 0 && i > 0) {
                m.col_idx[pos] = row - nx - 1;
                m.vals[pos] = -k_sw / 3.0;
                pos++;
            }
            if (j > 0) {
                m.col_idx[pos] = row - nx;
                m.vals[pos] = -(k_sw + k_se) / 6.0;
                pos++;
            }
            if (j > 0 && i + 1 < nx) {
                m.col_idx[pos] = row - nx + 1;
                m.vals[pos] = -k_se / 3.0;
                pos++;
            }
            if (i > 0) {
                m.col_idx[pos] = row - 1;
                m.vals[pos] = -(k_sw + k_nw) / 6.0;
                pos++;
            }

            double diag = 2.0 * (k_sw + k_se + k_nw + k_ne) / 3.0;
            m.col_idx[pos] = row;
            m.vals[pos] = diag;
            m.inv_diag[row] = 1.0 / diag;
            pos++;

            if (i + 1 < nx) {
                m.col_idx[pos] = row + 1;
                m.vals[pos] = -(k_se + k_ne) / 6.0;
                pos++;
            }
            if (j + 1 < ny && i > 0) {
                m.col_idx[pos] = row + nx - 1;
                m.vals[pos] = -k_nw / 3.0;
                pos++;
            }
            if (j + 1 < ny) {
                m.col_idx[pos] = row + nx;
                m.vals[pos] = -(k_nw + k_ne) / 6.0;
                pos++;
            }
            if (j + 1 < ny && i + 1 < nx) {
                m.col_idx[pos] = row + nx + 1;
                m.vals[pos] = -k_ne / 3.0;
                pos++;
            }
        }
    }
    m.row_ptr[n_dof] = pos;
    m.nnz = pos;
    return m;
}

static void fill_rhs(double *b, int nx, int ny, int solve_idx) {
    double h = 1.0 / (double)(nx + 1);
    double h2 = h * h;
    double cx = 0.2 + 0.6 * (double)((solve_idx * 5 + 3) % 11) / 10.0;
    double cy = 0.2 + 0.6 * (double)((solve_idx * 7 + 2) % 13) / 12.0;
    double mode_w = (double)((solve_idx % 5) - 2);
    for (int j = 0; j < ny; j++) {
        double y = (double)(j + 1) * h;
        double ty = 2.0 * y - 1.0;
        double dy = y - cy;
        double dy2 = dy * dy;
        for (int i = 0; i < nx; i++) {
            double x = (double)(i + 1) * h;
            double tx = 2.0 * x - 1.0;
            double dx = x - cx;
            double bump = 1.0 / (1.0 + 18.0 * (dx * dx + dy2));
            double mode = 1.0 + 0.4 * tx * ty + 0.25 * (tx * tx - ty * ty) * mode_w;
            b[j * nx + i] = h2 * (mode + 2.5 * bump);
        }
    }
}

static void csr_spmv(const CsrMatrix *m, const double *x, double *out) {
    int n = m->n_dof;
    for (int r = 0; r < n; r++) {
        int start = m->row_ptr[r];
        int end = m->row_ptr[r + 1];
        double sum = 0.0;
        for (int k = start; k < end; k++) {
            sum += m->vals[k] * x[m->col_idx[k]];
        }
        out[r] = sum;
    }
}

static double vec_dot(const double *a, const double *b, int n) {
    double sum = 0.0;
    for (int i = 0; i < n; i++) {
        sum += a[i] * b[i];
    }
    return sum;
}

typedef struct {
    int64_t total_iters;
    double res_l2_sum;
    double energy_sum;
    uint64_t checksum;
} SolveSummary;

static SolveSummary run_benchmark(const CsrMatrix *m, int nx, int ny, int num_solves) {
    int n = m->n_dof;
    double *b = (double *)malloc((size_t)n * sizeof(double));
    double *x = (double *)malloc((size_t)n * sizeof(double));
    double *r = (double *)malloc((size_t)n * sizeof(double));
    double *z = (double *)malloc((size_t)n * sizeof(double));
    double *p = (double *)malloc((size_t)n * sizeof(double));
    double *ap = (double *)malloc((size_t)n * sizeof(double));

    int64_t total_iters = 0;
    double res_l2_sum = 0.0;
    double energy_sum = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int s = 0; s < num_solves; s++) {
        fill_rhs(b, nx, ny, s);
        double rz = 0.0;
        double rr = 0.0;
        for (int i = 0; i < n; i++) {
            double bi = b[i];
            double zi = m->inv_diag[i] * bi;
            x[i] = 0.0;
            r[i] = bi;
            z[i] = zi;
            p[i] = zi;
            rz += bi * zi;
            rr += bi * bi;
        }

        int it = 0;
        while (it < MAX_CG_ITERS && rr > CG_TOL2) {
            csr_spmv(m, p, ap);
            double pap = vec_dot(p, ap, n);
            double alpha = rz / pap;
            double new_rr = 0.0;
            double new_rz = 0.0;
            for (int i = 0; i < n; i++) {
                double xi = x[i] + alpha * p[i];
                double ri = r[i] - alpha * ap[i];
                double zi = m->inv_diag[i] * ri;
                x[i] = xi;
                r[i] = ri;
                z[i] = zi;
                new_rr += ri * ri;
                new_rz += ri * zi;
            }
            double beta = new_rz / rz;
            for (int i = 0; i < n; i++) {
                p[i] = z[i] + beta * p[i];
            }
            rz = new_rz;
            rr = new_rr;
            it++;
        }

        csr_spmv(m, x, ap);
        double true_rr = 0.0;
        double energy = 0.0;
        for (int i = 0; i < n; i++) {
            double diff = b[i] - ap[i];
            true_rr += diff * diff;
            energy += x[i] * ap[i];
        }
        double res_l2 = sqrt(true_rr);
        total_iters += (int64_t)it;
        res_l2_sum += res_l2;
        energy_sum += energy;

        h = fnv64_step(h, (int64_t)it);
        h = fnv64_step(h, round_i64(res_l2 * 1.0e12));
        h = fnv64_step(h, round_i64(energy * 1.0e6));
        for (int i = 0; i < n; i += 8) {
            h = fnv64_step(h, round_i64(x[i] * 1.0e8));
        }
    }

    free(b);
    free(x);
    free(r);
    free(z);
    free(p);
    free(ap);

    SolveSummary out;
    out.total_iters = total_iters;
    out.res_l2_sum = res_l2_sum;
    out.energy_sum = energy_sum;
    out.checksum = h;
    return out;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_solves = BASE_SOLVES * scale;
    CsrMatrix mat = assemble_fem_csr(GRID_NX, GRID_NY);
    SolveSummary st = run_benchmark(&mat, GRID_NX, GRID_NY, num_solves);

    int64_t res_e12 = round_i64(st.res_l2_sum * 1.0e12);
    int64_t energy_e6 = round_i64(st.energy_sum * 1.0e6);
    printf("fem_poisson scale=%d nx=%d ny=%d nnz=%d solves=%d\n",
           scale, GRID_NX, GRID_NY, mat.nnz, num_solves);
    printf("result total_iters=%lld res_l2_e12=%lld energy_e6=%lld fnv64=%016llx\n",
           (long long)st.total_iters,
           (long long)res_e12,
           (long long)energy_e6,
           (unsigned long long)st.checksum);

    free(mat.row_ptr);
    free(mat.col_idx);
    free(mat.vals);
    free(mat.inv_diag);
    return 0;
}
