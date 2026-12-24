/*
 * 2D Triangular-Mesh Finite Element Method Linear Plane-Stress Elasticity
 * Stiffness Assembly (CSR Sparse Matrix) + Preconditioned Conjugate Gradient Solver
 * Reference C99 implementation (bit-identical to fem_elasticity_2d.zed).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MESH_NX 25
#define MESH_NY 13
#define BASE_SOLVES 4
#define MAX_CG_ITERS 500
#define CG_TOL2 1.0e-20
#define DOMAIN_LX 2.0
#define DOMAIN_LY 1.0
#define YOUNG_E0 1000.0
#define POISSON_NU 0.30
#define THICKNESS 1.0

#define FNV64_OFF_HI 3421674724ULL
#define FNV64_OFF_LO 2216829733ULL
#define FNV64_PRIME_LO 435ULL
#define FNV64_PRIME_HI_SHIFT 256ULL
#define U32_MASK 4294967295ULL

typedef struct {
    int nx;
    int ny;
    int n_nodes;
    int n_elems;
    double *xs;
    double *ys;
    int *e0;
    int *e1;
    int *e2;
} Mesh;

typedef struct {
    int n_dof;
    int nnz;
    int *row_ptr;
    int *col_idx;
    double *vals;
    double *inv_diag;
} CsrMatrix;

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static void fnv_mix(uint64_t *hi, uint64_t *lo, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (*lo) ^ (uv & U32_MASK);
    uint64_t xhi = (*hi) ^ ((uv >> 32) & U32_MASK);
    uint64_t plo = xlo * FNV64_PRIME_LO;
    *hi = (xhi * FNV64_PRIME_LO + xlo * FNV64_PRIME_HI_SHIFT + (plo >> 32)) & U32_MASK;
    *lo = plo & U32_MASK;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(b - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

static Mesh build_mesh(int nx, int ny) {
    Mesh m;
    m.nx = nx;
    m.ny = ny;
    m.n_nodes = nx * ny;
    m.n_elems = 2 * (nx - 1) * (ny - 1);
    m.xs = (double *)malloc((size_t)m.n_nodes * sizeof(double));
    m.ys = (double *)malloc((size_t)m.n_nodes * sizeof(double));
    m.e0 = (int *)malloc((size_t)m.n_elems * sizeof(int));
    m.e1 = (int *)malloc((size_t)m.n_elems * sizeof(int));
    m.e2 = (int *)malloc((size_t)m.n_elems * sizeof(int));
    double inv_nx = 1.0 / (double)(nx - 1);
    double inv_ny = 1.0 / (double)(ny - 1);
    for (int v = 0; v < m.n_nodes; v++) {
        int j = v / nx;
        int i = v % nx;
        double xi = (double)i * inv_nx;
        double eta = (double)j * inv_ny;
        double w = xi * (1.0 - xi) * eta * (1.0 - eta);
        double dx = 0.06 * w * (2.0 * xi - 1.0);
        double dy = 0.04 * w * (2.0 * eta - 1.0);
        m.xs[v] = (xi + dx) * DOMAIN_LX;
        m.ys[v] = (eta + dy) * DOMAIN_LY;
    }
    int e = 0;
    for (int j = 0; j < ny - 1; j++) {
        for (int i = 0; i < nx - 1; i++) {
            int v00 = j * nx + i;
            int v10 = v00 + 1;
            int v01 = v00 + nx;
            int v11 = v01 + 1;
            m.e0[e] = v00;
            m.e1[e] = v10;
            m.e2[e] = v11;
            e++;
            m.e0[e] = v00;
            m.e1[e] = v11;
            m.e2[e] = v01;
            e++;
        }
    }
    return m;
}

static CsrMatrix build_csr_pattern(int nx, int ny) {
    CsrMatrix mat;
    int n_nodes = nx * ny;
    mat.n_dof = 2 * n_nodes;
    int max_nnz = mat.n_dof * 14;
    mat.row_ptr = (int *)malloc((size_t)(mat.n_dof + 1) * sizeof(int));
    mat.col_idx = (int *)malloc((size_t)max_nnz * sizeof(int));
    int pos = 0;
    for (int v = 0; v < n_nodes; v++) {
        int j = v / nx;
        int i = v % nx;
        int nbs[7];
        int deg = 0;
        if (j > 0 && i > 0) nbs[deg++] = v - nx - 1;
        if (j > 0) nbs[deg++] = v - nx;
        if (i > 0) nbs[deg++] = v - 1;
        nbs[deg++] = v;
        if (i + 1 < nx) nbs[deg++] = v + 1;
        if (j + 1 < ny) nbs[deg++] = v + nx;
        if (j + 1 < ny && i + 1 < nx) nbs[deg++] = v + nx + 1;
        for (int d = 0; d < 2; d++) {
            mat.row_ptr[2 * v + d] = pos;
            for (int k = 0; k < deg; k++) {
                mat.col_idx[pos++] = 2 * nbs[k];
                mat.col_idx[pos++] = 2 * nbs[k] + 1;
            }
        }
    }
    mat.row_ptr[mat.n_dof] = pos;
    mat.nnz = pos;
    mat.vals = (double *)calloc((size_t)mat.nnz, sizeof(double));
    mat.inv_diag = (double *)calloc((size_t)mat.n_dof, sizeof(double));
    return mat;
}

static void csr_add(CsrMatrix *mat, int row, int col, double delta) {
    int start = mat->row_ptr[row];
    int end = mat->row_ptr[row + 1];
    for (int k = start; k < end; k++) {
        if (mat->col_idx[k] == col) {
            mat->vals[k] = mat->vals[k] + delta;
            return;
        }
    }
}

static double elem_young(double xc, double yc) {
    return YOUNG_E0 * (1.0 + 0.25 * (xc / DOMAIN_LX) + 0.15 * (yc / DOMAIN_LY));
}

static void assemble_stiffness(CsrMatrix *mat, const Mesh *mesh) {
    double g = 0.5 * (1.0 - POISSON_NU);
    double inv_one_nu2 = 1.0 / (1.0 - POISSON_NU * POISSON_NU);
    for (int e = 0; e < mesh->n_elems; e++) {
        int n[3] = {mesh->e0[e], mesh->e1[e], mesh->e2[e]};
        double x0 = mesh->xs[n[0]];
        double y0 = mesh->ys[n[0]];
        double x1 = mesh->xs[n[1]];
        double y1 = mesh->ys[n[1]];
        double x2 = mesh->xs[n[2]];
        double y2 = mesh->ys[n[2]];
        double area2 = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double b[3] = {y1 - y2, y2 - y0, y0 - y1};
        double c[3] = {x2 - x1, x0 - x2, x1 - x0};
        double xc = (x0 + x1 + x2) / 3.0;
        double yc = (y0 + y1 + y2) / 3.0;
        double emod = elem_young(xc, yc);
        double scale = (THICKNESS * emod * inv_one_nu2) / (2.0 * area2);
        for (int a = 0; a < 3; a++) {
            int ra = 2 * n[a];
            for (int l = 0; l < 3; l++) {
                int cb = 2 * n[l];
                double kxx = scale * (b[a] * b[l] + g * c[a] * c[l]);
                double kxy = scale * (POISSON_NU * b[a] * c[l] + g * c[a] * b[l]);
                double kyx = scale * (POISSON_NU * c[a] * b[l] + g * b[a] * c[l]);
                double kyy = scale * (c[a] * c[l] + g * b[a] * b[l]);
                csr_add(mat, ra, cb, kxx);
                csr_add(mat, ra, cb + 1, kxy);
                csr_add(mat, ra + 1, cb, kyx);
                csr_add(mat, ra + 1, cb + 1, kyy);
            }
        }
    }
    int nx = mesh->nx;
    for (int r = 0; r < mat->n_dof; r++) {
        int r_clamped = ((r / 2) % nx) == 0;
        int start = mat->row_ptr[r];
        int end = mat->row_ptr[r + 1];
        double diag = 1.0;
        for (int k = start; k < end; k++) {
            int c = mat->col_idx[k];
            int c_clamped = ((c / 2) % nx) == 0;
            if (r_clamped || c_clamped) {
                mat->vals[k] = (r == c) ? 1.0 : 0.0;
            }
            if (c == r) {
                diag = mat->vals[k];
            }
        }
        mat->inv_diag[r] = 1.0 / diag;
    }
}

static void fill_load(double *f, const Mesh *mesh, int solve_idx) {
    int nx = mesh->nx;
    int ny = mesh->ny;
    double shear_amp = -1.5 - 0.25 * (double)(solve_idx % 5);
    double axial_amp = 0.6 * (double)((solve_idx % 3) - 1);
    double body_amp = -0.02 * (1.0 + 0.1 * (double)(solve_idx % 7));
    double hy = DOMAIN_LY / (double)(ny - 1);
    double cell_area = (DOMAIN_LX / (double)(nx - 1)) * hy;
    for (int v = 0; v < mesh->n_nodes; v++) {
        int j = v / nx;
        int i = v % nx;
        if (i == 0) {
            f[2 * v] = 0.0;
            f[2 * v + 1] = 0.0;
        } else {
            double x = mesh->xs[v];
            double y = mesh->ys[v];
            double ty = 2.0 * (y / DOMAIN_LY) - 1.0;
            double fx = 0.15 * cell_area * (x / DOMAIN_LX) * ty * (double)((solve_idx % 4) + 1);
            double fy = body_amp * cell_area * (1.0 + 0.2 * (x / DOMAIN_LX));
            if (i == nx - 1) {
                double wt = (j == 0 || j == ny - 1) ? (0.5 * hy) : hy;
                double para = 1.0 - ty * ty;
                fx = fx + axial_amp * wt * (0.5 + 0.5 * ty);
                fy = fy + shear_amp * wt * (0.4 + 0.6 * para);
            }
            f[2 * v] = fx;
            f[2 * v + 1] = fy;
        }
    }
}

static void csr_spmv(const CsrMatrix *mat, const double *x, double *out) {
    for (int r = 0; r < mat->n_dof; r++) {
        int start = mat->row_ptr[r];
        int end = mat->row_ptr[r + 1];
        double sum = 0.0;
        for (int k = start; k < end; k++) {
            sum = sum + mat->vals[k] * x[mat->col_idx[k]];
        }
        out[r] = sum;
    }
}

static double vec_dot(const double *a, const double *b, int n) {
    double sum = 0.0;
    for (int i = 0; i < n; i++) {
        sum = sum + a[i] * b[i];
    }
    return sum;
}

static double max_von_mises(const Mesh *mesh, const double *u) {
    double g = 0.5 * (1.0 - POISSON_NU);
    double inv_one_nu2 = 1.0 / (1.0 - POISSON_NU * POISSON_NU);
    double vm_max = 0.0;
    for (int e = 0; e < mesh->n_elems; e++) {
        int n0 = mesh->e0[e];
        int n1 = mesh->e1[e];
        int n2 = mesh->e2[e];
        double x0 = mesh->xs[n0], y0 = mesh->ys[n0];
        double x1 = mesh->xs[n1], y1 = mesh->ys[n1];
        double x2 = mesh->xs[n2], y2 = mesh->ys[n2];
        double inv_a2 = 1.0 / ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0));
        double b0 = y1 - y2, b1 = y2 - y0, b2 = y0 - y1;
        double c0 = x2 - x1, c1 = x0 - x2, c2 = x1 - x0;
        double exx = (b0 * u[2 * n0] + b1 * u[2 * n1] + b2 * u[2 * n2]) * inv_a2;
        double eyy = (c0 * u[2 * n0 + 1] + c1 * u[2 * n1 + 1] + c2 * u[2 * n2 + 1]) * inv_a2;
        double gxy = (c0 * u[2 * n0] + b0 * u[2 * n0 + 1]
            + c1 * u[2 * n1] + b1 * u[2 * n1 + 1]
            + c2 * u[2 * n2] + b2 * u[2 * n2 + 1]) * inv_a2;
        double emod = elem_young((x0 + x1 + x2) / 3.0, (y0 + y1 + y2) / 3.0);
        double coef = emod * inv_one_nu2;
        double sxx = coef * (exx + POISSON_NU * eyy);
        double syy = coef * (POISSON_NU * exx + eyy);
        double txy = coef * g * gxy;
        double vm = sqrt(sxx * sxx - sxx * syy + syy * syy + 3.0 * txy * txy);
        if (vm > vm_max) {
            vm_max = vm;
        }
    }
    return vm_max;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_solves = BASE_SOLVES * scale;
    Mesh mesh = build_mesh(MESH_NX, MESH_NY);
    CsrMatrix mat = build_csr_pattern(MESH_NX, MESH_NY);
    assemble_stiffness(&mat, &mesh);

    int n = mat.n_dof;
    double *f = (double *)calloc((size_t)n, sizeof(double));
    double *u = (double *)calloc((size_t)n, sizeof(double));
    double *r = (double *)calloc((size_t)n, sizeof(double));
    double *z = (double *)calloc((size_t)n, sizeof(double));
    double *p = (double *)calloc((size_t)n, sizeof(double));
    double *ap = (double *)calloc((size_t)n, sizeof(double));

    int64_t total_iters = 0;
    double res_l2_sum = 0.0;
    double energy_sum = 0.0;
    double vm_max_sum = 0.0;
    uint64_t h_hi = FNV64_OFF_HI;
    uint64_t h_lo = FNV64_OFF_LO;

    for (int s = 0; s < num_solves; s++) {
        fill_load(f, &mesh, s);
        for (int i = 0; i < n; i++) {
            u[i] = 0.0;
            r[i] = f[i];
            z[i] = mat.inv_diag[i] * f[i];
            p[i] = z[i];
        }
        double rz = vec_dot(r, z, n);
        double rr = vec_dot(r, r, n);
        int it = 0;
        while (it < MAX_CG_ITERS && rr > CG_TOL2) {
            csr_spmv(&mat, p, ap);
            double pap = vec_dot(p, ap, n);
            double alpha = rz / pap;
            for (int i = 0; i < n; i++) {
                u[i] = u[i] + alpha * p[i];
            }
            for (int i = 0; i < n; i++) {
                r[i] = r[i] - alpha * ap[i];
            }
            for (int i = 0; i < n; i++) {
                z[i] = mat.inv_diag[i] * r[i];
            }
            double new_rr = vec_dot(r, r, n);
            double new_rz = vec_dot(r, z, n);
            double beta = new_rz / rz;
            for (int i = 0; i < n; i++) {
                p[i] = z[i] + beta * p[i];
            }
            rz = new_rz;
            rr = new_rr;
            it++;
        }
        csr_spmv(&mat, u, ap);
        double true_rr = 0.0;
        double energy2 = 0.0;
        for (int i = 0; i < n; i++) {
            double diff = f[i] - ap[i];
            true_rr = true_rr + diff * diff;
            energy2 = energy2 + u[i] * ap[i];
        }
        double res_l2 = sqrt(true_rr);
        double energy = 0.5 * energy2;
        double vm_max = max_von_mises(&mesh, u);

        fnv_mix(&h_hi, &h_lo, (int64_t)it);
        fnv_mix(&h_hi, &h_lo, round_i64(res_l2 * 1.0e12));
        fnv_mix(&h_hi, &h_lo, round_i64(energy * 1.0e6));
        fnv_mix(&h_hi, &h_lo, round_i64(vm_max * 1.0e6));
        for (int i = 0; i < n; i += 8) {
            fnv_mix(&h_hi, &h_lo, round_i64(u[i] * 1.0e8));
        }
        total_iters += it;
        res_l2_sum = res_l2_sum + res_l2;
        energy_sum = energy_sum + energy;
        vm_max_sum = vm_max_sum + vm_max;
    }

    int64_t res_e12 = round_i64(res_l2_sum * 1.0e12);
    int64_t energy_e6 = round_i64(energy_sum * 1.0e6);
    int64_t vm_e6 = round_i64(vm_max_sum * 1.0e6);
    printf(
        "fem_elasticity_2d scale=%d nx=%d ny=%d elems=%d dofs=%d nnz=%d solves=%d\n"
        "result total_iters=%lld res_l2_e12=%lld energy_e6=%lld vm_max_e6=%lld fnv64=%08x%08x\n",
        scale,
        MESH_NX,
        MESH_NY,
        mesh.n_elems,
        mat.n_dof,
        mat.nnz,
        num_solves,
        (long long)total_iters,
        (long long)res_e12,
        (long long)energy_e6,
        (long long)vm_e6,
        (unsigned int)h_hi,
        (unsigned int)h_lo
    );

    free(f);
    free(u);
    free(r);
    free(z);
    free(p);
    free(ap);
    free(mat.row_ptr);
    free(mat.col_idx);
    free(mat.vals);
    free(mat.inv_diag);
    free(mesh.xs);
    free(mesh.ys);
    free(mesh.e0);
    free(mesh.e1);
    free(mesh.e2);
    return 0;
}
