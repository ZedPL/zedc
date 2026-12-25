/* 2D Linear-Elasticity Triangular FEM Stiffness Assembly (CSR) + Jacobi PCG Benchmark (C99 Reference).
 *
 * Workload: Builds a warped 24x14 tapered arch-plate triangular mesh (336 nodes, 672 DOFs, 598 CST
 *           elements), constructs the exact CSR sparsity graph, and across `4 * scale` load cases
 *           assembles the plane-strain elasticity stiffness matrix with spatially graded Young's
 *           modulus and symmetric left-edge Dirichlet clamping, integrates body forces and top/right
 *           Neumann boundary tractions, solves `K u = f` via Jacobi-Preconditioned Conjugate Gradient,
 *           and computes max displacement, true residual, strain energy, and IEEE-754 FNV-1a checksum.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MESH_NX = 24,
    MESH_NY = 14,
    N_NODES = MESH_NX * MESH_NY,
    N_DOF = N_NODES * 2,
    N_ELEMS = (MESH_NX - 1) * (MESH_NY - 1) * 2,
    CASES_PER_SCALE = 4,
    MAX_PCG_ITERS = 600
};

static const double PLATE_L = 3.0;
static const double PLATE_H = 1.2;
static const double POISSON_NU = 0.28;
static const double PCG_TOL2 = 1.0e-20;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static uint64_t fnv64_i32(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)(v & 0xFFFFFFFFLL);
    return (h ^ u) * FNV64_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return (h ^ bits) * FNV64_PRIME;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int)(b - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static int is_fixed_node(int node) {
    return (node % MESH_NX) == 0;
}

static double elem_young(double xc, double yc, int cid) {
    double c_mod = (double)(cid % 5);
    return 1200.0 * (1.0 + 0.04 * c_mod + 0.25 * (xc / PLATE_L) + 0.15 * (yc / PLATE_H));
}

static void build_mesh(double *xs, double *ys, int *e0, int *e1, int *e2) {
    double inv_nx = 1.0 / (double)(MESH_NX - 1);
    double inv_ny = 1.0 / (double)(MESH_NY - 1);
    for (int v = 0; v < N_NODES; v++) {
        double xi = (double)(v % MESH_NX) * inv_nx;
        double eta = (double)(v / MESH_NX) * inv_ny;
        xs[v] = PLATE_L * xi;
        ys[v] = PLATE_H * eta * (1.0 - 0.25 * xi) + 0.18 * xi * (1.0 - xi);
    }
    int n_cells = (MESH_NX - 1) * (MESH_NY - 1);
    for (int c = 0; c < n_cells; c++) {
        int j = c / (MESH_NX - 1);
        int i = c % (MESH_NX - 1);
        int v00 = j * MESH_NX + i;
        int v10 = v00 + 1;
        int v01 = v00 + MESH_NX;
        int v11 = v01 + 1;
        int t0 = c * 2;
        int t1 = t0 + 1;
        e0[t0] = v00;
        e1[t0] = v10;
        e2[t0] = v11;
        e0[t1] = v00;
        e1[t1] = v11;
        e2[t1] = v01;
    }
}

static int build_csr_pattern(int *row_ptr, int *col_idx) {
    static const int dx[7] = {-1, 0, -1, 0, 1, 0, 1};
    static const int dy[7] = {-1, -1, 0, 0, 0, 1, 1};
    int nnz = 0;
    row_ptr[0] = 0;
    for (int u = 0; u < N_NODES; u++) {
        int ux = u % MESH_NX;
        int uy = u / MESH_NX;
        int nbs[7];
        int nb_cnt = 0;
        for (int k = 0; k < 7; k++) {
            int nx = ux + dx[k];
            int ny = uy + dy[k];
            if (nx >= 0 && nx < MESH_NX && ny >= 0 && ny < MESH_NY) {
                nbs[nb_cnt++] = ny * MESH_NX + nx;
            }
        }
        for (int d = 0; d < 2; d++) {
            int r = u * 2 + d;
            for (int k = 0; k < nb_cnt; k++) {
                col_idx[nnz++] = nbs[k] * 2;
                col_idx[nnz++] = nbs[k] * 2 + 1;
            }
            row_ptr[r + 1] = nnz;
        }
    }
    return nnz;
}

static void csr_add(const int *row_ptr, const int *col_idx, double *vals, int r, int c, double v) {
    int st = row_ptr[r];
    int en = row_ptr[r + 1];
    for (int p = st; p < en; p++) {
        if (col_idx[p] == c) {
            vals[p] = vals[p] + v;
            return;
        }
    }
}

static void assemble_stiffness(
    const double *xs, const double *ys,
    const int *e0, const int *e1, const int *e2,
    const int *row_ptr, const int *col_idx,
    double *vals, double *inv_diag, int nnz, int cid
) {
    for (int i = 0; i < nnz; i++) {
        vals[i] = 0.0;
    }
    double denom = (1.0 + POISSON_NU) * (1.0 - 2.0 * POISSON_NU);
    double d00_base = (1.0 - POISSON_NU) / denom;
    double d01_base = POISSON_NU / denom;
    double d22_base = (1.0 - 2.0 * POISSON_NU) / (2.0 * denom);

    for (int e = 0; e < N_ELEMS; e++) {
        int n[3] = {e0[e], e1[e], e2[e]};
        double x0 = xs[n[0]], y0 = ys[n[0]];
        double x1 = xs[n[1]], y1 = ys[n[1]];
        double x2 = xs[n[2]], y2 = ys[n[2]];
        double area2 = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double xc = (x0 + x1 + x2) / 3.0;
        double yc = (y0 + y1 + y2) / 3.0;
        double ym = elem_young(xc, yc, cid);
        double d00 = ym * d00_base;
        double d01 = ym * d01_base;
        double d22 = ym * d22_base;
        double fac = 1.0 / (2.0 * area2);
        double b[3] = {y1 - y2, y2 - y0, y0 - y1};
        double c[3] = {x2 - x1, x0 - x2, x1 - x0};
        for (int a = 0; a < 3; a++) {
            int na = n[a];
            if (is_fixed_node(na)) {
                continue;
            }
            for (int q = 0; q < 3; q++) {
                int nq = n[q];
                if (is_fixed_node(nq)) {
                    continue;
                }
                double kxx = fac * (d00 * b[a] * b[q] + d22 * c[a] * c[q]);
                double kxy = fac * (d01 * b[a] * c[q] + d22 * c[a] * b[q]);
                double kyx = fac * (d01 * c[a] * b[q] + d22 * b[a] * c[q]);
                double kyy = fac * (d00 * c[a] * c[q] + d22 * b[a] * b[q]);
                csr_add(row_ptr, col_idx, vals, na * 2, nq * 2, kxx);
                csr_add(row_ptr, col_idx, vals, na * 2, nq * 2 + 1, kxy);
                csr_add(row_ptr, col_idx, vals, na * 2 + 1, nq * 2, kyx);
                csr_add(row_ptr, col_idx, vals, na * 2 + 1, nq * 2 + 1, kyy);
            }
        }
    }
    for (int u = 0; u < N_NODES; u++) {
        if (is_fixed_node(u)) {
            csr_add(row_ptr, col_idx, vals, u * 2, u * 2, 1.0);
            csr_add(row_ptr, col_idx, vals, u * 2 + 1, u * 2 + 1, 1.0);
        }
    }
    for (int r = 0; r < N_DOF; r++) {
        double diag = 1.0;
        for (int p = row_ptr[r]; p < row_ptr[r + 1]; p++) {
            if (col_idx[p] == r) {
                diag = vals[p];
                break;
            }
        }
        inv_diag[r] = 1.0 / diag;
    }
}

static void assemble_loads(
    const double *xs, const double *ys,
    const int *e0, const int *e1, const int *e2,
    double *f, int cid
) {
    for (int r = 0; r < N_DOF; r++) {
        f[r] = 0.0;
    }
    double bx = 1.5 * (1.0 + 0.1 * (double)(cid % 4));
    double by = -9.81 * (1.0 + 0.12 * (double)(cid % 5));
    for (int e = 0; e < N_ELEMS; e++) {
        int n0 = e0[e], n1 = e1[e], n2 = e2[e];
        double area = 0.5 * ((xs[n1] - xs[n0]) * (ys[n2] - ys[n0]) - (xs[n2] - xs[n0]) * (ys[n1] - ys[n0]));
        double fx = (area / 3.0) * bx;
        double fy = (area / 3.0) * by;
        f[n0 * 2] = f[n0 * 2] + fx;
        f[n0 * 2 + 1] = f[n0 * 2 + 1] + fy;
        f[n1 * 2] = f[n1 * 2] + fx;
        f[n1 * 2 + 1] = f[n1 * 2 + 1] + fy;
        f[n2 * 2] = f[n2 * 2] + fx;
        f[n2 * 2 + 1] = f[n2 * 2 + 1] + fy;
    }
    double top_tx = 2.0 * (double)((cid % 3) - 1);
    double top_ty = -12.0 - 1.5 * (double)(cid % 4);
    for (int i = 0; i < MESH_NX - 1; i++) {
        int na = (MESH_NY - 1) * MESH_NX + i;
        int nb = na + 1;
        double dx = xs[nb] - xs[na];
        double dy = ys[nb] - ys[na];
        double half_len = 0.5 * sqrt(dx * dx + dy * dy);
        f[na * 2] = f[na * 2] + half_len * top_tx;
        f[na * 2 + 1] = f[na * 2 + 1] + half_len * top_ty;
        f[nb * 2] = f[nb * 2] + half_len * top_tx;
        f[nb * 2 + 1] = f[nb * 2 + 1] + half_len * top_ty;
    }
    double right_tx = 6.0 + 0.8 * (double)(cid % 5);
    double right_ty = -18.0 - 2.0 * (double)(cid % 3);
    for (int j = 0; j < MESH_NY - 1; j++) {
        int na = j * MESH_NX + (MESH_NX - 1);
        int nb = (j + 1) * MESH_NX + (MESH_NX - 1);
        double dx = xs[nb] - xs[na];
        double dy = ys[nb] - ys[na];
        double half_len = 0.5 * sqrt(dx * dx + dy * dy);
        f[na * 2] = f[na * 2] + half_len * right_tx;
        f[na * 2 + 1] = f[na * 2 + 1] + half_len * right_ty;
        f[nb * 2] = f[nb * 2] + half_len * right_tx;
        f[nb * 2 + 1] = f[nb * 2 + 1] + half_len * right_ty;
    }
    for (int j = 0; j < MESH_NY; j++) {
        int u = j * MESH_NX;
        f[u * 2] = 0.0;
        f[u * 2 + 1] = 0.0;
    }
}

static void csr_spmv(const int *row_ptr, const int *col_idx, const double *vals, const double *x, double *y) {
    for (int r = 0; r < N_DOF; r++) {
        double acc = 0.0;
        int st = row_ptr[r];
        int en = row_ptr[r + 1];
        for (int p = st; p < en; p++) {
            acc = acc + vals[p] * x[col_idx[p]];
        }
        y[r] = acc;
    }
}

static int solve_pcg(
    const int *row_ptr, const int *col_idx, const double *vals, const double *inv_diag,
    const double *f, double *u, double *r, double *z, double *p, double *ap
) {
    double f_norm2 = 0.0;
    double rho = 0.0;
    for (int i = 0; i < N_DOF; i++) {
        double fi = f[i];
        double zi = inv_diag[i] * fi;
        u[i] = 0.0;
        r[i] = fi;
        z[i] = zi;
        p[i] = zi;
        f_norm2 = f_norm2 + fi * fi;
        rho = rho + fi * zi;
    }
    double stop2 = PCG_TOL2 * f_norm2;
    int iters = 0;
    while (iters < MAX_PCG_ITERS) {
        csr_spmv(row_ptr, col_idx, vals, p, ap);
        double pap = 0.0;
        for (int i = 0; i < N_DOF; i++) {
            pap = pap + p[i] * ap[i];
        }
        if (pap <= 0.0) {
            break;
        }
        double alpha = rho / pap;
        double rr = 0.0;
        for (int i = 0; i < N_DOF; i++) {
            u[i] = u[i] + alpha * p[i];
            double ri = r[i] - alpha * ap[i];
            r[i] = ri;
            rr = rr + ri * ri;
        }
        iters = iters + 1;
        if (rr <= stop2) {
            break;
        }
        double rho_new = 0.0;
        for (int i = 0; i < N_DOF; i++) {
            double zi = inv_diag[i] * r[i];
            z[i] = zi;
            rho_new = rho_new + r[i] * zi;
        }
        double beta = rho_new / rho;
        for (int i = 0; i < N_DOF; i++) {
            p[i] = z[i] + beta * p[i];
        }
        rho = rho_new;
    }
    return iters;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_cases = CASES_PER_SCALE * scale;

    double xs[N_NODES], ys[N_NODES];
    int e0[N_ELEMS], e1[N_ELEMS], e2[N_ELEMS];
    int row_ptr[N_DOF + 1];
    int col_idx[N_DOF * 14];
    double vals[N_DOF * 14];
    double inv_diag[N_DOF];
    double f[N_DOF], u[N_DOF], r[N_DOF], z[N_DOF], p[N_DOF], ap[N_DOF];

    build_mesh(xs, ys, e0, e1, e2);
    int nnz = build_csr_pattern(row_ptr, col_idx);

    int total_iters = 0;
    double max_disp_peak = 0.0;
    double res_l2_sum = 0.0;
    double energy_sum = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int cid = 0; cid < n_cases; cid++) {
        assemble_stiffness(xs, ys, e0, e1, e2, row_ptr, col_idx, vals, inv_diag, nnz, cid);
        assemble_loads(xs, ys, e0, e1, e2, f, cid);
        int iters = solve_pcg(row_ptr, col_idx, vals, inv_diag, f, u, r, z, p, ap);

        csr_spmv(row_ptr, col_idx, vals, u, ap);
        double res2 = 0.0;
        double uku = 0.0;
        for (int i = 0; i < N_DOF; i++) {
            double diff = f[i] - ap[i];
            res2 = res2 + diff * diff;
            uku = uku + u[i] * ap[i];
        }
        double res_l2 = sqrt(res2);
        double energy = 0.5 * uku;

        double max_d2 = 0.0;
        for (int v = 0; v < N_NODES; v++) {
            double ux = u[v * 2];
            double uy = u[v * 2 + 1];
            double d2 = ux * ux + uy * uy;
            if (d2 > max_d2) {
                max_d2 = d2;
            }
        }
        double max_disp = sqrt(max_d2);
        if (max_disp > max_disp_peak) {
            max_disp_peak = max_disp;
        }
        total_iters = total_iters + iters;
        res_l2_sum = res_l2_sum + res_l2;
        energy_sum = energy_sum + energy;

        h = fnv64_i32(h, iters);
        h = fnv64_f64(h, max_disp);
        h = fnv64_f64(h, res_l2);
        h = fnv64_f64(h, energy);
        for (int i = 0; i < N_DOF; i++) {
            h = fnv64_f64(h, u[i]);
        }
    }

    printf("sim_fem_elastic_mesh scale=%d cases=%d nodes=%d elems=%d dofs=%d nnz=%d\n",
           scale, n_cases, N_NODES, N_ELEMS, N_DOF, nnz);
    printf("solver cg_iters=%d max_disp_e9=%lld res_l2_e12=%lld energy_e6=%lld\n",
           total_iters,
           (long long)round_i64(max_disp_peak * 1.0e9),
           (long long)round_i64(res_l2_sum * 1.0e12),
           (long long)round_i64(energy_sum * 1.0e6));
    printf("checksum fnv64=%016llx\n", (unsigned long long)h);
    return 0;
}
