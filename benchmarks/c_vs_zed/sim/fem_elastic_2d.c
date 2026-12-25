/*
 * 2D Triangular-Mesh Finite Element Method (FEM) Linear Elasticity Assembly +
 * Jacobi-Preconditioned Conjugate Gradient (PCG) Solver Benchmark (C99).
 *
 * Implements:
 *   - Distorted 16x16 structured triangular mesh (289 nodes, 512 CST elements,
 *     578 DOFs) representing a 2D plane-stress cantilever plate (Lx=2, Ly=1)
 *   - Deterministic CSR sparsity pattern (7-point triangulated stencil)
 *   - Full element-by-element plane-stress stiffness assembly K_e = (1/4A) B^T D B
 *     scattered into global CSR matrix K with SIMP-penalized Young's modulus
 *   - Symmetric Dirichlet boundary condition enforcement on left edge (x = 0)
 *   - Jacobi-preconditioned Conjugate Gradient solver to 1e-10 relative residual
 *   - Exact compliance energy (f^T u), max nodal displacement magnitude, and
 *     damped optimality-criteria density update across 240 quasi-static steps
 *   - Deterministic 64-bit FNV-1a checksum over rounded displacement fields
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 16
#define GRID_NY 16
#define NODE_NX (GRID_NX + 1)
#define NODE_NY (GRID_NY + 1)
#define N_NODES (NODE_NX * NODE_NY)
#define N_ELEMS (GRID_NX * GRID_NY * 2)
#define N_DOFS (N_NODES * 2)
#define N_STEPS 240
#define MAX_PCG_ITERS 300

static const double LX = 2.0;
static const double LY = 1.0;
static const double E0 = 1000.0;
static const double E_MIN = 10.0;
static const double NU = 0.30;
static const double PCG_TOL2 = 1.0e-20;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static void build_mesh(double *xs, double *ys, int *e0, int *e1, int *e2) {
    for (int iy = 0; iy < NODE_NY; iy++) {
        double r = (double)iy / (double)GRID_NY;
        for (int ix = 0; ix < NODE_NX; ix++) {
            double s = (double)ix / (double)GRID_NX;
            double phi = 16.0 * s * (1.0 - s) * r * (1.0 - r);
            int idx = iy * NODE_NX + ix;
            xs[idx] = LX * s + 0.015 * phi * (r - 0.5);
            ys[idx] = LY * r + 0.012 * phi * (s - 0.5);
        }
    }
    int elem = 0;
    for (int iy = 0; iy < GRID_NY; iy++) {
        for (int ix = 0; ix < GRID_NX; ix++) {
            int n00 = iy * NODE_NX + ix;
            int n10 = n00 + 1;
            int n01 = n00 + NODE_NX;
            int n11 = n01 + 1;
            e0[elem] = n00;
            e1[elem] = n10;
            e2[elem] = n11;
            elem++;
            e0[elem] = n00;
            e1[elem] = n11;
            e2[elem] = n01;
            elem++;
        }
    }
}

static int build_csr_pattern(int *row_ptr, int **col_idx_out) {
    static const int dx[7] = {-1, 0, -1, 0, 1, 0, 1};
    static const int dy[7] = {-1, -1, 0, 0, 0, 1, 1};
    int nnz = 0;
    row_ptr[0] = 0;
    for (int iy = 0; iy < NODE_NY; iy++) {
        for (int ix = 0; ix < NODE_NX; ix++) {
            int cnt = 0;
            for (int k = 0; k < 7; k++) {
                int nx = ix + dx[k];
                int ny = iy + dy[k];
                if (nx >= 0 && nx < NODE_NX && ny >= 0 && ny < NODE_NY) {
                    cnt += 2;
                }
            }
            int n = iy * NODE_NX + ix;
            nnz += cnt;
            row_ptr[2 * n + 1] = nnz;
            nnz += cnt;
            row_ptr[2 * n + 2] = nnz;
        }
    }
    int *col_idx = (int *)malloc((size_t)nnz * sizeof(int));
    if (!col_idx) {
        return -1;
    }
    for (int iy = 0; iy < NODE_NY; iy++) {
        for (int ix = 0; ix < NODE_NX; ix++) {
            int n = iy * NODE_NX + ix;
            int p0 = row_ptr[2 * n];
            int p1 = row_ptr[2 * n + 1];
            for (int k = 0; k < 7; k++) {
                int nx = ix + dx[k];
                int ny = iy + dy[k];
                if (nx >= 0 && nx < NODE_NX && ny >= 0 && ny < NODE_NY) {
                    int nb = ny * NODE_NX + nx;
                    col_idx[p0++] = 2 * nb;
                    col_idx[p0++] = 2 * nb + 1;
                    col_idx[p1++] = 2 * nb;
                    col_idx[p1++] = 2 * nb + 1;
                }
            }
        }
    }
    *col_idx_out = col_idx;
    return nnz;
}

static inline int find_csr_pos(const int *row_ptr, const int *col_idx, int row, int col) {
    int start = row_ptr[row];
    int end = row_ptr[row + 1];
    for (int p = start; p < end; p++) {
        if (col_idx[p] == col) {
            return p;
        }
    }
    return -1;
}

static void assemble_stiffness(
    const double *xs,
    const double *ys,
    const int *e0,
    const int *e1,
    const int *e2,
    const double *rho,
    const int *row_ptr,
    const int *col_idx,
    int nnz,
    double *vals
) {
    for (int i = 0; i < nnz; i++) {
        vals[i] = 0.0;
    }
    double inv_1m_nu2 = 1.0 / (1.0 - NU * NU);
    double half_1m_nu = 0.5 * (1.0 - NU);
    for (int e = 0; e < N_ELEMS; e++) {
        int nodes[3] = {e0[e], e1[e], e2[e]};
        double x0 = xs[nodes[0]];
        double y0 = ys[nodes[0]];
        double x1 = xs[nodes[1]];
        double y1 = ys[nodes[1]];
        double x2 = xs[nodes[2]];
        double y2 = ys[nodes[2]];

        double b[3] = {y1 - y2, y2 - y0, y0 - y1};
        double c[3] = {x2 - x1, x0 - x2, x1 - x0};
        double two_a = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double scale = 1.0 / (2.0 * two_a);

        double re = rho[e];
        double ee = E_MIN + re * re * re * (E0 - E_MIN);
        double d0 = ee * inv_1m_nu2;
        double d12 = d0 * NU;
        double d33 = d0 * half_1m_nu;

        for (int a = 0; a < 3; a++) {
            int ra = 2 * nodes[a];
            double ba = b[a];
            double ca = c[a];
            for (int j = 0; j < 3; j++) {
                int cb = 2 * nodes[j];
                double bb = b[j];
                double cc = c[j];
                double kxx = scale * (d0 * ba * bb + d33 * ca * cc);
                double kxy = scale * (d12 * ba * cc + d33 * ca * bb);
                double kyx = scale * (d12 * ca * bb + d33 * ba * cc);
                double kyy = scale * (d0 * ca * cc + d33 * ba * bb);

                int p00 = find_csr_pos(row_ptr, col_idx, ra, cb);
                int p10 = find_csr_pos(row_ptr, col_idx, ra + 1, cb);
                vals[p00] += kxx;
                vals[p00 + 1] += kxy;
                vals[p10] += kyx;
                vals[p10 + 1] += kyy;
            }
        }
    }
}

static void apply_dirichlet_and_precond(
    const int *row_ptr,
    const int *col_idx,
    double *vals,
    double *inv_diag
) {
    for (int row = 0; row < N_DOFS; row++) {
        int node = row / 2;
        int row_fixed = (node % NODE_NX) == 0;
        int start = row_ptr[row];
        int end = row_ptr[row + 1];
        double diag = 1.0;
        for (int p = start; p < end; p++) {
            int col = col_idx[p];
            int col_fixed = ((col / 2) % NODE_NX) == 0;
            if (row_fixed || col_fixed) {
                vals[p] = (row == col) ? 1.0 : 0.0;
            }
            if (row == col) {
                diag = vals[p];
            }
        }
        inv_diag[row] = 1.0 / diag;
    }
}

static void build_rhs(int step, double *f) {
    for (int i = 0; i < N_DOFS; i++) {
        f[i] = 0.0;
    }
    double fy_mod = 1.0 + 0.15 * (double)((step % 17) - 8) / 8.0;
    double fx_mod = 1.0 + 0.20 * (double)((step % 11) - 5) / 5.0;
    for (int iy = 0; iy < NODE_NY; iy++) {
        int node = iy * NODE_NX + GRID_NX;
        double w = (iy == 0 || iy == GRID_NY) ? 0.5 : 1.0;
        double y_rel = (double)iy / (double)GRID_NY - 0.5;
        f[2 * node] = 4.0 * w * y_rel * fx_mod;
        f[2 * node + 1] = -12.0 * w * fy_mod;
    }
}

static int solve_pcg(
    const int *row_ptr,
    const int *col_idx,
    const double *vals,
    const double *inv_diag,
    const double *f,
    double *u,
    double *r,
    double *z,
    double *p,
    double *ap
) {
    double b2 = 0.0;
    double rz = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        u[i] = 0.0;
        double fi = f[i];
        r[i] = fi;
        double zi = inv_diag[i] * fi;
        z[i] = zi;
        p[i] = zi;
        b2 += fi * fi;
        rz += fi * zi;
    }
    double tol2 = PCG_TOL2 * b2;
    int iters = 0;
    for (int it = 0; it < MAX_PCG_ITERS; it++) {
        double r2 = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            r2 += r[i] * r[i];
        }
        if (r2 <= tol2) {
            break;
        }
        iters++;
        double pap = 0.0;
        for (int row = 0; row < N_DOFS; row++) {
            int start = row_ptr[row];
            int end = row_ptr[row + 1];
            double sum = 0.0;
            for (int k = start; k < end; k++) {
                sum += vals[k] * p[col_idx[k]];
            }
            ap[row] = sum;
            pap += p[row] * sum;
        }
        if (pap <= 1.0e-30) {
            break;
        }
        double alpha = rz / pap;
        double rz_new = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            u[i] += alpha * p[i];
            double ri = r[i] - alpha * ap[i];
            r[i] = ri;
            double zi = inv_diag[i] * ri;
            z[i] = zi;
            rz_new += ri * zi;
        }
        double beta = rz_new / rz;
        for (int i = 0; i < N_DOFS; i++) {
            p[i] = z[i] + beta * p[i];
        }
        rz = rz_new;
    }
    return iters;
}

static void update_densities(
    const double *xs,
    const double *ys,
    const int *e0,
    const int *e1,
    const int *e2,
    const double *u,
    double *rho,
    double *elem_en
) {
    double inv_1m_nu2 = 1.0 / (1.0 - NU * NU);
    double half_1m_nu = 0.5 * (1.0 - NU);
    double sum_en = 0.0;
    for (int e = 0; e < N_ELEMS; e++) {
        int n0 = e0[e];
        int n1 = e1[e];
        int n2 = e2[e];
        double x0 = xs[n0], y0 = ys[n0];
        double x1 = xs[n1], y1 = ys[n1];
        double x2 = xs[n2], y2 = ys[n2];
        double b0 = y1 - y2, b1 = y2 - y0, b2 = y0 - y1;
        double c0 = x2 - x1, c1 = x0 - x2, c2 = x1 - x0;
        double two_a = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double inv_2a = 1.0 / two_a;

        double ux0 = u[2 * n0], uy0 = u[2 * n0 + 1];
        double ux1 = u[2 * n1], uy1 = u[2 * n1 + 1];
        double ux2 = u[2 * n2], uy2 = u[2 * n2 + 1];

        double exx = (b0 * ux0 + b1 * ux1 + b2 * ux2) * inv_2a;
        double eyy = (c0 * uy0 + c1 * uy1 + c2 * uy2) * inv_2a;
        double gxy = (c0 * ux0 + b0 * uy0 + c1 * ux1 + b1 * uy1 + c2 * ux2 + b2 * uy2) * inv_2a;

        double sxx = inv_1m_nu2 * (exx + NU * eyy);
        double syy = inv_1m_nu2 * (NU * exx + eyy);
        double sxy = inv_1m_nu2 * half_1m_nu * gxy;
        double en = 0.5 * two_a * (exx * sxx + eyy * syy + gxy * sxy);
        if (en < 0.0) {
            en = 0.0;
        }
        elem_en[e] = en;
        sum_en += en;
    }
    double mean_en = sum_en / (double)N_ELEMS;
    if (mean_en < 1.0e-30) {
        mean_en = 1.0e-30;
    }
    for (int e = 0; e < N_ELEMS; e++) {
        double target = sqrt(elem_en[e] / mean_en);
        if (target > 1.0) {
            target = 1.0;
        }
        double next = 0.85 * rho[e] + 0.15 * target;
        if (next < 0.20) {
            next = 0.20;
        }
        if (next > 1.0) {
            next = 1.0;
        }
        rho[e] = next;
    }
}

int main(void) {
    double xs[N_NODES];
    double ys[N_NODES];
    int e0[N_ELEMS];
    int e1[N_ELEMS];
    int e2[N_ELEMS];
    build_mesh(xs, ys, e0, e1, e2);

    int row_ptr[N_DOFS + 1];
    int *col_idx = NULL;
    int nnz = build_csr_pattern(row_ptr, &col_idx);
    if (nnz <= 0 || !col_idx) {
        return 1;
    }

    double *vals = (double *)malloc((size_t)nnz * sizeof(double));
    double *inv_diag = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *f = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *u = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *r = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *z = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *p = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *ap = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *rho = (double *)malloc((size_t)N_ELEMS * sizeof(double));
    double *elem_en = (double *)malloc((size_t)N_ELEMS * sizeof(double));
    if (!vals || !inv_diag || !f || !u || !r || !z || !p || !ap || !rho || !elem_en) {
        free(col_idx);
        free(vals);
        free(inv_diag);
        free(f);
        free(u);
        free(r);
        free(z);
        free(p);
        free(ap);
        free(rho);
        free(elem_en);
        return 1;
    }

    for (int e = 0; e < N_ELEMS; e++) {
        rho[e] = 0.75;
    }

    int total_iters = 0;
    double max_disp = 0.0;
    double compliance = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int step = 0; step < N_STEPS; step++) {
        assemble_stiffness(xs, ys, e0, e1, e2, rho, row_ptr, col_idx, nnz, vals);
        apply_dirichlet_and_precond(row_ptr, col_idx, vals, inv_diag);
        build_rhs(step, f);
        total_iters += solve_pcg(row_ptr, col_idx, vals, inv_diag, f, u, r, z, p, ap);

        double comp = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            comp += f[i] * u[i];
        }
        double md2 = 0.0;
        for (int n = 0; n < N_NODES; n++) {
            double ux = u[2 * n];
            double uy = u[2 * n + 1];
            double d2 = ux * ux + uy * uy;
            if (d2 > md2) {
                md2 = d2;
            }
        }
        max_disp = sqrt(md2);
        compliance = comp;
        h = fnv64_step(h, round_i64(max_disp * 1.0e9));
        h = fnv64_step(h, round_i64(compliance * 1.0e6));
        update_densities(xs, ys, e0, e1, e2, u, rho, elem_en);
    }

    for (int i = 0; i < N_DOFS; i++) {
        h = fnv64_step(h, round_i64(u[i] * 1.0e8));
    }

    printf(
        "fem_elastic_2d grid=%dx%d nodes=%d elems=%d dofs=%d nnz=%d steps=%d "
        "pcg_iters=%d max_disp_e9=%lld compliance_e6=%lld fnv64=%016llx\n",
        GRID_NX,
        GRID_NY,
        N_NODES,
        N_ELEMS,
        N_DOFS,
        nnz,
        N_STEPS,
        total_iters,
        (long long)round_i64(max_disp * 1.0e9),
        (long long)round_i64(compliance * 1.0e6),
        (unsigned long long)h
    );

    free(col_idx);
    free(vals);
    free(inv_diag);
    free(f);
    free(u);
    free(r);
    free(z);
    free(p);
    free(ap);
    free(rho);
    free(elem_en);
    return 0;
}
