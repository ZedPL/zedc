/* 2D Triangular-Mesh Linear-Elasticity FEM + Embedded Truss Chords (CSR) + Jacobi PCG (C99 Reference).
 *
 * Workload: Builds a 32x14 arched bridge-truss triangular mesh (448 nodes, 896 DOFs, 806 CST
 *           plane-stress elements + 381 embedded 2D truss bar members) with deterministic LCG
 *           interior node jitter, constructs the exact sorted CSR sparsity graph, and across
 *           `BASE_CASES * scale` moving-axle load cases assembles the coupled continuum + truss
 *           stiffness matrix with pinned-roller Dirichlet supports, solves `K u = f` via
 *           Jacobi-Preconditioned Conjugate Gradient, and evaluates peak displacement, peak truss
 *           axial stress, true residual norm, strain energy, and IEEE-754 FNV-1a checksum.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MESH_NX = 32,
    MESH_NY = 14,
    N_NODES = MESH_NX * MESH_NY,
    N_DOFS = N_NODES * 2,
    N_CELLS = (MESH_NX - 1) * (MESH_NY - 1),
    N_TRIS = N_CELLS * 2,
    BASE_CASES = 36,
    MAX_PCG_ITERS = 1200,
    LCG_SEED = 135792468,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    LCG_MASK = 2147483647
};

static const double SPAN_L = 4.0;
static const double SPAN_H = 1.4;
static const double ARCH_RISE = 0.24;
static const double THICKNESS = 0.15;
static const double YOUNG_PLATE = 1400.0;
static const double POISSON_NU = 0.28;
static const double BODY_RHO_G = -1.6;
static const double YOUNG_CHORD = 2800.0;
static const double AREA_CHORD = 0.08;
static const double YOUNG_WEB = 2100.0;
static const double AREA_WEB = 0.05;
static const double PCG_TOL2 = 1.0e-20;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static uint64_t fnv64_u32(uint64_t h, int64_t v) {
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

static int is_fixed_dof(int dof) {
    int node = dof / 2;
    int comp = dof % 2;
    int ix = node % MESH_NX;
    if (ix == 0) {
        return 1;
    }
    if (ix == MESH_NX - 1 && comp == 1) {
        return 1;
    }
    return 0;
}

static int find_csr_slot(const int *row_ptr, const int *col_idx, int row, int col) {
    int lo = row_ptr[row];
    int hi = row_ptr[row + 1] - 1;
    while (lo <= hi) {
        int mid = lo + (hi - lo) / 2;
        int c = col_idx[mid];
        if (c == col) {
            return mid;
        }
        if (c < col) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

static void build_csr_pattern(int *row_ptr, int *col_idx, int *out_nnz) {
    static const int dx[7] = {-1, 0, -1, 0, 1, 0, 1};
    static const int dy[7] = {-1, -1, 0, 0, 0, 1, 1};
    int nnz = 0;
    row_ptr[0] = 0;
    for (int u = 0; u < N_NODES; u++) {
        int ux = u % MESH_NX;
        int uy = u / MESH_NX;
        int nbs[7];
        int ncnt = 0;
        for (int k = 0; k < 7; k++) {
            int nx = ux + dx[k];
            int ny = uy + dy[k];
            if (nx >= 0 && nx < MESH_NX && ny >= 0 && ny < MESH_NY) {
                nbs[ncnt++] = ny * MESH_NX + nx;
            }
        }
        for (int c = 0; c < 2; c++) {
            int row = u * 2 + c;
            for (int m = 0; m < ncnt; m++) {
                col_idx[nnz++] = nbs[m] * 2;
                col_idx[nnz++] = nbs[m] * 2 + 1;
            }
            row_ptr[row + 1] = nnz;
        }
    }
    *out_nnz = nnz;
}

static void build_mesh(double *xs, double *ys, int *e0, int *e1, int *e2,
                       int *b0, int *b1, double *b_ea, double *b_e, int *out_nbars) {
    double inv_nx = 1.0 / (double)(MESH_NX - 1);
    double inv_ny = 1.0 / (double)(MESH_NY - 1);
    double hx = SPAN_L * inv_nx;
    double hy = SPAN_H * inv_ny;
    int64_t seed = LCG_SEED;
    for (int v = 0; v < N_NODES; v++) {
        int ix = v % MESH_NX;
        int iy = v / MESH_NX;
        double xi = (double)ix * inv_nx;
        double eta = (double)iy * inv_ny;
        double y_bot = ARCH_RISE * 4.0 * xi * (1.0 - xi);
        double bx = SPAN_L * xi;
        double by = y_bot + (SPAN_H - y_bot) * eta;
        if (ix > 0 && ix < MESH_NX - 1 && iy > 0 && iy < MESH_NY - 1) {
            seed = (seed * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
            double jx = ((double)(seed % 2001) * 0.001 - 1.0) * 0.12 * hx;
            seed = (seed * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
            double jy = ((double)(seed % 2001) * 0.001 - 1.0) * 0.12 * hy;
            bx = bx + jx;
            by = by + jy;
        }
        xs[v] = bx;
        ys[v] = by;
    }
    for (int c = 0; c < N_CELLS; c++) {
        int j = c / (MESH_NX - 1);
        int i = c % (MESH_NX - 1);
        int v00 = j * MESH_NX + i;
        int v10 = v00 + 1;
        int v01 = v00 + MESH_NX;
        int v11 = v01 + 1;
        e0[c * 2] = v00;
        e1[c * 2] = v10;
        e2[c * 2] = v11;
        e0[c * 2 + 1] = v00;
        e1[c * 2 + 1] = v11;
        e2[c * 2 + 1] = v01;
    }
    int nb = 0;
    for (int i = 0; i < MESH_NX - 1; i++) {
        b0[nb] = (MESH_NY - 1) * MESH_NX + i;
        b1[nb] = (MESH_NY - 1) * MESH_NX + i + 1;
        b_ea[nb] = YOUNG_CHORD * AREA_CHORD;
        b_e[nb] = YOUNG_CHORD;
        nb++;
        b0[nb] = i;
        b1[nb] = i + 1;
        b_ea[nb] = YOUNG_CHORD * AREA_CHORD;
        b_e[nb] = YOUNG_CHORD;
        nb++;
    }
    for (int i = 0; i < MESH_NX; i++) {
        if ((i % 4) == 0 || i == MESH_NX - 1) {
            for (int j = 0; j < MESH_NY - 1; j++) {
                b0[nb] = j * MESH_NX + i;
                b1[nb] = (j + 1) * MESH_NX + i;
                b_ea[nb] = YOUNG_WEB * AREA_WEB;
                b_e[nb] = YOUNG_WEB;
                nb++;
            }
        }
    }
    for (int c = 0; c < N_CELLS; c++) {
        int j = c / (MESH_NX - 1);
        int i = c % (MESH_NX - 1);
        if (((i + j) % 2) == 0) {
            int v00 = j * MESH_NX + i;
            int v11 = v00 + MESH_NX + 1;
            b0[nb] = v00;
            b1[nb] = v11;
            b_ea[nb] = YOUNG_WEB * AREA_WEB;
            b_e[nb] = YOUNG_WEB;
            nb++;
        }
    }
    *out_nbars = nb;
}

static void assemble_cst_element(const int *row_ptr, const int *col_idx,
                                 const double *xs, const double *ys,
                                 int n0, int n1, int n2, double e_scale,
                                 double *vals, double *rhs) {
    double x0 = xs[n0], y0 = ys[n0];
    double x1 = xs[n1], y1 = ys[n1];
    double x2 = xs[n2], y2 = ys[n2];
    double det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
    double area = 0.5 * det;
    double inv2a = 1.0 / det;
    double bx[3] = {(y1 - y2) * inv2a, (y2 - y0) * inv2a, (y0 - y1) * inv2a};
    double by[3] = {(x2 - x1) * inv2a, (x0 - x2) * inv2a, (x1 - x0) * inv2a};
    double xc = (x0 + x1 + x2) / 3.0;
    double yc = (y0 + y1 + y2) / 3.0;
    double young = YOUNG_PLATE * e_scale * (1.0 + 0.15 * (xc / SPAN_L) + 0.10 * (yc / SPAN_H));
    double c = young / (1.0 - POISSON_NU * POISSON_NU);
    double d11 = c;
    double d12 = c * POISSON_NU;
    double d33 = c * 0.5 * (1.0 - POISSON_NU);
    double scale = THICKNESS * area;
    int nodes[3] = {n0, n1, n2};
    double fy = BODY_RHO_G * scale / 3.0;
    for (int a = 0; a < 3; a++) {
        rhs[nodes[a] * 2 + 1] += fy;
        for (int b = 0; b < 3; b++) {
            double kxx = scale * (bx[a] * d11 * bx[b] + by[a] * d33 * by[b]);
            double kxy = scale * (bx[a] * d12 * by[b] + by[a] * d33 * bx[b]);
            double kyx = scale * (by[a] * d12 * bx[b] + bx[a] * d33 * by[b]);
            double kyy = scale * (by[a] * d11 * by[b] + bx[a] * d33 * bx[b]);
            int ra = nodes[a] * 2;
            int cb = nodes[b] * 2;
            int s0 = find_csr_slot(row_ptr, col_idx, ra, cb);
            int s1 = find_csr_slot(row_ptr, col_idx, ra + 1, cb);
            vals[s0] += kxx;
            vals[s0 + 1] += kxy;
            vals[s1] += kyx;
            vals[s1 + 1] += kyy;
        }
    }
}

static void assemble_bar_element(const int *row_ptr, const int *col_idx,
                                 const double *xs, const double *ys,
                                 int na, int nb, double ea,
                                 double *vals) {
    double dx = xs[nb] - xs[na];
    double dy = ys[nb] - ys[na];
    double len = sqrt(dx * dx + dy * dy);
    double inv_len = 1.0 / len;
    double cx = dx * inv_len;
    double cy = dy * inv_len;
    double k = ea * inv_len;
    double kxx = k * cx * cx;
    double kxy = k * cx * cy;
    double kyy = k * cy * cy;
    int ra = na * 2;
    int rb = nb * 2;
    int saa0 = find_csr_slot(row_ptr, col_idx, ra, ra);
    int saa1 = find_csr_slot(row_ptr, col_idx, ra + 1, ra);
    int sab0 = find_csr_slot(row_ptr, col_idx, ra, rb);
    int sab1 = find_csr_slot(row_ptr, col_idx, ra + 1, rb);
    int sba0 = find_csr_slot(row_ptr, col_idx, rb, ra);
    int sba1 = find_csr_slot(row_ptr, col_idx, rb + 1, ra);
    int sbb0 = find_csr_slot(row_ptr, col_idx, rb, rb);
    int sbb1 = find_csr_slot(row_ptr, col_idx, rb + 1, rb);
    vals[saa0] += kxx;
    vals[saa0 + 1] += kxy;
    vals[saa1] += kxy;
    vals[saa1 + 1] += kyy;
    vals[sab0] -= kxx;
    vals[sab0 + 1] -= kxy;
    vals[sab1] -= kxy;
    vals[sab1 + 1] -= kyy;
    vals[sba0] -= kxx;
    vals[sba0 + 1] -= kxy;
    vals[sba1] -= kxy;
    vals[sba1 + 1] -= kyy;
    vals[sbb0] += kxx;
    vals[sbb0 + 1] += kxy;
    vals[sbb1] += kxy;
    vals[sbb1 + 1] += kyy;
}

static void csr_spmv(const int *row_ptr, const int *col_idx, const double *vals,
                     const double *x, double *y) {
    for (int r = 0; r < N_DOFS; r++) {
        int s = row_ptr[r];
        int e = row_ptr[r + 1];
        double acc = 0.0;
        for (int k = s; k < e; k++) {
            acc += vals[k] * x[col_idx[k]];
        }
        y[r] = acc;
    }
}

static int solve_pcg(const int *row_ptr, const int *col_idx, const double *vals,
                     const double *inv_diag, const double *rhs,
                     double *u, double *r, double *z, double *p, double *ap) {
    double r0_norm2 = 0.0;
    double rz = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        u[i] = 0.0;
        double ri = rhs[i];
        double zi = inv_diag[i] * ri;
        r[i] = ri;
        z[i] = zi;
        p[i] = zi;
        r0_norm2 += ri * ri;
        rz += ri * zi;
    }
    double tol2 = PCG_TOL2 * r0_norm2;
    if (tol2 < 1.0e-30) {
        tol2 = 1.0e-30;
    }
    int iters = 0;
    for (int it = 0; it < MAX_PCG_ITERS; it++) {
        csr_spmv(row_ptr, col_idx, vals, p, ap);
        double pap = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            pap += p[i] * ap[i];
        }
        if (pap <= 1.0e-30) {
            break;
        }
        double alpha = rz / pap;
        double rnorm2 = 0.0;
        double rz_new = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            u[i] = u[i] + alpha * p[i];
            double ri = r[i] - alpha * ap[i];
            double zi = inv_diag[i] * ri;
            r[i] = ri;
            z[i] = zi;
            rnorm2 += ri * ri;
            rz_new += ri * zi;
        }
        iters = it + 1;
        if (rnorm2 <= tol2) {
            break;
        }
        double beta = rz_new / rz;
        for (int i = 0; i < N_DOFS; i++) {
            p[i] = z[i] + beta * p[i];
        }
        rz = rz_new;
    }
    return iters;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_cases = BASE_CASES * scale;
    double *xs = (double *)malloc((size_t)N_NODES * sizeof(double));
    double *ys = (double *)malloc((size_t)N_NODES * sizeof(double));
    int *e0 = (int *)malloc((size_t)N_TRIS * sizeof(int));
    int *e1 = (int *)malloc((size_t)N_TRIS * sizeof(int));
    int *e2 = (int *)malloc((size_t)N_TRIS * sizeof(int));
    int *b0 = (int *)malloc(1024 * sizeof(int));
    int *b1 = (int *)malloc(1024 * sizeof(int));
    double *b_ea = (double *)malloc(1024 * sizeof(double));
    double *b_e = (double *)malloc(1024 * sizeof(double));
    int *row_ptr = (int *)malloc((size_t)(N_DOFS + 1) * sizeof(int));
    int *col_idx = (int *)malloc((size_t)(N_DOFS * 16) * sizeof(int));
    int nnz = 0;
    int n_bars = 0;
    build_csr_pattern(row_ptr, col_idx, &nnz);
    build_mesh(xs, ys, e0, e1, e2, b0, b1, b_ea, b_e, &n_bars);

    double *vals = (double *)malloc((size_t)nnz * sizeof(double));
    double *inv_diag = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *rhs = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *u = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *r = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *z = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *p = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *ap = (double *)malloc((size_t)N_DOFS * sizeof(double));

    int64_t total_iters = 0;
    double max_disp_peak = 0.0;
    double max_stress_peak = 0.0;
    double res_l2_sum = 0.0;
    double energy_sum = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int cid = 0; cid < n_cases; cid++) {
        for (int k = 0; k < nnz; k++) {
            vals[k] = 0.0;
        }
        for (int i = 0; i < N_DOFS; i++) {
            rhs[i] = 0.0;
        }
        double e_scale = 1.0 + 0.03 * (double)(cid % 7);
        for (int t = 0; t < N_TRIS; t++) {
            assemble_cst_element(row_ptr, col_idx, xs, ys, e0[t], e1[t], e2[t], e_scale, vals, rhs);
        }
        for (int b = 0; b < n_bars; b++) {
            assemble_bar_element(row_ptr, col_idx, xs, ys, b0[b], b1[b], b_ea[b] * e_scale, vals);
        }
        /* Moving 2-axle load + distributed deck load on top chord */
        int axle1 = 4 + (cid * 5) % (MESH_NX - 10);
        int axle2 = axle1 + 3;
        int top_base = (MESH_NY - 1) * MESH_NX;
        rhs[(top_base + axle1) * 2 + 1] -= 18.0 + 1.5 * (double)(cid % 5);
        rhs[(top_base + axle2) * 2 + 1] -= 14.0 + 1.0 * (double)(cid % 4);
        for (int i = 1; i < MESH_NX - 1; i++) {
            double s = (double)i / (double)(MESH_NX - 1);
            rhs[(top_base + i) * 2] += 1.2 * (1.0 - s);
            rhs[(top_base + i) * 2 + 1] -= 2.5 * s * (1.0 - s);
        }
        /* Symmetric Dirichlet boundary conditions + Jacobi inverse diagonal */
        for (int row = 0; row < N_DOFS; row++) {
            int row_fixed = is_fixed_dof(row);
            int s = row_ptr[row];
            int e = row_ptr[row + 1];
            for (int k = s; k < e; k++) {
                int col = col_idx[k];
                if (row_fixed || is_fixed_dof(col)) {
                    vals[k] = (row == col) ? 1.0 : 0.0;
                }
                if (row == col) {
                    inv_diag[row] = 1.0 / vals[k];
                }
            }
            if (row_fixed) {
                rhs[row] = 0.0;
            }
        }
        int iters = solve_pcg(row_ptr, col_idx, vals, inv_diag, rhs, u, r, z, p, ap);
        csr_spmv(row_ptr, col_idx, vals, u, ap);
        double res2 = 0.0;
        double uku = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            double diff = rhs[i] - ap[i];
            res2 += diff * diff;
            uku += u[i] * ap[i];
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
        double max_stress = 0.0;
        for (int b = 0; b < n_bars; b++) {
            int na = b0[b];
            int nb = b1[b];
            double dx = xs[nb] - xs[na];
            double dy = ys[nb] - ys[na];
            double len = sqrt(dx * dx + dy * dy);
            double inv_len = 1.0 / len;
            double cx = dx * inv_len;
            double cy = dy * inv_len;
            double du = (u[nb * 2] - u[na * 2]) * cx + (u[nb * 2 + 1] - u[na * 2 + 1]) * cy;
            double sig = b_e[b] * e_scale * (du * inv_len);
            double asig = (sig < 0.0) ? (0.0 - sig) : sig;
            if (asig > max_stress) {
                max_stress = asig;
            }
        }
        total_iters += iters;
        if (max_disp > max_disp_peak) {
            max_disp_peak = max_disp;
        }
        if (max_stress > max_stress_peak) {
            max_stress_peak = max_stress;
        }
        res_l2_sum += res_l2;
        energy_sum += energy;
        h = fnv64_u32(h, iters);
        h = fnv64_f64(h, max_disp);
        h = fnv64_f64(h, max_stress);
        h = fnv64_f64(h, res_l2);
        h = fnv64_f64(h, energy);
        for (int i = 0; i < N_DOFS; i++) {
            h = fnv64_f64(h, u[i]);
        }
    }

    printf("sim_fem_elastic_truss_cg scale=%d cases=%d nodes=%d tris=%d bars=%d dofs=%d nnz=%d\n",
           scale, n_cases, N_NODES, N_TRIS, n_bars, N_DOFS, nnz);
    printf("solver cg_iters=%lld max_disp_e9=%lld max_stress_e6=%lld res_l2_e12=%lld energy_e6=%lld\n",
           (long long)total_iters,
           (long long)round_i64(max_disp_peak * 1.0e9),
           (long long)round_i64(max_stress_peak * 1.0e6),
           (long long)round_i64(res_l2_sum * 1.0e12),
           (long long)round_i64(energy_sum * 1.0e6));
    printf("checksum fnv64=%016llx\n", (unsigned long long)h);

    free(xs);
    free(ys);
    free(e0);
    free(e1);
    free(e2);
    free(b0);
    free(b1);
    free(b_ea);
    free(b_e);
    free(row_ptr);
    free(col_idx);
    free(vals);
    free(inv_diag);
    free(rhs);
    free(u);
    free(r);
    free(z);
    free(p);
    free(ap);
    return 0;
}
