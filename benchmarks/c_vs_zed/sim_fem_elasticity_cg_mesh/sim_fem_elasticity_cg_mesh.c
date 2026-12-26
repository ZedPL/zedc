/* 2D Triangular-Mesh Finite Element Method (FEM) Linear Plane-Stress Elasticity
 * CSR Stiffness Assembly + 2x2 Block-Jacobi Preconditioned Conjugate Gradient Benchmark (C99).
 *
 * Builds a tapered cantilever bracket discretized into a 32x16 alternating-diagonal triangular
 * mesh (512 nodes, 1024 DOFs, 930 CST elements) with deterministic LCG interior node jitter and
 * a compliant central elliptical core. Constructs the exact sorted 2x2-block CSR sparsity graph,
 * and across `BASE_CASES * scale` load cases assembles the symmetric Dirichlet-clamped plane-stress
 * stiffness matrix, solves `K u = f` via 2x2 Block-Jacobi PCG, and reports strain energy, max nodal
 * displacement, max plane-stress von Mises stress, true relative residual, and a 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MESH_NX 32
#define MESH_NY 16
#define N_NODES (MESH_NX * MESH_NY)
#define N_DOFS (2 * N_NODES)
#define N_TRIS (2 * (MESH_NX - 1) * (MESH_NY - 1))
#define MAX_DEG 10
#define BASE_CASES 4
#define MAX_CG_ITERS 600
#define LCG_MASK 2147483647LL
#define FNV64_OFFSET 14695981039346656037ULL
#define FNV64_PRIME 1099511628211ULL

static const double DOMAIN_LX = 4.0;
static const double DOMAIN_LY = 1.6;
static const double THICKNESS = 1.0;
static const double YOUNG_E0 = 2500.0;
static const double POISSON_NU = 0.28;
static const double BODY_RHO_G = -1.2;
static const double CG_TOL2 = 1.0e-18;
static const double INV_LCG = 1.0 / 2147483647.0;

typedef struct {
    double x[N_NODES];
    double y[N_NODES];
    int fixed[N_NODES];
    int tri_n0[N_TRIS];
    int tri_n1[N_TRIS];
    int tri_n2[N_TRIS];
    double elem_e[N_TRIS];
    int row_ptr[N_DOFS + 1];
    int *col_idx;
    int diag_pos[N_DOFS];
    int nnz;
} FemMesh;

typedef struct {
    int64_t total_iters;
    double total_energy;
    double max_disp;
    double max_vm;
    double max_rel_res;
    uint64_t fnv;
} BenchSummary;

static int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= FNV64_PRIME;
    }
    return h;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100) {
            return def_val;
        }
        acc = acc * 10 + d;
    }
    if (acc >= 1 && acc <= 64) {
        return acc;
    }
    return def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) {
        return parse_scale_arg(argv[1], 1);
    }
    return 1;
}

static void add_adj_edge(int *adj, int *deg, int u, int v) {
    int base = u * MAX_DEG;
    int d = deg[u];
    for (int k = 0; k < d; k++) {
        if (adj[base + k] == v) {
            return;
        }
    }
    if (d < MAX_DEG) {
        adj[base + d] = v;
        deg[u] = d + 1;
    }
}

static void sort_adj_row(int *adj, int u, int d) {
    int base = u * MAX_DEG;
    for (int i = 1; i < d; i++) {
        int key = adj[base + i];
        int j = i - 1;
        while (j >= 0 && adj[base + j] > key) {
            adj[base + j + 1] = adj[base + j];
            j--;
        }
        adj[base + j + 1] = key;
    }
}

static FemMesh *build_mesh(void) {
    FemMesh *m = (FemMesh *)calloc(1, sizeof(FemMesh));
    if (!m) {
        exit(2);
    }
    double hx = DOMAIN_LX / (double)(MESH_NX - 1);
    double hy = DOMAIN_LY / (double)(MESH_NY - 1);
    int64_t rng = 987654321LL;

    for (int iy = 0; iy < MESH_NY; iy++) {
        double v = (double)iy / (double)(MESH_NY - 1);
        for (int ix = 0; ix < MESH_NX; ix++) {
            int nid = iy * MESH_NX + ix;
            double u = (double)ix / (double)(MESH_NX - 1);
            double y_scale = 1.0 - 0.28 * u;
            double px = u * DOMAIN_LX;
            double py = (v - 0.5) * DOMAIN_LY * y_scale;
            if (ix > 0 && ix < MESH_NX - 1 && iy > 0 && iy < MESH_NY - 1) {
                rng = lcg_next(rng);
                double jx = ((double)rng * INV_LCG - 0.5) * 0.14 * hx;
                rng = lcg_next(rng);
                double jy = ((double)rng * INV_LCG - 0.5) * 0.14 * hy * y_scale;
                px = px + jx;
                py = py + jy;
            }
            m->x[nid] = px;
            m->y[nid] = py;
            m->fixed[nid] = (ix == 0) ? 1 : 0;
        }
    }

    int t = 0;
    for (int iy = 0; iy < MESH_NY - 1; iy++) {
        for (int ix = 0; ix < MESH_NX - 1; ix++) {
            int n00 = iy * MESH_NX + ix;
            int n10 = n00 + 1;
            int n01 = n00 + MESH_NX;
            int n11 = n01 + 1;
            if (((ix + iy) & 1) == 0) {
                m->tri_n0[t] = n00;
                m->tri_n1[t] = n10;
                m->tri_n2[t] = n11;
                t++;
                m->tri_n0[t] = n00;
                m->tri_n1[t] = n11;
                m->tri_n2[t] = n01;
                t++;
            } else {
                m->tri_n0[t] = n00;
                m->tri_n1[t] = n10;
                m->tri_n2[t] = n01;
                t++;
                m->tri_n0[t] = n10;
                m->tri_n1[t] = n11;
                m->tri_n2[t] = n01;
                t++;
            }
        }
    }

    for (int e = 0; e < N_TRIS; e++) {
        int n0 = m->tri_n0[e];
        int n1 = m->tri_n1[e];
        int n2 = m->tri_n2[e];
        double xc = (m->x[n0] + m->x[n1] + m->x[n2]) / 3.0;
        double yc = (m->y[n0] + m->y[n1] + m->y[n2]) / 3.0;
        double dx = (xc - 1.8) / 0.85;
        double dy = yc / 0.36;
        double r2 = dx * dx + dy * dy;
        m->elem_e[e] = YOUNG_E0 * (0.45 + 0.55 * (r2 / (1.0 + r2)));
    }

    int *adj = (int *)calloc((size_t)(N_NODES * MAX_DEG), sizeof(int));
    int *deg = (int *)calloc((size_t)N_NODES, sizeof(int));
    if (!adj || !deg) {
        exit(2);
    }

    for (int n = 0; n < N_NODES; n++) {
        add_adj_edge(adj, deg, n, n);
    }
    for (int e = 0; e < N_TRIS; e++) {
        int a = m->tri_n0[e];
        int b = m->tri_n1[e];
        int c = m->tri_n2[e];
        add_adj_edge(adj, deg, a, b);
        add_adj_edge(adj, deg, a, c);
        add_adj_edge(adj, deg, b, a);
        add_adj_edge(adj, deg, b, c);
        add_adj_edge(adj, deg, c, a);
        add_adj_edge(adj, deg, c, b);
    }

    int nnz = 0;
    for (int n = 0; n < N_NODES; n++) {
        sort_adj_row(adj, n, deg[n]);
        int r_nnz = 2 * deg[n];
        m->row_ptr[2 * n] = nnz;
        nnz += r_nnz;
        m->row_ptr[2 * n + 1] = nnz;
        nnz += r_nnz;
    }
    m->row_ptr[N_DOFS] = nnz;
    m->nnz = nnz;

    m->col_idx = (int *)calloc((size_t)nnz, sizeof(int));
    if (!m->col_idx) {
        exit(2);
    }

    for (int n = 0; n < N_NODES; n++) {
        int base = n * MAX_DEG;
        int d = deg[n];
        int p0 = m->row_ptr[2 * n];
        int p1 = m->row_ptr[2 * n + 1];
        for (int k = 0; k < d; k++) {
            int nb = adj[base + k];
            int c0 = 2 * nb;
            int c1 = c0 + 1;
            m->col_idx[p0 + 2 * k] = c0;
            m->col_idx[p0 + 2 * k + 1] = c1;
            m->col_idx[p1 + 2 * k] = c0;
            m->col_idx[p1 + 2 * k + 1] = c1;
            if (nb == n) {
                m->diag_pos[2 * n] = p0 + 2 * k;
                m->diag_pos[2 * n + 1] = p1 + 2 * k + 1;
            }
        }
    }

    free(deg);
    free(adj);
    return m;
}

static int find_col(const FemMesh *m, int row, int col) {
    int lo = m->row_ptr[row];
    int hi = m->row_ptr[row + 1] - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        int c = m->col_idx[mid];
        if (c == col) {
            return mid;
        }
        if (c < col) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return lo;
}

static void assemble_system(const FemMesh *m, int case_idx, double *val, double *rhs) {
    for (int i = 0; i < m->nnz; i++) {
        val[i] = 0.0;
    }
    for (int i = 0; i < N_DOFS; i++) {
        rhs[i] = 0.0;
    }

    double e_mod = 1.0 + 0.04 * (double)(case_idx % 5);
    double inv_one_m_nu2 = 1.0 / (1.0 - POISSON_NU * POISSON_NU);

    for (int e = 0; e < N_TRIS; e++) {
        int nodes[3];
        nodes[0] = m->tri_n0[e];
        nodes[1] = m->tri_n1[e];
        nodes[2] = m->tri_n2[e];

        double x0 = m->x[nodes[0]];
        double y0 = m->y[nodes[0]];
        double x1 = m->x[nodes[1]];
        double y1 = m->y[nodes[1]];
        double x2 = m->x[nodes[2]];
        double y2 = m->y[nodes[2]];

        double two_a = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double b[3];
        double c[3];
        b[0] = y1 - y2;
        b[1] = y2 - y0;
        b[2] = y0 - y1;
        c[0] = x2 - x1;
        c[1] = x0 - x2;
        c[2] = x1 - x0;

        double ee = m->elem_e[e] * e_mod;
        double d11 = ee * inv_one_m_nu2;
        double d12 = d11 * POISSON_NU;
        double d33 = d11 * (0.5 * (1.0 - POISSON_NU));
        double sk = THICKNESS / (2.0 * two_a);

        double fy_body = (BODY_RHO_G * 0.5 * two_a * THICKNESS) / 3.0;
        for (int i = 0; i < 3; i++) {
            int ni = nodes[i];
            if (m->fixed[ni] == 0) {
                rhs[2 * ni + 1] = rhs[2 * ni + 1] + fy_body;
            }
        }

        for (int i = 0; i < 3; i++) {
            int ni = nodes[i];
            if (m->fixed[ni] != 0) {
                continue;
            }
            double bi = b[i];
            double ci = c[i];
            for (int j = 0; j < 3; j++) {
                int nj = nodes[j];
                if (m->fixed[nj] != 0) {
                    continue;
                }
                double bj = b[j];
                double cj = c[j];
                double kxx = sk * ((d11 * bi * bj) + (d33 * ci * cj));
                double kxy = sk * ((d12 * bi * cj) + (d33 * ci * bj));
                double kyx = sk * ((d12 * ci * bj) + (d33 * bi * cj));
                double kyy = sk * ((d11 * ci * cj) + (d33 * bi * bj));

                int p0 = find_col(m, 2 * ni, 2 * nj);
                int p1 = find_col(m, 2 * ni + 1, 2 * nj);
                val[p0] = val[p0] + kxx;
                val[p0 + 1] = val[p0 + 1] + kxy;
                val[p1] = val[p1] + kyx;
                val[p1 + 1] = val[p1 + 1] + kyy;
            }
        }
    }

    double shear_y = -2.2 - 0.35 * (double)(case_idx % 7);
    double axial_x = 0.65 * (double)((case_idx % 5) - 2);
    double dy_tip = (DOMAIN_LY * 0.72) / (double)(MESH_NY - 1);
    for (int iy = 0; iy < MESH_NY; iy++) {
        int nid = iy * MESH_NX + (MESH_NX - 1);
        double w = (iy == 0 || iy == MESH_NY - 1) ? 0.5 : 1.0;
        double seg = w * dy_tip * THICKNESS;
        rhs[2 * nid] = rhs[2 * nid] + axial_x * seg;
        rhs[2 * nid + 1] = rhs[2 * nid + 1] + shear_y * seg;
    }

    for (int n = 0; n < N_NODES; n++) {
        if (m->fixed[n] != 0) {
            val[m->diag_pos[2 * n]] = 1.0;
            val[m->diag_pos[2 * n + 1]] = 1.0;
            rhs[2 * n] = 0.0;
            rhs[2 * n + 1] = 0.0;
        }
    }
}

static void csr_matvec(const FemMesh *m, const double *val, const double *x, double *y) {
    for (int r = 0; r < N_DOFS; r++) {
        int start = m->row_ptr[r];
        int end = m->row_ptr[r + 1];
        double acc = 0.0;
        for (int k = start; k < end; k++) {
            acc = acc + val[k] * x[m->col_idx[k]];
        }
        y[r] = acc;
    }
}

static double vec_dot(const double *a, const double *b) {
    double acc = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        acc = acc + a[i] * b[i];
    }
    return acc;
}

static void apply_block_jacobi(const double *mxx, const double *mxy, const double *myx,
                               const double *myy, const double *r, double *z) {
    for (int n = 0; n < N_NODES; n++) {
        double rx = r[2 * n];
        double ry = r[2 * n + 1];
        z[2 * n] = mxx[n] * rx + mxy[n] * ry;
        z[2 * n + 1] = myx[n] * rx + myy[n] * ry;
    }
}

static int solve_block_jacobi_pcg(const FemMesh *m, const double *val, const double *rhs,
                                  double *u, double *r, double *z, double *p, double *ap,
                                  double *mxx, double *mxy, double *myx, double *myy) {
    for (int n = 0; n < N_NODES; n++) {
        int p0 = m->diag_pos[2 * n];
        int p1 = m->diag_pos[2 * n + 1];
        double a = val[p0];
        double b = val[p0 + 1];
        double c = val[p1 - 1];
        double d = val[p1];
        double det = a * d - b * c;
        double inv_det = 1.0 / det;
        mxx[n] = d * inv_det;
        mxy[n] = (0.0 - b) * inv_det;
        myx[n] = (0.0 - c) * inv_det;
        myy[n] = a * inv_det;
    }

    for (int i = 0; i < N_DOFS; i++) {
        u[i] = 0.0;
        r[i] = rhs[i];
    }
    apply_block_jacobi(mxx, mxy, myx, myy, r, z);
    for (int i = 0; i < N_DOFS; i++) {
        p[i] = z[i];
    }

    double rhs2 = vec_dot(rhs, rhs);
    double stop_tol2 = CG_TOL2 * (rhs2 > 1.0 ? rhs2 : 1.0);
    double rz = vec_dot(r, z);

    int iters = 0;
    while (iters < MAX_CG_ITERS) {
        double r2 = vec_dot(r, r);
        if (r2 <= stop_tol2) {
            break;
        }
        csr_matvec(m, val, p, ap);
        double pap = vec_dot(p, ap);
        if (pap <= 1.0e-30) {
            break;
        }
        double alpha = rz / pap;
        for (int i = 0; i < N_DOFS; i++) {
            u[i] = u[i] + alpha * p[i];
            r[i] = r[i] - alpha * ap[i];
        }
        apply_block_jacobi(mxx, mxy, myx, myy, r, z);
        double rz_new = vec_dot(r, z);
        double beta = rz_new / rz;
        for (int i = 0; i < N_DOFS; i++) {
            p[i] = z[i] + beta * p[i];
        }
        rz = rz_new;
        iters++;
    }
    return iters;
}

static void postprocess_case(const FemMesh *m, int case_idx, const double *val, const double *rhs,
                             const double *u, double *ap, int iters, BenchSummary *sum) {
    csr_matvec(m, val, u, ap);
    double res2 = 0.0;
    double rhs2 = 0.0;
    double energy = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        double diff = ap[i] - rhs[i];
        res2 = res2 + diff * diff;
        rhs2 = rhs2 + rhs[i] * rhs[i];
        energy = energy + u[i] * rhs[i];
    }
    energy = 0.5 * energy;
    double rel_res = (rhs2 > 0.0) ? (sqrt(res2) / sqrt(rhs2)) : sqrt(res2);

    uint64_t h = fnv64_i64(sum->fnv, (int64_t)iters);
    double max_disp = 0.0;
    for (int n = 0; n < N_NODES; n++) {
        double ux = u[2 * n];
        double uy = u[2 * n + 1];
        double d = sqrt(ux * ux + uy * uy);
        if (d > max_disp) {
            max_disp = d;
        }
        h = fnv64_i64(h, round_i64(ux * 1.0e7));
        h = fnv64_i64(h, round_i64(uy * 1.0e7));
    }

    double e_mod = 1.0 + 0.04 * (double)(case_idx % 5);
    double inv_one_m_nu2 = 1.0 / (1.0 - POISSON_NU * POISSON_NU);
    double max_vm = 0.0;
    for (int e = 0; e < N_TRIS; e++) {
        int n0 = m->tri_n0[e];
        int n1 = m->tri_n1[e];
        int n2 = m->tri_n2[e];
        double x0 = m->x[n0];
        double y0 = m->y[n0];
        double x1 = m->x[n1];
        double y1 = m->y[n1];
        double x2 = m->x[n2];
        double y2 = m->y[n2];
        double two_a = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double inv_2a = 1.0 / two_a;

        double b0 = y1 - y2;
        double b1 = y2 - y0;
        double b2 = y0 - y1;
        double c0 = x2 - x1;
        double c1 = x0 - x2;
        double c2 = x1 - x0;

        double u0x = u[2 * n0];
        double u0y = u[2 * n0 + 1];
        double u1x = u[2 * n1];
        double u1y = u[2 * n1 + 1];
        double u2x = u[2 * n2];
        double u2y = u[2 * n2 + 1];

        double exx = inv_2a * ((b0 * u0x) + (b1 * u1x) + (b2 * u2x));
        double eyy = inv_2a * ((c0 * u0y) + (c1 * u1y) + (c2 * u2y));
        double gxy = inv_2a * ((c0 * u0x) + (b0 * u0y) + (c1 * u1x) + (b1 * u1y) + (c2 * u2x) + (b2 * u2y));

        double ee = m->elem_e[e] * e_mod;
        double d11 = ee * inv_one_m_nu2;
        double d12 = d11 * POISSON_NU;
        double d33 = d11 * (0.5 * (1.0 - POISSON_NU));

        double sxx = d11 * exx + d12 * eyy;
        double syy = d12 * exx + d11 * eyy;
        double txy = d33 * gxy;
        double vm2 = (sxx * sxx) - (sxx * syy) + (syy * syy) + (3.0 * (txy * txy));
        double vm = (vm2 > 0.0) ? sqrt(vm2) : 0.0;
        if (vm > max_vm) {
            max_vm = vm;
        }
        h = fnv64_i64(h, round_i64(vm * 1.0e4));
    }

    sum->total_iters += iters;
    sum->total_energy = sum->total_energy + energy;
    if (max_disp > sum->max_disp) {
        sum->max_disp = max_disp;
    }
    if (max_vm > sum->max_vm) {
        sum->max_vm = max_vm;
    }
    if (rel_res > sum->max_rel_res) {
        sum->max_rel_res = rel_res;
    }
    sum->fnv = h;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int total_cases = scale * BASE_CASES;
    FemMesh *m = build_mesh();

    double *val = (double *)malloc((size_t)m->nnz * sizeof(double));
    double *rhs = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *u = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *r = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *z = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *p = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *ap = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *mxx = (double *)malloc((size_t)N_NODES * sizeof(double));
    double *mxy = (double *)malloc((size_t)N_NODES * sizeof(double));
    double *myx = (double *)malloc((size_t)N_NODES * sizeof(double));
    double *myy = (double *)malloc((size_t)N_NODES * sizeof(double));

    BenchSummary sum;
    sum.total_iters = 0;
    sum.total_energy = 0.0;
    sum.max_disp = 0.0;
    sum.max_vm = 0.0;
    sum.max_rel_res = 0.0;
    sum.fnv = FNV64_OFFSET;

    for (int c = 0; c < total_cases; c++) {
        assemble_system(m, c, val, rhs);
        int iters = solve_block_jacobi_pcg(m, val, rhs, u, r, z, p, ap, mxx, mxy, myx, myy);
        postprocess_case(m, c, val, rhs, u, ap, iters, &sum);
    }

    int ok = (sum.total_iters > 0 && sum.max_rel_res < 1.0e-7) ? 1 : 0;
    printf("sim_fem_elasticity_cg_mesh scale=%d nodes=%d tris=%d dofs=%d nnz=%d cases=%d"
           " iters=%lld energy_e6=%lld max_disp_e9=%lld max_vm_e4=%lld rel_res_e12=%lld"
           " ok=%d checksum=%016llx\n",
           scale,
           N_NODES,
           N_TRIS,
           N_DOFS,
           m->nnz,
           total_cases,
           (long long)sum.total_iters,
           (long long)round_i64(sum.total_energy * 1.0e6),
           (long long)round_i64(sum.max_disp * 1.0e9),
           (long long)round_i64(sum.max_vm * 1.0e4),
           (long long)round_i64(sum.max_rel_res * 1.0e12),
           ok,
           (unsigned long long)sum.fnv);

    free(myy);
    free(myx);
    free(mxy);
    free(mxx);
    free(ap);
    free(p);
    free(z);
    free(r);
    free(u);
    free(rhs);
    free(val);
    free(m->col_idx);
    free(m);
    return (ok == 1) ? 0 : 1;
}
