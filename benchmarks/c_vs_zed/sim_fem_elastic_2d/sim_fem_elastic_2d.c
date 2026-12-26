/*
 * 2D Linear Elastic Finite Element Method (FEM) Stiffness Assembly + PCG Solve
 * Reference C99 implementation (`gcc -std=c99 -O3 -ffp-contract=off -lm`).
 *
 * Problem: Cook's Membrane (2D plane-stress tapered cantilever panel):
 *   - Domain: left edge x=0, y in [0, 44]; right edge x=48, y in [44, 60].
 *   - Mesh: 32x24 graded quad grid split into 1536 Constant Strain Triangle (CST)
 *     elements with alternating cross-diagonals (825 nodes, 1650 DOFs).
 *   - Dynamic sorted CSR sparsity graph built from triangle connectivity.
 *   - Across `4 * scale` load cases:
 *       1) Element stiffness assembly K_e = t * A * B^T D B into CSR matrix
 *          with spatially graded Young's modulus E(x, y) and case-varying nu.
 *       2) Consistent body force + right-edge traction load vector assembly.
 *       3) Symmetric Dirichlet BC enforcement on the left edge (homogeneous on
 *          even cases, prescribed non-zero settlement/tilt lifting on odd cases).
 *       4) Jacobi-preconditioned Conjugate Gradient (PCG) solve to rel_tol=1e-10.
 *       5) Post-processing: tip displacement, strain energy, max nodal disp,
 *          max plane-stress von Mises stress, true residual norm, and bit-exact
 *          IEEE-754 f64 FNV-1a 64-bit displacement checksum.
 *
 * Bit-exact parity with pure Zed (`sim_fem_elastic_2d.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MESH_NX 32
#define MESH_NY 24
#define N_NODES ((MESH_NX + 1) * (MESH_NY + 1)) /* 825 */
#define N_DOFS (2 * N_NODES)                    /* 1650 */
#define N_TRIS (2 * MESH_NX * MESH_NY)          /* 1536 */
#define MAX_NODE_DEG 12
#define BASE_CASES 4
#define MAX_CG_ITERS 1000
#define MAX_SCALE 64

static const double THICKNESS = 1.0;
static const double YOUNG_E0 = 1000.0;
static const double CG_REL_TOL2 = 1.0e-20;

typedef struct {
    double x[N_NODES];
    double y[N_NODES];
    int fixed_node[N_NODES];
    int tri_n0[N_TRIS];
    int tri_n1[N_TRIS];
    int tri_n2[N_TRIS];
    int row_ptr[N_DOFS + 1];
    int *col_idx;
    int diag_pos[N_DOFS];
    int nnz;
} FemMesh;

static int parse_scale(int argc, char **argv) {
    int s = 1;
    for (int i = 1; i < argc; i++) {
        const char *arg = argv[i];
        if (strcmp(arg, "--scale") == 0 && i + 1 < argc) {
            arg = argv[++i];
        } else if (arg[0] == '-') {
            continue;
        }
        int val = 0;
        int ok = (arg[0] != '\0');
        for (int k = 0; arg[k] != '\0'; k++) {
            if (arg[k] < '0' || arg[k] > '9') {
                ok = 0;
                break;
            }
            val = val * 10 + (arg[k] - '0');
            if (val > MAX_SCALE) {
                val = MAX_SCALE;
            }
        }
        if (ok && val >= 1) {
            s = val;
        }
    }
    if (s < 1) s = 1;
    if (s > MAX_SCALE) s = MAX_SCALE;
    return s;
}

static uint64_t fnv64_mix_f64(uint64_t h, double v) {
    uint64_t bits = 0;
    if (v != 0.0) {
        memcpy(&bits, &v, sizeof(bits));
    }
    h ^= bits;
    h *= 1099511628211ULL;
    return h;
}

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static void add_node_edge(int *adj, int *deg, int u, int v) {
    int base = u * MAX_NODE_DEG;
    int d = deg[u];
    for (int k = 0; k < d; k++) {
        if (adj[base + k] == v) {
            return;
        }
    }
    if (d < MAX_NODE_DEG) {
        adj[base + d] = v;
        deg[u] = d + 1;
    }
}

static void sort_int_row(int *arr, int base, int d) {
    for (int i = 1; i < d; i++) {
        int key = arr[base + i];
        int j = i - 1;
        while (j >= 0 && arr[base + j] > key) {
            arr[base + j + 1] = arr[base + j];
            j--;
        }
        arr[base + j + 1] = key;
    }
}

static void build_mesh(FemMesh *m) {
    int nx1 = MESH_NX + 1;
    for (int iy = 0; iy <= MESH_NY; iy++) {
        double eta = (double)iy / (double)MESH_NY;
        for (int ix = 0; ix <= MESH_NX; ix++) {
            int nid = iy * nx1 + ix;
            double xi = (double)ix / (double)MESH_NX;
            /* Mild quadratic x-grading toward clamped root (x=0) */
            double xig = 0.85 * xi + 0.15 * xi * xi;
            double x = 48.0 * xig;
            double y_bot = 44.0 * xig;
            double y_top = 44.0 + 16.0 * xig;
            double y = y_bot + (y_top - y_bot) * eta;
            m->x[nid] = x;
            m->y[nid] = y;
            m->fixed_node[nid] = (ix == 0) ? 1 : 0;
        }
    }

    int *adj = (int *)calloc((size_t)(N_NODES * MAX_NODE_DEG), sizeof(int));
    int *deg = (int *)calloc((size_t)N_NODES, sizeof(int));
    for (int n = 0; n < N_NODES; n++) {
        add_node_edge(adj, deg, n, n);
    }

    int tid = 0;
    for (int iy = 0; iy < MESH_NY; iy++) {
        for (int ix = 0; ix < MESH_NX; ix++) {
            int n00 = iy * nx1 + ix;
            int n10 = n00 + 1;
            int n01 = n00 + nx1;
            int n11 = n01 + 1;
            int a0, a1, a2, b0, b1, b2;
            if (((ix + iy) & 1) == 0) {
                a0 = n00; a1 = n10; a2 = n11;
                b0 = n00; b1 = n11; b2 = n01;
            } else {
                a0 = n00; a1 = n10; a2 = n01;
                b0 = n10; b1 = n11; b2 = n01;
            }
            m->tri_n0[tid] = a0;
            m->tri_n1[tid] = a1;
            m->tri_n2[tid] = a2;
            tid++;
            m->tri_n0[tid] = b0;
            m->tri_n1[tid] = b1;
            m->tri_n2[tid] = b2;
            tid++;

            int tris[2][3] = {{a0, a1, a2}, {b0, b1, b2}};
            for (int t = 0; t < 2; t++) {
                for (int p = 0; p < 3; p++) {
                    for (int q = 0; q < 3; q++) {
                        add_node_edge(adj, deg, tris[t][p], tris[t][q]);
                    }
                }
            }
        }
    }

    for (int n = 0; n < N_NODES; n++) {
        sort_int_row(adj, n * MAX_NODE_DEG, deg[n]);
    }

    int pos = 0;
    for (int n = 0; n < N_NODES; n++) {
        int row_nnz = 2 * deg[n];
        m->row_ptr[2 * n] = pos;
        pos += row_nnz;
        m->row_ptr[2 * n + 1] = pos;
        pos += row_nnz;
    }
    m->row_ptr[N_DOFS] = pos;
    m->nnz = pos;
    m->col_idx = (int *)malloc((size_t)pos * sizeof(int));

    for (int n = 0; n < N_NODES; n++) {
        int base = n * MAX_NODE_DEG;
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

    free(adj);
    free(deg);
}

static int csr_find(const FemMesh *m, int row, int col) {
    int lo = m->row_ptr[row];
    int hi = m->row_ptr[row + 1] - 1;
    while (lo <= hi) {
        int mid = lo + (hi - lo) / 2;
        int c = m->col_idx[mid];
        if (c == col) {
            return mid;
        } else if (c < col) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

static void assemble_system(
    const FemMesh *m,
    int case_idx,
    double *val,
    double *rhs,
    double *u_dir
) {
    memset(val, 0, (size_t)m->nnz * sizeof(double));
    memset(rhs, 0, (size_t)N_DOFS * sizeof(double));
    memset(u_dir, 0, (size_t)N_DOFS * sizeof(double));

    int cm = case_idx % 4;
    double nu = 0.28 + 0.02 * (double)cm;
    double e_case_scale = 1.0 + 0.05 * (double)cm;

    double bx = 0.0;
    double by = 0.0;
    double tx = 0.0;
    double ty = 0.0;
    if (cm == 0) {
        bx = 0.0; by = -0.02; tx = 0.0; ty = 1.0;
    } else if (cm == 1) {
        bx = 0.01; by = -0.03; tx = 0.35; ty = 0.90;
    } else if (cm == 2) {
        bx = -0.01; by = -0.025; tx = -0.25; ty = 1.15;
    } else {
        bx = 0.005; by = -0.015; tx = 0.15; ty = -0.85;
    }

    for (int t = 0; t < N_TRIS; t++) {
        int n0 = m->tri_n0[t];
        int n1 = m->tri_n1[t];
        int n2 = m->tri_n2[t];
        int nodes[3] = {n0, n1, n2};

        double x0 = m->x[n0], y0 = m->y[n0];
        double x1 = m->x[n1], y1 = m->y[n1];
        double x2 = m->x[n2], y2 = m->y[n2];

        double det2 = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
        double area = 0.5 * det2;

        double cx = (x0 + x1 + x2) / 3.0;
        double cy = (y0 + y1 + y2) / 3.0;
        double e_mod = YOUNG_E0 * e_case_scale * (1.0 + 0.15 * (cx / 48.0) - 0.10 * (cy / 60.0));

        double c_iso = e_mod / (1.0 - nu * nu);
        double d11 = c_iso;
        double d12 = c_iso * nu;
        double d33 = c_iso * 0.5 * (1.0 - nu);
        double fac = THICKNESS / (4.0 * area);

        double b[3] = {y1 - y2, y2 - y0, y0 - y1};
        double c[3] = {x2 - x1, x0 - x2, x1 - x0};

        for (int a = 0; a < 3; a++) {
            int na = nodes[a];
            double ba = b[a];
            double ca = c[a];
            for (int bb = 0; bb < 3; bb++) {
                int nb = nodes[bb];
                double b_b = b[bb];
                double c_b = c[bb];
                double kxx = fac * (d11 * ba * b_b + d33 * ca * c_b);
                double kxy = fac * (d12 * ba * c_b + d33 * ca * b_b);
                double kyx = fac * (d12 * ca * b_b + d33 * ba * c_b);
                double kyy = fac * (d11 * ca * c_b + d33 * ba * b_b);

                int p00 = csr_find(m, 2 * na, 2 * nb);
                int p01 = p00 + 1;
                int p10 = csr_find(m, 2 * na + 1, 2 * nb);
                int p11 = p10 + 1;
                val[p00] += kxx;
                val[p01] += kxy;
                val[p10] += kyx;
                val[p11] += kyy;
            }
        }

        double bf_scale = area * THICKNESS / 3.0;
        for (int a = 0; a < 3; a++) {
            int na = nodes[a];
            rhs[2 * na] += bf_scale * bx;
            rhs[2 * na + 1] += bf_scale * by;
        }
    }

    /* Consistent right-edge traction along ix == MESH_NX */
    int nx1 = MESH_NX + 1;
    for (int iy = 0; iy < MESH_NY; iy++) {
        int na = iy * nx1 + MESH_NX;
        int nb = (iy + 1) * nx1 + MESH_NX;
        double dx = m->x[nb] - m->x[na];
        double dy = m->y[nb] - m->y[na];
        double seg_len = sqrt(dx * dx + dy * dy);
        double half_f = 0.5 * seg_len * THICKNESS;
        rhs[2 * na] += half_f * tx;
        rhs[2 * na + 1] += half_f * ty;
        rhs[2 * nb] += half_f * tx;
        rhs[2 * nb + 1] += half_f * ty;
    }

    /* Prescribed Dirichlet values on left edge (ix == 0) */
    if ((case_idx % 2) == 1) {
        for (int n = 0; n < N_NODES; n++) {
            if (m->fixed_node[n]) {
                double yn = m->y[n] / 44.0;
                u_dir[2 * n] = 0.002 * (yn - 0.5);
                u_dir[2 * n + 1] = -0.005 * yn;
            }
        }
    }

    /* Symmetric Dirichlet elimination:
     * 1) For free rows r, lift rhs[r] -= K[r, col] * u_dir[col] and zero K[r, col]
     * 2) For fixed rows r, zero row r, set K[r, r] = 1.0, rhs[r] = u_dir[r]
     */
    for (int r = 0; r < N_DOFS; r++) {
        int rn = r / 2;
        int rs = m->row_ptr[r];
        int re = m->row_ptr[r + 1];
        if (m->fixed_node[rn]) {
            for (int p = rs; p < re; p++) {
                val[p] = 0.0;
            }
            val[m->diag_pos[r]] = 1.0;
            rhs[r] = u_dir[r];
        } else {
            double lift = 0.0;
            for (int p = rs; p < re; p++) {
                int col = m->col_idx[p];
                if (m->fixed_node[col / 2]) {
                    lift += val[p] * u_dir[col];
                    val[p] = 0.0;
                }
            }
            rhs[r] -= lift;
        }
    }
}

static void spmv(const FemMesh *m, const double *val, const double *x, double *y) {
    for (int r = 0; r < N_DOFS; r++) {
        int rs = m->row_ptr[r];
        int re = m->row_ptr[r + 1];
        double s = 0.0;
        for (int p = rs; p < re; p++) {
            s += val[p] * x[m->col_idx[p]];
        }
        y[r] = s;
    }
}

static int solve_jacobi_pcg(const FemMesh *m, const double *val, const double *rhs, double *u) {
    double inv_diag[N_DOFS];
    double r[N_DOFS];
    double z[N_DOFS];
    double p[N_DOFS];
    double ap[N_DOFS];

    double rhs2 = 0.0;
    double rz = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        double d = val[m->diag_pos[i]];
        inv_diag[i] = (d != 0.0) ? (1.0 / d) : 1.0;
        u[i] = 0.0;
        r[i] = rhs[i];
        z[i] = inv_diag[i] * r[i];
        p[i] = z[i];
        rhs2 += rhs[i] * rhs[i];
        rz += r[i] * z[i];
    }

    double tol2 = CG_REL_TOL2 * rhs2;
    if (tol2 < 1.0e-30) {
        tol2 = 1.0e-30;
    }

    int iters = 0;
    for (int k = 0; k < MAX_CG_ITERS; k++) {
        spmv(m, val, p, ap);
        double pap = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            pap += p[i] * ap[i];
        }
        if (pap <= 1.0e-30) {
            break;
        }
        double alpha = rz / pap;
        double rr = 0.0;
        double rz_new = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            u[i] += alpha * p[i];
            r[i] -= alpha * ap[i];
            rr += r[i] * r[i];
            z[i] = inv_diag[i] * r[i];
            rz_new += r[i] * z[i];
        }
        iters = k + 1;
        if (rr <= tol2) {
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
    int scale = parse_scale(argc, argv);
    int total_cases = BASE_CASES * scale;

    FemMesh mesh;
    build_mesh(&mesh);

    double *val = (double *)malloc((size_t)mesh.nnz * sizeof(double));
    double rhs[N_DOFS];
    double u_dir[N_DOFS];
    double u[N_DOFS];
    double ku[N_DOFS];

    int total_iters = 0;
    double total_energy = 0.0;
    double tip_uy_sum = 0.0;
    double max_disp = 0.0;
    double max_vm = 0.0;
    double max_res = 0.0;
    uint64_t fnv = 14695981039346656037ULL;

    int tip_node = MESH_NY * (MESH_NX + 1) + MESH_NX;

    for (int c = 0; c < total_cases; c++) {
        assemble_system(&mesh, c, val, rhs, u_dir);
        int iters = solve_jacobi_pcg(&mesh, val, rhs, u);
        total_iters += iters;

        spmv(&mesh, val, u, ku);
        double res2 = 0.0;
        double energy = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            double diff = ku[i] - rhs[i];
            res2 += diff * diff;
            energy += 0.5 * u[i] * rhs[i];
            fnv = fnv64_mix_f64(fnv, u[i]);
        }
        double res = sqrt(res2);
        if (res > max_res) max_res = res;
        total_energy += energy;
        tip_uy_sum += u[2 * tip_node + 1];

        for (int n = 0; n < N_NODES; n++) {
            double ux = u[2 * n];
            double uy = u[2 * n + 1];
            double d = sqrt(ux * ux + uy * uy);
            if (d > max_disp) max_disp = d;
        }

        int cm = c % 4;
        double nu = 0.28 + 0.02 * (double)cm;
        double e_case_scale = 1.0 + 0.05 * (double)cm;
        for (int t = 0; t < N_TRIS; t++) {
            int n0 = mesh.tri_n0[t];
            int n1 = mesh.tri_n1[t];
            int n2 = mesh.tri_n2[t];
            double x0 = mesh.x[n0], y0 = mesh.y[n0];
            double x1 = mesh.x[n1], y1 = mesh.y[n1];
            double x2 = mesh.x[n2], y2 = mesh.y[n2];
            double det2 = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
            double inv_det2 = 1.0 / det2;

            double b0 = y1 - y2, b1 = y2 - y0, b2 = y0 - y1;
            double c0 = x2 - x1, c1 = x0 - x2, c2 = x1 - x0;

            double exx = inv_det2 * (b0 * u[2 * n0] + b1 * u[2 * n1] + b2 * u[2 * n2]);
            double eyy = inv_det2 * (c0 * u[2 * n0 + 1] + c1 * u[2 * n1 + 1] + c2 * u[2 * n2 + 1]);
            double gxy = inv_det2 * (
                c0 * u[2 * n0] + b0 * u[2 * n0 + 1]
                + c1 * u[2 * n1] + b1 * u[2 * n1 + 1]
                + c2 * u[2 * n2] + b2 * u[2 * n2 + 1]
            );

            double cx = (x0 + x1 + x2) / 3.0;
            double cy = (y0 + y1 + y2) / 3.0;
            double e_mod = YOUNG_E0 * e_case_scale * (1.0 + 0.15 * (cx / 48.0) - 0.10 * (cy / 60.0));
            double c_iso = e_mod / (1.0 - nu * nu);
            double sxx = c_iso * (exx + nu * eyy);
            double syy = c_iso * (nu * exx + eyy);
            double txy = c_iso * 0.5 * (1.0 - nu) * gxy;
            double vm2 = sxx * sxx - sxx * syy + syy * syy + 3.0 * txy * txy;
            double vm = (vm2 > 0.0) ? sqrt(vm2) : 0.0;
            if (vm > max_vm) max_vm = vm;
        }
    }

    printf(
        "sim_fem_elastic_2d scale=%d nodes=%d tris=%d dofs=%d nnz=%d cases=%d\n",
        scale, N_NODES, N_TRIS, N_DOFS, mesh.nnz, total_cases
    );
    printf(
        "result iters=%d energy_e6=%lld tip_uy_e6=%lld max_disp_e6=%lld max_vm_e4=%lld res_e12=%lld fnv64=%016llx\n",
        total_iters,
        (long long)round_i64(total_energy * 1.0e6),
        (long long)round_i64(tip_uy_sum * 1.0e6),
        (long long)round_i64(max_disp * 1.0e6),
        (long long)round_i64(max_vm * 1.0e4),
        (long long)round_i64(max_res * 1.0e12),
        (unsigned long long)fnv
    );

    free(val);
    free(mesh.col_idx);
    return (total_iters > 0 && max_res < 1.0e-5) ? 0 : 1;
}
