/* 2D Triangular-Mesh Finite Element Method (FEM) Linear Plane-Strain Elasticity
 * Stiffness Assembly (CSR) + Jacobi-Preconditioned Conjugate Gradient (PCG) Benchmark.
 *
 * Builds a tapered cantilever plate discretized into a 28x16 union-jack triangular mesh
 * (448 nodes, 896 DOFs, 810 CST elements) with deterministic xorshift64 interior node
 * jitter, constructs the exact sorted CSR sparsity graph, and across `BASE_CASES * scale`
 * load cases assembles the plane-strain stiffness matrix with heterogeneous element
 * moduli and symmetric left-edge Dirichlet clamping, solves `K u = f` via Jacobi PCG,
 * evaluates strain energy, max nodal displacement, max plane-strain von Mises stress,
 * true residual norm, and a 64-bit FNV-1a checksum.
 *
 * Parity: Strict IEEE-754 bit-exact f64 parity with Pure-Zed (`-ffp-contract=off`).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MESH_NX = 28,
    MESH_NY = 16,
    N_NODES = MESH_NX * MESH_NY,
    N_DOFS = N_NODES * 2,
    N_CELLS = (MESH_NX - 1) * (MESH_NY - 1),
    N_TRIS = N_CELLS * 2,
    BASE_CASES = 6,
    MAX_CG_ITERS = 600,
    MAX_SCALE = 1024
};

static const double DOMAIN_LX = 3.0;
static const double DOMAIN_LY = 1.2;
static const double THICKNESS = 1.0;
static const double YOUNG_E0 = 2000.0;
static const double POISSON_NU = 0.30;
static const double BODY_RHO_G = -1.25;
static const double CG_TOL2 = 1.0e-18;
static const double INV_2P32 = 1.0 / 4294967296.0;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    uint64_t state;
} Rng64;

static uint64_t rng_next(Rng64 *rng) {
    uint64_t x = rng->state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng->state = x;
    return x;
}

static double rng_sym_unit(Rng64 *rng) {
    uint64_t x = rng_next(rng);
    double u = (double)(uint32_t)(x & 0xFFFFFFFFULL) * INV_2P32;
    return (2.0 * u) - 1.0;
}

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= FNV64_PRIME;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') return def_val;
        int64_t next = (acc * 10) + (int64_t)(c - '0');
        if (next > MAX_SCALE) return def_val;
        acc = next;
    }
    return (acc > 0) ? acc : def_val;
}

typedef struct {
    double x[N_NODES];
    double y[N_NODES];
    int fixed_node[N_NODES];
    int tri_n0[N_TRIS];
    int tri_n1[N_TRIS];
    int tri_n2[N_TRIS];
    double elem_e_base[N_TRIS];
    int row_ptr[N_DOFS + 1];
    int *col_idx;
    int diag_pos[N_DOFS];
    int nnz;
} FemMesh;

static void build_mesh(FemMesh *m) {
    Rng64 rng;
    rng.state = (0x9E3779B9ULL << 32) | 0x7F4A7C15ULL;

    double dx = DOMAIN_LX / (double)(MESH_NX - 1);
    double dy = DOMAIN_LY / (double)(MESH_NY - 1);

    for (int iy = 0; iy < MESH_NY; iy++) {
        for (int ix = 0; ix < MESH_NX; ix++) {
            int nid = (iy * MESH_NX) + ix;
            double x0 = (double)ix * dx;
            double frac_x = x0 / DOMAIN_LX;
            double taper = 1.0 - (0.18 * frac_x);
            double y_mid = 0.5 * DOMAIN_LY;
            double y0 = y_mid + ((((double)iy * dy) - y_mid) * taper);
            double jx = 0.0;
            double jy = 0.0;
            if (ix > 0 && ix < (MESH_NX - 1) && iy > 0 && iy < (MESH_NY - 1)) {
                jx = (0.10 * dx) * rng_sym_unit(&rng);
                jy = (0.10 * dy) * rng_sym_unit(&rng);
            }
            m->x[nid] = x0 + jx;
            m->y[nid] = y0 + jy;
            m->fixed_node[nid] = (ix == 0) ? 1 : 0;
        }
    }

    int tid = 0;
    for (int iy = 0; iy < (MESH_NY - 1); iy++) {
        for (int ix = 0; ix < (MESH_NX - 1); ix++) {
            int n00 = (iy * MESH_NX) + ix;
            int n10 = n00 + 1;
            int n01 = n00 + MESH_NX;
            int n11 = n01 + 1;
            if (((ix + iy) & 1) == 0) {
                m->tri_n0[tid] = n00;
                m->tri_n1[tid] = n10;
                m->tri_n2[tid] = n11;
                tid++;
                m->tri_n0[tid] = n00;
                m->tri_n1[tid] = n11;
                m->tri_n2[tid] = n01;
                tid++;
            } else {
                m->tri_n0[tid] = n00;
                m->tri_n1[tid] = n10;
                m->tri_n2[tid] = n01;
                tid++;
                m->tri_n0[tid] = n10;
                m->tri_n1[tid] = n11;
                m->tri_n2[tid] = n01;
                tid++;
            }
        }
    }

    for (int e = 0; e < N_TRIS; e++) {
        int a = m->tri_n0[e];
        int b = m->tri_n1[e];
        int c = m->tri_n2[e];
        double xc = ((m->x[a] + m->x[b]) + m->x[c]) / 3.0;
        double u = rng_sym_unit(&rng);
        double factor = (1.0 + (0.12 * u)) + (0.08 * (xc / DOMAIN_LX));
        m->elem_e_base[e] = YOUNG_E0 * factor;
    }
}

static void build_csr_graph(FemMesh *m) {
    /* On a structured 2D triangular grid each node has at most 9 neighbors including self. */
    int max_deg = 12;
    int *adj = (int *)malloc((size_t)(N_NODES * max_deg) * sizeof(int));
    int *deg = (int *)calloc((size_t)N_NODES, sizeof(int));

    for (int i = 0; i < N_NODES; i++) {
        adj[i * max_deg] = i;
        deg[i] = 1;
    }

    for (int e = 0; e < N_TRIS; e++) {
        int ns[3] = { m->tri_n0[e], m->tri_n1[e], m->tri_n2[e] };
        for (int a = 0; a < 3; a++) {
            int u = ns[a];
            for (int b = 0; b < 3; b++) {
                int v = ns[b];
                int base = u * max_deg;
                int d = deg[u];
                int found = 0;
                for (int k = 0; k < d; k++) {
                    if (adj[base + k] == v) {
                        found = 1;
                        break;
                    }
                }
                if (!found) {
                    adj[base + d] = v;
                    deg[u] = d + 1;
                }
            }
        }
    }

    /* Insertion-sort each node's neighbor list for deterministic CSR column ordering. */
    for (int u = 0; u < N_NODES; u++) {
        int base = u * max_deg;
        int d = deg[u];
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

    int nnz = 0;
    m->row_ptr[0] = 0;
    for (int u = 0; u < N_NODES; u++) {
        int row_nnz = deg[u] * 2;
        m->row_ptr[(u * 2) + 1] = nnz + row_nnz;
        nnz += row_nnz;
        m->row_ptr[(u * 2) + 2] = nnz + row_nnz;
        nnz += row_nnz;
    }
    m->nnz = nnz;
    m->col_idx = (int *)malloc((size_t)nnz * sizeof(int));

    for (int u = 0; u < N_NODES; u++) {
        int base = u * max_deg;
        int d = deg[u];
        int r0 = u * 2;
        int r1 = r0 + 1;
        int p0 = m->row_ptr[r0];
        int p1 = m->row_ptr[r1];
        for (int k = 0; k < d; k++) {
            int v = adj[base + k];
            int c0 = v * 2;
            int c1 = c0 + 1;
            m->col_idx[p0 + (k * 2)] = c0;
            m->col_idx[p0 + (k * 2) + 1] = c1;
            m->col_idx[p1 + (k * 2)] = c0;
            m->col_idx[p1 + (k * 2) + 1] = c1;
            if (v == u) {
                m->diag_pos[r0] = p0 + (k * 2);
                m->diag_pos[r1] = p1 + (k * 2) + 1;
            }
        }
    }

    free(deg);
    free(adj);
}

static int csr_find(const FemMesh *m, int row, int col) {
    int lo = m->row_ptr[row];
    int hi = m->row_ptr[row + 1] - 1;
    while (lo <= hi) {
        int mid = lo + ((hi - lo) / 2);
        int c = m->col_idx[mid];
        if (c == col) return mid;
        if (c < col) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

static void assemble_system(const FemMesh *m, int case_idx, double *val, double *rhs) {
    for (int i = 0; i < m->nnz; i++) val[i] = 0.0;
    for (int i = 0; i < N_DOFS; i++) rhs[i] = 0.0;

    double case_scale = 1.0 + (0.015 * (double)(case_idx % 12));
    double shear_load = -12.0 * (1.0 + (0.10 * (double)(case_idx % 8)));
    double axial_load = 4.5 * (double)((case_idx % 5) - 2);
    double top_load = -3.0 * (1.0 + (0.05 * (double)(case_idx % 6)));

    double nu = POISSON_NU;
    double denom_d = (1.0 + nu) * (1.0 - (2.0 * nu));
    double d11_unit = (1.0 - nu) / denom_d;
    double d12_unit = nu / denom_d;
    double d33_unit = (1.0 - (2.0 * nu)) / (2.0 * denom_d);

    for (int e = 0; e < N_TRIS; e++) {
        int n0 = m->tri_n0[e];
        int n1 = m->tri_n1[e];
        int n2 = m->tri_n2[e];

        double x0 = m->x[n0], y0 = m->y[n0];
        double x1 = m->x[n1], y1 = m->y[n1];
        double x2 = m->x[n2], y2 = m->y[n2];

        double two_a = ((x1 - x0) * (y2 - y0)) - ((x2 - x0) * (y1 - y0));
        double area = 0.5 * two_a;
        double inv_4a = THICKNESS / (4.0 * area);

        double b[3] = { y1 - y2, y2 - y0, y0 - y1 };
        double c[3] = { x2 - x1, x0 - x2, x1 - x0 };

        double ee = m->elem_e_base[e] * case_scale;
        double d11 = ee * d11_unit;
        double d12 = ee * d12_unit;
        double d33 = ee * d33_unit;

        int dofs[6] = {
            n0 * 2, (n0 * 2) + 1,
            n1 * 2, (n1 * 2) + 1,
            n2 * 2, (n2 * 2) + 1
        };

        /* Element stiffness K_e = (t / 4A) * B_tilde^T * D * B_tilde. */
        double bt0[6] = { b[0], 0.0, b[1], 0.0, b[2], 0.0 };
        double bt1[6] = { 0.0, c[0], 0.0, c[1], 0.0, c[2] };
        double bt2[6] = { c[0], b[0], c[1], b[1], c[2], b[2] };

        for (int i = 0; i < 6; i++) {
            double db0 = (d11 * bt0[i]) + (d12 * bt1[i]);
            double db1 = (d12 * bt0[i]) + (d11 * bt1[i]);
            double db2 = d33 * bt2[i];
            int row = dofs[i];
            for (int j = 0; j < 6; j++) {
                double ke_ij = inv_4a * (((bt0[j] * db0) + (bt1[j] * db1)) + (bt2[j] * db2));
                int pos = csr_find(m, row, dofs[j]);
                val[pos] = val[pos] + ke_ij;
            }
        }

        /* Consistent body force per CST triangle: (area * rho * g) / 3 on each y-DOF. */
        double fy_node = (area * BODY_RHO_G) / 3.0;
        rhs[(n0 * 2) + 1] = rhs[(n0 * 2) + 1] + fy_node;
        rhs[(n1 * 2) + 1] = rhs[(n1 * 2) + 1] + fy_node;
        rhs[(n2 * 2) + 1] = rhs[(n2 * 2) + 1] + fy_node;
    }

    /* Right-edge Neumann boundary tractions (ix = MESH_NX - 1). */
    for (int iy = 0; iy < (MESH_NY - 1); iy++) {
        int n0 = (iy * MESH_NX) + (MESH_NX - 1);
        int n1 = ((iy + 1) * MESH_NX) + (MESH_NX - 1);
        double ex = m->x[n1] - m->x[n0];
        double ey = m->y[n1] - m->y[n0];
        double seg_len = sqrt((ex * ex) + (ey * ey));
        double half_fx = 0.5 * (axial_load * seg_len);
        double half_fy = 0.5 * (shear_load * seg_len);
        rhs[n0 * 2] = rhs[n0 * 2] + half_fx;
        rhs[n1 * 2] = rhs[n1 * 2] + half_fx;
        rhs[(n0 * 2) + 1] = rhs[(n0 * 2) + 1] + half_fy;
        rhs[(n1 * 2) + 1] = rhs[(n1 * 2) + 1] + half_fy;
    }

    /* Top-edge Neumann normal load (iy = MESH_NY - 1). */
    for (int ix = 0; ix < (MESH_NX - 1); ix++) {
        int n0 = ((MESH_NY - 1) * MESH_NX) + ix;
        int n1 = n0 + 1;
        double ex = m->x[n1] - m->x[n0];
        double ey = m->y[n1] - m->y[n0];
        double seg_len = sqrt((ex * ex) + (ey * ey));
        double half_fy = 0.5 * (top_load * seg_len);
        rhs[(n0 * 2) + 1] = rhs[(n0 * 2) + 1] + half_fy;
        rhs[(n1 * 2) + 1] = rhs[(n1 * 2) + 1] + half_fy;
    }

    /* Symmetric Dirichlet clamping on left edge (ix = 0, u_x = u_y = 0). */
    for (int r = 0; r < N_DOFS; r++) {
        int node_r = r / 2;
        int start = m->row_ptr[r];
        int end = m->row_ptr[r + 1];
        if (m->fixed_node[node_r]) {
            for (int k = start; k < end; k++) {
                val[k] = 0.0;
            }
            val[m->diag_pos[r]] = 1.0;
            rhs[r] = 0.0;
        } else {
            for (int k = start; k < end; k++) {
                int col_node = m->col_idx[k] / 2;
                if (m->fixed_node[col_node]) {
                    val[k] = 0.0;
                }
            }
        }
    }
}

static void spmv(const FemMesh *m, const double *val, const double *x, double *y) {
    for (int r = 0; r < N_DOFS; r++) {
        int start = m->row_ptr[r];
        int end = m->row_ptr[r + 1];
        double acc = 0.0;
        for (int k = start; k < end; k++) {
            acc = acc + (val[k] * x[m->col_idx[k]]);
        }
        y[r] = acc;
    }
}

static int solve_jacobi_pcg(
    const FemMesh *m,
    const double *val,
    const double *rhs,
    double *u,
    double *r_vec,
    double *z_vec,
    double *p_vec,
    double *ap_vec,
    double *inv_d
) {
    double rhs_norm2 = 0.0;
    double rz = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        u[i] = 0.0;
        double ri = rhs[i];
        r_vec[i] = ri;
        rhs_norm2 = rhs_norm2 + (ri * ri);
        double d = val[m->diag_pos[i]];
        double id = (d > 0.0) ? (1.0 / d) : 1.0;
        inv_d[i] = id;
        double zi = id * ri;
        z_vec[i] = zi;
        p_vec[i] = zi;
        rz = rz + (ri * zi);
    }

    double tol2 = CG_TOL2 * rhs_norm2;
    int iters = 0;
    for (int it = 0; it < MAX_CG_ITERS; it++) {
        spmv(m, val, p_vec, ap_vec);
        double pap = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            pap = pap + (p_vec[i] * ap_vec[i]);
        }
        if (pap <= 1.0e-30) break;
        double alpha = rz / pap;

        double r_norm2 = 0.0;
        double rz_new = 0.0;
        for (int i = 0; i < N_DOFS; i++) {
            u[i] = u[i] + (alpha * p_vec[i]);
            double ri = r_vec[i] - (alpha * ap_vec[i]);
            r_vec[i] = ri;
            r_norm2 = r_norm2 + (ri * ri);
            double zi = inv_d[i] * ri;
            z_vec[i] = zi;
            rz_new = rz_new + (ri * zi);
        }
        iters = it + 1;
        if (r_norm2 <= tol2) break;
        double beta = rz_new / rz;
        for (int i = 0; i < N_DOFS; i++) {
            p_vec[i] = z_vec[i] + (beta * p_vec[i]);
        }
        rz = rz_new;
    }
    return iters;
}

typedef struct {
    int64_t total_iters;
    double total_energy;
    double max_disp;
    double max_vm;
    double max_res;
    uint64_t fnv;
} CaseSummary;

static void postprocess_case(
    const FemMesh *m,
    int case_idx,
    const double *val,
    const double *rhs,
    const double *u,
    double *ku,
    int iters,
    CaseSummary *sum
) {
    spmv(m, val, u, ku);
    double energy = 0.0;
    double res2 = 0.0;
    for (int i = 0; i < N_DOFS; i++) {
        energy = energy + (0.5 * (u[i] * rhs[i]));
        double diff = rhs[i] - ku[i];
        res2 = res2 + (diff * diff);
    }
    double res = sqrt(res2);

    double max_d2 = 0.0;
    for (int i = 0; i < N_NODES; i++) {
        double ux = u[i * 2];
        double uy = u[(i * 2) + 1];
        double d2 = (ux * ux) + (uy * uy);
        if (d2 > max_d2) max_d2 = d2;
    }
    double max_d = sqrt(max_d2);

    double case_scale = 1.0 + (0.015 * (double)(case_idx % 12));
    double nu = POISSON_NU;
    double denom_d = (1.0 + nu) * (1.0 - (2.0 * nu));
    double d11_unit = (1.0 - nu) / denom_d;
    double d12_unit = nu / denom_d;
    double d33_unit = (1.0 - (2.0 * nu)) / (2.0 * denom_d);

    double max_vm = 0.0;
    uint64_t h = fnv64_i64(sum->fnv, (int64_t)iters);
    for (int i = 0; i < N_DOFS; i++) {
        h = fnv64_i64(h, round_i64(u[i] * 1.0e9));
    }

    for (int e = 0; e < N_TRIS; e++) {
        int n0 = m->tri_n0[e];
        int n1 = m->tri_n1[e];
        int n2 = m->tri_n2[e];

        double x0 = m->x[n0], y0 = m->y[n0];
        double x1 = m->x[n1], y1 = m->y[n1];
        double x2 = m->x[n2], y2 = m->y[n2];
        double two_a = ((x1 - x0) * (y2 - y0)) - ((x2 - x0) * (y1 - y0));
        double inv_2a = 1.0 / two_a;

        double b0 = y1 - y2, b1 = y2 - y0, b2 = y0 - y1;
        double c0 = x2 - x1, c1 = x0 - x2, c2 = x1 - x0;

        double ux0 = u[n0 * 2], uy0 = u[(n0 * 2) + 1];
        double ux1 = u[n1 * 2], uy1 = u[(n1 * 2) + 1];
        double ux2 = u[n2 * 2], uy2 = u[(n2 * 2) + 1];

        double exx = inv_2a * (((b0 * ux0) + (b1 * ux1)) + (b2 * ux2));
        double eyy = inv_2a * (((c0 * uy0) + (c1 * uy1)) + (c2 * uy2));
        double gxy = inv_2a *
            (((((c0 * ux0) + (b0 * uy0)) + ((c1 * ux1) + (b1 * uy1))) + (c2 * ux2)) + (b2 * uy2));

        double ee = m->elem_e_base[e] * case_scale;
        double sxx = (ee * d11_unit * exx) + (ee * d12_unit * eyy);
        double syy = (ee * d12_unit * exx) + (ee * d11_unit * eyy);
        double txy = (ee * d33_unit) * gxy;
        double szz = nu * (sxx + syy);

        double s_sum = sxx + syy;
        double vm2 = (((((sxx * sxx) - (sxx * syy)) + (syy * syy)) + (3.0 * (txy * txy))) + (szz * szz))
            - (szz * s_sum);
        double vm = (vm2 > 0.0) ? sqrt(vm2) : 0.0;
        if (vm > max_vm) max_vm = vm;
        h = fnv64_i64(h, round_i64(vm * 1.0e4));
    }

    sum->total_iters += (int64_t)iters;
    sum->total_energy = sum->total_energy + energy;
    if (max_d > sum->max_disp) sum->max_disp = max_d;
    if (max_vm > sum->max_vm) sum->max_vm = max_vm;
    if (res > sum->max_res) sum->max_res = res;
    sum->fnv = h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_cases = scale * BASE_CASES;

    FemMesh *m = (FemMesh *)calloc(1, sizeof(FemMesh));
    build_mesh(m);
    build_csr_graph(m);

    double *val = (double *)malloc((size_t)m->nnz * sizeof(double));
    double *rhs = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *u = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *r_vec = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *z_vec = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *p_vec = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *ap_vec = (double *)malloc((size_t)N_DOFS * sizeof(double));
    double *inv_d = (double *)malloc((size_t)N_DOFS * sizeof(double));

    CaseSummary sum;
    sum.total_iters = 0;
    sum.total_energy = 0.0;
    sum.max_disp = 0.0;
    sum.max_vm = 0.0;
    sum.max_res = 0.0;
    sum.fnv = FNV64_OFFSET;

    for (int64_t c = 0; c < total_cases; c++) {
        assemble_system(m, (int)c, val, rhs);
        int iters = solve_jacobi_pcg(m, val, rhs, u, r_vec, z_vec, p_vec, ap_vec, inv_d);
        postprocess_case(m, (int)c, val, rhs, u, ap_vec, iters, &sum);
    }

    printf("sim_fem_2d_elasticity scale=%lld nodes=%d tris=%d dofs=%d nnz=%d cases=%lld\n",
           (long long)scale, N_NODES, N_TRIS, N_DOFS, m->nnz, (long long)total_cases);
    printf("result iters=%lld energy_e6=%lld max_disp_e9=%lld max_vm_e4=%lld res_e12=%lld fnv64=%016llx\n",
           (long long)sum.total_iters,
           (long long)round_i64(sum.total_energy * 1.0e6),
           (long long)round_i64(sum.max_disp * 1.0e9),
           (long long)round_i64(sum.max_vm * 1.0e4),
           (long long)round_i64(sum.max_res * 1.0e12),
           (unsigned long long)sum.fnv);

    int ok = (sum.total_iters > 0 && sum.max_res < 1.0e-5) ? 0 : 1;

    free(inv_d);
    free(ap_vec);
    free(p_vec);
    free(z_vec);
    free(r_vec);
    free(u);
    free(rhs);
    free(val);
    free(m->col_idx);
    free(m);
    return ok;
}
