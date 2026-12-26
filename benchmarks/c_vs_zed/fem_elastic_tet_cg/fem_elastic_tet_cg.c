/* 3D Tetrahedral Neo-Hookean FEM Sparse CSR Stiffness Assembly + Jacobi-PCG Solver (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 10
#define GRID_NY 7
#define GRID_NZ 7
#define N_NODES (GRID_NX * GRID_NY * GRID_NZ)
#define N_DOF (N_NODES * 3)
#define N_CELLS ((GRID_NX - 1) * (GRID_NY - 1) * (GRID_NZ - 1))
#define N_TETS (N_CELLS * 5)
#define MAX_DEG 32
#define BASE_STEPS 4
#define NEWTON_ITERS 2
#define MAX_CG_ITERS 240
#define LCG_MASK 2147483647LL
#define U32_MASK 4294967295ULL

static const double HX = 0.20;
static const double HY = 0.20;
static const double HZ = 0.20;
static const double CG_REL_TOL2 = 1.0e-14;
static const double PAP_EPS = 1.0e-30;
static const double CONV_TOL = 1.0e-6;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t ri64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        uint64_t x = lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out = { (uint32_t)hi, (uint32_t)lo };
    return out;
}

static int nid(int ix, int iy, int iz) {
    return (ix * GRID_NY + iy) * GRID_NZ + iz;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static void adj_insert(int *adj, int *deg, int u, int v) {
    int base = u * MAX_DEG;
    int d = deg[u];
    int pos = 0;
    while (pos < d && adj[base + pos] < v) {
        pos++;
    }
    if (pos < d && adj[base + pos] == v) return;
    if (d >= MAX_DEG) return;
    for (int k = d; k > pos; k--) {
        adj[base + k] = adj[base + k - 1];
    }
    adj[base + pos] = v;
    deg[u] = d + 1;
}

static int adj_find(const int *adj, const int *deg, int u, int v) {
    int base = u * MAX_DEG;
    int d = deg[u];
    for (int k = 0; k < d; k++) {
        if (adj[base + k] == v) return k;
    }
    return 0;
}

static double det3(const double m[9]) {
    return m[0] * (m[4] * m[8] - m[5] * m[7])
         - m[1] * (m[3] * m[8] - m[5] * m[6])
         + m[2] * (m[3] * m[7] - m[4] * m[6]);
}

static void inv3_t(const double m[9], double inv_det, double out[9]) {
    /* Computes m^{-T} = cof(m) / det(m), row-major. */
    out[0] = (m[4] * m[8] - m[5] * m[7]) * inv_det;
    out[1] = (m[5] * m[6] - m[3] * m[8]) * inv_det;
    out[2] = (m[3] * m[7] - m[4] * m[6]) * inv_det;
    out[3] = (m[2] * m[7] - m[1] * m[8]) * inv_det;
    out[4] = (m[0] * m[8] - m[2] * m[6]) * inv_det;
    out[5] = (m[1] * m[6] - m[0] * m[7]) * inv_det;
    out[6] = (m[1] * m[5] - m[2] * m[4]) * inv_det;
    out[7] = (m[2] * m[3] - m[0] * m[5]) * inv_det;
    out[8] = (m[0] * m[4] - m[1] * m[3]) * inv_det;
}

typedef struct {
    double pos[N_NODES * 3];
    int fixed[N_NODES];
    int tets[N_TETS * 4];
    double vol[N_TETS];
    double dn[N_TETS * 12];
    double mu[N_TETS];
    double lam[N_TETS];
    double node_vol[N_NODES];
    int row_ptr[N_DOF + 1];
    int *col_idx;
    int diag_pos[N_DOF];
    int tet_blk[N_TETS * 16];
    int nnz;
} Mesh;

static void build_mesh(Mesh *ms) {
    int64_t seed = 13374242LL;
    for (int ix = 0; ix < GRID_NX; ix++) {
        for (int iy = 0; iy < GRID_NY; iy++) {
            for (int iz = 0; iz < GRID_NZ; iz++) {
                int u = nid(ix, iy, iz);
                double x = (double)ix * HX;
                double y = (double)iy * HY;
                double z = (double)iz * HZ;
                if (ix > 0 && ix < GRID_NX - 1 && iy > 0 && iy < GRID_NY - 1 &&
                    iz > 0 && iz < GRID_NZ - 1) {
                    seed = lcg_next(seed);
                    double rx = ((double)seed / 2147483647.0 - 0.5) * 0.16 * HX;
                    seed = lcg_next(seed);
                    double ry = ((double)seed / 2147483647.0 - 0.5) * 0.16 * HY;
                    seed = lcg_next(seed);
                    double rz = ((double)seed / 2147483647.0 - 0.5) * 0.16 * HZ;
                    x += rx;
                    y += ry;
                    z += rz;
                }
                ms->pos[u * 3 + 0] = x;
                ms->pos[u * 3 + 1] = y;
                ms->pos[u * 3 + 2] = z;
                ms->fixed[u] = (ix == 0 || ix == GRID_NX - 1) ? 1 : 0;
                ms->node_vol[u] = 0.0;
            }
        }
    }

    int te = 0;
    for (int ix = 0; ix < GRID_NX - 1; ix++) {
        for (int iy = 0; iy < GRID_NY - 1; iy++) {
            for (int iz = 0; iz < GRID_NZ - 1; iz++) {
                int c000 = nid(ix, iy, iz);
                int c100 = nid(ix + 1, iy, iz);
                int c010 = nid(ix, iy + 1, iz);
                int c110 = nid(ix + 1, iy + 1, iz);
                int c001 = nid(ix, iy, iz + 1);
                int c101 = nid(ix + 1, iy, iz + 1);
                int c011 = nid(ix, iy + 1, iz + 1);
                int c111 = nid(ix + 1, iy + 1, iz + 1);
                int t5[20];
                if (((ix + iy + iz) & 1) == 0) {
                    t5[0] = c000; t5[1] = c100; t5[2] = c110; t5[3] = c101;
                    t5[4] = c000; t5[5] = c110; t5[6] = c010; t5[7] = c011;
                    t5[8] = c000; t5[9] = c001; t5[10] = c101; t5[11] = c011;
                    t5[12] = c111; t5[13] = c101; t5[14] = c011; t5[15] = c110;
                    t5[16] = c000; t5[17] = c101; t5[18] = c110; t5[19] = c011;
                } else {
                    t5[0] = c000; t5[1] = c100; t5[2] = c010; t5[3] = c001;
                    t5[4] = c110; t5[5] = c010; t5[6] = c100; t5[7] = c111;
                    t5[8] = c101; t5[9] = c100; t5[10] = c001; t5[11] = c111;
                    t5[12] = c011; t5[13] = c001; t5[14] = c010; t5[15] = c111;
                    t5[16] = c100; t5[17] = c010; t5[18] = c001; t5[19] = c111;
                }
                for (int k = 0; k < 5; k++) {
                    ms->tets[te * 4 + 0] = t5[k * 4 + 0];
                    ms->tets[te * 4 + 1] = t5[k * 4 + 1];
                    ms->tets[te * 4 + 2] = t5[k * 4 + 2];
                    ms->tets[te * 4 + 3] = t5[k * 4 + 3];
                    te++;
                }
            }
        }
    }

    int *adj = (int *)calloc((size_t)(N_NODES * MAX_DEG), sizeof(int));
    int *deg = (int *)calloc((size_t)N_NODES, sizeof(int));
    for (int e = 0; e < N_TETS; e++) {
        int v0 = ms->tets[e * 4 + 0];
        int v1 = ms->tets[e * 4 + 1];
        int v2 = ms->tets[e * 4 + 2];
        int v3 = ms->tets[e * 4 + 3];
        double x0 = ms->pos[v0 * 3 + 0], y0 = ms->pos[v0 * 3 + 1], z0 = ms->pos[v0 * 3 + 2];
        double dm[9];
        dm[0] = ms->pos[v1 * 3 + 0] - x0; dm[1] = ms->pos[v2 * 3 + 0] - x0; dm[2] = ms->pos[v3 * 3 + 0] - x0;
        dm[3] = ms->pos[v1 * 3 + 1] - y0; dm[4] = ms->pos[v2 * 3 + 1] - y0; dm[5] = ms->pos[v3 * 3 + 1] - y0;
        dm[6] = ms->pos[v1 * 3 + 2] - z0; dm[7] = ms->pos[v2 * 3 + 2] - z0; dm[8] = ms->pos[v3 * 3 + 2] - z0;
        double d = det3(dm);
        double v_elem = d / 6.0;
        ms->vol[e] = v_elem;
        double qv = v_elem * 0.25;
        ms->node_vol[v0] += qv;
        ms->node_vol[v1] += qv;
        ms->node_vol[v2] += qv;
        ms->node_vol[v3] += qv;

        double dm_it[9];
        inv3_t(dm, 1.0 / d, dm_it);
        double dn1x = dm_it[0], dn1y = dm_it[3], dn1z = dm_it[6];
        double dn2x = dm_it[1], dn2y = dm_it[4], dn2z = dm_it[7];
        double dn3x = dm_it[2], dn3y = dm_it[5], dn3z = dm_it[8];
        double dn0x = 0.0 - (dn1x + dn2x + dn3x);
        double dn0y = 0.0 - (dn1y + dn2y + dn3y);
        double dn0z = 0.0 - (dn1z + dn2z + dn3z);
        int db = e * 12;
        ms->dn[db + 0] = dn0x; ms->dn[db + 1] = dn0y; ms->dn[db + 2] = dn0z;
        ms->dn[db + 3] = dn1x; ms->dn[db + 4] = dn1y; ms->dn[db + 5] = dn1z;
        ms->dn[db + 6] = dn2x; ms->dn[db + 7] = dn2y; ms->dn[db + 8] = dn2z;
        ms->dn[db + 9] = dn3x; ms->dn[db + 10] = dn3y; ms->dn[db + 11] = dn3z;

        seed = lcg_next(seed);
        double young = 1000.0 + 400.0 * ((double)seed / 2147483647.0);
        seed = lcg_next(seed);
        double nu = 0.25 + 0.12 * ((double)seed / 2147483647.0);
        ms->mu[e] = young / (2.0 * (1.0 + nu));
        ms->lam[e] = (young * nu) / ((1.0 + nu) * (1.0 - 2.0 * nu));

        int vs[4] = { v0, v1, v2, v3 };
        for (int a = 0; a < 4; a++) {
            for (int b = 0; b < 4; b++) {
                adj_insert(adj, deg, vs[a], vs[b]);
            }
        }
    }

    int nnz = 0;
    for (int u = 0; u < N_NODES; u++) {
        int d = deg[u];
        for (int i = 0; i < 3; i++) {
            ms->row_ptr[u * 3 + i] = nnz;
            nnz += d * 3;
        }
    }
    ms->row_ptr[N_DOF] = nnz;
    ms->nnz = nnz;
    ms->col_idx = (int *)calloc((size_t)nnz, sizeof(int));

    for (int u = 0; u < N_NODES; u++) {
        int d = deg[u];
        int base = u * MAX_DEG;
        for (int i = 0; i < 3; i++) {
            int rp = ms->row_ptr[u * 3 + i];
            for (int k = 0; k < d; k++) {
                int v = adj[base + k];
                ms->col_idx[rp + k * 3 + 0] = v * 3 + 0;
                ms->col_idx[rp + k * 3 + 1] = v * 3 + 1;
                ms->col_idx[rp + k * 3 + 2] = v * 3 + 2;
                if (v == u) {
                    ms->diag_pos[u * 3 + i] = rp + k * 3 + i;
                }
            }
        }
    }

    for (int e = 0; e < N_TETS; e++) {
        for (int a = 0; a < 4; a++) {
            int va = ms->tets[e * 4 + a];
            for (int b = 0; b < 4; b++) {
                int vb = ms->tets[e * 4 + b];
                ms->tet_blk[e * 16 + a * 4 + b] = adj_find(adj, deg, va, vb);
            }
        }
    }

    free(adj);
    free(deg);
}

static void assemble_neohookean(
    const Mesh *ms,
    const double *u,
    double *vals,
    double *f_int
) {
    for (int k = 0; k < ms->nnz; k++) vals[k] = 0.0;
    for (int i = 0; i < N_DOF; i++) f_int[i] = 0.0;

    for (int e = 0; e < N_TETS; e++) {
        int v0 = ms->tets[e * 4 + 0];
        int v1 = ms->tets[e * 4 + 1];
        int v2 = ms->tets[e * 4 + 2];
        int v3 = ms->tets[e * 4 + 3];
        int vs[4] = { v0, v1, v2, v3 };
        double v_elem = ms->vol[e];
        double mu = ms->mu[e];
        double lam = ms->lam[e];
        int db = e * 12;

        double f[9] = { 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0 };
        for (int a = 0; a < 4; a++) {
            int va = vs[a] * 3;
            double ux = u[va + 0], uy = u[va + 1], uz = u[va + 2];
            double g0 = ms->dn[db + a * 3 + 0];
            double g1 = ms->dn[db + a * 3 + 1];
            double g2 = ms->dn[db + a * 3 + 2];
            f[0] += ux * g0; f[1] += ux * g1; f[2] += ux * g2;
            f[3] += uy * g0; f[4] += uy * g1; f[5] += uy * g2;
            f[6] += uz * g0; f[7] += uz * g1; f[8] += uz * g2;
        }

        double j_det = det3(f);
        double g[9];
        inv3_t(f, 1.0 / j_det, g);

        double j_term = lam * (j_det - 1.0) * j_det;
        double p[9];
        for (int k = 0; k < 9; k++) {
            p[k] = mu * (f[k] - g[k]) + j_term * g[k];
        }

        double w[12];
        for (int a = 0; a < 4; a++) {
            double g0 = ms->dn[db + a * 3 + 0];
            double g1 = ms->dn[db + a * 3 + 1];
            double g2 = ms->dn[db + a * 3 + 2];
            int va = vs[a] * 3;
            f_int[va + 0] += v_elem * (p[0] * g0 + p[1] * g1 + p[2] * g2);
            f_int[va + 1] += v_elem * (p[3] * g0 + p[4] * g1 + p[5] * g2);
            f_int[va + 2] += v_elem * (p[6] * g0 + p[7] * g1 + p[8] * g2);
            w[a * 3 + 0] = g[0] * g0 + g[1] * g1 + g[2] * g2;
            w[a * 3 + 1] = g[3] * g0 + g[4] * g1 + g[5] * g2;
            w[a * 3 + 2] = g[6] * g0 + g[7] * g1 + g[8] * g2;
        }

        double c1 = mu - lam * j_det * (j_det - 1.0);
        double c2 = lam * j_det * (2.0 * j_det - 1.0);
        for (int a = 0; a < 4; a++) {
            int va = vs[a];
            double ax = ms->dn[db + a * 3 + 0];
            double ay = ms->dn[db + a * 3 + 1];
            double az = ms->dn[db + a * 3 + 2];
            double wax = w[a * 3 + 0], way = w[a * 3 + 1], waz = w[a * 3 + 2];
            for (int b = 0; b < 4; b++) {
                int slot = ms->tet_blk[e * 16 + a * 4 + b] * 3;
                double bx = ms->dn[db + b * 3 + 0];
                double by = ms->dn[db + b * 3 + 1];
                double bz = ms->dn[db + b * 3 + 2];
                double wbx = w[b * 3 + 0], wby = w[b * 3 + 1], wbz = w[b * 3 + 2];
                double mu_s = mu * (ax * bx + ay * by + az * bz);

                int r0 = ms->row_ptr[va * 3 + 0] + slot;
                vals[r0 + 0] += v_elem * (mu_s + c1 * wbx * wax + c2 * wax * wbx);
                vals[r0 + 1] += v_elem * (c1 * wbx * way + c2 * wax * wby);
                vals[r0 + 2] += v_elem * (c1 * wbx * waz + c2 * wax * wbz);

                int r1 = ms->row_ptr[va * 3 + 1] + slot;
                vals[r1 + 0] += v_elem * (c1 * wby * wax + c2 * way * wbx);
                vals[r1 + 1] += v_elem * (mu_s + c1 * wby * way + c2 * way * wby);
                vals[r1 + 2] += v_elem * (c1 * wby * waz + c2 * way * wbz);

                int r2 = ms->row_ptr[va * 3 + 2] + slot;
                vals[r2 + 0] += v_elem * (c1 * wbz * wax + c2 * waz * wbx);
                vals[r2 + 1] += v_elem * (c1 * wbz * way + c2 * waz * wby);
                vals[r2 + 2] += v_elem * (mu_s + c1 * wbz * waz + c2 * waz * wbz);
            }
        }
    }
}

static void apply_dirichlet_and_diag(
    const Mesh *ms,
    double *vals,
    double *rhs,
    double *inv_diag
) {
    for (int r = 0; r < N_DOF; r++) {
        int rs = ms->row_ptr[r];
        int re = ms->row_ptr[r + 1];
        if (ms->fixed[r / 3]) {
            for (int k = rs; k < re; k++) {
                vals[k] = (ms->col_idx[k] == r) ? 1.0 : 0.0;
            }
            rhs[r] = 0.0;
            inv_diag[r] = 1.0;
        } else {
            for (int k = rs; k < re; k++) {
                if (ms->fixed[ms->col_idx[k] / 3]) {
                    vals[k] = 0.0;
                }
            }
            double d = vals[ms->diag_pos[r]];
            inv_diag[r] = (d > 1.0e-18 || d < -1.0e-18) ? (1.0 / d) : 1.0;
        }
    }
}

static void spmv(const Mesh *ms, const double *vals, const double *x, double *y) {
    for (int r = 0; r < N_DOF; r++) {
        int rs = ms->row_ptr[r];
        int re = ms->row_ptr[r + 1];
        double acc = 0.0;
        for (int k = rs; k < re; k++) {
            acc += vals[k] * x[ms->col_idx[k]];
        }
        y[r] = acc;
    }
}

static int solve_jacobi_cg(
    const Mesh *ms,
    const double *vals,
    const double *inv_diag,
    const double *rhs,
    double *du,
    double *r_vec,
    double *z_vec,
    double *p_vec,
    double *ap_vec,
    int *out_spmv
) {
    double rr0 = 0.0;
    double rz = 0.0;
    for (int i = 0; i < N_DOF; i++) {
        du[i] = 0.0;
        double ri = rhs[i];
        r_vec[i] = ri;
        double zi = inv_diag[i] * ri;
        z_vec[i] = zi;
        p_vec[i] = zi;
        rr0 += ri * ri;
        rz += ri * zi;
    }
    int iters = 0;
    int spmv_cnt = 0;
    double tol2 = CG_REL_TOL2 * rr0;
    if (rr0 > PAP_EPS) {
        for (int it = 0; it < MAX_CG_ITERS; it++) {
            spmv(ms, vals, p_vec, ap_vec);
            spmv_cnt++;
            double pap = 0.0;
            for (int i = 0; i < N_DOF; i++) {
                pap += p_vec[i] * ap_vec[i];
            }
            if (pap <= PAP_EPS) break;
            double alpha = rz / pap;
            double rr_new = 0.0;
            double rz_new = 0.0;
            for (int i = 0; i < N_DOF; i++) {
                du[i] += alpha * p_vec[i];
                double rn = r_vec[i] - alpha * ap_vec[i];
                r_vec[i] = rn;
                double zn = inv_diag[i] * rn;
                z_vec[i] = zn;
                rr_new += rn * rn;
                rz_new += rn * zn;
            }
            iters++;
            if (rr_new <= tol2) break;
            double beta = rz_new / rz;
            for (int i = 0; i < N_DOF; i++) {
                p_vec[i] = z_vec[i] + beta * p_vec[i];
            }
            rz = rz_new;
        }
    }
    *out_spmv = spmv_cnt;
    return iters;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    Mesh *ms = (Mesh *)calloc(1, sizeof(Mesh));
    build_mesh(ms);

    double *vals = (double *)calloc((size_t)ms->nnz, sizeof(double));
    double *u = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *f_ext = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *f_int = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *rhs = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *inv_diag = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *du = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *r_vec = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *z_vec = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *p_vec = (double *)calloc((size_t)N_DOF, sizeof(double));
    double *ap_vec = (double *)calloc((size_t)N_DOF, sizeof(double));

    int n_steps = BASE_STEPS * scale;
    int total_solves = n_steps * NEWTON_ITERS;
    int64_t total_iters = 0;
    int64_t total_spmv = 0;
    int converged = 0;
    double res_l2_sum = 0.0;
    double max_rel_res = 0.0;
    double energy_sum = 0.0;
    double max_mid_uy = 0.0;
    Hash64 h = { 3421674724U, 2216829733U };

    for (int s = 0; s < n_steps; s++) {
        int phase = (s - (s / 8) * 8) + 1;
        if (phase == 1) {
            for (int i = 0; i < N_DOF; i++) u[i] = 0.0;
        }
        double lfac = 0.08 * (double)phase;
        for (int n = 0; n < N_NODES; n++) {
            int ix = n / (GRID_NY * GRID_NZ);
            double y = ms->pos[n * 3 + 1];
            double nv = ms->node_vol[n];
            f_ext[n * 3 + 0] = 0.0;
            double fy = -6.0 * lfac * nv;
            double fz = 0.0;
            if (ix == 4 || ix == 5) {
                fy += -0.45 * lfac;
                fz += 0.18 * lfac * (y - 0.6);
            }
            f_ext[n * 3 + 1] = fy;
            f_ext[n * 3 + 2] = fz;
        }

        for (int nit = 0; nit < NEWTON_ITERS; nit++) {
            assemble_neohookean(ms, u, vals, f_int);
            for (int i = 0; i < N_DOF; i++) {
                rhs[i] = f_ext[i] - f_int[i];
            }
            apply_dirichlet_and_diag(ms, vals, rhs, inv_diag);
            int spmv_cnt = 0;
            int iters = solve_jacobi_cg(ms, vals, inv_diag, rhs, du, r_vec, z_vec, p_vec, ap_vec, &spmv_cnt);
            for (int i = 0; i < N_DOF; i++) {
                u[i] += du[i];
            }
            spmv(ms, vals, du, ap_vec);
            double res2 = 0.0;
            double rhs2 = 0.0;
            double eng = 0.0;
            for (int i = 0; i < N_DOF; i++) {
                double diff = rhs[i] - ap_vec[i];
                res2 += diff * diff;
                rhs2 += rhs[i] * rhs[i];
                eng += du[i] * ap_vec[i];
            }
            double res_l2 = sqrt(res2);
            double rhs_l2 = sqrt(rhs2);
            double rel_res = (rhs_l2 > 0.0) ? (res_l2 / rhs_l2) : 0.0;
            if (rel_res > max_rel_res) max_rel_res = rel_res;
            if (rel_res < CONV_TOL) converged++;
            res_l2_sum += res_l2;
            energy_sum += 0.5 * eng;
            total_iters += iters;
            total_spmv += spmv_cnt + 1;

            h = fnv64_step(h, (int64_t)iters);
            h = fnv64_step(h, ri64(eng * 1000000.0));
            for (int i = 0; i < N_DOF; i += 7) {
                h = fnv64_step(h, ri64(u[i] * 100000000.0));
            }
        }
        for (int iy = 0; iy < GRID_NY; iy++) {
            for (int iz = 0; iz < GRID_NZ; iz++) {
                int tn = nid(4, iy, iz);
                double uy = 0.0 - u[tn * 3 + 1];
                if (uy > max_mid_uy) max_mid_uy = uy;
            }
        }
    }

    printf("fem_elastic_tet_cg scale=%d nodes=%d dofs=%d tets=%d nnz=%d steps=%d solves=%d\n",
           scale, N_NODES, N_DOF, N_TETS, ms->nnz, n_steps, total_solves);
    printf("solver total_iters=%lld total_spmv=%lld converged=%d/%d\n",
           (long long)total_iters, (long long)total_spmv, converged, total_solves);
    printf("result energy_e6=%lld res_l2_e9=%lld max_rel_e9=%lld max_mid_uy_e6=%lld fnv64=%08x%08x\n",
           (long long)ri64(energy_sum * 1000000.0),
           (long long)ri64(res_l2_sum * 1000000000.0),
           (long long)ri64(max_rel_res * 1000000000.0),
           (long long)ri64(max_mid_uy * 1000000.0),
           h.hi, h.lo);

    free(ms->col_idx);
    free(ms);
    free(vals);
    free(u);
    free(f_ext);
    free(f_int);
    free(rhs);
    free(inv_diag);
    free(du);
    free(r_vec);
    free(z_vec);
    free(p_vec);
    free(ap_vec);
    return (converged == total_solves) ? 0 : 1;
}
