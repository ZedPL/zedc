/* Deterministic 2D Q4 Isoparametric FEM Stiffness Assembly + Jacobi PCG Benchmark (C99).
 *
 * Solves `scale * 8` Cook's membrane plane-stress linear elasticity cases on a 24x16 Q4 mesh
 * (384 elements, 425 nodes, 850 DOFs, 14,308 CSR nonzeros) using 2x2 Gauss quadrature,
 * symmetric Dirichlet boundary elimination, Jacobi-preconditioned Conjugate Gradient (PCG),
 * element-center von Mises stress post-processing, and 64-bit FNV-1a verification.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NX = 24,
    NY = 16,
    NX1 = 25,
    NY1 = 17,
    N_NODES = NX1 * NY1,
    N_ELEMS = NX * NY,
    N_DOF = 2 * N_NODES,
    CASES_PER_SCALE = 8,
    MAX_PCG_ITERS = 600
};

static const double GP = 0.57735026918962576451;
static const double PCG_TOL = 1.0e-10;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv_fold_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= FNV_PRIME;
    }
    return h;
}

static void fmt_fixed6(double v, char *buf, size_t cap) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(buf, cap, "0.000000");
        return;
    }
    int neg = q < 0;
    uint64_t aq = neg ? (uint64_t)(-(q + 1)) + 1ULL : (uint64_t)q;
    snprintf(buf, cap, "%s%llu.%06llu",
             neg ? "-" : "",
             (unsigned long long)(aq / 1000000ULL),
             (unsigned long long)(aq % 1000000ULL));
}

static void fmt_u64_hex(uint64_t v, char *buf) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; ++i) {
        buf[i] = HEX[(v >> (60 - i * 4)) & 0xfU];
    }
    buf[16] = '\0';
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int d = (int)(unsigned char)s[i] - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return (acc > 0) ? (int)acc : def_val;
}

static int build_csr(int *row_ptr, int *col_idx) {
    int pos = 0;
    for (int r = 0; r < N_DOF; ++r) {
        row_ptr[r] = pos;
        int rn = r / 2;
        int rx = rn % NX1;
        int ry = rn / NX1;
        int x_lo = (rx > 0) ? (rx - 1) : 0;
        int x_hi = (rx < NX) ? (rx + 1) : NX;
        int y_lo = (ry > 0) ? (ry - 1) : 0;
        int y_hi = (ry < NY) ? (ry + 1) : NY;
        for (int jy = y_lo; jy <= y_hi; ++jy) {
            for (int jx = x_lo; jx <= x_hi; ++jx) {
                int nb = jy * NX1 + jx;
                col_idx[pos++] = 2 * nb;
                col_idx[pos++] = 2 * nb + 1;
            }
        }
    }
    row_ptr[N_DOF] = pos;
    return pos;
}

static int csr_pos(const int *row_ptr, int row_dof, int col_dof) {
    int rn = row_dof / 2;
    int rx = rn % NX1;
    int ry = rn / NX1;
    int cn = col_dof / 2;
    int cx = cn % NX1;
    int cy = cn / NX1;
    int x_lo = (rx > 0) ? (rx - 1) : 0;
    int x_hi = (rx < NX) ? (rx + 1) : NX;
    int y_lo = (ry > 0) ? (ry - 1) : 0;
    int wx = x_hi - x_lo + 1;
    int slot = 2 * ((cy - y_lo) * wx + (cx - x_lo)) + (col_dof & 1);
    return row_ptr[row_dof] + slot;
}

static void build_mesh(double skew, double *nx_pos, double *ny_pos) {
    for (int iy = 0; iy < NY1; ++iy) {
        double v = (double)iy / (double)NY;
        for (int ix = 0; ix < NX1; ++ix) {
            double u = (double)ix / (double)NX;
            double x = 48.0 * u;
            double y_bot = skew * u;
            double y_top = 44.0 + (skew - 28.0) * u;
            double camber = 1.2 * u * (1.0 - u) * (2.0 * v - 1.0);
            int nid = iy * NX1 + ix;
            nx_pos[nid] = x;
            ny_pos[nid] = y_bot + (y_top - y_bot) * v + camber;
        }
    }
}

static void q4_phys_derivs(double xi, double eta,
                           const double ex[4], const double ey[4],
                           double bx[4], double by[4], double *det_out) {
    double om_xi = 1.0 - xi;
    double op_xi = 1.0 + xi;
    double om_et = 1.0 - eta;
    double op_et = 1.0 + eta;
    double dxi[4] = {-0.25 * om_et, 0.25 * om_et, 0.25 * op_et, -0.25 * op_et};
    double det_n[4] = {-0.25 * om_xi, -0.25 * op_xi, 0.25 * op_xi, 0.25 * om_xi};
    double j00 = dxi[0] * ex[0] + dxi[1] * ex[1] + dxi[2] * ex[2] + dxi[3] * ex[3];
    double j01 = dxi[0] * ey[0] + dxi[1] * ey[1] + dxi[2] * ey[2] + dxi[3] * ey[3];
    double j10 = det_n[0] * ex[0] + det_n[1] * ex[1] + det_n[2] * ex[2] + det_n[3] * ex[3];
    double j11 = det_n[0] * ey[0] + det_n[1] * ey[1] + det_n[2] * ey[2] + det_n[3] * ey[3];
    double det = j00 * j11 - j01 * j10;
    double inv_det = 1.0 / det;
    for (int a = 0; a < 4; ++a) {
        bx[a] = (j11 * dxi[a] - j01 * det_n[a]) * inv_det;
        by[a] = (j00 * det_n[a] - j10 * dxi[a]) * inv_det;
    }
    *det_out = det;
}

static void assemble_stiffness(const int *row_ptr, int nnz,
                               const double *nx_pos, const double *ny_pos,
                               double d00, double d01, double d22, double thick,
                               double *k_vals) {
    for (int i = 0; i < nnz; ++i) k_vals[i] = 0.0;
    for (int ey = 0; ey < NY; ++ey) {
        for (int ex = 0; ex < NX; ++ex) {
            int nids[4] = {
                ey * NX1 + ex,
                ey * NX1 + ex + 1,
                (ey + 1) * NX1 + ex + 1,
                (ey + 1) * NX1 + ex
            };
            double px[4] = {nx_pos[nids[0]], nx_pos[nids[1]], nx_pos[nids[2]], nx_pos[nids[3]]};
            double py[4] = {ny_pos[nids[0]], ny_pos[nids[1]], ny_pos[nids[2]], ny_pos[nids[3]]};
            for (int gp = 0; gp < 4; ++gp) {
                double xi = (gp == 0 || gp == 3) ? -GP : GP;
                double eta = (gp < 2) ? -GP : GP;
                double bx[4], by[4], det = 0.0;
                q4_phys_derivs(xi, eta, px, py, bx, by, &det);
                double w = thick * det;
                for (int a = 0; a < 4; ++a) {
                    int ra0 = 2 * nids[a];
                    int ra1 = ra0 + 1;
                    double bxa = bx[a];
                    double bya = by[a];
                    for (int b = 0; b < 4; ++b) {
                        int cb0 = 2 * nids[b];
                        int cb1 = cb0 + 1;
                        double bxb = bx[b];
                        double byb = by[b];
                        double k00 = (bxa * d00 * bxb + bya * d22 * byb) * w;
                        double k01 = (bxa * d01 * byb + bya * d22 * bxb) * w;
                        double k10 = (bya * d01 * bxb + bxa * d22 * byb) * w;
                        double k11 = (bya * d00 * byb + bxa * d22 * bxb) * w;
                        k_vals[csr_pos(row_ptr, ra0, cb0)] += k00;
                        k_vals[csr_pos(row_ptr, ra0, cb1)] += k01;
                        k_vals[csr_pos(row_ptr, ra1, cb0)] += k10;
                        k_vals[csr_pos(row_ptr, ra1, cb1)] += k11;
                    }
                }
            }
        }
    }
}

static void apply_dirichlet(const int *row_ptr, const int *col_idx, double *k_vals) {
    for (int r = 0; r < N_DOF; ++r) {
        int rx = (r / 2) % NX1;
        int start = row_ptr[r];
        int end = row_ptr[r + 1];
        for (int p = start; p < end; ++p) {
            int c = col_idx[p];
            int cx = (c / 2) % NX1;
            if (rx == 0) {
                k_vals[p] = (c == r) ? 1.0 : 0.0;
            } else if (cx == 0) {
                k_vals[p] = 0.0;
            }
        }
    }
}

static void build_rhs(const double *ny_pos, double axial_load, double shear_load, double *rhs) {
    for (int i = 0; i < N_DOF; ++i) rhs[i] = 0.0;
    for (int ey = 0; ey < NY; ++ey) {
        int n_lo = ey * NX1 + NX;
        int n_hi = (ey + 1) * NX1 + NX;
        double seg_len = ny_pos[n_hi] - ny_pos[n_lo];
        double frac = 0.5 * seg_len / 16.0;
        double fx = axial_load * frac;
        double fy = shear_load * frac;
        rhs[2 * n_lo] += fx;
        rhs[2 * n_hi] += fx;
        rhs[2 * n_lo + 1] += fy;
        rhs[2 * n_hi + 1] += fy;
    }
}

static void spmv_csr(const int *row_ptr, const int *col_idx, const double *k_vals,
                     const double *x, double *y) {
    for (int r = 0; r < N_DOF; ++r) {
        double sum = 0.0;
        int start = row_ptr[r];
        int end = row_ptr[r + 1];
        for (int p = start; p < end; ++p) {
            sum += k_vals[p] * x[col_idx[p]];
        }
        y[r] = sum;
    }
}

static double dot_vec(const double *a, const double *b) {
    double s = 0.0;
    for (int i = 0; i < N_DOF; ++i) s += a[i] * b[i];
    return s;
}

static int solve_pcg(const int *row_ptr, const int *col_idx, const double *k_vals,
                     const double *rhs, double *u, double *r, double *z,
                     double *p, double *ap, double *inv_d, double *rel_res_out) {
    for (int i = 0; i < N_DOF; ++i) {
        double d = k_vals[csr_pos(row_ptr, i, i)];
        inv_d[i] = 1.0 / d;
        u[i] = 0.0;
        r[i] = rhs[i];
        z[i] = inv_d[i] * r[i];
        p[i] = z[i];
    }
    double r0_norm = sqrt(dot_vec(r, r));
    double rz = dot_vec(r, z);
    double rel_res = 1.0;
    int it = 0;
    while (it < MAX_PCG_ITERS) {
        spmv_csr(row_ptr, col_idx, k_vals, p, ap);
        double pap = dot_vec(p, ap);
        double alpha = rz / pap;
        double rr = 0.0;
        double rz_new = 0.0;
        for (int i = 0; i < N_DOF; ++i) {
            u[i] = u[i] + alpha * p[i];
            double ri = r[i] - alpha * ap[i];
            r[i] = ri;
            double zi = inv_d[i] * ri;
            z[i] = zi;
            rr += ri * ri;
            rz_new += ri * zi;
        }
        it += 1;
        rel_res = sqrt(rr) / r0_norm;
        if (rel_res <= PCG_TOL) break;
        double beta = rz_new / rz;
        for (int i = 0; i < N_DOF; ++i) {
            p[i] = z[i] + beta * p[i];
        }
        rz = rz_new;
    }
    *rel_res_out = rel_res;
    return it;
}

static double postprocess_stress(const double *nx_pos, const double *ny_pos, const double *u,
                                 double d00, double d01, double d22, uint64_t *hash_io) {
    uint64_t h = *hash_io;
    double max_vm = 0.0;
    for (int ey = 0; ey < NY; ++ey) {
        for (int ex = 0; ex < NX; ++ex) {
            int nids[4] = {
                ey * NX1 + ex,
                ey * NX1 + ex + 1,
                (ey + 1) * NX1 + ex + 1,
                (ey + 1) * NX1 + ex
            };
            double px[4] = {nx_pos[nids[0]], nx_pos[nids[1]], nx_pos[nids[2]], nx_pos[nids[3]]};
            double py[4] = {ny_pos[nids[0]], ny_pos[nids[1]], ny_pos[nids[2]], ny_pos[nids[3]]};
            double bx[4], by[4], det = 0.0;
            q4_phys_derivs(0.0, 0.0, px, py, bx, by, &det);
            double exx = 0.0, eyy = 0.0, gxy = 0.0;
            for (int a = 0; a < 4; ++a) {
                double ux = u[2 * nids[a]];
                double uy = u[2 * nids[a] + 1];
                exx += bx[a] * ux;
                eyy += by[a] * uy;
                gxy += by[a] * ux + bx[a] * uy;
            }
            double sxx = d00 * exx + d01 * eyy;
            double syy = d01 * exx + d00 * eyy;
            double txy = d22 * gxy;
            double vm = sqrt(sxx * sxx - sxx * syy + syy * syy + 3.0 * txy * txy);
            if (vm > max_vm) max_vm = vm;
            if (((ey * NX + ex) & 3) == 0) {
                h = fnv_fold_i64(h, round_i64(vm * 1000000.0));
            }
        }
    }
    *hash_io = h;
    return max_vm;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_cases = scale * CASES_PER_SCALE;
    int row_ptr[N_DOF + 1];
    int *col_idx = (int *)malloc((size_t)(N_DOF * 18) * sizeof(int));
    int nnz = build_csr(row_ptr, col_idx);
    double *k_vals = (double *)malloc((size_t)nnz * sizeof(double));
    double nx_pos[N_NODES], ny_pos[N_NODES];
    double rhs[N_DOF], u[N_DOF], r[N_DOF], z[N_DOF], p[N_DOF], ap[N_DOF], inv_d[N_DOF];

    int total_iters = 0;
    double energy_sum = 0.0;
    double tip_uy_last = 0.0;
    double max_vm_peak = 0.0;
    double max_rel_res = 0.0;
    uint64_t h = FNV_OFFSET;

    for (int c = 0; c < n_cases; ++c) {
        int k1 = c % 7;
        int k2 = (c / 7) % 5;
        int k3 = c % 11;
        double young = 1000.0 + 125.0 * (double)k1;
        double nu = 0.25 + 0.025 * (double)k2;
        double thick = 1.0 + 0.1 * (double)(c % 4);
        double skew = 40.0 + 1.5 * (double)k3;
        double shear_load = 10.0 + 1.25 * (double)(c % 9);
        double axial_load = 2.0 * (double)((c % 5) - 2);
        double cm = young / (1.0 - nu * nu);
        double d00 = cm;
        double d01 = cm * nu;
        double d22 = cm * 0.5 * (1.0 - nu);

        build_mesh(skew, nx_pos, ny_pos);
        assemble_stiffness(row_ptr, nnz, nx_pos, ny_pos, d00, d01, d22, thick, k_vals);
        apply_dirichlet(row_ptr, col_idx, k_vals);
        build_rhs(ny_pos, axial_load, shear_load, rhs);

        double rel_res = 0.0;
        int iters = solve_pcg(row_ptr, col_idx, k_vals, rhs, u, r, z, p, ap, inv_d, &rel_res);
        double energy = 0.5 * dot_vec(u, rhs);
        int tip_node = NY * NX1 + NX;
        double tip_ux = u[2 * tip_node];
        double tip_uy = u[2 * tip_node + 1];
        double max_vm = postprocess_stress(nx_pos, ny_pos, u, d00, d01, d22, &h);

        total_iters += iters;
        energy_sum += energy;
        tip_uy_last = tip_uy;
        if (max_vm > max_vm_peak) max_vm_peak = max_vm;
        if (rel_res > max_rel_res) max_rel_res = rel_res;

        h = fnv_fold_i64(h, (int64_t)iters);
        h = fnv_fold_i64(h, round_i64(tip_ux * 1000000000.0));
        h = fnv_fold_i64(h, round_i64(tip_uy * 1000000000.0));
        h = fnv_fold_i64(h, round_i64(energy * 1000000000.0));
        h = fnv_fold_i64(h, round_i64(max_vm * 1000000.0));
    }

    char e_buf[64], t_buf[64], v_buf[64], h_buf[17];
    fmt_fixed6(energy_sum, e_buf, sizeof(e_buf));
    fmt_fixed6(tip_uy_last, t_buf, sizeof(t_buf));
    fmt_fixed6(max_vm_peak, v_buf, sizeof(v_buf));
    fmt_u64_hex(h, h_buf);

    printf("physics_fem_stiffness scale=%d cases=%d elems=%d dofs=%d nnz=%d\n",
           scale, n_cases, N_ELEMS, N_DOF, nnz);
    printf("result total_iters=%d energy_sum=%s tip_uy_last=%s max_vm_peak=%s "
           "rel_res_max_e12=%lld fnv64=%s\n",
           total_iters, e_buf, t_buf, v_buf,
           (long long)round_i64(max_rel_res * 1000000000000.0), h_buf);

    free(k_vals);
    free(col_idx);
    return 0;
}
