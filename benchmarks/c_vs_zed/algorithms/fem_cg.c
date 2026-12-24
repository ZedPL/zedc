#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum {
    GRID_G = 64,
    N_DOF = GRID_G * GRID_G,
    MAX_NNZ = N_DOF * 5,
    MAX_ITERS = 400
};

typedef struct {
    int row_ptr[N_DOF + 1];
    int col_idx[MAX_NNZ];
    double val[MAX_NNZ];
    int nnz;
} CsrMat;

typedef struct {
    int nnz;
    int iters;
    int converged;
    int64_t l2_res_e12;
    int64_t sol_chk_e6;
} CgRes;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static double newton_sqrt(double s) {
    if (s <= 0.0) return 0.0;
    double g = (s >= 1.0) ? s : 1.0;
    for (int i = 0; i < 60; i++) {
        g = 0.5 * (g + s / g);
    }
    return g;
}

static int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static void assemble_csr_poisson(CsrMat *a, int rep) {
    int k = 0;
    a->row_ptr[0] = 0;
    for (int gy = 0; gy < GRID_G; gy++) {
        for (int gx = 0; gx < GRID_G; gx++) {
            int row = gy * GRID_G + gx;
            if (gy > 0) {
                a->col_idx[k] = row - GRID_G;
                a->val[k] = -1.0;
                k++;
            }
            if (gx > 0) {
                a->col_idx[k] = row - 1;
                a->val[k] = -1.0;
                k++;
            }
            a->col_idx[k] = row;
            a->val[k] = 4.0 + 0.01 * (double)((gy + gx + rep) % 5);
            k++;
            if (gx + 1 < GRID_G) {
                a->col_idx[k] = row + 1;
                a->val[k] = -1.0;
                k++;
            }
            if (gy + 1 < GRID_G) {
                a->col_idx[k] = row + GRID_G;
                a->val[k] = -1.0;
                k++;
            }
            a->row_ptr[row + 1] = k;
        }
    }
    a->nnz = k;
}

static void build_rhs(double *b, int rep) {
    double h = 1.0 / (double)(GRID_G + 1);
    double h2 = h * h;
    for (int gy = 0; gy < GRID_G; gy++) {
        double yf = (double)(gy + 1) * h;
        for (int gx = 0; gx < GRID_G; gx++) {
            double xf = (double)(gx + 1) * h;
            int m = ((gx * 7 + gy * 13 + rep * 17) % 11) - 5;
            double f = 1.0 + 2.0 * xf * (1.0 - xf) + 3.0 * yf * (1.0 - yf) + 0.25 * (double)m;
            b[gy * GRID_G + gx] = h2 * f;
        }
    }
}

static void csr_spmv(const CsrMat *a, const double *x, double *y) {
    for (int r = 0; r < N_DOF; r++) {
        int s = a->row_ptr[r];
        int e = a->row_ptr[r + 1];
        double acc = 0.0;
        for (int k = s; k < e; k++) {
            acc = acc + a->val[k] * x[a->col_idx[k]];
        }
        y[r] = acc;
    }
}

static double vec_dot(const double *u, const double *v) {
    double acc = 0.0;
    for (int i = 0; i < N_DOF; i++) {
        acc = acc + u[i] * v[i];
    }
    return acc;
}

static void vec_axpy(double *y, double alpha, const double *x) {
    for (int i = 0; i < N_DOF; i++) {
        y[i] = y[i] + alpha * x[i];
    }
}

static void vec_xpby(double *p, const double *r, double beta) {
    for (int i = 0; i < N_DOF; i++) {
        p[i] = r[i] + beta * p[i];
    }
}

static CgRes run_fem_cg(int rep) {
    static CsrMat mat;
    static double b[N_DOF];
    static double x[N_DOF];
    static double r[N_DOF];
    static double p[N_DOF];
    static double ap[N_DOF];

    assemble_csr_poisson(&mat, rep);
    build_rhs(b, rep);
    for (int i = 0; i < N_DOF; i++) {
        x[i] = 0.0;
        r[i] = b[i];
        p[i] = b[i];
    }

    double rs_old = vec_dot(r, r);
    double tol2 = 1.0e-20 * rs_old;
    int it = 0;
    while (it < MAX_ITERS && rs_old > tol2) {
        csr_spmv(&mat, p, ap);
        double p_ap = vec_dot(p, ap);
        double alpha = rs_old / p_ap;
        vec_axpy(x, alpha, p);
        vec_axpy(r, 0.0 - alpha, ap);
        double rs_new = vec_dot(r, r);
        double beta = rs_new / rs_old;
        vec_xpby(p, r, beta);
        rs_old = rs_new;
        it++;
    }

    csr_spmv(&mat, x, ap);
    double true_res2 = 0.0;
    double wsum = 0.0;
    for (int i = 0; i < N_DOF; i++) {
        double d = b[i] - ap[i];
        true_res2 = true_res2 + d * d;
        wsum = wsum + x[i] * (double)((i % 17) + 1);
    }
    double l2_res = newton_sqrt(true_res2);

    CgRes res;
    res.nnz = mat.nnz;
    res.iters = it;
    res.converged = (l2_res < 1.0e-9) ? 1 : 0;
    res.l2_res_e12 = round_i64(l2_res * 1.0e12);
    res.sol_chk_e6 = round_i64(wsum * 1.0e6);
    return res;
}

int main(int argc, char **argv) {
    int reps = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) reps = v;
    }

    int nnz = 0;
    int total_iters = 0;
    int converged = 0;
    int64_t sum_res = 0;
    int64_t sum_sol = 0;

    int64_t t0 = now_ns();
    for (int rep = 0; rep < reps; rep++) {
        CgRes r = run_fem_cg(rep);
        nnz = r.nnz;
        total_iters += r.iters;
        converged += r.converged;
        sum_res += r.l2_res_e12;
        sum_sol += r.sol_chk_e6;
    }
    int64_t t1 = now_ns();

    printf("bench=fem_cg reps=%d grid=%dx%d nnz=%d total_iters=%d converged=%d\n",
           reps, GRID_G, GRID_G, nnz, total_iters, converged);
    printf("result l2_res_e12=%lld sol_chk_e6=%lld\n",
           (long long)sum_res, (long long)sum_sol);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return (converged == reps) ? 0 : 1;
}
