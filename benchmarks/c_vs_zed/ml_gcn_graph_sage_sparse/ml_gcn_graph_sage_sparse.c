// 2-Layer GraphSAGE / GCN over CSR sparse adjacency: forward + ReLU + cross-entropy backprop
// + SGD with momentum and L2 weight decay (C99 reference, bit-exact with Pure Zed).

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_NODES = 2048,
    D_IN = 32,
    D_HID = 32,
    D_OUT = 8,
    BASE_EPOCHS = 24,

    OFF_W1N = 0,
    OFF_W1S = 1024,
    OFF_B1 = 2048,
    OFF_W2N = 2080,
    OFF_W2S = 2336,
    OFF_B2 = 2592,
    P_LEN = 2600
};

static const double LR = 0.25;
static const double MOMENTUM = 0.9;
static const double WEIGHT_DECAY = 1.0e-4;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double lcg_uniform(int64_t s, double amp) {
    double u = (double)(s & 2147483647LL) / 2147483648.0;
    return (u * 2.0 - 1.0) * amp;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            sc = sc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_log(double x) {
    if (x <= 1.0e-300) {
        return -690.7755278982137;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 2.0) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static void fnv64_mix(uint32_t *hi, uint32_t *lo, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(*lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(plo & 4294967295ULL);
}

static void fnv64_range(uint32_t *hi, uint32_t *lo, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        double x = a[off + i];
        double ax = fabs_d(x);
        int small = ax < 0.0009765625 && ax > 0.0;
        double m = small ? ax * 1024.0 : ax;
        int64_t e = small ? 1013 : 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e = e + 1;
        }
        while (m > 0.0 && m < 1.0 && e > 0) {
            m = m * 2.0;
            e = e - 1;
        }
        double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
        int64_t mhi = ((int64_t)t) & 1048575LL;
        uint32_t whi = x == 0.0 ? 0U : (uint32_t)((x < 0.0 ? 2147483648LL : 0LL) + e * 1048576LL + mhi);
        uint32_t wlo = x == 0.0 ? 0U : (uint32_t)(((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
        fnv64_mix(hi, lo, whi, wlo);
    }
}

static double l2_norm(const double *a, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

typedef struct {
    int *row_ptr;
    int *col_idx;
    double *edge_w;
    int *labels;
    int n_edges;
} GraphCSR;

static GraphCSR build_graph(void) {
    int *deg = (int *)calloc((size_t)N_NODES, sizeof(int));
    int *row_ptr = (int *)calloc((size_t)(N_NODES + 1), sizeof(int));
    int *labels = (int *)calloc((size_t)N_NODES, sizeof(int));
    int comm_sz = N_NODES / D_OUT;
    int64_t s = 4201337;
    int total_e = 0;
    for (int u = 0; u < N_NODES; u++) {
        labels[u] = (u * D_OUT) / N_NODES;
        s = lcg_next(s);
        int d = 4 + (int)(s % 9LL);
        deg[u] = d;
        row_ptr[u] = total_e;
        total_e = total_e + d;
    }
    row_ptr[N_NODES] = total_e;

    int *col_idx = (int *)calloc((size_t)total_e, sizeof(int));
    double *edge_w = (double *)calloc((size_t)total_e, sizeof(double));
    for (int u = 0; u < N_NODES; u++) {
        int c = labels[u];
        int c_base = c * comm_sz;
        int start = row_ptr[u];
        int d = deg[u];
        int intra_k = d - 2;
        for (int k = 0; k < d; k++) {
            s = lcg_next(s);
            int v = 0;
            if (k == 0) {
                v = c_base + ((u - c_base + 1) % comm_sz);
            } else if (k < intra_k) {
                int cand = c_base + (int)(s % (int64_t)comm_sz);
                v = cand == u ? c_base + ((cand - c_base + 1) % comm_sz) : cand;
            } else {
                int cand = (int)(s % (int64_t)N_NODES);
                v = cand == u ? (cand + 1) % N_NODES : cand;
            }
            col_idx[start + k] = v;
        }
    }
    for (int u = 0; u < N_NODES; u++) {
        int start = row_ptr[u];
        int end = row_ptr[u + 1];
        double du = (double)(deg[u] + 1);
        for (int e = start; e < end; e++) {
            int v = col_idx[e];
            double dv = (double)(deg[v] + 1);
            edge_w[e] = 1.0 / sqrt(du * dv);
        }
    }
    free(deg);
    GraphCSR g;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    g.edge_w = edge_w;
    g.labels = labels;
    g.n_edges = total_e;
    return g;
}

static void init_features(double *x, const int *labels) {
    int64_t s = 9876543;
    for (int u = 0; u < N_NODES; u++) {
        int c = labels[u];
        int base = u * D_IN;
        for (int j = 0; j < D_IN; j++) {
            s = lcg_next(s);
            double sig = (j % D_OUT) == c ? 0.45 : -0.05;
            x[base + j] = sig + lcg_uniform(s, 0.35);
        }
    }
}

static void init_params(double *p) {
    int64_t s = 19088743;
    for (int i = 0; i < P_LEN; i++) {
        s = lcg_next(s);
        int is_bias = (i >= OFF_B1 && i < OFF_W2N) || i >= OFF_B2;
        double amp = i < OFF_B1 ? 0.18 : 0.22;
        p[i] = is_bias ? 0.0 : lcg_uniform(s, amp);
    }
}

static void spmm_csr(
    const int *row_ptr,
    const int *col_idx,
    const double *edge_w,
    const double *src,
    double *dst,
    int dim
) {
    for (int u = 0; u < N_NODES; u++) {
        int ubase = u * dim;
        for (int j = 0; j < dim; j++) {
            dst[ubase + j] = 0.0;
        }
        int start = row_ptr[u];
        int end = row_ptr[u + 1];
        for (int e = start; e < end; e++) {
            int vbase = col_idx[e] * dim;
            double w = edge_w[e];
            for (int j = 0; j < dim; j++) {
                dst[ubase + j] = dst[ubase + j] + w * src[vbase + j];
            }
        }
    }
}

static void spmm_csr_transpose_add(
    const int *row_ptr,
    const int *col_idx,
    const double *edge_w,
    const double *d_out,
    double *d_in,
    int dim
) {
    for (int u = 0; u < N_NODES; u++) {
        int ubase = u * dim;
        int start = row_ptr[u];
        int end = row_ptr[u + 1];
        for (int e = start; e < end; e++) {
            int vbase = col_idx[e] * dim;
            double w = edge_w[e];
            for (int j = 0; j < dim; j++) {
                d_in[vbase + j] = d_in[vbase + j] + w * d_out[ubase + j];
            }
        }
    }
}

static void sage_linear_fwd(
    const double *m_in,
    const double *s_in,
    const double *params,
    int wn_off,
    int ws_off,
    int b_off,
    double *z_out,
    double *h_out,
    int d_in,
    int d_out,
    int apply_relu
) {
    for (int u = 0; u < N_NODES; u++) {
        int ibase = u * d_in;
        int obase = u * d_out;
        for (int j = 0; j < d_out; j++) {
            double acc = params[b_off + j];
            for (int k = 0; k < d_in; k++) {
                int widx = k * d_out + j;
                acc = acc + m_in[ibase + k] * params[wn_off + widx]
                    + s_in[ibase + k] * params[ws_off + widx];
            }
            z_out[obase + j] = acc;
            if (apply_relu != 0) {
                h_out[obase + j] = acc > 0.0 ? acc : 0.0;
            }
        }
    }
}

typedef struct {
    double loss;
    int train_correct;
    int train_total;
    int val_correct;
    int val_total;
} LossStats;

static LossStats softmax_ce_fwd_bwd(
    const double *z2,
    const int *labels,
    double *prob,
    double *dz2
) {
    int train_total = 0;
    for (int u = 0; u < N_NODES; u++) {
        if ((u & 3) != 3) {
            train_total = train_total + 1;
        }
    }
    double inv_tr = 1.0 / (double)train_total;
    double loss_sum = 0.0;
    int tr_ok = 0;
    int va_ok = 0;
    int va_tot = 0;
    for (int u = 0; u < N_NODES; u++) {
        int base = u * D_OUT;
        double mx = z2[base];
        int pred = 0;
        for (int c = 1; c < D_OUT; c++) {
            double v = z2[base + c];
            if (v > mx) {
                mx = v;
                pred = c;
            }
        }
        double denom = 0.0;
        for (int c = 0; c < D_OUT; c++) {
            double e = fast_exp(z2[base + c] - mx);
            prob[base + c] = e;
            denom = denom + e;
        }
        double inv_d = 1.0 / denom;
        int y = labels[u];
        int is_train = (u & 3) != 3;
        for (int c = 0; c < D_OUT; c++) {
            double p = prob[base + c] * inv_d;
            prob[base + c] = p;
            if (is_train) {
                double target = c == y ? 1.0 : 0.0;
                dz2[base + c] = (p - target) * inv_tr;
            } else {
                dz2[base + c] = 0.0;
            }
        }
        if (is_train) {
            loss_sum = loss_sum - fast_log(prob[base + y]);
            if (pred == y) {
                tr_ok = tr_ok + 1;
            }
        } else {
            va_tot = va_tot + 1;
            if (pred == y) {
                va_ok = va_ok + 1;
            }
        }
    }
    LossStats st;
    st.loss = loss_sum * inv_tr;
    st.train_correct = tr_ok;
    st.train_total = train_total;
    st.val_correct = va_ok;
    st.val_total = va_tot;
    return st;
}

static void sage_linear_bwd_params(
    const double *m_in,
    const double *s_in,
    const double *dz_out,
    double *grads,
    int wn_off,
    int ws_off,
    int b_off,
    int d_in,
    int d_out
) {
    for (int u = 0; u < N_NODES; u++) {
        int ibase = u * d_in;
        int obase = u * d_out;
        for (int j = 0; j < d_out; j++) {
            double g = dz_out[obase + j];
            grads[b_off + j] = grads[b_off + j] + g;
            for (int k = 0; k < d_in; k++) {
                int widx = k * d_out + j;
                grads[wn_off + widx] = grads[wn_off + widx] + m_in[ibase + k] * g;
                grads[ws_off + widx] = grads[ws_off + widx] + s_in[ibase + k] * g;
            }
        }
    }
}

static void sage_linear_bwd_inputs(
    const double *dz_out,
    const double *params,
    int wn_off,
    int ws_off,
    double *dm_in,
    double *ds_in,
    int d_in,
    int d_out
) {
    for (int u = 0; u < N_NODES; u++) {
        int ibase = u * d_in;
        int obase = u * d_out;
        for (int k = 0; k < d_in; k++) {
            double acc_m = 0.0;
            double acc_s = 0.0;
            int wrow = k * d_out;
            for (int j = 0; j < d_out; j++) {
                double g = dz_out[obase + j];
                acc_m = acc_m + g * params[wn_off + wrow + j];
                acc_s = acc_s + g * params[ws_off + wrow + j];
            }
            dm_in[ibase + k] = acc_m;
            ds_in[ibase + k] = acc_s;
        }
    }
}

static void relu_bwd(const double *z1, const double *dh1, double *dz1, int len) {
    for (int i = 0; i < len; i++) {
        dz1[i] = z1[i] > 0.0 ? dh1[i] : 0.0;
    }
}

static double sgd_momentum_step(double *params, const double *grads, double *vel) {
    double gnorm = l2_norm(grads, P_LEN);
    for (int i = 0; i < P_LEN; i++) {
        int is_bias = (i >= OFF_B1 && i < OFF_W2N) || i >= OFF_B2;
        double g = is_bias ? grads[i] : grads[i] + WEIGHT_DECAY * params[i];
        double nv = MOMENTUM * vel[i] + g;
        vel[i] = nv;
        params[i] = params[i] - LR * nv;
    }
    return gnorm;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int epochs = BASE_EPOCHS * scale;

    GraphCSR g = build_graph();
    double *x = (double *)calloc((size_t)(N_NODES * D_IN), sizeof(double));
    double *m1 = (double *)calloc((size_t)(N_NODES * D_IN), sizeof(double));
    double *z1 = (double *)calloc((size_t)(N_NODES * D_HID), sizeof(double));
    double *h1 = (double *)calloc((size_t)(N_NODES * D_HID), sizeof(double));
    double *m2 = (double *)calloc((size_t)(N_NODES * D_HID), sizeof(double));
    double *z2 = (double *)calloc((size_t)(N_NODES * D_OUT), sizeof(double));
    double *prob = (double *)calloc((size_t)(N_NODES * D_OUT), sizeof(double));
    double *dz2 = (double *)calloc((size_t)(N_NODES * D_OUT), sizeof(double));
    double *dm2 = (double *)calloc((size_t)(N_NODES * D_HID), sizeof(double));
    double *dh1 = (double *)calloc((size_t)(N_NODES * D_HID), sizeof(double));
    double *dz1 = (double *)calloc((size_t)(N_NODES * D_HID), sizeof(double));
    double *params = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *grads = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *vel = (double *)calloc((size_t)P_LEN, sizeof(double));

    init_features(x, g.labels);
    init_params(params);

    double loss0 = 0.0;
    double loss_last = 0.0;
    double gn_sum = 0.0;
    double tr_acc = 0.0;
    double va_acc = 0.0;

    for (int ep = 0; ep < epochs; ep++) {
        for (int i = 0; i < P_LEN; i++) {
            grads[i] = 0.0;
        }
        spmm_csr(g.row_ptr, g.col_idx, g.edge_w, x, m1, D_IN);
        sage_linear_fwd(m1, x, params, OFF_W1N, OFF_W1S, OFF_B1, z1, h1, D_IN, D_HID, 1);
        spmm_csr(g.row_ptr, g.col_idx, g.edge_w, h1, m2, D_HID);
        sage_linear_fwd(m2, h1, params, OFF_W2N, OFF_W2S, OFF_B2, z2, z2, D_HID, D_OUT, 0);

        LossStats ls = softmax_ce_fwd_bwd(z2, g.labels, prob, dz2);
        sage_linear_bwd_params(m2, h1, dz2, grads, OFF_W2N, OFF_W2S, OFF_B2, D_HID, D_OUT);
        sage_linear_bwd_inputs(dz2, params, OFF_W2N, OFF_W2S, dm2, dh1, D_HID, D_OUT);
        spmm_csr_transpose_add(g.row_ptr, g.col_idx, g.edge_w, dm2, dh1, D_HID);
        relu_bwd(z1, dh1, dz1, N_NODES * D_HID);
        sage_linear_bwd_params(m1, x, dz1, grads, OFF_W1N, OFF_W1S, OFF_B1, D_IN, D_HID);

        double gn = sgd_momentum_step(params, grads, vel);
        if (ep == 0) {
            loss0 = ls.loss;
        }
        loss_last = ls.loss;
        gn_sum = gn_sum + gn;
        tr_acc = (double)ls.train_correct / (double)ls.train_total;
        va_acc = (double)ls.val_correct / (double)ls.val_total;
    }

    double p_l2 = l2_norm(params, P_LEN);
    uint32_t h = 3421674724U;
    uint32_t l = 2216829733U;
    fnv64_range(&h, &l, params, 0, P_LEN);
    fnv64_range(&h, &l, vel, 0, P_LEN);
    fnv64_range(&h, &l, prob, 0, N_NODES * D_OUT);

    printf(
        "ml_gcn_graph_sage_sparse scale=%d epochs=%d nodes=%d edges=%d d_in=%d d_hid=%d d_out=%d params=%d\n"
        "train loss0_e6=%lld loss_last_e6=%lld tr_acc_e4=%lld va_acc_e4=%lld grad_norm_e6=%lld"
        " param_l2_e6=%lld fnv64=%08x%08x\n",
        scale,
        epochs,
        N_NODES,
        g.n_edges,
        D_IN,
        D_HID,
        D_OUT,
        P_LEN,
        (long long)round_i64(loss0 * 1.0e6),
        (long long)round_i64(loss_last * 1.0e6),
        (long long)round_i64(tr_acc * 1.0e4),
        (long long)round_i64(va_acc * 1.0e4),
        (long long)round_i64(gn_sum * 1.0e6),
        (long long)round_i64(p_l2 * 1.0e6),
        h,
        l
    );

    free(g.row_ptr);
    free(g.col_idx);
    free(g.edge_w);
    free(g.labels);
    free(x);
    free(m1);
    free(z1);
    free(h1);
    free(m2);
    free(z2);
    free(prob);
    free(dz2);
    free(dm2);
    free(dh1);
    free(dz1);
    free(params);
    free(grads);
    free(vel);
    return 0;
}
