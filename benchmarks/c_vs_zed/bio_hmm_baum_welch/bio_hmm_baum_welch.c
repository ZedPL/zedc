/* Biological Hidden Markov Model Scaled Forward-Backward & Baum-Welch EM Benchmark (C99 Reference).
 *
 * Workload: 12-state, 20-amino-acid protein domain Hidden Markov Model trained via Rabiner (1989)
 *           scaled Forward-Backward algorithm and Baum-Welch Expectation-Maximization (EM),
 *           followed by log-space Viterbi decoding over deterministic multi-regime sequences.
 * Config:   N=12 states, M=20 amino acids, T=256 residues/seq, S=4*scale seqs, 12 EM iterations.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, zero libm calls).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_STATES = 12,
    N_OBS = 20,
    SEQ_LEN = 256,
    SEQS_PER_SCALE = 4,
    EM_ITERS = 12,
    A_SZ = N_STATES * N_STATES,
    B_SZ = N_STATES * N_OBS,
    AB_SEQ_SZ = SEQ_LEN * N_STATES
};

static const double NEG_INF = -1.0e30;
static const double SQRT_HALF = 0.7071067811865476;
static const double SQRT_TWO = 1.4142135623730951;
static const double LN_TWO = 0.6931471805599453;
static const double INV_TOL = 1.0e-11;
static const double MONO_TOL = 1.0e-9;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double fmax_d(double a, double b) {
    return (a > b) ? a : b;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return NEG_INF;
    }
    double m = x;
    int64_t e = 0;
    while (m >= SQRT_TWO) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < SQRT_HALF) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
    return 2.0 * u * p + (double)e * LN_TWO;
}

static uint64_t fnv64_f64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_int(uint64_t h, int v) {
    return (h ^ (uint64_t)(uint32_t)v) * FNV64_PRIME;
}

static void gen_sequences(int *obs, int n_seqs) {
    for (int sq = 0; sq < n_seqs; sq++) {
        int64_t s = 104729LL + (int64_t)sq * 7919LL;
        int reg = sq % 4;
        int sub = (sq / 4) % 3;
        int base = sq * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            s = lcg_next(s);
            int r = (int)(s % 100LL);
            if (r >= 68) {
                if (r < 88) {
                    sub = (sub + 1) % 3;
                } else {
                    reg = (reg + 1 + (int)((s / 100LL) % 3LL)) % 4;
                    sub = 0;
                }
            }
            s = lcg_next(s);
            int u = (int)(s % 100LL);
            int sym;
            if (u < 62) {
                sym = (reg * 5 + (u + sub * 2) % 5) % N_OBS;
            } else if (u < 84) {
                sym = (reg * 5 + 5 + sub + (u % 5)) % N_OBS;
            } else {
                sym = u % N_OBS;
            }
            obs[base + t] = sym;
        }
    }
}

static void init_hmm(double *pi, double *a, double *b) {
    double pi_sum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        double w = 1.0 + 0.15 * (double)((i * 5 + 3) % 7);
        pi[i] = w;
        pi_sum = pi_sum + w;
    }
    for (int i = 0; i < N_STATES; i++) {
        pi[i] = pi[i] / pi_sum;
    }
    for (int i = 0; i < N_STATES; i++) {
        double row_sum = 0.0;
        int nxt = (i + 1) % N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            double bonus = (i == j) ? 4.0 : ((j == nxt) ? 2.0 : 0.0);
            double w = bonus + 0.25 + 0.05 * (double)((i * 11 + j * 7 + 3) % 13);
            a[i * N_STATES + j] = w;
            row_sum = row_sum + w;
        }
        for (int j = 0; j < N_STATES; j++) {
            a[i * N_STATES + j] = a[i * N_STATES + j] / row_sum;
        }
    }
    for (int i = 0; i < N_STATES; i++) {
        double row_sum = 0.0;
        int dom = i % 4;
        for (int m = 0; m < N_OBS; m++) {
            double dom_w = ((m / 5) == dom) ? 0.6 : 0.0;
            double w = 1.0 + dom_w + 0.04 * (double)((i * 17 + m * 13 + 5) % 19);
            b[i * N_OBS + m] = w;
            row_sum = row_sum + w;
        }
        for (int m = 0; m < N_OBS; m++) {
            b[i * N_OBS + m] = b[i * N_OBS + m] / row_sum;
        }
    }
}

static double forward_pass(
    const double *pi, const double *a, const double *b,
    const int *obs, int seq_off,
    double *alpha, double *scale_c
) {
    int o0 = obs[seq_off];
    double s0 = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        double v = pi[i] * b[i * N_OBS + o0];
        alpha[i] = v;
        s0 = s0 + v;
    }
    double c0 = 1.0 / s0;
    scale_c[0] = c0;
    for (int i = 0; i < N_STATES; i++) {
        alpha[i] = alpha[i] * c0;
    }
    double ll = 0.0 - fast_ln(c0);

    for (int t = 1; t < SEQ_LEN; t++) {
        int ot = obs[seq_off + t];
        int prev_off = (t - 1) * N_STATES;
        int curr_off = t * N_STATES;
        double st = 0.0;
        for (int j = 0; j < N_STATES; j++) {
            double acc = 0.0;
            for (int i = 0; i < N_STATES; i++) {
                acc = acc + alpha[prev_off + i] * a[i * N_STATES + j];
            }
            double val = acc * b[j * N_OBS + ot];
            alpha[curr_off + j] = val;
            st = st + val;
        }
        double ct = 1.0 / st;
        scale_c[t] = ct;
        for (int j = 0; j < N_STATES; j++) {
            alpha[curr_off + j] = alpha[curr_off + j] * ct;
        }
        ll = ll - fast_ln(ct);
    }
    return ll;
}

static void backward_pass(
    const double *a, const double *b,
    const int *obs, int seq_off,
    const double *scale_c, double *beta
) {
    int last_off = (SEQ_LEN - 1) * N_STATES;
    double c_last = scale_c[SEQ_LEN - 1];
    for (int i = 0; i < N_STATES; i++) {
        beta[last_off + i] = c_last;
    }
    for (int t = SEQ_LEN - 2; t >= 0; t--) {
        int ot1 = obs[seq_off + t + 1];
        double ct = scale_c[t];
        int curr_off = t * N_STATES;
        int next_off = (t + 1) * N_STATES;
        for (int i = 0; i < N_STATES; i++) {
            double acc = 0.0;
            for (int j = 0; j < N_STATES; j++) {
                acc = acc + a[i * N_STATES + j] * b[j * N_OBS + ot1] * beta[next_off + j];
            }
            beta[curr_off + i] = acc * ct;
        }
    }
}

static void estep_accum(
    const double *a, const double *b,
    const int *obs, int seq_off,
    const double *alpha, const double *beta, const double *scale_c,
    double *pi_acc, double *a_num, double *a_den, double *b_num, double *b_den,
    double *max_g_err, double *max_x_err
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int ot = obs[seq_off + t];
        double inv_ct = 1.0 / scale_c[t];
        int row_off = t * N_STATES;
        double g_sum = 0.0;
        for (int i = 0; i < N_STATES; i++) {
            double gi = alpha[row_off + i] * beta[row_off + i] * inv_ct;
            g_sum = g_sum + gi;
            if (t == 0) {
                pi_acc[i] = pi_acc[i] + gi;
            }
            b_num[i * N_OBS + ot] = b_num[i * N_OBS + ot] + gi;
            b_den[i] = b_den[i] + gi;
            if (t < SEQ_LEN - 1) {
                a_den[i] = a_den[i] + gi;
            }
        }
        *max_g_err = fmax_d(*max_g_err, fabs_d(g_sum - 1.0));
        if (t < SEQ_LEN - 1) {
            int ot1 = obs[seq_off + t + 1];
            int next_off = (t + 1) * N_STATES;
            for (int i = 0; i < N_STATES; i++) {
                double ai = alpha[row_off + i];
                double gi = ai * beta[row_off + i] * inv_ct;
                double xi_sum = 0.0;
                for (int j = 0; j < N_STATES; j++) {
                    double xij = ai * a[i * N_STATES + j] * b[j * N_OBS + ot1] * beta[next_off + j];
                    a_num[i * N_STATES + j] = a_num[i * N_STATES + j] + xij;
                    xi_sum = xi_sum + xij;
                }
                *max_x_err = fmax_d(*max_x_err, fabs_d(xi_sum - gi));
            }
        }
    }
}

static void mstep_update(
    double *pi, double *a, double *b,
    const double *pi_acc, const double *a_num, const double *a_den,
    const double *b_num, const double *b_den
) {
    double pi_sum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        pi_sum = pi_sum + pi_acc[i];
    }
    for (int i = 0; i < N_STATES; i++) {
        pi[i] = pi_acc[i] / pi_sum;
    }
    for (int i = 0; i < N_STATES; i++) {
        double den = a_den[i];
        for (int j = 0; j < N_STATES; j++) {
            a[i * N_STATES + j] = a_num[i * N_STATES + j] / den;
        }
    }
    for (int i = 0; i < N_STATES; i++) {
        double den = b_den[i];
        for (int m = 0; m < N_OBS; m++) {
            b[i * N_OBS + m] = b_num[i * N_OBS + m] / den;
        }
    }
}

static int check_params_valid(const double *pi, const double *a, const double *b) {
    double s = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        s = s + pi[i];
    }
    if (fabs_d(s - 1.0) > INV_TOL) {
        return 0;
    }
    for (int i = 0; i < N_STATES; i++) {
        double ra = 0.0;
        for (int j = 0; j < N_STATES; j++) {
            ra = ra + a[i * N_STATES + j];
        }
        if (fabs_d(ra - 1.0) > INV_TOL) {
            return 0;
        }
        double rb = 0.0;
        for (int m = 0; m < N_OBS; m++) {
            rb = rb + b[i * N_OBS + m];
        }
        if (fabs_d(rb - 1.0) > INV_TOL) {
            return 0;
        }
    }
    return 1;
}

static void viterbi_decode_all(
    const double *pi, const double *a, const double *b,
    const int *obs, int n_seqs,
    double *ll_sum_out, int *trans_out, uint64_t *hash_io
) {
    static double log_a[A_SZ];
    static double log_b[B_SZ];
    static double v0[N_STATES];
    static double v1[N_STATES];
    static int bt[AB_SEQ_SZ];
    static int path[SEQ_LEN];

    for (int i = 0; i < A_SZ; i++) {
        log_a[i] = fast_ln(a[i]);
    }
    for (int i = 0; i < B_SZ; i++) {
        log_b[i] = fast_ln(b[i]);
    }

    double ll_sum = 0.0;
    int transitions = 0;
    uint64_t h = *hash_io;

    for (int sq = 0; sq < n_seqs; sq++) {
        int seq_off = sq * SEQ_LEN;
        int o0 = obs[seq_off];
        for (int i = 0; i < N_STATES; i++) {
            v0[i] = fast_ln(pi[i]) + log_b[i * N_OBS + o0];
            bt[i] = 0;
        }
        for (int t = 1; t < SEQ_LEN; t++) {
            int ot = obs[seq_off + t];
            for (int j = 0; j < N_STATES; j++) {
                double best_sc = v0[0] + log_a[j];
                int best_i = 0;
                for (int i = 1; i < N_STATES; i++) {
                    double sc = v0[i] + log_a[i * N_STATES + j];
                    if (sc > best_sc) {
                        best_sc = sc;
                        best_i = i;
                    }
                }
                v1[j] = best_sc + log_b[j * N_OBS + ot];
                bt[t * N_STATES + j] = best_i;
            }
            for (int j = 0; j < N_STATES; j++) {
                v0[j] = v1[j];
            }
        }
        double best_end = v0[0];
        int cur = 0;
        for (int i = 1; i < N_STATES; i++) {
            if (v0[i] > best_end) {
                best_end = v0[i];
                cur = i;
            }
        }
        ll_sum = ll_sum + best_end;
        path[SEQ_LEN - 1] = cur;
        for (int t = SEQ_LEN - 1; t > 0; t--) {
            cur = bt[t * N_STATES + cur];
            path[t - 1] = cur;
        }
        for (int t = 0; t < SEQ_LEN; t++) {
            if (t > 0 && path[t] != path[t - 1]) {
                transitions = transitions + 1;
            }
            h = fnv64_int(h, path[t]);
        }
    }

    *ll_sum_out = ll_sum;
    *trans_out = transitions;
    *hash_io = h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000LL) {
            return def_val;
        }
        acc = acc * 10LL + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_seqs = SEQS_PER_SCALE * scale;
    int *obs = (int *)malloc((size_t)(n_seqs * SEQ_LEN) * sizeof(int));
    if (obs == NULL) {
        return 1;
    }
    gen_sequences(obs, n_seqs);

    static double pi[N_STATES];
    static double a[A_SZ];
    static double b[B_SZ];
    static double pi_acc[N_STATES];
    static double a_num[A_SZ];
    static double a_den[N_STATES];
    static double b_num[B_SZ];
    static double b_den[N_STATES];
    static double scale_c[SEQ_LEN];
    static double alpha[AB_SEQ_SZ];
    static double beta[AB_SEQ_SZ];

    init_hmm(pi, a, b);

    double ll_init = 0.0;
    double ll_prev = 0.0;
    double ll_final = 0.0;
    int mono_ok = 0;
    double max_g_err = 0.0;
    double max_x_err = 0.0;

    for (int it = 0; it < EM_ITERS; it++) {
        memset(pi_acc, 0, sizeof(pi_acc));
        memset(a_num, 0, sizeof(a_num));
        memset(a_den, 0, sizeof(a_den));
        memset(b_num, 0, sizeof(b_num));
        memset(b_den, 0, sizeof(b_den));
        double iter_ll = 0.0;
        for (int sq = 0; sq < n_seqs; sq++) {
            int seq_off = sq * SEQ_LEN;
            iter_ll = iter_ll + forward_pass(pi, a, b, obs, seq_off, alpha, scale_c);
            backward_pass(a, b, obs, seq_off, scale_c, beta);
            estep_accum(a, b, obs, seq_off, alpha, beta, scale_c,
                        pi_acc, a_num, a_den, b_num, b_den, &max_g_err, &max_x_err);
        }
        if (it == 0) {
            ll_init = iter_ll;
        } else if (iter_ll >= ll_prev - MONO_TOL) {
            mono_ok = mono_ok + 1;
        }
        ll_prev = iter_ll;
        ll_final = iter_ll;
        mstep_update(pi, a, b, pi_acc, a_num, a_den, b_num, b_den);
    }

    int params_ok = check_params_valid(pi, a, b);
    uint64_t h = FNV64_OFFSET;
    h = fnv64_f64_range(h, pi, N_STATES);
    h = fnv64_f64_range(h, a, A_SZ);
    h = fnv64_f64_range(h, b, B_SZ);

    double vit_ll = 0.0;
    int vit_trans = 0;
    viterbi_decode_all(pi, a, b, obs, n_seqs, &vit_ll, &vit_trans, &h);
    free(obs);

    printf("bio_hmm_baum_welch scale=%d seqs=%d len=%d states=%d obs=%d iters=%d\n",
           scale, n_seqs, SEQ_LEN, N_STATES, N_OBS, EM_ITERS);
    printf("em ll_init_e4=%lld ll_final_e4=%lld ll_gain_e4=%lld mono_ok=%d/%d max_g_err_e15=%lld max_x_err_e15=%lld\n",
           (long long)round_i64(ll_init * 1.0e4),
           (long long)round_i64(ll_final * 1.0e4),
           (long long)round_i64((ll_final - ll_init) * 1.0e4),
           mono_ok, EM_ITERS - 1,
           (long long)round_i64(max_g_err * 1.0e15),
           (long long)round_i64(max_x_err * 1.0e15));
    printf("viterbi ll_e4=%lld transitions=%d params_ok=%d fnv64=%016llx\n",
           (long long)round_i64(vit_ll * 1.0e4),
           vit_trans, params_ok, (unsigned long long)h);
    return 0;
}
