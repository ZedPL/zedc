/* Log-Space Viterbi + Forward-Backward CpG Island HMM Decoding Benchmark (C99 Reference).
 *
 * Workload: Classic Durbin et al. (1998) 8-state CpG island Hidden Markov Model (A+,C+,G+,T+ vs
 *           A-,C-,G-,T-) with sequencing-error-aware emissions over synthetic genomic contigs.
 *           Executes full log-space Viterbi MAP decoding with backpointer traceback, log-space
 *           Forward-Backward DP via exact log_add_exp, posterior CpG island calling, and
 *           ground-truth F1 / forward-backward consistency / FNV-1a 64-bit verification.
 * Config:   S=8 states, A=4 DNA bases, T=2048 bp/contig, N=8*scale contigs (default scale=1).
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (zero libm transcendental calls).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_STATES = 8,
    N_BASES = 4,
    SEQ_LEN = 2048,
    CONTIGS_PER_SCALE = 8,
    MIN_ISLAND_LEN = 12,
    A_SZ = N_STATES * N_STATES,
    E_SZ = N_STATES * N_BASES,
    DP_SZ = SEQ_LEN * N_STATES
};

static const double NEG_INF = -1.0e30;
static const double P_EXIT = 0.010;
static const double P_ENTER = 0.0025;
static const double E_MATCH = 0.97;
static const double E_MISMATCH = 0.01;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const double PLUS_M[16] = {
    0.180, 0.274, 0.426, 0.120,
    0.171, 0.368, 0.274, 0.187,
    0.161, 0.339, 0.375, 0.125,
    0.079, 0.355, 0.384, 0.182
};

static const double MINUS_M[16] = {
    0.300, 0.205, 0.285, 0.210,
    0.322, 0.298, 0.078, 0.302,
    0.248, 0.246, 0.298, 0.208,
    0.177, 0.239, 0.292, 0.292
};

static const double INIT_PI[8] = {
    0.04, 0.06, 0.06, 0.04,
    0.24, 0.16, 0.16, 0.24
};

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
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
    return 2.0 * u * p + (double)e * 0.6931471805599453;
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
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double log_add_exp(double a, double b) {
    if (a <= -5.0e29) {
        return b;
    }
    if (b <= -5.0e29) {
        return a;
    }
    double hi = (a >= b) ? a : b;
    double lo = (a >= b) ? b : a;
    double diff = lo - hi;
    if (diff < -40.0) {
        return hi;
    }
    return hi + fast_ln(1.0 + fast_exp(diff));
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

static uint64_t fnv64_int_range(uint64_t h, const int *a, int len) {
    for (int i = 0; i < len; i++) {
        h = (h ^ (uint64_t)(uint32_t)a[i]) * FNV64_PRIME;
    }
    return h;
}

static void init_model(double *pi, double *a, double *e, double *log_pi, double *log_a, double *log_e) {
    for (int i = 0; i < N_STATES; i++) {
        pi[i] = INIT_PI[i];
        log_pi[i] = fast_ln(pi[i]);
    }
    for (int i = 0; i < N_STATES; i++) {
        int b = i % 4;
        for (int j = 0; j < 4; j++) {
            double p_plus = PLUS_M[b * 4 + j];
            double p_minus = MINUS_M[b * 4 + j];
            if (i < 4) {
                a[i * N_STATES + j] = (1.0 - P_EXIT) * p_plus;
                a[i * N_STATES + 4 + j] = P_EXIT * p_minus;
            } else {
                a[i * N_STATES + j] = P_ENTER * p_plus;
                a[i * N_STATES + 4 + j] = (1.0 - P_ENTER) * p_minus;
            }
        }
    }
    for (int idx = 0; idx < A_SZ; idx++) {
        log_a[idx] = fast_ln(a[idx]);
    }
    for (int s = 0; s < N_STATES; s++) {
        int own = s % 4;
        for (int x = 0; x < N_BASES; x++) {
            double p = (x == own) ? E_MATCH : E_MISMATCH;
            e[s * N_BASES + x] = p;
            log_e[s * N_BASES + x] = fast_ln(p);
        }
    }
}

static int sample_cdf(const double *probs, int off, int len, double u) {
    double acc = 0.0;
    for (int i = 0; i < len - 1; i++) {
        acc = acc + probs[off + i];
        if (u < acc) {
            return i;
        }
    }
    return len - 1;
}

static void gen_contig(const double *pi, const double *a, const double *e, int cid, int *obs, int *truth) {
    int64_t seed = 104729LL + (int64_t)cid * 7919LL;
    seed = lcg_next(seed);
    double u0 = (double)(seed % 1000000LL) / 1000000.0;
    int st = sample_cdf(pi, 0, N_STATES, u0);
    for (int t = 0; t < SEQ_LEN; t++) {
        if (t > 0) {
            seed = lcg_next(seed);
            double ut = (double)(seed % 1000000LL) / 1000000.0;
            st = sample_cdf(a, st * N_STATES, N_STATES, ut);
        }
        truth[t] = (st < 4) ? 1 : 0;
        seed = lcg_next(seed);
        double ue = (double)(seed % 1000000LL) / 1000000.0;
        obs[t] = sample_cdf(e, st * N_BASES, N_BASES, ue);
    }
}

static double viterbi_decode(
    const double *log_pi,
    const double *log_a,
    const double *log_e,
    const int *obs,
    double *v0,
    double *v1,
    int *bp,
    int *vpath
) {
    int o0 = obs[0];
    for (int s = 0; s < N_STATES; s++) {
        v0[s] = log_pi[s] + log_e[s * N_BASES + o0];
        bp[s] = s;
    }
    for (int t = 1; t < SEQ_LEN; t++) {
        int ot = obs[t];
        int bp_row = t * N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            double best = NEG_INF;
            int arg = 0;
            for (int i = 0; i < N_STATES; i++) {
                double cand = v0[i] + log_a[i * N_STATES + j];
                if (cand > best) {
                    best = cand;
                    arg = i;
                }
            }
            v1[j] = best + log_e[j * N_BASES + ot];
            bp[bp_row + j] = arg;
        }
        for (int s = 0; s < N_STATES; s++) {
            v0[s] = v1[s];
        }
    }
    double best_end = NEG_INF;
    int last_s = 0;
    for (int s = 0; s < N_STATES; s++) {
        if (v0[s] > best_end) {
            best_end = v0[s];
            last_s = s;
        }
    }
    int cur = last_s;
    for (int t = SEQ_LEN - 1; t >= 0; t--) {
        vpath[t] = cur;
        if (t > 0) {
            cur = bp[t * N_STATES + cur];
        }
    }
    return best_end;
}

static double forward_log(
    const double *log_pi,
    const double *log_a,
    const double *log_e,
    const int *obs,
    double *alpha
) {
    int o0 = obs[0];
    for (int s = 0; s < N_STATES; s++) {
        alpha[s] = log_pi[s] + log_e[s * N_BASES + o0];
    }
    for (int t = 1; t < SEQ_LEN; t++) {
        int ot = obs[t];
        int prev_row = (t - 1) * N_STATES;
        int cur_row = t * N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            double acc = NEG_INF;
            for (int i = 0; i < N_STATES; i++) {
                acc = log_add_exp(acc, alpha[prev_row + i] + log_a[i * N_STATES + j]);
            }
            alpha[cur_row + j] = acc + log_e[j * N_BASES + ot];
        }
    }
    int last_row = (SEQ_LEN - 1) * N_STATES;
    double fwd_ll = NEG_INF;
    for (int s = 0; s < N_STATES; s++) {
        fwd_ll = log_add_exp(fwd_ll, alpha[last_row + s]);
    }
    return fwd_ll;
}

static double backward_log(
    const double *log_pi,
    const double *log_a,
    const double *log_e,
    const int *obs,
    double *beta
) {
    int last_row = (SEQ_LEN - 1) * N_STATES;
    for (int s = 0; s < N_STATES; s++) {
        beta[last_row + s] = 0.0;
    }
    for (int t = SEQ_LEN - 2; t >= 0; t--) {
        int onext = obs[t + 1];
        int cur_row = t * N_STATES;
        int nxt_row = (t + 1) * N_STATES;
        for (int i = 0; i < N_STATES; i++) {
            double acc = NEG_INF;
            for (int j = 0; j < N_STATES; j++) {
                double term = log_a[i * N_STATES + j] + log_e[j * N_BASES + onext] + beta[nxt_row + j];
                acc = log_add_exp(acc, term);
            }
            beta[cur_row + i] = acc;
        }
    }
    int o0 = obs[0];
    double bwd_ll = NEG_INF;
    for (int s = 0; s < N_STATES; s++) {
        bwd_ll = log_add_exp(bwd_ll, log_pi[s] + log_e[s * N_BASES + o0] + beta[s]);
    }
    return bwd_ll;
}

typedef struct {
    double vit_ll_sum;
    double fwd_ll_sum;
    double max_fb_err;
    double max_post_err;
    double cpg_dinuc_post;
    int64_t vit_cpg_bases;
    int64_t post_cpg_bases;
    int64_t agree_bases;
    int64_t vit_islands;
    int64_t post_islands;
    int64_t vit_tp;
    int64_t vit_fp;
    int64_t vit_fn;
    int64_t post_tp;
    int64_t post_fp;
    int64_t post_fn;
    uint64_t fnv;
} BenchStats;

static void score_contig(
    const double *alpha,
    const double *beta,
    const int *obs,
    const int *truth,
    const int *vpath,
    double vit_ll,
    double fwd_ll,
    double bwd_ll,
    double *post_cpg,
    BenchStats *st
) {
    st->vit_ll_sum = st->vit_ll_sum + vit_ll;
    st->fwd_ll_sum = st->fwd_ll_sum + fwd_ll;
    st->max_fb_err = fmax_d(st->max_fb_err, fabs_d(fwd_ll - bwd_ll));
    int v_run = 0;
    int p_run = 0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int row = t * N_STATES;
        double p_plus = 0.0;
        double p_minus = 0.0;
        for (int s = 0; s < 4; s++) {
            p_plus = p_plus + fast_exp(alpha[row + s] + beta[row + s] - fwd_ll);
        }
        for (int s = 4; s < N_STATES; s++) {
            p_minus = p_minus + fast_exp(alpha[row + s] + beta[row + s] - fwd_ll);
        }
        double err = fabs_d((p_plus + p_minus) - 1.0);
        st->max_post_err = fmax_d(st->max_post_err, err);
        post_cpg[t] = p_plus;
        int vc = (vpath[t] < 4) ? 1 : 0;
        int pc = (p_plus >= 0.5) ? 1 : 0;
        int tr = truth[t];
        st->vit_cpg_bases += vc;
        st->post_cpg_bases += pc;
        st->agree_bases += (vc == pc) ? 1 : 0;
        if (vc == 1 && tr == 1) {
            st->vit_tp += 1;
        } else if (vc == 1 && tr == 0) {
            st->vit_fp += 1;
        } else if (vc == 0 && tr == 1) {
            st->vit_fn += 1;
        }
        if (pc == 1 && tr == 1) {
            st->post_tp += 1;
        } else if (pc == 1 && tr == 0) {
            st->post_fp += 1;
        } else if (pc == 0 && tr == 1) {
            st->post_fn += 1;
        }
        if (vc == 1) {
            v_run += 1;
        } else {
            if (v_run >= MIN_ISLAND_LEN) {
                st->vit_islands += 1;
            }
            v_run = 0;
        }
        if (pc == 1) {
            p_run += 1;
        } else {
            if (p_run >= MIN_ISLAND_LEN) {
                st->post_islands += 1;
            }
            p_run = 0;
        }
        if (t > 0 && obs[t - 1] == 1 && obs[t] == 2) {
            st->cpg_dinuc_post = st->cpg_dinuc_post + p_plus;
        }
    }
    if (v_run >= MIN_ISLAND_LEN) {
        st->vit_islands += 1;
    }
    if (p_run >= MIN_ISLAND_LEN) {
        st->post_islands += 1;
    }
    st->fnv = fnv64_int_range(st->fnv, vpath, SEQ_LEN);
    st->fnv = fnv64_f64_range(st->fnv, post_cpg, SEQ_LEN);
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
    }
    if (acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return def_val;
}

static int parse_scale_args(int argc, char **argv) {
    int sc = 1;
    int i = 1;
    while (i < argc) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1], 1);
            i += 2;
        } else if (i == 1) {
            sc = parse_pos_int(argv[i], 1);
            i += 1;
        } else {
            i += 1;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int n_contigs = CONTIGS_PER_SCALE * scale;
    double pi[N_STATES];
    double a[A_SZ];
    double e[E_SZ];
    double log_pi[N_STATES];
    double log_a[A_SZ];
    double log_e[E_SZ];
    init_model(pi, a, e, log_pi, log_a, log_e);

    double *alpha = (double *)malloc((size_t)DP_SZ * sizeof(double));
    double *beta = (double *)malloc((size_t)DP_SZ * sizeof(double));
    double *post_cpg = (double *)malloc((size_t)SEQ_LEN * sizeof(double));
    int *obs = (int *)malloc((size_t)SEQ_LEN * sizeof(int));
    int *truth = (int *)malloc((size_t)SEQ_LEN * sizeof(int));
    int *bp = (int *)malloc((size_t)DP_SZ * sizeof(int));
    int *vpath = (int *)malloc((size_t)SEQ_LEN * sizeof(int));
    double v0[N_STATES];
    double v1[N_STATES];
    if (!alpha || !beta || !post_cpg || !obs || !truth || !bp || !vpath) {
        return 1;
    }

    BenchStats st;
    memset(&st, 0, sizeof(st));
    st.fnv = FNV64_OFFSET;
    for (int cid = 0; cid < n_contigs; cid++) {
        gen_contig(pi, a, e, cid, obs, truth);
        double v_ll = viterbi_decode(log_pi, log_a, log_e, obs, v0, v1, bp, vpath);
        double f_ll = forward_log(log_pi, log_a, log_e, obs, alpha);
        double b_ll = backward_log(log_pi, log_a, log_e, obs, beta);
        score_contig(alpha, beta, obs, truth, vpath, v_ll, f_ll, b_ll, post_cpg, &st);
    }

    printf(
        "bio_viterbi_cpg_island_hmm scale=%d contigs=%d len=%d states=%d bases=%d\n"
        "ll vit_e4=%lld fwd_e4=%lld max_fb_err_e12=%lld max_post_err_e12=%lld cpg_dinuc_e4=%lld\n"
        "calls vit_bp=%lld post_bp=%lld agree=%lld vit_isl=%lld post_isl=%lld\n"
        "eval vit_tp=%lld vit_fp=%lld vit_fn=%lld post_tp=%lld post_fp=%lld post_fn=%lld fnv64=%016llx\n",
        scale,
        n_contigs,
        SEQ_LEN,
        N_STATES,
        N_BASES,
        (long long)round_i64(st.vit_ll_sum * 1.0e4),
        (long long)round_i64(st.fwd_ll_sum * 1.0e4),
        (long long)round_i64(st.max_fb_err * 1.0e12),
        (long long)round_i64(st.max_post_err * 1.0e12),
        (long long)round_i64(st.cpg_dinuc_post * 1.0e4),
        (long long)st.vit_cpg_bases,
        (long long)st.post_cpg_bases,
        (long long)st.agree_bases,
        (long long)st.vit_islands,
        (long long)st.post_islands,
        (long long)st.vit_tp,
        (long long)st.vit_fp,
        (long long)st.vit_fn,
        (long long)st.post_tp,
        (long long)st.post_fp,
        (long long)st.post_fn,
        (unsigned long long)st.fnv
    );

    free(alpha);
    free(beta);
    free(post_cpg);
    free(obs);
    free(truth);
    free(bp);
    free(vpath);
    return 0;
}
