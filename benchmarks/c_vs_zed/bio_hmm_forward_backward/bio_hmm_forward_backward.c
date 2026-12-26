/* Hidden Markov Model Scaled Forward-Backward + Baum-Welch EM Benchmark (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 *
 * Trains a 16-state, 16-symbol chromatin-state genomic HMM via Rabiner (1989) scaled
 * Forward-Backward and Baum-Welch EM parameter re-estimation, followed by posterior MAP
 * decoding, posterior entropy evaluation, and 64-bit FNV-1a checksums.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_STATES 16
#define N_OBS 16
#define SEQ_LEN 256
#define N_SEQS 12
#define BASE_ITERS 10
#define N_TRANS (N_STATES * N_STATES)
#define N_EMIT (N_STATES * N_OBS)
#define N_ALPHA (SEQ_LEN * N_STATES)
#define N_ALL_OBS (N_SEQS * SEQ_LEN)

static const double EPS_FLOOR = 1.0e-9;
static const double SQRT2_V = 1.4142135623730951;
static const double INV_SQRT2_V = 0.7071067811865476;
static const double LN2_V = 0.6931471805599453;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static double fmax_d(double a, double b) {
    return a > b ? a : b;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

/* Deterministic IEEE-754 natural log for x > 0 (bit-exact with Pure-Zed). */
static double ln_pos(double x) {
    if (x <= 1.0e-300) {
        return -690.7755278982137;
    }
    double m = x;
    int64_t k = 0;
    while (m >= SQRT2_V) {
        m = m * 0.5;
        k = k + 1;
    }
    while (m < INV_SQRT2_V) {
        m = m * 2.0;
        k = k - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p = 1.0 / 13.0;
    p = 1.0 / 11.0 + u2 * p;
    p = 1.0 / 9.0 + u2 * p;
    p = 1.0 / 7.0 + u2 * p;
    p = 1.0 / 5.0 + u2 * p;
    p = 1.0 / 3.0 + u2 * p;
    p = 1.0 + u2 * p;
    return 2.0 * u * p + (double)k * LN2_V;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct {
    double pi[N_STATES];
    double a[N_TRANS];
    double b[N_EMIT];
    double pi_acc[N_STATES];
    double a_num[N_TRANS];
    double a_den[N_STATES];
    double b_num[N_EMIT];
    double b_den[N_STATES];
    double alpha[N_ALPHA];
    double beta[N_ALPHA];
    double scale[SEQ_LEN];
    int obs[N_ALL_OBS];
} HmmBuf;

static int sample_cdf(const double *row, int offset, int n, double u) {
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        acc += row[offset + i];
        if (u <= acc) {
            return i;
        }
    }
    return n - 1;
}

static void init_data_and_model(HmmBuf *hb) {
    double true_pi[N_STATES];
    double true_a[N_TRANS];
    double true_b[N_EMIT];
    int64_t rng = 1357924681LL;

    double pi_sum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        rng = lcg_next(rng);
        double w = 0.5 + (double)(rng & 1023LL) / 1024.0;
        true_pi[i] = w;
        pi_sum += w;
    }
    for (int i = 0; i < N_STATES; i++) {
        true_pi[i] /= pi_sum;
    }

    for (int i = 0; i < N_STATES; i++) {
        double rsum = 0.0;
        int next1 = (i + 1) % N_STATES;
        int next2 = (i + 3) % N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            rng = lcg_next(rng);
            double noise = 0.01 + (double)(rng & 255LL) / 10240.0;
            double w = noise;
            if (j == i) {
                w += 0.62;
            } else if (j == next1) {
                w += 0.22;
            } else if (j == next2) {
                w += 0.08;
            }
            true_a[i * N_STATES + j] = w;
            rsum += w;
        }
        for (int j = 0; j < N_STATES; j++) {
            true_a[i * N_STATES + j] /= rsum;
        }
    }

    for (int i = 0; i < N_STATES; i++) {
        double rsum = 0.0;
        int pref1 = i;
        int pref2 = (i + 5) % N_OBS;
        int pref3 = (i * 3 + 2) % N_OBS;
        for (int m = 0; m < N_OBS; m++) {
            rng = lcg_next(rng);
            double w = 0.015 + (double)(rng & 255LL) / 8192.0;
            if (m == pref1) {
                w += 0.45;
            } else if (m == pref2) {
                w += 0.24;
            } else if (m == pref3) {
                w += 0.14;
            }
            true_b[i * N_OBS + m] = w;
            rsum += w;
        }
        for (int m = 0; m < N_OBS; m++) {
            true_b[i * N_OBS + m] /= rsum;
        }
    }

    for (int s = 0; s < N_SEQS; s++) {
        rng = lcg_next(rng);
        double u0 = (double)(rng & 1048575LL) / 1048576.0;
        int st = sample_cdf(true_pi, 0, N_STATES, u0);
        for (int t = 0; t < SEQ_LEN; t++) {
            rng = lcg_next(rng);
            double ue = (double)(rng & 1048575LL) / 1048576.0;
            hb->obs[s * SEQ_LEN + t] = sample_cdf(true_b, st * N_OBS, N_OBS, ue);
            rng = lcg_next(rng);
            double ut = (double)(rng & 1048575LL) / 1048576.0;
            st = sample_cdf(true_a, st * N_STATES, N_STATES, ut);
        }
    }

    /* Perturbed initial parameters for Baum-Welch EM */
    double ipi_sum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        rng = lcg_next(rng);
        double w = 1.0 + (double)(rng & 511LL) / 1024.0;
        hb->pi[i] = w;
        ipi_sum += w;
    }
    for (int i = 0; i < N_STATES; i++) {
        hb->pi[i] /= ipi_sum;
    }

    for (int i = 0; i < N_STATES; i++) {
        double rsum = 0.0;
        for (int j = 0; j < N_STATES; j++) {
            rng = lcg_next(rng);
            double w = 0.06 + (double)(rng & 511LL) / 8192.0;
            if (j == i) {
                w += 0.20;
            }
            hb->a[i * N_STATES + j] = w;
            rsum += w;
        }
        for (int j = 0; j < N_STATES; j++) {
            hb->a[i * N_STATES + j] /= rsum;
        }
    }

    for (int i = 0; i < N_STATES; i++) {
        double rsum = 0.0;
        for (int m = 0; m < N_OBS; m++) {
            rng = lcg_next(rng);
            double w = 0.06 + (double)(rng & 511LL) / 8192.0;
            if (m == i) {
                w += 0.12;
            }
            hb->b[i * N_OBS + m] = w;
            rsum += w;
        }
        for (int m = 0; m < N_OBS; m++) {
            hb->b[i * N_OBS + m] /= rsum;
        }
    }
}

static double forward_scaled(HmmBuf *hb, int seq_off) {
    int o0 = hb->obs[seq_off];
    double s0 = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        double v = hb->pi[i] * hb->b[i * N_OBS + o0];
        hb->alpha[i] = v;
        s0 += v;
    }
    double c0 = s0 > 1.0e-300 ? 1.0 / s0 : 1.0;
    hb->scale[0] = c0;
    for (int i = 0; i < N_STATES; i++) {
        hb->alpha[i] *= c0;
    }
    double ll = -ln_pos(c0);

    for (int t = 1; t < SEQ_LEN; t++) {
        int ot = hb->obs[seq_off + t];
        int prev = (t - 1) * N_STATES;
        int cur = t * N_STATES;
        double st = 0.0;
        for (int j = 0; j < N_STATES; j++) {
            double acc = 0.0;
            for (int i = 0; i < N_STATES; i++) {
                acc += hb->alpha[prev + i] * hb->a[i * N_STATES + j];
            }
            double v = acc * hb->b[j * N_OBS + ot];
            hb->alpha[cur + j] = v;
            st += v;
        }
        double ct = st > 1.0e-300 ? 1.0 / st : 1.0;
        hb->scale[t] = ct;
        for (int j = 0; j < N_STATES; j++) {
            hb->alpha[cur + j] *= ct;
        }
        ll -= ln_pos(ct);
    }
    return ll;
}

static void backward_scaled(HmmBuf *hb, int seq_off) {
    int last = (SEQ_LEN - 1) * N_STATES;
    double clast = hb->scale[SEQ_LEN - 1];
    for (int i = 0; i < N_STATES; i++) {
        hb->beta[last + i] = clast;
    }
    for (int t = SEQ_LEN - 2; t >= 0; t--) {
        int onext = hb->obs[seq_off + t + 1];
        int cur = t * N_STATES;
        int nxt = (t + 1) * N_STATES;
        double ct = hb->scale[t];
        for (int i = 0; i < N_STATES; i++) {
            double acc = 0.0;
            int arow = i * N_STATES;
            for (int j = 0; j < N_STATES; j++) {
                acc += hb->a[arow + j] * hb->b[j * N_OBS + onext] * hb->beta[nxt + j];
            }
            hb->beta[cur + i] = acc * ct;
        }
    }
}

static void accumulate_estep(HmmBuf *hb, int seq_off, double *max_g_err, double *max_x_err) {
    for (int t = 0; t < SEQ_LEN - 1; t++) {
        int ot = hb->obs[seq_off + t];
        int onext = hb->obs[seq_off + t + 1];
        int cur = t * N_STATES;
        int nxt = (t + 1) * N_STATES;
        double inv_ct = 1.0 / hb->scale[t];
        double gsum = 0.0;
        double xsum = 0.0;
        for (int i = 0; i < N_STATES; i++) {
            double ai = hb->alpha[cur + i];
            double gi = ai * hb->beta[cur + i] * inv_ct;
            gsum += gi;
            if (t == 0) {
                hb->pi_acc[i] += gi;
            }
            hb->a_den[i] += gi;
            hb->b_den[i] += gi;
            hb->b_num[i * N_OBS + ot] += gi;
            int arow = i * N_STATES;
            for (int j = 0; j < N_STATES; j++) {
                double xij = ai * hb->a[arow + j] * hb->b[j * N_OBS + onext] * hb->beta[nxt + j];
                hb->a_num[arow + j] += xij;
                xsum += xij;
            }
        }
        *max_g_err = fmax_d(*max_g_err, fabs_d(gsum - 1.0));
        *max_x_err = fmax_d(*max_x_err, fabs_d(xsum - 1.0));
    }
    int last = (SEQ_LEN - 1) * N_STATES;
    int olast = hb->obs[seq_off + SEQ_LEN - 1];
    double inv_cl = 1.0 / hb->scale[SEQ_LEN - 1];
    double gsum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        double gi = hb->alpha[last + i] * hb->beta[last + i] * inv_cl;
        gsum += gi;
        hb->b_den[i] += gi;
        hb->b_num[i * N_OBS + olast] += gi;
    }
    *max_g_err = fmax_d(*max_g_err, fabs_d(gsum - 1.0));
}

static void mstep_update(HmmBuf *hb) {
    double pi_sum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        pi_sum += hb->pi_acc[i];
    }
    double pi_den = pi_sum + (double)N_STATES * EPS_FLOOR;
    for (int i = 0; i < N_STATES; i++) {
        hb->pi[i] = (hb->pi_acc[i] + EPS_FLOOR) / pi_den;
    }

    for (int i = 0; i < N_STATES; i++) {
        double aden = hb->a_den[i] + (double)N_STATES * EPS_FLOOR;
        int arow = i * N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            hb->a[arow + j] = (hb->a_num[arow + j] + EPS_FLOOR) / aden;
        }
    }

    for (int i = 0; i < N_STATES; i++) {
        double bden = hb->b_den[i] + (double)N_OBS * EPS_FLOOR;
        int brow = i * N_OBS;
        for (int m = 0; m < N_OBS; m++) {
            hb->b[brow + m] = (hb->b_num[brow + m] + EPS_FLOOR) / bden;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }
    int n_iters = BASE_ITERS * scale;
    HmmBuf *hb = (HmmBuf *)calloc(1, sizeof(HmmBuf));
    if (!hb) {
        return 1;
    }

    init_data_and_model(hb);

    double ll_init = 0.0;
    double ll_prev = -1.0e30;
    double ll_final = 0.0;
    int mono_ok = 0;
    double max_g_err = 0.0;
    double max_x_err = 0.0;
    uint64_t param_h = 14695981039346656037ULL;
    uint64_t path_h = 14695981039346656037ULL;

    for (int it = 0; it < n_iters; it++) {
        for (int i = 0; i < N_STATES; i++) {
            hb->pi_acc[i] = 0.0;
            hb->a_den[i] = 0.0;
            hb->b_den[i] = 0.0;
        }
        for (int k = 0; k < N_TRANS; k++) {
            hb->a_num[k] = 0.0;
        }
        for (int k = 0; k < N_EMIT; k++) {
            hb->b_num[k] = 0.0;
        }

        double iter_ll = 0.0;
        for (int s = 0; s < N_SEQS; s++) {
            int seq_off = s * SEQ_LEN;
            iter_ll += forward_scaled(hb, seq_off);
            backward_scaled(hb, seq_off);
            accumulate_estep(hb, seq_off, &max_g_err, &max_x_err);
        }
        mstep_update(hb);

        if (it == 0) {
            ll_init = iter_ll;
        } else if (iter_ll >= ll_prev - 1.0e-7) {
            mono_ok += 1;
        }
        ll_prev = iter_ll;
        ll_final = iter_ll;
        param_h = fnv64_step(param_h, round_i64(iter_ll * 10000.0));
    }

    /* Fold trained parameters into param_fnv64 */
    for (int i = 0; i < N_STATES; i++) {
        param_h = fnv64_step(param_h, round_i64(hb->pi[i] * 1.0e9));
    }
    for (int k = 0; k < N_TRANS; k++) {
        param_h = fnv64_step(param_h, round_i64(hb->a[k] * 1.0e9));
    }
    for (int k = 0; k < N_EMIT; k++) {
        param_h = fnv64_step(param_h, round_i64(hb->b[k] * 1.0e9));
    }

    /* Final posterior MAP decoding + entropy */
    int64_t transitions = 0;
    int64_t state0_count = 0;
    double post_entropy = 0.0;
    for (int s = 0; s < N_SEQS; s++) {
        int seq_off = s * SEQ_LEN;
        (void)forward_scaled(hb, seq_off);
        backward_scaled(hb, seq_off);
        int prev_st = -1;
        for (int t = 0; t < SEQ_LEN; t++) {
            int cur = t * N_STATES;
            double inv_ct = 1.0 / hb->scale[t];
            int best_i = 0;
            double best_g = -1.0;
            for (int i = 0; i < N_STATES; i++) {
                double gi = hb->alpha[cur + i] * hb->beta[cur + i] * inv_ct;
                if (gi > best_g) {
                    best_g = gi;
                    best_i = i;
                }
                if (gi > 1.0e-15) {
                    post_entropy -= gi * ln_pos(gi);
                }
            }
            if (best_i == 0) {
                state0_count += 1;
            }
            if (prev_st >= 0 && best_i != prev_st) {
                transitions += 1;
            }
            prev_st = best_i;
            path_h = fnv64_step(path_h, (int64_t)best_i);
        }
    }

    printf("bio_hmm_forward_backward scale=%d states=%d obs=%d seqs=%d seq_len=%d iters=%d\n",
           scale, N_STATES, N_OBS, N_SEQS, SEQ_LEN, n_iters);
    printf("em ll_init_e4=%lld ll_final_e4=%lld ll_gain_e4=%lld "
           "mono_ok=%d/%d max_gamma_err_e12=%lld max_xi_err_e12=%lld\n",
           (long long)round_i64(ll_init * 10000.0),
           (long long)round_i64(ll_final * 10000.0),
           (long long)round_i64((ll_final - ll_init) * 10000.0),
           mono_ok,
           n_iters > 1 ? n_iters - 1 : 0,
           (long long)round_i64(max_g_err * 1.0e12),
           (long long)round_i64(max_x_err * 1.0e12));
    printf("decode transitions=%lld post_entropy_e4=%lld state0_count=%lld\n",
           (long long)transitions,
           (long long)round_i64(post_entropy * 10000.0),
           (long long)state0_count);
    printf("result param_fnv64=%016llx path_fnv64=%016llx\n",
           (unsigned long long)param_h,
           (unsigned long long)path_h);

    free(hb);
    return 0;
}
