/* 32-State Hidden Markov Model (HMM) Log-Space Viterbi + Forward-Backward DP.
 * Reference C99 implementation (zero libm dependency for bit-exact f64 parity).
 *
 * Scales:
 *   1x (arg=1 or arg=512):   T = 512,  N = 32 states, M = 64 symbols
 *   8x (arg=8 or arg=4096):  T = 4096, N = 32 states, M = 64 symbols
 *
 * Compile:
 *   gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       viterbi_hmm.c -o viterbi_hmm_c
 */
#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define N_STATES 32
#define M_OBS 64
#define BASE_T 512
#define NEG_INF (-1.0e300)
#define LN2 0.693147180559945309417
#define INV_LN2 1.44269504088896340736

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static Fnv64 fnv64_init(void) {
    Fnv64 h;
    h.hi = 0xcbf29ce4u;
    h.lo = 0x84222325u;
    return h;
}

static Fnv64 fnv64_byte(Fnv64 h, uint32_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (b & 0xffu));
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo_prod = lo * 435ULL;
    uint64_t carry = lo_prod >> 32;
    uint64_t hi_prod = hi * 435ULL + lo * 256ULL + carry;
    Fnv64 out;
    out.hi = (uint32_t)(hi_prod & 0xffffffffULL);
    out.lo = (uint32_t)(lo_prod & 0xffffffffULL);
    return out;
}

static Fnv64 fnv64_u32(Fnv64 h, uint32_t v) {
    h = fnv64_byte(h, v & 0xffu);
    h = fnv64_byte(h, (v >> 8) & 0xffu);
    h = fnv64_byte(h, (v >> 16) & 0xffu);
    h = fnv64_byte(h, (v >> 24) & 0xffu);
    return h;
}

typedef struct {
    uint32_t hi;
    uint32_t lo;
} F64Words;

static F64Words f64_ieee_words(double x) {
    F64Words w;
    if (x == 0.0) {
        w.hi = 0u;
        w.lo = 0u;
        return w;
    }
    uint32_t sign = (x < 0.0) ? 1u : 0u;
    double ax = (x < 0.0) ? (0.0 - x) : x;
    int e = 1023;
    while (ax >= 2.0 && e < 2046) {
        ax = ax * 0.5;
        e = e + 1;
    }
    while (ax < 1.0 && e > 0) {
        ax = ax * 2.0;
        e = e - 1;
    }
    double frac = (e > 0) ? (ax - 1.0) : (ax * 0.5);
    double t = frac * 1048576.0;
    int64_t m_hi = (int64_t)t;
    int64_t m_lo = (int64_t)((t - (double)m_hi) * 4294967296.0);
    w.hi = sign * 2147483648u + (uint32_t)e * 1048576u + (uint32_t)m_hi;
    w.lo = (uint32_t)m_lo;
    return w;
}

static Fnv64 fnv64_f64(Fnv64 h, double x) {
    F64Words w = f64_ieee_words(x);
    h = fnv64_u32(h, w.lo);
    h = fnv64_u32(h, w.hi);
    return h;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static void init_pow2_neg(double *tbl) {
    double p = 1.0;
    for (int k = 0; k < 64; k++) {
        tbl[k] = p;
        p = p * 0.5;
    }
}

/* Deterministic IEEE-754 exp(d) for d <= 0.0. */
static double det_exp_neg(double d, const double *pow2_neg) {
    if (d < -40.0) {
        return 0.0;
    }
    int k = (int)((0.0 - d) * INV_LN2 + 0.5);
    if (k < 0) k = 0;
    if (k > 63) k = 63;
    double r = d + (double)k * LN2;
    double term = 1.0;
    double sum = 1.0;
    for (int i = 1; i <= 14; i++) {
        term = term * r / (double)i;
        sum = sum + term;
    }
    return sum * pow2_neg[k];
}

/* Deterministic IEEE-754 natural log(x) for x > 0.0. */
static double det_log(double x) {
    double m = x;
    int e = 0;
    while (m >= 2.0) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0) {
        m = m * 2.0;
        e = e - 1;
    }
    double y = (m - 1.0) / (m + 1.0);
    double y2 = y * y;
    double term = y;
    double sum = 0.0;
    for (int i = 1; i <= 21; i += 2) {
        sum = sum + term / (double)i;
        term = term * y2;
    }
    return 2.0 * sum + (double)e * LN2;
}

static double logsumexp_n(const double *v, int n, const double *pow2_neg) {
    double mx = v[0];
    for (int i = 1; i < n; i++) {
        if (v[i] > mx) {
            mx = v[i];
        }
    }
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        acc = acc + det_exp_neg(v[i] - mx, pow2_neg);
    }
    return mx + det_log(acc);
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static void init_hmm(double *log_pi, double *log_a, double *log_b) {
    int64_t seed = 135792468LL;

    double pi_sum = 0.0;
    for (int i = 0; i < N_STATES; i++) {
        seed = lcg_next(seed);
        double w = 1.0 + (double)(seed % 1000LL) * 0.004;
        log_pi[i] = w;
        pi_sum = pi_sum + w;
    }
    for (int i = 0; i < N_STATES; i++) {
        log_pi[i] = det_log(log_pi[i] / pi_sum);
    }

    for (int i = 0; i < N_STATES; i++) {
        double row_sum = 0.0;
        for (int j = 0; j < N_STATES; j++) {
            seed = lcg_next(seed);
            int d = (j - i + N_STATES) % N_STATES;
            double base = (d == 0) ? 14.0 : ((d == 1 || d == N_STATES - 1) ? 4.0 : 0.35);
            double w = base + (double)(seed % 1000LL) * 0.001;
            log_a[i * N_STATES + j] = w;
            row_sum = row_sum + w;
        }
        for (int j = 0; j < N_STATES; j++) {
            log_a[i * N_STATES + j] = det_log(log_a[i * N_STATES + j] / row_sum);
        }
    }

    for (int i = 0; i < N_STATES; i++) {
        double row_sum = 0.0;
        int center = (i * 2) % M_OBS;
        for (int k = 0; k < M_OBS; k++) {
            seed = lcg_next(seed);
            int dist = k - center;
            if (dist < 0) dist = -dist;
            if (dist > M_OBS / 2) dist = M_OBS - dist;
            double peak = (dist <= 2) ? (6.0 - (double)dist * 1.5) : 0.25;
            double w = peak + (double)(seed % 1000LL) * 0.0008;
            log_b[i * M_OBS + k] = w;
            row_sum = row_sum + w;
        }
        for (int k = 0; k < M_OBS; k++) {
            log_b[i * M_OBS + k] = det_log(log_b[i * M_OBS + k] / row_sum);
        }
    }
}

static void generate_obs(int *obs, int seq_t) {
    int64_t seed = 987654321LL;
    int state = 3;
    for (int t = 0; t < seq_t; t++) {
        seed = lcg_next(seed);
        int r = (int)(seed % 100LL);
        /* r < 58 stays in current state (no self-assignment). */
        if (r >= 58) {
            if (r < 79) {
                state = (state + 1) % N_STATES;
            } else if (r < 93) {
                state = (state + N_STATES - 1) % N_STATES;
            } else {
                state = (int)((seed / 100LL) % N_STATES);
            }
        }
        seed = lcg_next(seed);
        int jitter = (int)(seed % 5LL) - 2;
        int sym = (state * 2 + jitter + M_OBS) % M_OBS;
        obs[t] = sym;
    }
}

static double run_viterbi(
    const double *log_pi,
    const double *log_a,
    const double *log_b,
    const int *obs,
    int seq_t,
    int *bp,
    int *path
) {
    double prev[N_STATES];
    double curr[N_STATES];
    int o0 = obs[0];
    for (int j = 0; j < N_STATES; j++) {
        prev[j] = log_pi[j] + log_b[j * M_OBS + o0];
        bp[j] = 0;
    }
    for (int t = 1; t < seq_t; t++) {
        int ot = obs[t];
        for (int j = 0; j < N_STATES; j++) {
            double best_v = prev[0] + log_a[j];
            int best_i = 0;
            for (int i = 1; i < N_STATES; i++) {
                double cand = prev[i] + log_a[i * N_STATES + j];
                if (cand > best_v) {
                    best_v = cand;
                    best_i = i;
                }
            }
            curr[j] = best_v + log_b[j * M_OBS + ot];
            bp[t * N_STATES + j] = best_i;
        }
        for (int j = 0; j < N_STATES; j++) {
            prev[j] = curr[j];
        }
    }
    double best_final = prev[0];
    int best_s = 0;
    for (int i = 1; i < N_STATES; i++) {
        if (prev[i] > best_final) {
            best_final = prev[i];
            best_s = i;
        }
    }
    path[seq_t - 1] = best_s;
    for (int t = seq_t - 1; t > 0; t--) {
        path[t - 1] = bp[t * N_STATES + path[t]];
    }
    return best_final;
}

static double run_forward(
    const double *log_pi,
    const double *log_a,
    const double *log_b,
    const int *obs,
    int seq_t,
    const double *pow2_neg,
    double *alpha
) {
    double tmp[N_STATES];
    int o0 = obs[0];
    for (int j = 0; j < N_STATES; j++) {
        alpha[j] = log_pi[j] + log_b[j * M_OBS + o0];
    }
    for (int t = 1; t < seq_t; t++) {
        int ot = obs[t];
        int prev_off = (t - 1) * N_STATES;
        int cur_off = t * N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            for (int i = 0; i < N_STATES; i++) {
                tmp[i] = alpha[prev_off + i] + log_a[i * N_STATES + j];
            }
            alpha[cur_off + j] = log_b[j * M_OBS + ot] + logsumexp_n(tmp, N_STATES, pow2_neg);
        }
    }
    int last_off = (seq_t - 1) * N_STATES;
    return logsumexp_n(alpha + last_off, N_STATES, pow2_neg);
}

static double run_backward_and_posterior(
    const double *log_pi,
    const double *log_a,
    const double *log_b,
    const int *obs,
    int seq_t,
    const double *pow2_neg,
    const double *alpha,
    double fwd_ll,
    int *post_state
) {
    double beta_next[N_STATES];
    double beta_cur[N_STATES];
    double tmp[N_STATES];

    for (int i = 0; i < N_STATES; i++) {
        beta_next[i] = 0.0;
    }

    int last_off = (seq_t - 1) * N_STATES;
    double best_g = alpha[last_off] - fwd_ll;
    int best_s = 0;
    for (int i = 1; i < N_STATES; i++) {
        double g = alpha[last_off + i] - fwd_ll;
        if (g > best_g) {
            best_g = g;
            best_s = i;
        }
    }
    post_state[seq_t - 1] = best_s;

    for (int t = seq_t - 2; t >= 0; t--) {
        int o_next = obs[t + 1];
        int cur_off = t * N_STATES;
        for (int i = 0; i < N_STATES; i++) {
            for (int j = 0; j < N_STATES; j++) {
                tmp[j] = log_a[i * N_STATES + j] + log_b[j * M_OBS + o_next] + beta_next[j];
            }
            beta_cur[i] = logsumexp_n(tmp, N_STATES, pow2_neg);
        }
        best_g = alpha[cur_off] + beta_cur[0] - fwd_ll;
        best_s = 0;
        for (int i = 1; i < N_STATES; i++) {
            double g = alpha[cur_off + i] + beta_cur[i] - fwd_ll;
            if (g > best_g) {
                best_g = g;
                best_s = i;
            }
        }
        post_state[t] = best_s;
        for (int i = 0; i < N_STATES; i++) {
            beta_next[i] = beta_cur[i];
        }
    }

    int o0 = obs[0];
    for (int i = 0; i < N_STATES; i++) {
        tmp[i] = log_pi[i] + log_b[i * M_OBS + o0] + beta_next[i];
    }
    return logsumexp_n(tmp, N_STATES, pow2_neg);
}

int main(int argc, char **argv) {
    int seq_t = BASE_T;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) {
            seq_t = (v <= 64) ? (v * BASE_T) : v;
        }
    }

    double pow2_neg[64];
    double log_pi[N_STATES];
    double log_a[N_STATES * N_STATES];
    double log_b[N_STATES * M_OBS];

    int *obs = (int *)malloc((size_t)seq_t * sizeof(int));
    int *bp = (int *)malloc((size_t)seq_t * (size_t)N_STATES * sizeof(int));
    int *path = (int *)malloc((size_t)seq_t * sizeof(int));
    int *post_state = (int *)malloc((size_t)seq_t * sizeof(int));
    double *alpha = (double *)malloc((size_t)seq_t * (size_t)N_STATES * sizeof(double));
    if (!obs || !bp || !path || !post_state || !alpha) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t t0 = now_ns();
    init_pow2_neg(pow2_neg);
    init_hmm(log_pi, log_a, log_b);
    generate_obs(obs, seq_t);

    double vit_ll = run_viterbi(log_pi, log_a, log_b, obs, seq_t, bp, path);
    double fwd_ll = run_forward(log_pi, log_a, log_b, obs, seq_t, pow2_neg, alpha);
    double bwd_ll = run_backward_and_posterior(
        log_pi, log_a, log_b, obs, seq_t, pow2_neg, alpha, fwd_ll, post_state
    );

    int transitions = 0;
    int post_agree = 0;
    Fnv64 h = fnv64_init();
    for (int t = 0; t < seq_t; t++) {
        if (t > 0 && path[t] != path[t - 1]) {
            transitions++;
        }
        if (path[t] == post_state[t]) {
            post_agree++;
        }
        h = fnv64_byte(h, (uint32_t)path[t]);
        h = fnv64_byte(h, (uint32_t)post_state[t]);
    }
    h = fnv64_f64(h, vit_ll);
    h = fnv64_f64(h, fwd_ll);
    h = fnv64_f64(h, bwd_ll);
    int64_t t1 = now_ns();

    printf(
        "bench=viterbi_hmm T=%d N=%d M=%d transitions=%d post_agree=%d\n"
        "result vit_ll_e6=%lld fwd_ll_e6=%lld bwd_ll_e6=%lld fnv64=%08x%08x\n",
        seq_t, N_STATES, M_OBS, transitions, post_agree,
        (long long)round_i64(vit_ll * 1.0e6),
        (long long)round_i64(fwd_ll * 1.0e6),
        (long long)round_i64(bwd_ll * 1.0e6),
        h.hi, h.lo
    );
    fprintf(stderr, "viterbi_hmm_c T=%d time_ms=%.4f\n", seq_t, (double)(t1 - t0) * 1e-6);

    free(obs);
    free(bp);
    free(path);
    free(post_state);
    free(alpha);
    return 0;
}
