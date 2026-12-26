/*
 * 64-State Dense HMM Viterbi Dynamic-Programming Decoder Benchmark (C99).
 *
 * Wave 96 benchmark: w96_bench_12_viterbi_dense
 *   - N_STATES = 64 hidden states
 *   - N_OBS    = 32 discrete observation symbols
 *   - SEQ_LEN  = 4096 sequence length (T = 4096)
 *   - Log-space IEEE-754 double precision (compiled with -O3 -ffp-contract=off -lm)
 *   - Transposed log-transition matrix log_trans_t[j * 64 + i] for unit-stride inner loop
 *   - Prints deterministic optimal path FNV-1a checksum and exact IEEE-754 max log-prob hex
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_STATES 64
#define N_OBS 32
#define SEQ_LEN 4096

static const double NEG_INF = -1.0e300;
static const double LN2_VAL = 0.69314718055994530942;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double ln_exact(double x) {
    double m = x;
    int64_t e = 0;
    while (m > 1.5) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.75) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double s = 1.0 / 13.0 + u2 * (1.0 / 15.0);
    s = 1.0 / 11.0 + u2 * s;
    s = 1.0 / 9.0 + u2 * s;
    s = 1.0 / 7.0 + u2 * s;
    s = 1.0 / 5.0 + u2 * s;
    s = 1.0 / 3.0 + u2 * s;
    s = 1.0 + u2 * s;
    return 2.0 * u * s + (double)e * LN2_VAL;
}

static inline uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    h ^= (uint64_t)b;
    h *= 1099511628211ULL;
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static inline uint64_t f64_to_bits(double x) {
    uint64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

int main(void) {
    double log_init[N_STATES];
    double log_trans_t[N_STATES * N_STATES];
    double log_emit[N_STATES * N_OBS];
    int32_t obs[SEQ_LEN];

    int32_t *backptr = (int32_t *)malloc((size_t)SEQ_LEN * (size_t)N_STATES * sizeof(int32_t));
    int32_t *path = (int32_t *)malloc((size_t)SEQ_LEN * sizeof(int32_t));
    if (!backptr || !path) {
        free(backptr);
        free(path);
        return 1;
    }

    int64_t seed = 96124096LL;

    /* 1. Initial state log-probabilities (normalized). */
    double init_w[N_STATES];
    double init_sum = 0.0;
    for (int s = 0; s < N_STATES; s++) {
        seed = lcg_next(seed);
        double w = 0.25 + (double)(seed & 65535LL) / 65536.0;
        init_w[s] = w;
        init_sum = init_sum + w;
    }
    for (int s = 0; s < N_STATES; s++) {
        log_init[s] = ln_exact(init_w[s] / init_sum);
    }

    /* 2. Dense 64x64 transition matrix (stored transposed as log_trans_t[j * 64 + i]). */
    double row_w[N_STATES];
    for (int i = 0; i < N_STATES; i++) {
        double row_sum = 0.0;
        for (int j = 0; j < N_STATES; j++) {
            seed = lcg_next(seed);
            double base = 0.02 + (double)(seed & 16383LL) / 16384.0 * 0.08;
            int d = j - i;
            if (d < 0) {
                d = -d;
            }
            if (d > 32) {
                d = 64 - d;
            }
            double bonus = (d == 0) ? 2.40 : (d == 1) ? 0.85 : (d == 2) ? 0.30 : 0.0;
            double w = base + bonus;
            row_w[j] = w;
            row_sum = row_sum + w;
        }
        for (int j = 0; j < N_STATES; j++) {
            log_trans_t[j * N_STATES + i] = ln_exact(row_w[j] / row_sum);
        }
    }

    /* 3. Dense 64x32 emission matrix (normalized per state). */
    double emit_w[N_OBS];
    for (int s = 0; s < N_STATES; s++) {
        int pref0 = s & 31;
        int pref1 = (s * 3 + 7) & 31;
        double row_sum = 0.0;
        for (int o = 0; o < N_OBS; o++) {
            seed = lcg_next(seed);
            double base = 0.05 + (double)(seed & 16383LL) / 16384.0 * 0.15;
            double bonus = (o == pref0) ? 1.80 : (o == pref1) ? 0.90 : 0.0;
            double w = base + bonus;
            emit_w[o] = w;
            row_sum = row_sum + w;
        }
        for (int o = 0; o < N_OBS; o++) {
            log_emit[s * N_OBS + o] = ln_exact(emit_w[o] / row_sum);
        }
    }

    /* 4. Deterministic observation sequence of length T = 4096. */
    int cur_state = 0;
    for (int t = 0; t < SEQ_LEN; t++) {
        seed = lcg_next(seed);
        int r_step = (int)(seed & 1023LL);
        if (r_step < 560) {
            cur_state = cur_state;
        } else if (r_step < 760) {
            cur_state = (cur_state + 1) & 63;
        } else if (r_step < 900) {
            cur_state = (cur_state + 63) & 63;
        } else {
            cur_state = (cur_state + 3 + (r_step & 7)) & 63;
        }
        seed = lcg_next(seed);
        int r_obs = (int)(seed & 255LL);
        int sym = 0;
        if (r_obs < 140) {
            sym = cur_state & 31;
        } else if (r_obs < 210) {
            sym = (cur_state * 3 + 7) & 31;
        } else {
            sym = (int)((seed >> 8) & 31LL);
        }
        obs[t] = sym;
    }

    /* 5. Viterbi forward DP (t = 0 initialization). */
    double dp_a[N_STATES];
    double dp_b[N_STATES];
    double *dp_prev = dp_a;
    double *dp_curr = dp_b;

    int obs0 = obs[0];
    for (int s = 0; s < N_STATES; s++) {
        dp_prev[s] = log_init[s] + log_emit[s * N_OBS + obs0];
        backptr[s] = 0;
    }

    /* 6. Viterbi forward DP (t = 1 .. T-1). */
    for (int t = 1; t < SEQ_LEN; t++) {
        int obs_t = obs[t];
        int t_off = t * N_STATES;
        for (int j = 0; j < N_STATES; j++) {
            int row_off = j * N_STATES;
            double best_score = NEG_INF;
            int best_prev = 0;
            for (int i = 0; i < N_STATES; i++) {
                double cand = dp_prev[i] + log_trans_t[row_off + i];
                if (cand > best_score) {
                    best_score = cand;
                    best_prev = i;
                }
            }
            dp_curr[j] = best_score + log_emit[j * N_OBS + obs_t];
            backptr[t_off + j] = best_prev;
        }
        double *tmp = dp_prev;
        dp_prev = dp_curr;
        dp_curr = tmp;
    }

    /* 7. Termination: find optimal final state. */
    double max_log_prob = NEG_INF;
    int best_last = 0;
    for (int s = 0; s < N_STATES; s++) {
        if (dp_prev[s] > max_log_prob) {
            max_log_prob = dp_prev[s];
            best_last = s;
        }
    }

    /* 8. Backtracking from T-1 down to 0. */
    path[SEQ_LEN - 1] = best_last;
    int cur = best_last;
    for (int t = SEQ_LEN - 1; t > 0; t--) {
        cur = backptr[t * N_STATES + cur];
        path[t - 1] = cur;
    }

    /* 9. Checksum & summary metrics. */
    uint64_t path_hash = 14695981039346656037ULL;
    int64_t path_sum = 0;
    int64_t switches = 0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int st = path[t];
        path_hash = fnv64_i64(path_hash, (int64_t)st);
        path_sum += (int64_t)st;
        if (t > 0 && st != path[t - 1]) {
            switches++;
        }
    }

    uint64_t max_bits = f64_to_bits(max_log_prob);
    printf("w96_viterbi_dense states=%d obs=%d T=%d path_fnv64=%016llx max_log_prob_hex=%016llx switches=%lld path_sum=%lld first=%d last=%d\n",
           N_STATES,
           N_OBS,
           SEQ_LEN,
           (unsigned long long)path_hash,
           (unsigned long long)max_bits,
           (long long)switches,
           (long long)path_sum,
           path[0],
           path[SEQ_LEN - 1]);

    free(backptr);
    free(path);
    return 0;
}
