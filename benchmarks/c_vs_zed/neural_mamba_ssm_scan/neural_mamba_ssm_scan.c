/* Mamba Selective State Space Model (SSM) Associative Scan Benchmark (C99 Reference).
 *
 * Workload: Mamba Selective SSM forward pass with causal depthwise 1D convolution (K=4),
 *           SiLU activation, input-dependent selective discretization (softplus dt, B, C,
 *           ZOH A_bar = exp(dt * A), B_bar * x), parallel Blelloch associative prefix scan
 *           over affine transitions (A_bar, B_bar * x), exact sequential recurrence parity
 *           verification, and SiLU output gating in IEEE-754 f64.
 * Scaling:  Linear O(N) via channel count D = BASE_CHANNELS * scale (L=256, N_state=16, K=4).
 * Parity:   Bit-identical stdout with Pure-Zed (-ffp-contract=off, pure-arithmetic exp/ln).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SEQ_L = 256,
    D_STATE = 16,
    D_CONV = 4,
    BASE_CHANNELS = 128,
    O_XIN = 0,
    O_ZIN = 256,
    O_XCONV = 512,
    O_XACT = 768,
    O_DT = 1024,
    O_YSSM = 1280,
    O_YOUT = 1536,
    O_AORIG = 1792,
    O_BORIG = 2048,
    O_ASCAN = 2304,
    O_BSCAN = 2560,
    O_WCONV = 2816,
    O_HFINAL = 2820,
    ARENA_LEN = 2836
};

typedef struct {
    double y_sum;
    double h_sum;
    double max_err;
    uint32_t hh;
    uint32_t hl;
} Stats;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
                 - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
              + r * (1.0 / 3628800.0
              + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
              + r * (1.0 / 720.0
              + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
             + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : (0 - k);
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return -1.0e30;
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

static double sigmoid_d(double x) {
    if (x >= 0.0) {
        return 1.0 / (1.0 + fast_exp(0.0 - x));
    }
    double ex = fast_exp(x);
    return ex / (1.0 + ex);
}

static double silu_d(double x) {
    return x * sigmoid_d(x);
}

static double softplus_d(double x) {
    if (x > 20.0) {
        return x;
    }
    if (x < -20.0) {
        return fast_exp(x);
    }
    return fast_ln(1.0 + fast_exp(x));
}

static void fnv64_mix_u32(uint32_t *hi, uint32_t *lo, uint32_t v) {
    uint64_t h = ((uint64_t)(*hi) << 32) | (uint64_t)(*lo);
    h ^= (uint64_t)v;
    h *= 1099511628211ULL;
    *hi = (uint32_t)(h >> 32);
    *lo = (uint32_t)(h & 0xffffffffU);
}

static void fnv64_range(uint32_t *hi, uint32_t *lo, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        int64_t q = round_i64(a[off + i] * 1.0e6);
        uint64_t u = (uint64_t)q;
        fnv64_mix_u32(hi, lo, (uint32_t)(u & 0xffffffffU));
        fnv64_mix_u32(hi, lo, (uint32_t)(u >> 32));
    }
}

static void blelloch_ssm_scan(double *m) {
    for (int t = 0; t < SEQ_L; t++) {
        m[O_ASCAN + t] = m[O_AORIG + t];
        m[O_BSCAN + t] = m[O_BORIG + t];
    }
    for (int stride = 1; stride < SEQ_L; stride = stride * 2) {
        int step = stride * 2;
        for (int idx = step - 1; idx < SEQ_L; idx += step) {
            int left = idx - stride;
            double a_l = m[O_ASCAN + left];
            double b_l = m[O_BSCAN + left];
            double a_r = m[O_ASCAN + idx];
            double b_r = m[O_BSCAN + idx];
            m[O_ASCAN + idx] = a_r * a_l;
            m[O_BSCAN + idx] = a_r * b_l + b_r;
        }
    }
    m[O_ASCAN + SEQ_L - 1] = 1.0;
    m[O_BSCAN + SEQ_L - 1] = 0.0;
    for (int stride = SEQ_L / 2; stride >= 1; stride = stride / 2) {
        int step = stride * 2;
        for (int idx = step - 1; idx < SEQ_L; idx += step) {
            int left = idx - stride;
            double a_l = m[O_ASCAN + left];
            double b_l = m[O_BSCAN + left];
            double a_r = m[O_ASCAN + idx];
            double b_r = m[O_BSCAN + idx];
            m[O_ASCAN + left] = a_r;
            m[O_BSCAN + left] = b_r;
            m[O_ASCAN + idx] = a_l * a_r;
            m[O_BSCAN + idx] = a_l * b_r + b_l;
        }
    }
}

static void run_channel(double *m, Stats *st, int ch) {
    int64_t seed = 104729LL + (int64_t)ch * 7919LL;
    for (int t = 0; t < SEQ_L; t++) {
        seed = lcg_next(seed);
        m[O_XIN + t] = (double)((seed % 2001LL) - 1000LL) * 0.0008;
        seed = lcg_next(seed);
        m[O_ZIN + t] = (double)((seed % 2001LL) - 1000LL) * 0.0008;
        m[O_YSSM + t] = 0.0;
    }
    for (int k = 0; k < D_CONV; k++) {
        seed = lcg_next(seed);
        m[O_WCONV + k] = (double)((seed % 2001LL) - 1000LL) * 0.00045;
    }
    seed = lcg_next(seed);
    double b_conv = (double)((seed % 2001LL) - 1000LL) * 0.0001;
    seed = lcg_next(seed);
    double w_dt = (double)((seed % 2001LL) - 1000LL) * 0.0004;
    seed = lcg_next(seed);
    double b_dt = (double)((seed % 2001LL) - 1000LL) * 0.0003 - 1.2;
    seed = lcg_next(seed);
    double d_skip = (double)((seed % 2001LL) - 1000LL) * 0.0003 + 0.5;

    for (int t = 0; t < SEQ_L; t++) {
        double acc = b_conv;
        for (int k = 0; k < D_CONV; k++) {
            int j = t - k;
            if (j >= 0) {
                acc = acc + m[O_WCONV + k] * m[O_XIN + j];
            }
        }
        m[O_XCONV + t] = acc;
        double xa = silu_d(acc);
        m[O_XACT + t] = xa;
        m[O_DT + t] = softplus_d(w_dt * xa + b_dt);
    }

    double max_err = st->max_err;
    for (int n = 0; n < D_STATE; n++) {
        seed = lcg_next(seed);
        double a_log = (double)((seed % 2001LL) - 1000LL) * 0.00035 - 0.45 - 0.08 * (double)n;
        double a_val = 0.0 - fast_exp(a_log);
        seed = lcg_next(seed);
        double w_b = (double)((seed % 2001LL) - 1000LL) * 0.0004;
        seed = lcg_next(seed);
        double b_b = (double)((seed % 2001LL) - 1000LL) * 0.0002;
        seed = lcg_next(seed);
        double w_c = (double)((seed % 2001LL) - 1000LL) * 0.0004;
        seed = lcg_next(seed);
        double b_c = (double)((seed % 2001LL) - 1000LL) * 0.0002;

        for (int t = 0; t < SEQ_L; t++) {
            double dt_t = m[O_DT + t];
            double xa_t = m[O_XACT + t];
            double b_t = w_b * xa_t + b_b;
            m[O_AORIG + t] = fast_exp(dt_t * a_val);
            m[O_BORIG + t] = dt_t * b_t * xa_t;
        }

        blelloch_ssm_scan(m);

        double h_seq = 0.0;
        double h_last = 0.0;
        for (int t = 0; t < SEQ_L; t++) {
            double a_t = m[O_AORIG + t];
            double b_t = m[O_BORIG + t];
            double h_scan = a_t * m[O_BSCAN + t] + b_t;
            h_seq = a_t * h_seq + b_t;
            double diff = fabs_d(h_scan - h_seq);
            if (diff > max_err) {
                max_err = diff;
            }
            double c_t = w_c * m[O_XACT + t] + b_c;
            m[O_YSSM + t] = m[O_YSSM + t] + c_t * h_scan;
            h_last = h_scan;
        }
        m[O_HFINAL + n] = h_last;
        st->h_sum = st->h_sum + h_last;
    }
    st->max_err = max_err;

    double ys = st->y_sum;
    for (int t = 0; t < SEQ_L; t++) {
        double y_val = (m[O_YSSM + t] + d_skip * m[O_XACT + t]) * silu_d(m[O_ZIN + t]);
        m[O_YOUT + t] = y_val;
        ys = ys + y_val;
    }
    st->y_sum = ys;
    fnv64_range(&st->hh, &st->hl, m, O_YOUT, SEQ_L);
    fnv64_range(&st->hh, &st->hl, m, O_HFINAL, D_STATE);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    if (acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int channels = BASE_CHANNELS * scale;
    double *mem = (double *)calloc((size_t)ARENA_LEN, sizeof(double));
    if (!mem) {
        return 1;
    }
    Stats st;
    st.y_sum = 0.0;
    st.h_sum = 0.0;
    st.max_err = 0.0;
    st.hh = 3421674724U;
    st.hl = 2216829733U;
    for (int ch = 0; ch < channels; ch++) {
        run_channel(mem, &st, ch);
    }
    printf(
        "neural_mamba_ssm_scan scale=%d L=%d D=%d N=%d K=%d "
        "y_e6=%lld h_e6=%lld err_e12=%lld fnv64=%08x%08x\n",
        scale,
        SEQ_L,
        channels,
        D_STATE,
        D_CONV,
        (long long)round_i64(st.y_sum * 1.0e6),
        (long long)round_i64(st.h_sum * 1.0e6),
        (long long)round_i64(st.max_err * 1.0e12),
        st.hh,
        st.hl
    );
    free(mem);
    return 0;
}
