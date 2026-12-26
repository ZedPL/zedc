/*
 * Deterministic Order-16 Autocorrelation + Levinson-Durbin LPC Vocoder Benchmark (C99 Reference).
 *
 * Implements a complete streaming speech LPC analysis/synthesis pipeline:
 *   - Deterministic 16 kHz voiced/unvoiced 3-formant speech-like PCM synthesis + pre-emphasis
 *   - 256-sample Hamming-windowed frames (50% overlap, hop=128)
 *   - Order-16 autocorrelation with rational lag window and diagonal floor
 *   - Order-16 Levinson-Durbin recursion producing PARCOR reflection & LPC predictor coefficients
 *   - Continuous-state inverse FIR analysis -> exact all-pole IIR round-trip verification
 *   - 6-bit RMS-adaptive residual quantization -> all-pole IIR vocoder synthesis + de-emphasis
 *
 * Compiles with: gcc -std=c99 -O3 -ffp-contract=off dsp_lpc_levinson.c -lm -o dsp_lpc_levinson_c
 * Bit-exact parity with Pure-Zed (`dsp_lpc_levinson.zed`, `PortCaps = []`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define LPC_ORDER 16
#define FRAME_LEN 256
#define HOP_LEN 128
#define N_FRAMES 4096

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double PRE_EMPH = 0.97;
static const double NOISE_FLOOR = 1.0e-10;
static const double LAG_BW_EPS = 1.0e-4;
static const double QUANT_MAX = 31.0;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double hamming[FRAME_LEN];
    double lag_win[LPC_ORDER + 1];
} Tables;

typedef struct {
    int64_t seed;
    int pitch_pos;
    double f1_y1, f1_y2;
    double f2_y1, f2_y2;
    double f3_y1, f3_y2;
    double pre_x1;
    double de_y1;
    double frame_buf[FRAME_LEN];
    double ana_mem[LPC_ORDER];
    double ex_mem[LPC_ORDER];
    double syn_mem[LPC_ORDER];
    int mem_wr;
    double sig_ssq;
    double err_ssq;
    double out_ssq;
    double peak_out;
    double pred_gain_sum;
    double max_parcor;
    double max_rec_err;
    Hash64 hash;
} VocoderState;

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static inline double abs_f(double v) {
    return (v < 0.0) ? (0.0 - v) : v;
}

static inline double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI) ? (PI_VAL - r)
             : (r < 0.0 - HALF_PI) ? (0.0 - PI_VAL - r)
             : r;
    double u2 = u * u;
    double p1 = 1.0 / 6227020800.0;
    double p2 = (0.0 - 1.0) / 39916800.0 + u2 * p1;
    double p3 = 1.0 / 362880.0 + u2 * p2;
    double p4 = (0.0 - 1.0) / 5040.0 + u2 * p3;
    double p5 = 1.0 / 120.0 + u2 * p4;
    double p6 = (0.0 - 1.0) / 6.0 + u2 * p5;
    return u * (1.0 + u2 * p6);
}

static double cos_a(double x) {
    return sin_a(HALF_PI - x);
}

static inline Hash64 fnv64_byte(Hash64 h, uint32_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (b & 255u));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
                   & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint32_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static inline int64_t lcg_next(int64_t seed) {
    return (seed * 1103515245LL + 12345LL) & 2147483647LL;
}

static void build_tables(Tables *tb) {
    double inv_nm1 = 1.0 / (double)(FRAME_LEN - 1);
    for (int n = 0; n < FRAME_LEN; n++) {
        tb->hamming[n] = 0.54 - 0.46 * cos_a(TWO_PI * (double)n * inv_nm1);
    }
    tb->lag_win[0] = 1.0 + LAG_BW_EPS;
    for (int k = 1; k <= LPC_ORDER; k++) {
        double dk = (double)k;
        tb->lag_win[k] = 1.0 / (1.0 + 0.0004 * dk * dk);
    }
}

static void init_state(VocoderState *st) {
    st->seed = 123456789LL;
    st->pitch_pos = 0;
    st->f1_y1 = 0.0;
    st->f1_y2 = 0.0;
    st->f2_y1 = 0.0;
    st->f2_y2 = 0.0;
    st->f3_y1 = 0.0;
    st->f3_y2 = 0.0;
    st->pre_x1 = 0.0;
    st->de_y1 = 0.0;
    for (int i = 0; i < FRAME_LEN; i++) {
        st->frame_buf[i] = 0.0;
    }
    for (int i = 0; i < LPC_ORDER; i++) {
        st->ana_mem[i] = 0.0;
        st->ex_mem[i] = 0.0;
        st->syn_mem[i] = 0.0;
    }
    st->mem_wr = 0;
    st->sig_ssq = 0.0;
    st->err_ssq = 0.0;
    st->out_ssq = 0.0;
    st->peak_out = 0.0;
    st->pred_gain_sum = 0.0;
    st->max_parcor = 0.0;
    st->max_rec_err = 0.0;
    st->hash.hi = 3421674724u;
    st->hash.lo = 2216829733u;
}

static void gen_hop(VocoderState *st, int frame, double *raw_hop) {
    for (int i = 0; i < HOP_LEN; i++) {
        st->frame_buf[i] = st->frame_buf[HOP_LEN + i];
    }

    int voiced = ((frame / 16) % 3) != 2;
    int period = 96 + (frame % 32);
    double mod = sin_a(TWO_PI * (double)frame / 96.0);
    double w1 = TWO_PI * (580.0 + 120.0 * mod) / 16000.0;
    double w2 = TWO_PI * (1650.0 - 260.0 * mod) / 16000.0;
    double w3 = TWO_PI * (2680.0 + 140.0 * mod) / 16000.0;

    double r1 = 0.94;
    double r2 = 0.91;
    double r3 = 0.88;
    double c1 = 2.0 * r1 * cos_a(w1);
    double d1 = r1 * r1;
    double c2 = 2.0 * r2 * cos_a(w2);
    double d2 = r2 * r2;
    double c3 = 2.0 * r3 * cos_a(w3);
    double d3 = r3 * r3;

    for (int n = 0; n < HOP_LEN; n++) {
        st->seed = lcg_next(st->seed);
        double noise = ((double)st->seed / 2147483648.0 - 0.5) * 2.0;
        double exc = 0.0;
        if (voiced) {
            double pulse = (st->pitch_pos == 0) ? 0.85 : (st->pitch_pos == 1 ? -0.35 : 0.0);
            exc = pulse + 0.04 * noise;
            st->pitch_pos = st->pitch_pos + 1;
            if (st->pitch_pos >= period) {
                st->pitch_pos = 0;
            }
        } else {
            exc = 0.22 * noise;
        }

        double y1 = 0.14 * exc + c1 * st->f1_y1 - d1 * st->f1_y2;
        st->f1_y2 = st->f1_y1;
        st->f1_y1 = y1;

        double y2 = 0.18 * y1 + c2 * st->f2_y1 - d2 * st->f2_y2;
        st->f2_y2 = st->f2_y1;
        st->f2_y1 = y2;

        double y3 = 0.22 * y2 + c3 * st->f3_y1 - d3 * st->f3_y2;
        st->f3_y2 = st->f3_y1;
        st->f3_y1 = y3;

        raw_hop[n] = y3;
        double pre = y3 - PRE_EMPH * st->pre_x1;
        st->pre_x1 = y3;
        st->frame_buf[HOP_LEN + n] = pre;
    }
}

static void compute_autocorr(const double *frame_buf, const Tables *tb, double *r) {
    double sw[FRAME_LEN];
    for (int n = 0; n < FRAME_LEN; n++) {
        sw[n] = frame_buf[n] * tb->hamming[n];
    }
    for (int k = 0; k <= LPC_ORDER; k++) {
        double acc = 0.0;
        int limit = FRAME_LEN - k;
        for (int n = 0; n < limit; n++) {
            acc = acc + sw[n] * sw[n + k];
        }
        r[k] = acc * tb->lag_win[k];
    }
    r[0] = r[0] + NOISE_FLOOR;
}

static void levinson_durbin(
    const double *r,
    double *a,
    double *out_pred_gain,
    double *out_max_k
) {
    double a_tmp[LPC_ORDER + 1];
    a[0] = 1.0;
    for (int i = 1; i <= LPC_ORDER; i++) {
        a[i] = 0.0;
    }
    double err = r[0];
    double max_k = 0.0;

    for (int m = 1; m <= LPC_ORDER; m++) {
        double acc = r[m];
        for (int j = 1; j < m; j++) {
            acc = acc + a[j] * r[m - j];
        }
        double km = (0.0 - acc) / err;
        if (km > 0.999999) {
            km = 0.999999;
        } else if (km < 0.0 - 0.999999) {
            km = 0.0 - 0.999999;
        }
        double ak = abs_f(km);
        if (ak > max_k) {
            max_k = ak;
        }

        a_tmp[0] = 1.0;
        for (int j = 1; j < m; j++) {
            a_tmp[j] = a[j] + km * a[m - j];
        }
        a_tmp[m] = km;
        for (int j = 0; j <= m; j++) {
            a[j] = a_tmp[j];
        }
        err = err * (1.0 - km * km);
    }

    *out_pred_gain = r[0] / (err + NOISE_FLOOR);
    *out_max_k = max_k;
}

static inline double dot_lpc(const double *a, const double *mem, int wr) {
    double s = 0.0;
    for (int i = 1; i <= LPC_ORDER; i++) {
        int idx = (wr - i) & 15;
        s = s + a[i] * mem[idx];
    }
    return s;
}

static void analyze_and_synthesize(VocoderState *st, const double *raw_hop, const double *a) {
    double res[HOP_LEN];
    double res_ssq = 0.0;
    int wr0 = st->mem_wr;

    int wr_a = wr0;
    for (int n = 0; n < HOP_LEN; n++) {
        double x = st->frame_buf[HOP_LEN + n];
        double e = x + dot_lpc(a, st->ana_mem, wr_a);
        st->ana_mem[wr_a] = x;
        wr_a = (wr_a + 1) & 15;
        res[n] = e;
        res_ssq = res_ssq + e * e;
    }

    int wr_e = wr0;
    for (int n = 0; n < HOP_LEN; n++) {
        double y = res[n] - dot_lpc(a, st->ex_mem, wr_e);
        st->ex_mem[wr_e] = y;
        wr_e = (wr_e + 1) & 15;
        double rec_err = abs_f(y - st->frame_buf[HOP_LEN + n]);
        if (rec_err > st->max_rec_err) {
            st->max_rec_err = rec_err;
        }
    }

    double sigma = sqrt(res_ssq / (double)HOP_LEN + NOISE_FLOOR);
    double step = (3.0 * sigma) / QUANT_MAX;
    double inv_step = 1.0 / step;

    int wr_s = wr0;
    for (int n = 0; n < HOP_LEN; n++) {
        int64_t qi = round_i64(res[n] * inv_step);
        if (qi > 31) {
            qi = 31;
        } else if (qi < -31) {
            qi = -31;
        }
        double eq = (double)qi * step;
        double y_syn = eq - dot_lpc(a, st->syn_mem, wr_s);
        st->syn_mem[wr_s] = y_syn;
        wr_s = (wr_s + 1) & 15;

        double out = y_syn + PRE_EMPH * st->de_y1;
        st->de_y1 = out;

        double rx = raw_hop[n];
        double diff = out - rx;
        st->sig_ssq = st->sig_ssq + rx * rx;
        st->err_ssq = st->err_ssq + diff * diff;
        st->out_ssq = st->out_ssq + out * out;
        double ao = abs_f(out);
        if (ao > st->peak_out) {
            st->peak_out = ao;
        }
        if ((n & 3) == 0) {
            st->hash = fnv64_i64(st->hash, round_i64(out * 1000000.0));
        }
    }

    st->mem_wr = wr_s;
    for (int i = 1; i <= LPC_ORDER; i++) {
        st->hash = fnv64_i64(st->hash, round_i64(a[i] * 1000000.0));
    }
}

int main(void) {
    Tables tb;
    VocoderState st;
    build_tables(&tb);
    init_state(&st);

    double raw_hop[HOP_LEN];
    double r[LPC_ORDER + 1];
    double a[LPC_ORDER + 1];

    for (int f = 0; f < N_FRAMES; f++) {
        gen_hop(&st, f, raw_hop);
        compute_autocorr(st.frame_buf, &tb, r);
        double pg = 0.0;
        double mk = 0.0;
        levinson_durbin(r, a, &pg, &mk);
        st.pred_gain_sum = st.pred_gain_sum + pg;
        if (mk > st.max_parcor) {
            st.max_parcor = mk;
        }
        analyze_and_synthesize(&st, raw_hop, a);
    }

    int64_t total_samples = (int64_t)N_FRAMES * (int64_t)HOP_LEN;
    double rms = sqrt(st.out_ssq / (double)total_samples);
    double snr = sqrt(st.sig_ssq / (st.err_ssq + NOISE_FLOOR));
    double avg_pg = st.pred_gain_sum / (double)N_FRAMES;

    int64_t rms_e6 = round_i64(rms * 1000000.0);
    int64_t peak_e6 = round_i64(st.peak_out * 1000000.0);
    int64_t snr_e6 = round_i64(snr * 1000000.0);
    int64_t pg_e4 = round_i64(avg_pg * 10000.0);
    int64_t parcor_e6 = round_i64(st.max_parcor * 1000000.0);
    int64_t rec_e12 = round_i64(st.max_rec_err * 1000000000000.0);

    st.hash = fnv64_i64(st.hash, rms_e6);
    st.hash = fnv64_i64(st.hash, peak_e6);
    st.hash = fnv64_i64(st.hash, snr_e6);
    st.hash = fnv64_i64(st.hash, pg_e4);
    st.hash = fnv64_i64(st.hash, parcor_e6);
    st.hash = fnv64_i64(st.hash, rec_e12);

    printf("dsp_lpc_levinson order=%d frame=%d hop=%d frames=%d samples=%lld\n",
           LPC_ORDER, FRAME_LEN, HOP_LEN, N_FRAMES, (long long)total_samples);
    printf("result rms_e6=%lld peak_e6=%lld snr_ratio_e6=%lld pred_gain_e4=%lld "
           "max_parcor_e6=%lld max_rec_err_e12=%lld fnv64=%08x%08x\n",
           (long long)rms_e6, (long long)peak_e6, (long long)snr_e6, (long long)pg_e4,
           (long long)parcor_e6, (long long)rec_e12, st.hash.hi, st.hash.lo);
    return 0;
}
