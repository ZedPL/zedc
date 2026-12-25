/*
 * Deterministic Multi-Channel Cascaded Biquad IIR Filter Bank + Hann-Windowed
 * Overlap-Add Radix-2 FFT/IFFT STFT Spectral Gate Denoiser Benchmark.
 *
 * Pipeline (4 channels, 48 kHz, 512-pt Hann STFT, 75% overlap / 128-sample hop):
 *   1. Deterministic synthetic multi-tone + FM vibrato + 4200 Hz narrowband hum +
 *      LCG broadband noise generator per channel.
 *   2. 4-stage cascaded Direct-Form II Transposed (DF-II-T) biquad IIR filter bank
 *      per channel (85 Hz HPF Butterworth, 14 kHz LPF Butterworth, 1200 Hz +3 dB
 *      peaking EQ, 4200 Hz Q=6.0 notch filter) with RBJ cookbook coefficients.
 *   3. Hann-windowed 512-point radix-2 Cooley-Tukey DIT FFT.
 *   4. Per-bin asymmetric noise-floor tracker + soft spectral gate / Wiener gain
 *      with attack/release temporal smoothing and Hermitian spectrum symmetry.
 *   5. 512-point radix-2 IFFT + Hann-weighted overlap-add (WOLA) synthesis,
 *      accumulating RMS energy, peak amplitude, zero-crossings, and FNV-1a checksum.
 *
 * Uses strict IEEE-754 double + hardware sqrt() only (deterministic polynomial
 * sin/cos, zero libm trig) for 100% bit-exact parity with
 * benchmarks/c_vs_zed/dsp/biquad_stft_denoise.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_CH 4
#define N_SECTIONS 4
#define FFT_N 512
#define LOG2_N 9
#define N_BINS 257
#define HOP 128
#define FRAMES_PER_SCALE 32

#define SR 48000.0
#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    double b0;
    double b1;
    double b2;
    double a1;
    double a2;
} BiquadCoef;

typedef struct {
    double win[FFT_N];
    double win2[FFT_N];
    double tw_re[FFT_N / 2];
    double tw_im[FFT_N / 2];
    int64_t bitrev[FFT_N];
    BiquadCoef bq[N_SECTIONS];
} Tables;

typedef struct {
    double in_buf[FFT_N];
    double z1[N_SECTIONS];
    double z2[N_SECTIONS];
    double nf[N_BINS];
    double gain[N_BINS];
    double ola[FFT_N];
    double wsum[FFT_N];
    int64_t seed;
    int64_t sample_idx;
    double osc_ph;
    double hum_ph;
    double prev_y;
} ChannelState;

typedef struct {
    double in_ssq;
    double out_ssq;
    double peak_amp;
    int64_t gated_bins;
    int64_t zcr;
    Hash64 hash;
} BenchAgg;

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static double abs_d(double v) {
    return v < 0.0 ? (0.0 - v) : v;
}

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_D) / TWO_PI_D);
    return x - (double)q * TWO_PI_D;
}

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI_D) ? (PI_D - r) : ((r < 0.0 - HALF_PI_D) ? (0.0 - PI_D - r) : r);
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
    return sin_a(x + HALF_PI_D);
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t xlo = h.lo ^ (b & 255);
    int64_t plo = xlo * 435;
    int64_t nhi = (h.hi * 435 + (xlo & 16777215) * 256 + (plo >> 32)) & 4294967295LL;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & 4294967295LL;
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255);
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int c = (unsigned char)s[i];
        if (c < 48 || c > 57 || acc > 1000000) return def_val;
        acc = acc * 10 + (c - 48);
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static int64_t rev_bits(int64_t x) {
    int64_t rev = 0;
    for (int b = 0; b < LOG2_N; b++) {
        rev = rev * 2 + (x & 1);
        x >>= 1;
    }
    return rev;
}

static BiquadCoef make_hpf(double fc, double q) {
    double w0 = TWO_PI_D * fc / SR;
    double c = cos_a(w0);
    double s = sin_a(w0);
    double alpha = s / (2.0 * q);
    double inv_a0 = 1.0 / (1.0 + alpha);
    BiquadCoef cf;
    cf.b0 = ((1.0 + c) * 0.5) * inv_a0;
    cf.b1 = (0.0 - (1.0 + c)) * inv_a0;
    cf.b2 = ((1.0 + c) * 0.5) * inv_a0;
    cf.a1 = (0.0 - 2.0 * c) * inv_a0;
    cf.a2 = (1.0 - alpha) * inv_a0;
    return cf;
}

static BiquadCoef make_lpf(double fc, double q) {
    double w0 = TWO_PI_D * fc / SR;
    double c = cos_a(w0);
    double s = sin_a(w0);
    double alpha = s / (2.0 * q);
    double inv_a0 = 1.0 / (1.0 + alpha);
    BiquadCoef cf;
    cf.b0 = ((1.0 - c) * 0.5) * inv_a0;
    cf.b1 = (1.0 - c) * inv_a0;
    cf.b2 = ((1.0 - c) * 0.5) * inv_a0;
    cf.a1 = (0.0 - 2.0 * c) * inv_a0;
    cf.a2 = (1.0 - alpha) * inv_a0;
    return cf;
}

static BiquadCoef make_peaking(double fc, double q, double a_lin) {
    double w0 = TWO_PI_D * fc / SR;
    double c = cos_a(w0);
    double s = sin_a(w0);
    double alpha = s / (2.0 * q);
    double inv_a0 = 1.0 / (1.0 + alpha / a_lin);
    BiquadCoef cf;
    cf.b0 = (1.0 + alpha * a_lin) * inv_a0;
    cf.b1 = (0.0 - 2.0 * c) * inv_a0;
    cf.b2 = (1.0 - alpha * a_lin) * inv_a0;
    cf.a1 = (0.0 - 2.0 * c) * inv_a0;
    cf.a2 = (1.0 - alpha / a_lin) * inv_a0;
    return cf;
}

static BiquadCoef make_notch(double fc, double q) {
    double w0 = TWO_PI_D * fc / SR;
    double c = cos_a(w0);
    double s = sin_a(w0);
    double alpha = s / (2.0 * q);
    double inv_a0 = 1.0 / (1.0 + alpha);
    BiquadCoef cf;
    cf.b0 = 1.0 * inv_a0;
    cf.b1 = (0.0 - 2.0 * c) * inv_a0;
    cf.b2 = 1.0 * inv_a0;
    cf.a1 = (0.0 - 2.0 * c) * inv_a0;
    cf.a2 = (1.0 - alpha) * inv_a0;
    return cf;
}

static void build_tables(Tables *tb) {
    for (int i = 0; i < FFT_N; i++) {
        double w = 0.5 * (1.0 - cos_a(TWO_PI_D * (double)i / (double)FFT_N));
        tb->win[i] = w;
        tb->win2[i] = w * w;
        tb->bitrev[i] = rev_bits(i);
    }
    for (int k = 0; k < FFT_N / 2; k++) {
        tb->tw_re[k] = cos_a((0.0 - TWO_PI_D) * (double)k / (double)FFT_N);
        tb->tw_im[k] = sin_a((0.0 - TWO_PI_D) * (double)k / (double)FFT_N);
    }
    tb->bq[0] = make_hpf(85.0, 0.7071067811865476);
    tb->bq[1] = make_lpf(14000.0, 0.7071067811865476);
    tb->bq[2] = make_peaking(1200.0, 1.8, 1.1885022274370185);
    tb->bq[3] = make_notch(4200.0, 6.0);
}

static void init_channel(ChannelState *st, int ch) {
    for (int i = 0; i < FFT_N; i++) {
        st->in_buf[i] = 0.0;
        st->ola[i] = 0.0;
        st->wsum[i] = 0.0;
    }
    for (int s = 0; s < N_SECTIONS; s++) {
        st->z1[s] = 0.0;
        st->z2[s] = 0.0;
    }
    for (int k = 0; k < N_BINS; k++) {
        st->nf[k] = 0.0;
        st->gain[k] = 1.0;
    }
    st->seed = 135792468LL + (int64_t)ch * 26544357LL;
    st->sample_idx = 0;
    st->osc_ph = 0.0;
    st->hum_ph = 0.0;
    st->prev_y = 0.0;
}

static double gen_and_filter_hop(ChannelState *st, const Tables *tb, int ch) {
    for (int i = 0; i < FFT_N - HOP; i++) {
        st->in_buf[i] = st->in_buf[i + HOP];
    }
    double f_base = 320.0 + 55.0 * (double)ch;
    double env_ph_off = 0.7 * (double)ch;
    double hum_step = TWO_PI_D * 4200.0 / SR;
    double in_ssq_add = 0.0;

    for (int j = 0; j < HOP; j++) {
        int64_t ns = (st->seed * 1103515245LL + 12345LL) & 2147483647LL;
        double noise = ((double)(ns & 65535LL) / 32768.0 - 1.0) * 0.06;
        double f_inst = f_base + 18.0 * sin_a(TWO_PI_D * (double)st->sample_idx / 12000.0);
        double nph = wrap_pi(st->osc_ph + TWO_PI_D * f_inst / SR);
        double nhum = wrap_pi(st->hum_ph + hum_step);
        double env = 0.55 + 0.45 * sin_a(TWO_PI_D * (double)st->sample_idx / 4096.0 + env_ph_off);
        double x = env * (0.42 * sin_a(nph) + 0.22 * sin_a(2.0 * nph + 0.4) + 0.12 * sin_a(3.0 * nph - 0.6))
            + 0.18 * sin_a(nhum)
            + noise;

        for (int s = 0; s < N_SECTIONS; s++) {
            BiquadCoef c = tb->bq[s];
            double y = c.b0 * x + st->z1[s];
            st->z1[s] = c.b1 * x - c.a1 * y + st->z2[s];
            st->z2[s] = c.b2 * x - c.a2 * y;
            x = y;
        }
        st->in_buf[FFT_N - HOP + j] = x;
        in_ssq_add += x * x;
        st->seed = ns;
        st->sample_idx += 1;
        st->osc_ph = nph;
        st->hum_ph = nhum;
    }
    return in_ssq_add;
}

static void fft_radix2(double *re, double *im, const Tables *tb) {
    int half = 1;
    for (int s = 0; s < LOG2_N; s++) {
        int m = half * 2;
        int step = FFT_N / m;
        for (int base = 0; base < FFT_N; base += m) {
            for (int j = 0; j < half; j++) {
                int idx = j * step;
                double wr = tb->tw_re[idx];
                double wi = tb->tw_im[idx];
                int p = base + j;
                int q = p + half;
                double ur = re[p];
                double ui = im[p];
                double vr = re[q];
                double vi = im[q];
                double tr = wr * vr - wi * vi;
                double ti = wr * vi + wi * vr;
                re[p] = ur + tr;
                im[p] = ui + ti;
                re[q] = ur - tr;
                im[q] = ui - ti;
            }
        }
        half = m;
    }
}

static int64_t spectral_gate(ChannelState *st, double *re, double *im, int64_t frame_idx) {
    int64_t gated = 0;
    for (int k = 0; k < N_BINS; k++) {
        double rk = re[k];
        double ik = im[k];
        double mag = sqrt(rk * rk + ik * ik);
        double nf_prev = st->nf[k];
        double nf_new = nf_prev;
        if (frame_idx < 4) {
            nf_new = (frame_idx == 0) ? mag : (0.75 * nf_prev + 0.25 * mag);
        } else if (mag < nf_prev * 1.35) {
            nf_new = 0.90 * nf_prev + 0.10 * mag;
        } else {
            nf_new = 0.992 * nf_prev + 0.008 * mag;
        }
        st->nf[k] = nf_new;

        double thr = nf_new * 1.85 + 1.0e-5;
        double g_inst;
        if (mag <= thr) {
            g_inst = 0.06 + 0.14 * (mag / thr);
        } else {
            double excess = (mag - thr) / (mag + 1.0e-9);
            double e2 = excess * excess;
            g_inst = 0.20 + 0.80 * (e2 / (e2 + 0.08));
        }

        double g_prev = st->gain[k];
        double g = (g_inst > g_prev) ? (0.35 * g_prev + 0.65 * g_inst) : (0.82 * g_prev + 0.18 * g_inst);
        st->gain[k] = g;
        if (g < 0.5) gated += 1;

        double nr = rk * g;
        double ni = ik * g;
        re[k] = nr;
        im[k] = ni;
        if (k > 0 && k < FFT_N / 2) {
            re[FFT_N - k] = nr;
            im[FFT_N - k] = 0.0 - ni;
        }
    }
    return gated;
}

static void wola_emit(ChannelState *st, const Tables *tb, const double *td, BenchAgg *agg) {
    double inv_n = 1.0 / (double)FFT_N;
    for (int i = 0; i < FFT_N; i++) {
        st->ola[i] += (td[i] * inv_n) * tb->win[i];
        st->wsum[i] += tb->win2[i];
    }
    for (int j = 0; j < HOP; j++) {
        double ws = st->wsum[j];
        double y = (ws > 1.0e-6) ? (st->ola[j] / ws) : st->ola[j];
        agg->out_ssq += y * y;
        double ay = abs_d(y);
        if (ay > agg->peak_amp) agg->peak_amp = ay;
        if ((st->prev_y <= 0.0 && y > 0.0) || (st->prev_y >= 0.0 && y < 0.0)) {
            agg->zcr += 1;
        }
        st->prev_y = y;
        int64_t q = round_i64(clamp_d(y, -4.0, 4.0) * 32768.0);
        agg->hash = fnv64_i64(agg->hash, q);
    }
    for (int i = 0; i < FFT_N - HOP; i++) {
        st->ola[i] = st->ola[i + HOP];
        st->wsum[i] = st->wsum[i + HOP];
    }
    for (int i = FFT_N - HOP; i < FFT_N; i++) {
        st->ola[i] = 0.0;
        st->wsum[i] = 0.0;
    }
}

static void run_channel(const Tables *tb, int ch, int64_t n_frames, BenchAgg *agg) {
    ChannelState st;
    init_channel(&st, ch);
    double re[FFT_N];
    double im[FFT_N];
    double ire[FFT_N];
    double iim[FFT_N];

    for (int64_t f = 0; f < n_frames; f++) {
        agg->in_ssq += gen_and_filter_hop(&st, tb, ch);
        for (int i = 0; i < FFT_N; i++) {
            int64_t r = tb->bitrev[i];
            re[i] = st.in_buf[r] * tb->win[r];
            im[i] = 0.0;
        }
        fft_radix2(re, im, tb);
        agg->gated_bins += spectral_gate(&st, re, im, f);
        for (int i = 0; i < FFT_N; i++) {
            int64_t r = tb->bitrev[i];
            ire[i] = re[r];
            iim[i] = 0.0 - im[r];
        }
        fft_radix2(ire, iim, tb);
        wola_emit(&st, tb, ire, agg);
    }
}

static void print_fixed6(double v) {
    int64_t q = round_i64(v * 1000000.0);
    int64_t whole = q / 1000000LL;
    int64_t frac = q - whole * 1000000LL;
    printf("%lld.%06lld", (long long)whole, (long long)frac);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_frames = FRAMES_PER_SCALE * scale;
    int64_t total_frames = n_frames * N_CH;
    int64_t total_samples = total_frames * HOP;

    Tables tb;
    build_tables(&tb);

    BenchAgg agg;
    agg.in_ssq = 0.0;
    agg.out_ssq = 0.0;
    agg.peak_amp = 0.0;
    agg.gated_bins = 0;
    agg.zcr = 0;
    agg.hash.hi = 3421674724LL;
    agg.hash.lo = 2216829733LL;

    for (int ch = 0; ch < N_CH; ch++) {
        run_channel(&tb, ch, n_frames, &agg);
    }

    double in_rms = sqrt(agg.in_ssq / (double)total_samples);
    double out_rms = sqrt(agg.out_ssq / (double)total_samples);

    printf(
        "biquad_stft_denoise scale=%lld channels=%d frames=%lld samples=%lld "
        "gated_bins=%lld zcr=%lld in_rms=",
        (long long)scale, N_CH, (long long)total_frames, (long long)total_samples,
        (long long)agg.gated_bins, (long long)agg.zcr
    );
    print_fixed6(in_rms);
    printf(" out_rms=");
    print_fixed6(out_rms);
    printf(" peak=");
    print_fixed6(agg.peak_amp);
    printf(" fnv64=%08x%08x\n", (unsigned)agg.hash.hi, (unsigned)agg.hash.lo);
    return 0;
}
