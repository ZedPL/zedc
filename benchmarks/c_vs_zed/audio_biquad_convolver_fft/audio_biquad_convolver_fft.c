/*
 * Partitioned Overlap-Add FFT Convolution Reverb + Cascaded 8-Band
 * Direct-Form-II Transposed Biquad Equalizer over Deterministic Stereo PCM.
 *
 * Reference C99 implementation matching audio_biquad_convolver_fft.zed bit-for-bit.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_N = 256,
    FFT_N = 512,
    FFT_HALF = 256,
    FFT_LOG2 = 9,
    NUM_PARTS = 16,
    NUM_BANDS = 8,
    BASE_BLOCKS = 256,
    IR_LEN = NUM_PARTS * BLOCK_N,
    FDL_LEN = NUM_PARTS * FFT_N
};

static const double PI_V = 3.14159265358979323846;
static const double TWO_PI_V = 6.28318530717958647692;
static const double FS_HZ = 48000.0;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int rev[FFT_N];
    double tw_re[FFT_HALF];
    double tw_im[FFT_HALF];
    double sin_lut[FFT_N];
    double ir_l_re[FDL_LEN];
    double ir_l_im[FDL_LEN];
    double ir_r_re[FDL_LEN];
    double ir_r_im[FDL_LEN];
    double bq_b0[NUM_BANDS];
    double bq_b1[NUM_BANDS];
    double bq_b2[NUM_BANDS];
    double bq_a1[NUM_BANDS];
    double bq_a2[NUM_BANDS];
} DspTables;

typedef struct {
    double fdl_re[FDL_LEN];
    double fdl_im[FDL_LEN];
    double ola[BLOCK_N];
    double z1[NUM_BANDS];
    double z2[NUM_BANDS];
    double sum_sq;
    double peak;
} ChanState;

static double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static double wrap_pi(double x) {
    int64_t k = floor_i64((x + PI_V) / TWO_PI_V);
    return x - (double)k * TWO_PI_V;
}

static double sin_t(double x) {
    double r = wrap_pi(x);
    double r2 = r * r;
    double term = r;
    double sum = r;
    for (int i = 1; i <= 16; i++) {
        term = term * (0.0 - r2) / (double)(2 * i * (2 * i + 1));
        sum = sum + term;
    }
    return sum;
}

static double cos_t(double x) {
    double r = wrap_pi(x);
    double r2 = r * r;
    double term = 1.0;
    double sum = 1.0;
    for (int i = 1; i <= 16; i++) {
        term = term * (0.0 - r2) / (double)((2 * i - 1) * (2 * i));
        sum = sum + term;
    }
    return sum;
}

static double sqrt_pure(double x) {
    if (x <= 0.0) return 0.0;
    double m = x;
    double sc = 1.0;
    while (m < 0.25) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    while (m >= 1.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    double y = 0.5 + 0.5 * m;
    for (int i = 0; i < 8; i++) {
        y = 0.5 * (y + m / y);
    }
    return y * sc;
}

static Hash64 fnv64_byte(Hash64 h, int b) {
    uint64_t lo_x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t lo_prod = lo_x * 435ULL;
    uint32_t lo_new = (uint32_t)(lo_prod & 0xFFFFFFFFULL);
    uint64_t carry = lo_prod >> 32;
    uint64_t hi_shl = (lo_x & 0xFFFFFFULL) * 256ULL;
    uint32_t hi_new = (uint32_t)(((uint64_t)h.hi * 435ULL + carry + hi_shl) & 0xFFFFFFFFULL);
    Hash64 out = {hi_new, lo_new};
    return out;
}

static Hash64 fnv64_i16_le(Hash64 h, int64_t s) {
    int b0 = (int)(s & 255);
    int b1 = (int)((s >> 8) & 255);
    return fnv64_byte(fnv64_byte(h, b0), b1);
}

static void fft512(double *re, double *im, const DspTables *tbl, int inverse) {
    for (int i = 0; i < FFT_N; i++) {
        int j = tbl->rev[i];
        if (i < j) {
            double tr = re[i];
            double ti = im[i];
            re[i] = re[j];
            im[i] = im[j];
            re[j] = tr;
            im[j] = ti;
        }
    }
    double sign = inverse ? (0.0 - 1.0) : 1.0;
    for (int blen = 2; blen <= FFT_N; blen *= 2) {
        int half = blen / 2;
        int step = FFT_N / blen;
        for (int i = 0; i < FFT_N; i += blen) {
            for (int k = 0; k < half; k++) {
                int tw = k * step;
                double wr = tbl->tw_re[tw];
                double wi = sign * tbl->tw_im[tw];
                int p = i + k;
                int q = p + half;
                double ur = re[p];
                double ui = im[p];
                double qr = re[q];
                double qi = im[q];
                double vr = qr * wr - qi * wi;
                double vi = qr * wi + qi * wr;
                re[p] = ur + vr;
                re[q] = ur - vr;
                im[p] = ui + vi;
                im[q] = ui - vi;
            }
        }
    }
}

static void build_biquad_band(DspTables *tbl, int band, int kind, double fc, double q, double a_gain) {
    double w0 = TWO_PI_V * fc / FS_HZ;
    double cw = cos_t(w0);
    double sw = sin_t(w0);
    double alpha = sw / (2.0 * q);
    double b0, b1, b2, a0, a1, a2;
    if (kind == 0) {
        double sa = 2.0 * sqrt_pure(a_gain) * alpha;
        b0 = a_gain * ((a_gain + 1.0) - (a_gain - 1.0) * cw + sa);
        b1 = 2.0 * a_gain * ((a_gain - 1.0) - (a_gain + 1.0) * cw);
        b2 = a_gain * ((a_gain + 1.0) - (a_gain - 1.0) * cw - sa);
        a0 = (a_gain + 1.0) + (a_gain - 1.0) * cw + sa;
        a1 = (0.0 - 2.0) * ((a_gain - 1.0) + (a_gain + 1.0) * cw);
        a2 = (a_gain + 1.0) + (a_gain - 1.0) * cw - sa;
    } else if (kind == 2) {
        double sa = 2.0 * sqrt_pure(a_gain) * alpha;
        b0 = a_gain * ((a_gain + 1.0) + (a_gain - 1.0) * cw + sa);
        b1 = (0.0 - 2.0) * a_gain * ((a_gain - 1.0) + (a_gain + 1.0) * cw);
        b2 = a_gain * ((a_gain + 1.0) + (a_gain - 1.0) * cw - sa);
        a0 = (a_gain + 1.0) - (a_gain - 1.0) * cw + sa;
        a1 = 2.0 * ((a_gain - 1.0) - (a_gain + 1.0) * cw);
        a2 = (a_gain + 1.0) - (a_gain - 1.0) * cw - sa;
    } else {
        b0 = 1.0 + alpha * a_gain;
        b1 = (0.0 - 2.0) * cw;
        b2 = 1.0 - alpha * a_gain;
        a0 = 1.0 + alpha / a_gain;
        a1 = (0.0 - 2.0) * cw;
        a2 = 1.0 - alpha / a_gain;
    }
    double inv_a0 = 1.0 / a0;
    tbl->bq_b0[band] = b0 * inv_a0;
    tbl->bq_b1[band] = b1 * inv_a0;
    tbl->bq_b2[band] = b2 * inv_a0;
    tbl->bq_a1[band] = a1 * inv_a0;
    tbl->bq_a2[band] = a2 * inv_a0;
}

static void build_ir_channel(const DspTables *tbl, double *ir_re, double *ir_im, int seed, int tap_shift) {
    double ir_time[IR_LEN];
    int64_t lcg = seed;
    double decay = 1.0;
    for (int t = 0; t < IR_LEN; t++) {
        lcg = (lcg * 1103515245LL + 12345LL) % 2147483648LL;
        double n = ((double)(lcg % 2048) / 1024.0 - 1.0) * 0.045 * decay;
        double er = 0.0;
        if (t == 0) er = 0.55;
        else if (t == 97 + tap_shift) er = 0.28;
        else if (t == 211 + tap_shift * 2) er = (0.0 - 0.21);
        else if (t == 389 + tap_shift * 3) er = 0.16;
        else if (t == 617 + tap_shift * 4) er = (0.0 - 0.12);
        else if (t == 941 + tap_shift * 5) er = 0.085;
        ir_time[t] = er + n;
        decay = decay * 0.9987;
    }
    double re[FFT_N];
    double im[FFT_N];
    for (int p = 0; p < NUM_PARTS; p++) {
        int base_t = p * BLOCK_N;
        for (int i = 0; i < FFT_N; i++) {
            re[i] = (i < BLOCK_N) ? ir_time[base_t + i] : 0.0;
            im[i] = 0.0;
        }
        fft512(re, im, tbl, 0);
        int base_f = p * FFT_N;
        for (int k = 0; k < FFT_N; k++) {
            ir_re[base_f + k] = re[k];
            ir_im[base_f + k] = im[k];
        }
    }
}

static void build_tables(DspTables *tbl) {
    double inv_n = 1.0 / (double)FFT_N;
    for (int i = 0; i < FFT_N; i++) {
        int x = i;
        int r = 0;
        for (int b = 0; b < FFT_LOG2; b++) {
            r = r * 2 + (x % 2);
            x = x / 2;
        }
        tbl->rev[i] = r;
    }
    for (int k = 0; k < FFT_HALF; k++) {
        tbl->tw_re[k] = cos_t((0.0 - TWO_PI_V) * (double)k * inv_n);
        tbl->tw_im[k] = sin_t((0.0 - TWO_PI_V) * (double)k * inv_n);
    }
    for (int n = 0; n < FFT_N; n++) {
        tbl->sin_lut[n] = sin_t(TWO_PI_V * (double)n * inv_n);
    }
    build_biquad_band(tbl, 0, 0, 80.0, 0.7071067811865476, 1.1547819846894583);
    build_biquad_band(tbl, 1, 1, 200.0, 1.2, 0.9172759353897821);
    build_biquad_band(tbl, 2, 1, 500.0, 1.4, 1.0592537251772889);
    build_biquad_band(tbl, 3, 1, 1200.0, 1.5, 0.8912509381337456);
    build_biquad_band(tbl, 4, 1, 2500.0, 1.8, 1.1350108156723152);
    build_biquad_band(tbl, 5, 1, 5000.0, 1.6, 1.0901844923956282);
    build_biquad_band(tbl, 6, 1, 9000.0, 1.3, 0.9332543007969910);
    build_biquad_band(tbl, 7, 2, 14000.0, 0.7071067811865476, 1.1220184543019633);
    build_ir_channel(tbl, tbl->ir_l_re, tbl->ir_l_im, 718293, 0);
    build_ir_channel(tbl, tbl->ir_r_re, tbl->ir_r_im, 941527, 13);
}

static int64_t synth_stereo_block(
    const DspTables *tbl,
    double *dry_l,
    double *dry_r,
    int base_s,
    int64_t lcg
) {
    for (int i = 0; i < BLOCK_N; i++) {
        int s = base_s + i;
        lcg = (lcg * 1103515245LL + 12345LL) % 2147483648LL;
        double nl = ((double)(lcg % 1024) / 512.0 - 1.0) * 0.018;
        lcg = (lcg * 1103515245LL + 12345LL) % 2147483648LL;
        double nr = ((double)(lcg % 1024) / 512.0 - 1.0) * 0.018;
        double env = 0.60 + 0.40 * tbl->sin_lut[(s / 64) % FFT_N];
        double l1 = 0.24 * tbl->sin_lut[s % FFT_N];
        double l2 = 0.19 * tbl->sin_lut[(s * 3 + 17) % FFT_N];
        double l3 = 0.15 * tbl->sin_lut[(s * 11 + 43) % FFT_N];
        double l4 = 0.10 * tbl->sin_lut[(s * 37 + 89) % FFT_N];
        double r1 = 0.24 * tbl->sin_lut[(s + 71) % FFT_N];
        double r2 = 0.18 * tbl->sin_lut[(s * 5 + 29) % FFT_N];
        double r3 = 0.15 * tbl->sin_lut[(s * 13 + 61) % FFT_N];
        double r4 = 0.11 * tbl->sin_lut[(s * 41 + 103) % FFT_N];
        dry_l[i] = env * (l1 + l2 + l3 + l4) + nl;
        dry_r[i] = env * (r1 + r2 + r3 + r4) + nr;
    }
    return lcg;
}

static void convolve_channel(
    ChanState *ch,
    const DspTables *tbl,
    const double *ir_re,
    const double *ir_im,
    const double *dry,
    double *out,
    double *fft_re,
    double *fft_im,
    double *acc_re,
    double *acc_im,
    int slot
) {
    for (int i = 0; i < FFT_N; i++) {
        fft_re[i] = (i < BLOCK_N) ? dry[i] : 0.0;
        fft_im[i] = 0.0;
    }
    fft512(fft_re, fft_im, tbl, 0);
    int dst = slot * FFT_N;
    for (int k = 0; k < FFT_N; k++) {
        ch->fdl_re[dst + k] = fft_re[k];
        ch->fdl_im[dst + k] = fft_im[k];
        acc_re[k] = 0.0;
        acc_im[k] = 0.0;
    }
    for (int p = 0; p < NUM_PARTS; p++) {
        int s_slot = (slot - p + NUM_PARTS) % NUM_PARTS;
        int f_off = s_slot * FFT_N;
        int h_off = p * FFT_N;
        for (int k = 0; k < FFT_N; k++) {
            double xr = ch->fdl_re[f_off + k];
            double xi = ch->fdl_im[f_off + k];
            double hr = ir_re[h_off + k];
            double hi = ir_im[h_off + k];
            acc_re[k] = acc_re[k] + (xr * hr - xi * hi);
            acc_im[k] = acc_im[k] + (xr * hi + xi * hr);
        }
    }
    fft512(acc_re, acc_im, tbl, 1);
    double inv_n = 1.0 / (double)FFT_N;
    for (int i = 0; i < BLOCK_N; i++) {
        double wet = acc_re[i] * inv_n + ch->ola[i];
        out[i] = 0.62 * dry[i] + 0.38 * wet;
        ch->ola[i] = acc_re[BLOCK_N + i] * inv_n;
    }
}

static void apply_biquad_eq(ChanState *ch, const DspTables *tbl, double *buf) {
    for (int b = 0; b < NUM_BANDS; b++) {
        double b0 = tbl->bq_b0[b];
        double b1 = tbl->bq_b1[b];
        double b2 = tbl->bq_b2[b];
        double a1 = tbl->bq_a1[b];
        double a2 = tbl->bq_a2[b];
        double z1 = ch->z1[b];
        double z2 = ch->z2[b];
        for (int i = 0; i < BLOCK_N; i++) {
            double x = buf[i];
            double y = b0 * x + z1;
            z1 = b1 * x - a1 * y + z2;
            z2 = b2 * x - a2 * y;
            buf[i] = y;
        }
        ch->z1[b] = z1;
        ch->z2[b] = z2;
    }
}

static Hash64 meter_and_hash_stereo(
    ChanState *ch_l,
    ChanState *ch_r,
    const double *out_l,
    const double *out_r,
    Hash64 fnv
) {
    for (int i = 0; i < BLOCK_N; i++) {
        double l = clamp_f64(out_l[i], -1.0, 1.0);
        double r = clamp_f64(out_r[i], -1.0, 1.0);
        ch_l->sum_sq = ch_l->sum_sq + l * l;
        ch_r->sum_sq = ch_r->sum_sq + r * r;
        double al = abs_f64(l);
        double ar = abs_f64(r);
        if (al > ch_l->peak) ch_l->peak = al;
        if (ar > ch_r->peak) ch_r->peak = ar;
        int64_t ql = round_i64(l * 32767.0);
        int64_t qr = round_i64(r * 32767.0);
        fnv = fnv64_i16_le(fnv64_i16_le(fnv, ql), qr);
    }
    return fnv;
}

static int parse_scale(const char *s) {
    int acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int i = 0; ok && s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int blocks = BASE_BLOCKS * scale;
    int total_samples = blocks * BLOCK_N;
    DspTables *tbl = (DspTables *)calloc(1, sizeof(DspTables));
    ChanState *ch_l = (ChanState *)calloc(1, sizeof(ChanState));
    ChanState *ch_r = (ChanState *)calloc(1, sizeof(ChanState));
    if (!tbl || !ch_l || !ch_r) return 1;
    build_tables(tbl);
    double dry_l[BLOCK_N], dry_r[BLOCK_N], out_l[BLOCK_N], out_r[BLOCK_N];
    double fft_re[FFT_N], fft_im[FFT_N], acc_re[FFT_N], acc_im[FFT_N];
    int64_t lcg = 1337421;
    Hash64 fnv = {3421674724U, 2216829733U};
    for (int blk = 0; blk < blocks; blk++) {
        int slot = blk % NUM_PARTS;
        lcg = synth_stereo_block(tbl, dry_l, dry_r, blk * BLOCK_N, lcg);
        convolve_channel(
            ch_l, tbl, tbl->ir_l_re, tbl->ir_l_im, dry_l, out_l, fft_re, fft_im, acc_re, acc_im, slot
        );
        convolve_channel(
            ch_r, tbl, tbl->ir_r_re, tbl->ir_r_im, dry_r, out_r, fft_re, fft_im, acc_re, acc_im, slot
        );
        apply_biquad_eq(ch_l, tbl, out_l);
        apply_biquad_eq(ch_r, tbl, out_r);
        fnv = meter_and_hash_stereo(ch_l, ch_r, out_l, out_r, fnv);
    }
    int64_t rms_l_e6 = round_i64(sqrt_pure(ch_l->sum_sq / (double)total_samples) * 1000000.0);
    int64_t rms_r_e6 = round_i64(sqrt_pure(ch_r->sum_sq / (double)total_samples) * 1000000.0);
    int64_t peak_l_e6 = round_i64(ch_l->peak * 1000000.0);
    int64_t peak_r_e6 = round_i64(ch_r->peak * 1000000.0);
    printf(
        "audio_biquad_convolver_fft scale=%d blocks=%d samples=%d parts=%d bands=%d\n",
        scale, blocks, total_samples, NUM_PARTS, NUM_BANDS
    );
    printf(
        "rms_l_e6=%lld rms_r_e6=%lld peak_l_e6=%lld peak_r_e6=%lld fnv64=%08x%08x\n",
        (long long)rms_l_e6, (long long)rms_r_e6, (long long)peak_l_e6, (long long)peak_r_e6,
        fnv.hi, fnv.lo
    );
    free(tbl);
    free(ch_l);
    free(ch_r);
    return 0;
}
