/*
 * Overlap-Add Radix-2 FFT Partitioned Impulse-Response Convolver + 4-Band
 * Cascaded Biquad Parametric EQ Benchmark (C99 Reference).
 *
 * Bit-exact parity with Pure-Zed (`audio_fft_convolver_biquad_eq.zed`).
 * Compiles with: gcc -std=c99 -O3 -ffp-contract=off -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK_N 256
#define FFT_N 512
#define FFT_HALF 256
#define FFT_BITS 9
#define NUM_PARTS 8
#define NUM_BANDS 4
#define BASE_BLOCKS 128
#define SIN_LUT_N 1024

static const double FS_HZ = 48000.0;
static const double PI_V = 3.14159265358979323846;
static const double TWO_PI_V = 6.28318530717958647692;
static const double HALF_PI_V = 1.57079632679489661923;
static const double LN10_V = 2.30258509299404568402;

static const int64_t U32_MASK = 4294967295LL;
static const int64_t LCG_MASK = 2147483647LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    double b0[NUM_BANDS];
    double b1[NUM_BANDS];
    double b2[NUM_BANDS];
    double a1[NUM_BANDS];
    double a2[NUM_BANDS];
} BiquadCoeffs;

typedef struct {
    int rev[FFT_N];
    double tw_re[FFT_HALF];
    double tw_im[FFT_HALF];
    double sin_lut[SIN_LUT_N];
    double ir_l_re[NUM_PARTS * FFT_N];
    double ir_l_im[NUM_PARTS * FFT_N];
    double ir_r_re[NUM_PARTS * FFT_N];
    double ir_r_im[NUM_PARTS * FFT_N];
    BiquadCoeffs bq;
} DspTables;

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static double clamp_f64(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static double sin_pure(double x) {
    double r = x - (double)floor_i64((x + PI_V) / TWO_PI_V) * TWO_PI_V;
    double r2 = r * r;
    double term = r;
    double sum = r;
    for (int i = 1; i <= 16; ++i) {
        double nt = term * (0.0 - r2) / (double)(2 * i * (2 * i + 1));
        term = nt;
        sum = sum + nt;
    }
    return sum;
}

static double cos_pure(double x) {
    return sin_pure(x + HALF_PI_V);
}

static double exp_pure(double x) {
    double xs = x * 0.0625;
    double term = 1.0;
    double sum = 1.0;
    for (int i = 1; i <= 16; ++i) {
        double nt = term * xs / (double)i;
        term = nt;
        sum = sum + nt;
    }
    double e1 = sum * sum;
    double e2 = e1 * e1;
    double e3 = e2 * e2;
    return e3 * e3;
}

static double sqrt_pure(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double g = (x > 1.0) ? (x * 0.5) : 1.0;
    for (int i = 0; i < 24; ++i) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    int64_t xlo = h.lo ^ (int64_t)(uv & 0xFFFFFFFFULL);
    int64_t xhi = h.hi ^ (int64_t)((uv >> 32) & 0xFFFFFFFFULL);
    int64_t plo = xlo * 435LL;
    int64_t nhi = (xhi * 435LL + xlo * 256LL + (plo >> 32)) & U32_MASK;
    int64_t nlo = plo & U32_MASK;
    Hash64 res = {nhi, nlo};
    return res;
}

static int bit_reverse_9(int x) {
    int r = 0;
    int v = x;
    for (int i = 0; i < FFT_BITS; ++i) {
        r = (r << 1) | (v & 1);
        v = v >> 1;
    }
    return r;
}

static void fft_512(
    const double *in_re,
    const double *in_im,
    double *re,
    double *im,
    const int *rev,
    const double *tw_re,
    const double *tw_im,
    int inv
) {
    for (int i = 0; i < FFT_N; ++i) {
        int j = rev[i];
        re[i] = in_re[j];
        im[i] = in_im[j];
    }
    for (int stage = 0; stage < FFT_BITS; ++stage) {
        int half = 1 << stage;
        int step = half << 1;
        int tw_stride = FFT_HALF >> stage;
        for (int base = 0; base < FFT_N; base += step) {
            for (int j = 0; j < half; ++j) {
                int tw_idx = j * tw_stride;
                double wr = tw_re[tw_idx];
                double wi = inv ? (0.0 - tw_im[tw_idx]) : tw_im[tw_idx];
                int i0 = base + j;
                int i1 = i0 + half;
                double ur = re[i0];
                double ui = im[i0];
                double vr = re[i1];
                double vi = im[i1];
                double tr = wr * vr - wi * vi;
                double ti = wr * vi + wi * vr;
                re[i0] = ur + tr;
                im[i0] = ui + ti;
                re[i1] = ur - tr;
                im[i1] = ui - ti;
            }
        }
    }
    if (inv) {
        double inv_n = 1.0 / (double)FFT_N;
        for (int i = 0; i < FFT_N; ++i) {
            re[i] = re[i] * inv_n;
            im[i] = im[i] * inv_n;
        }
    }
}

static void design_biquad_band(
    BiquadCoeffs *bq,
    int band,
    int kind,
    double f0,
    double gain_db,
    double q
) {
    double a_amp = exp_pure(gain_db * LN10_V / 40.0);
    double w0 = TWO_PI_V * f0 / FS_HZ;
    double cw = cos_pure(w0);
    double sw = sin_pure(w0);
    double alpha = sw / (2.0 * q);
    double b0 = 1.0, b1 = 0.0, b2 = 0.0;
    double a0 = 1.0, a1 = 0.0, a2 = 0.0;

    if (kind == 0) {
        /* Low-shelf */
        double s2a = 2.0 * sqrt_pure(a_amp) * alpha;
        b0 = a_amp * ((a_amp + 1.0) - (a_amp - 1.0) * cw + s2a);
        b1 = 2.0 * a_amp * ((a_amp - 1.0) - (a_amp + 1.0) * cw);
        b2 = a_amp * ((a_amp + 1.0) - (a_amp - 1.0) * cw - s2a);
        a0 = (a_amp + 1.0) + (a_amp - 1.0) * cw + s2a;
        a1 = (0.0 - 2.0) * ((a_amp - 1.0) + (a_amp + 1.0) * cw);
        a2 = (a_amp + 1.0) + (a_amp - 1.0) * cw - s2a;
    } else if (kind == 1) {
        /* Peaking EQ */
        b0 = 1.0 + alpha * a_amp;
        b1 = (0.0 - 2.0) * cw;
        b2 = 1.0 - alpha * a_amp;
        a0 = 1.0 + alpha / a_amp;
        a1 = (0.0 - 2.0) * cw;
        a2 = 1.0 - alpha / a_amp;
    } else {
        /* High-shelf */
        double s2a = 2.0 * sqrt_pure(a_amp) * alpha;
        b0 = a_amp * ((a_amp + 1.0) + (a_amp - 1.0) * cw + s2a);
        b1 = (0.0 - 2.0) * a_amp * ((a_amp - 1.0) + (a_amp + 1.0) * cw);
        b2 = a_amp * ((a_amp + 1.0) + (a_amp - 1.0) * cw - s2a);
        a0 = (a_amp + 1.0) - (a_amp - 1.0) * cw + s2a;
        a1 = 2.0 * ((a_amp - 1.0) - (a_amp + 1.0) * cw);
        a2 = (a_amp + 1.0) - (a_amp - 1.0) * cw - s2a;
    }
    bq->b0[band] = b0 / a0;
    bq->b1[band] = b1 / a0;
    bq->b2[band] = b2 / a0;
    bq->a1[band] = a1 / a0;
    bq->a2[band] = a2 / a0;
}

static void build_ir_channel(
    double *ir_re,
    double *ir_im,
    const int *rev,
    const double *tw_re,
    const double *tw_im,
    int is_right
) {
    int total_ir = NUM_PARTS * BLOCK_N;
    double raw[NUM_PARTS * BLOCK_N];
    int64_t seed = is_right ? 987654321LL : 123456789LL;
    for (int n = 0; n < total_ir; ++n) {
        seed = lcg_next(seed);
        double u = ((double)seed / 1073741824.0) - 1.0;
        double env = exp_pure((0.0 - 5.5) * (double)n / (double)total_ir);
        double v = u * env * 0.10;
        if (n == 0) {
            v = v + 0.55;
        } else if (n == (is_right ? 47 : 37)) {
            v = v + 0.24;
        } else if (n == (is_right ? 113 : 97)) {
            v = v - 0.17;
        } else if (n == (is_right ? 241 : 211)) {
            v = v + 0.12;
        } else if (n == (is_right ? 487 : 443)) {
            v = v - 0.08;
        }
        raw[n] = v * 0.45;
    }

    double pad_re[FFT_N];
    double pad_im[FFT_N];
    double out_re[FFT_N];
    double out_im[FFT_N];
    for (int p = 0; p < NUM_PARTS; ++p) {
        for (int i = 0; i < FFT_N; ++i) {
            pad_re[i] = (i < BLOCK_N) ? raw[p * BLOCK_N + i] : 0.0;
            pad_im[i] = 0.0;
        }
        fft_512(pad_re, pad_im, out_re, out_im, rev, tw_re, tw_im, 0);
        for (int k = 0; k < FFT_N; ++k) {
            ir_re[p * FFT_N + k] = out_re[k];
            ir_im[p * FFT_N + k] = out_im[k];
        }
    }
}

static void init_dsp_tables(DspTables *tbl) {
    for (int i = 0; i < FFT_N; ++i) {
        tbl->rev[i] = bit_reverse_9(i);
    }
    for (int k = 0; k < FFT_HALF; ++k) {
        double ang = (0.0 - TWO_PI_V) * (double)k / (double)FFT_N;
        tbl->tw_re[k] = cos_pure(ang);
        tbl->tw_im[k] = sin_pure(ang);
    }
    for (int i = 0; i < SIN_LUT_N; ++i) {
        tbl->sin_lut[i] = sin_pure(TWO_PI_V * (double)i / (double)SIN_LUT_N);
    }
    build_ir_channel(tbl->ir_l_re, tbl->ir_l_im, tbl->rev, tbl->tw_re, tbl->tw_im, 0);
    build_ir_channel(tbl->ir_r_re, tbl->ir_r_im, tbl->rev, tbl->tw_re, tbl->tw_im, 1);
    design_biquad_band(&tbl->bq, 0, 0, 100.0, 3.5, 0.7071067811865476);
    design_biquad_band(&tbl->bq, 1, 1, 420.0, -2.5, 1.4);
    design_biquad_band(&tbl->bq, 2, 1, 2800.0, 4.0, 1.8);
    design_biquad_band(&tbl->bq, 3, 2, 9500.0, 2.0, 0.7071067811865476);
}

static int verify_fft_roundtrip(const DspTables *tbl) {
    double src_re[FFT_N];
    double src_im[FFT_N];
    double mid_re[FFT_N];
    double mid_im[FFT_N];
    double rec_re[FFT_N];
    double rec_im[FFT_N];
    for (int i = 0; i < FFT_N; ++i) {
        src_re[i] = tbl->sin_lut[(i * 7) & (SIN_LUT_N - 1)] * 0.5
            + ((i == 19) ? 0.75 : 0.0);
        src_im[i] = 0.0;
    }
    fft_512(src_re, src_im, mid_re, mid_im, tbl->rev, tbl->tw_re, tbl->tw_im, 0);
    fft_512(mid_re, mid_im, rec_re, rec_im, tbl->rev, tbl->tw_re, tbl->tw_im, 1);
    double max_err = 0.0;
    for (int i = 0; i < FFT_N; ++i) {
        double er = abs_f64(rec_re[i] - src_re[i]);
        double ei = abs_f64(rec_im[i] - src_im[i]);
        if (er > max_err) {
            max_err = er;
        }
        if (ei > max_err) {
            max_err = ei;
        }
    }
    return max_err < 1e-11 ? 1 : 0;
}

static int64_t synth_stereo_block(
    const double *sin_lut,
    double *dl,
    double *dr,
    int64_t sample_base,
    int64_t lcg
) {
    int64_t s = lcg;
    for (int i = 0; i < BLOCK_N; ++i) {
        int64_t n = sample_base + (int64_t)i;
        int i1 = (int)((n * 3) & (SIN_LUT_N - 1));
        int i2 = (int)((n * 9 + 137) & (SIN_LUT_N - 1));
        int i3 = (int)((n * 27 + 311) & (SIN_LUT_N - 1));
        int i4 = (int)((n * 83 + 521) & (SIN_LUT_N - 1));
        int i5 = (int)((n * 197 + 73) & (SIN_LUT_N - 1));
        int ie = (int)(((n >> 3) + 64) & (SIN_LUT_N - 1));
        double env = 0.65 + 0.35 * sin_lut[ie];
        s = lcg_next(s);
        double dither = (((double)s / 1073741824.0) - 1.0) * 0.008;
        double sl = (0.34 * sin_lut[i1] + 0.24 * sin_lut[i2] + 0.18 * sin_lut[i3]
            + 0.14 * sin_lut[i4] + 0.10 * sin_lut[i5]) * env + dither;
        int ir1 = (int)((n * 3 + 91) & (SIN_LUT_N - 1));
        int ir2 = (int)((n * 9 + 263) & (SIN_LUT_N - 1));
        int ir3 = (int)((n * 27 + 499) & (SIN_LUT_N - 1));
        int ir4 = (int)((n * 83 + 641) & (SIN_LUT_N - 1));
        int ir5 = (int)((n * 197 + 219) & (SIN_LUT_N - 1));
        double sr = (0.32 * sin_lut[ir1] + 0.26 * sin_lut[ir2] + 0.18 * sin_lut[ir3]
            + 0.14 * sin_lut[ir4] + 0.10 * sin_lut[ir5]) * env - dither;
        dl[i] = sl;
        dr[i] = sr;
    }
    return s;
}

static void convolve_channel(
    double *fdl_re,
    double *fdl_im,
    double *overlap,
    const DspTables *tbl,
    int is_right,
    const double *dry,
    double *out,
    int slot
) {
    double pad_re[FFT_N];
    double pad_im[FFT_N];
    double spec_re[FFT_N];
    double spec_im[FFT_N];
    double acc_re[FFT_N];
    double acc_im[FFT_N];
    double time_re[FFT_N];
    double time_im[FFT_N];

    for (int i = 0; i < FFT_N; ++i) {
        pad_re[i] = (i < BLOCK_N) ? dry[i] : 0.0;
        pad_im[i] = 0.0;
    }
    fft_512(pad_re, pad_im, spec_re, spec_im, tbl->rev, tbl->tw_re, tbl->tw_im, 0);

    int slot_off = slot * FFT_N;
    for (int k = 0; k < FFT_N; ++k) {
        fdl_re[slot_off + k] = spec_re[k];
        fdl_im[slot_off + k] = spec_im[k];
        acc_re[k] = 0.0;
        acc_im[k] = 0.0;
    }

    const double *ir_re = is_right ? tbl->ir_r_re : tbl->ir_l_re;
    const double *ir_im = is_right ? tbl->ir_r_im : tbl->ir_l_im;

    for (int p = 0; p < NUM_PARTS; ++p) {
        int pslot = (slot - p + NUM_PARTS) % NUM_PARTS;
        int foff = pslot * FFT_N;
        int ioff = p * FFT_N;
        for (int k = 0; k < FFT_N; ++k) {
            double fr = fdl_re[foff + k];
            double fi = fdl_im[foff + k];
            double hr = ir_re[ioff + k];
            double hi = ir_im[ioff + k];
            acc_re[k] = acc_re[k] + (fr * hr - fi * hi);
            acc_im[k] = acc_im[k] + (fr * hi + fi * hr);
        }
    }

    fft_512(acc_re, acc_im, time_re, time_im, tbl->rev, tbl->tw_re, tbl->tw_im, 1);

    for (int i = 0; i < BLOCK_N; ++i) {
        out[i] = time_re[i] + overlap[i];
        overlap[i] = time_re[BLOCK_N + i];
    }
}

static void apply_biquad_eq(
    double *z1,
    double *z2,
    const BiquadCoeffs *bq,
    double *buf
) {
    for (int b = 0; b < NUM_BANDS; ++b) {
        double b0 = bq->b0[b];
        double b1 = bq->b1[b];
        double b2 = bq->b2[b];
        double a1 = bq->a1[b];
        double a2 = bq->a2[b];
        double s1 = z1[b];
        double s2 = z2[b];
        for (int i = 0; i < BLOCK_N; ++i) {
            double x = buf[i];
            double y = b0 * x + s1;
            double ns1 = b1 * x - a1 * y + s2;
            double ns2 = b2 * x - a2 * y;
            buf[i] = y;
            s1 = ns1;
            s2 = ns2;
        }
        z1[b] = s1;
        z2[b] = s2;
    }
    for (int i = 0; i < BLOCK_N; ++i) {
        buf[i] = clamp_f64(buf[i], -4.0, 4.0);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (argv[i][0] == '-' && argv[i][1] == '-' && argv[i][2] == 's'
            && argv[i][3] == 'c' && argv[i][4] == 'a' && argv[i][5] == 'l'
            && argv[i][6] == 'e' && argv[i][7] == '\0' && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int blocks = BASE_BLOCKS * scale;
    int64_t total_samples = (int64_t)blocks * (int64_t)BLOCK_N;

    DspTables *tbl = (DspTables *)calloc(1, sizeof(DspTables));
    if (!tbl) {
        return 1;
    }
    init_dsp_tables(tbl);
    int fft_ok = verify_fft_roundtrip(tbl);

    double fdl_l_re[NUM_PARTS * FFT_N] = {0};
    double fdl_l_im[NUM_PARTS * FFT_N] = {0};
    double fdl_r_re[NUM_PARTS * FFT_N] = {0};
    double fdl_r_im[NUM_PARTS * FFT_N] = {0};
    double ov_l[BLOCK_N] = {0};
    double ov_r[BLOCK_N] = {0};
    double z1_l[NUM_BANDS] = {0};
    double z2_l[NUM_BANDS] = {0};
    double z1_r[NUM_BANDS] = {0};
    double z2_r[NUM_BANDS] = {0};
    double dl[BLOCK_N] = {0};
    double dr[BLOCK_N] = {0};
    double ol[BLOCK_N] = {0};
    double or_buf[BLOCK_N] = {0};

    double sql = 0.0;
    double sqr = 0.0;
    double pkl = 0.0;
    double pkr = 0.0;
    int64_t lcg = 1337421LL;
    Hash64 h = {3421674724LL, 2216829733LL};

    for (int blk = 0; blk < blocks; ++blk) {
        int slot = blk % NUM_PARTS;
        lcg = synth_stereo_block(tbl->sin_lut, dl, dr, (int64_t)blk * (int64_t)BLOCK_N, lcg);
        convolve_channel(fdl_l_re, fdl_l_im, ov_l, tbl, 0, dl, ol, slot);
        convolve_channel(fdl_r_re, fdl_r_im, ov_r, tbl, 1, dr, or_buf, slot);
        apply_biquad_eq(z1_l, z2_l, &tbl->bq, ol);
        apply_biquad_eq(z1_r, z2_r, &tbl->bq, or_buf);
        for (int i = 0; i < BLOCK_N; ++i) {
            double xl = ol[i];
            double xr = or_buf[i];
            sql = sql + xl * xl;
            sqr = sqr + xr * xr;
            double al = abs_f64(xl);
            double ar = abs_f64(xr);
            if (al > pkl) {
                pkl = al;
            }
            if (ar > pkr) {
                pkr = ar;
            }
            h = fnv_step(h, round_i64(xl * 1000000.0));
            h = fnv_step(h, round_i64(xr * 1000000.0));
        }
    }

    int64_t rms_l_e6 = round_i64(sqrt_pure(sql / (double)total_samples) * 1000000.0);
    int64_t rms_r_e6 = round_i64(sqrt_pure(sqr / (double)total_samples) * 1000000.0);
    int64_t peak_l_e6 = round_i64(pkl * 1000000.0);
    int64_t peak_r_e6 = round_i64(pkr * 1000000.0);
    h = fnv_step(h, rms_l_e6);
    h = fnv_step(h, rms_r_e6);
    h = fnv_step(h, peak_l_e6);
    h = fnv_step(h, peak_r_e6);

    int ok = (fft_ok == 1 && rms_l_e6 > 0 && rms_r_e6 > 0
        && peak_l_e6 < 4000000 && peak_r_e6 < 4000000
        && total_samples == (int64_t)blocks * (int64_t)BLOCK_N) ? 1 : 0;

    printf(
        "audio_fft_convolver_biquad_eq scale=%d blocks=%d samples=%lld parts=%d bands=%d"
        " rms_l_e6=%lld rms_r_e6=%lld peak_l_e6=%lld peak_r_e6=%lld ok=%d checksum=%08x%08x\n",
        scale,
        blocks,
        (long long)total_samples,
        NUM_PARTS,
        NUM_BANDS,
        (long long)rms_l_e6,
        (long long)rms_r_e6,
        (long long)peak_l_e6,
        (long long)peak_r_e6,
        ok,
        (unsigned int)(h.hi & U32_MASK),
        (unsigned int)(h.lo & U32_MASK)
    );

    free(tbl);
    return ok ? 0 : 1;
}
