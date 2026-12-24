/*
 * Real-Time Audio DSP Pipeline Benchmark (C99 Reference).
 *
 * 8-Band Parametric Biquad IIR EQ (hardcoded 48 kHz IEEE-754 f64 coefficients, TDF-II)
 * + 4-Comb / 2-Allpass Stereo Schroeder Reverb (lowpass-damped combs + series allpass)
 * + Stereo-Linked Feed-Forward Dynamic Limiter, processing N * 16384 stereo frames
 * (1x: N=1, 8x: N=8) with zero libm transcendentals, deterministic RMS/peak metering,
 * and 64-bit FNV-1a checksum over 16-bit little-endian quantized PCM output.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int FRAMES_PER_UNIT = 16384;
static const int EQ_BANDS = 8;
static const int DELAY_TOTAL = 11574;

static const double COMB_FB = 0.805;
static const double COMB_DAMP = 0.25;
static const double COMB_DAMP1 = 0.75;
static const double AP_FB = 0.5;
static const double WET_MIX = 0.32;
static const double DRY_MIX = 0.68;

static const double ATT_COEFF = 0.95918945710913817;
static const double REL_COEFF = 0.99958342012683377;
static const double LIM_THRESH = 0.85;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

/* Hardcoded 48 kHz Audio EQ Cookbook IEEE-754 f64 coefficients: {b0, b1, b2, a1, a2} * 8 */
static const double EQ_COEFFS[40] = {
    /* Band 0: HPF 40Hz Q=0.7071 */
    0.99630444296934917, -1.9926088859386983, 0.99630444296934917,
    -1.9925952287503019, 0.99262254312709497,
    /* Band 1: LowShelf 100Hz +3dB S=1.0 */
    1.0016016782329504, -1.9829902537073576, 0.98159050617891908,
    -1.983019741064115, 0.98316269705511194,
    /* Band 2: Peaking 250Hz -2.5dB Q=1.2 */
    0.99612358958849667, -1.9679476057337106, 0.97287824438618287,
    -1.9679476057337106, 0.96900183397467965,
    /* Band 3: Peaking 600Hz +1.5dB Q=1.0 */
    1.0065475165795406, -1.9245799657070433, 0.92398363237753844,
    -1.9245799657070433, 0.930531148957079,
    /* Band 4: Peaking 1500Hz -1.5dB Q=1.4 */
    0.98880308021161267, -1.8230908921731186, 0.87000427405821346,
    -1.8230908921731186, 0.85880735426982635,
    /* Band 5: Peaking 3500Hz +2.5dB Q=1.1 */
    1.0494543078673635, -1.5277702478913815, 0.65398719184923659,
    -1.5277702478913815, 0.70344149971660019,
    /* Band 6: HighShelf 8000Hz +2dB S=1.0 */
    1.1627848976530646, -0.79050060475909312, 0.29591698181181869,
    -0.55920188206265509, 0.2274031567684448,
    /* Band 7: LPF 16000Hz Q=0.7071 */
    0.4651530771650465, 0.930306154330093, 0.4651530771650465,
    0.62020410288672856, 0.24040820577345756
};

static const int DELAY_OFF[12] = {
    0, 1116, 2304, 3581, 4937, 6076, 7287, 8587, 9966, 10191, 10747, 10995
};

static const int DELAY_LEN[12] = {
    1116, 1188, 1277, 1356, 1139, 1211, 1300, 1379, 225, 556, 248, 579
};

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline double clamp_f64(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline double wrap1(double p) {
    return p >= 1.0 ? (p - 1.0) : p;
}

static inline double sin_turns(double t) {
    double u;
    if (t < 0.25) {
        u = 4.0 * t;
    } else if (t < 0.75) {
        u = 2.0 - 4.0 * t;
    } else {
        u = 4.0 * t - 4.0;
    }
    double u2 = u * u;
    return u * (1.5707963267948966 + u2 * (-0.6459640975062463 + u2 * 0.07969262624616704));
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double sqrt_pure(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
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
    double cur = 0.5 + 0.5 * m;
    for (int i = 0; i < 8; i++) {
        cur = 0.5 * (cur + m / cur);
    }
    return cur * sc;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_pcm16(uint64_t h, double sample) {
    double cs = clamp_f64(sample, -1.0, 1.0);
    int64_t q = round_i64(cs * 32767.0);
    if (q < -32768) {
        q = -32768;
    } else if (q > 32767) {
        q = 32767;
    }
    uint32_t u16 = (uint32_t)(q < 0 ? (q + 65536) : q);
    h = fnv64_byte(h, u16 & 0xFFu);
    return fnv64_byte(h, (u16 >> 8) & 0xFFu);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_frames = scale * FRAMES_PER_UNIT;
    int total_samples = total_frames * 2;

    double eq_z[32] = {0.0};
    double comb_filt[8] = {0.0};
    int delay_pos[12] = {0};
    double *delay_buf = (double *)calloc((size_t)DELAY_TOTAL, sizeof(double));
    if (!delay_buf) {
        return 1;
    }

    double p0 = 0.0;
    double p1 = 0.0;
    double p2 = 0.0;
    double p3 = 0.0;
    double burst = 1.0;
    int64_t lcg = 1337421;
    double lim_env = 0.0;

    double sum_sq = 0.0;
    double peak = 0.0;
    uint64_t fnv = FNV64_OFFSET;

    double step0 = 110.0 / 48000.0;
    double step1 = 440.0 / 48000.0;
    double step2 = 1320.0 / 48000.0;
    double step3 = 3520.0 / 48000.0;
    double att_1m = 1.0 - ATT_COEFF;
    double rel_1m = 1.0 - REL_COEFF;

    for (int n = 0; n < total_frames; n++) {
        if ((n & 2047) == 0) {
            burst = 1.0;
        } else {
            burst = burst * 0.996;
        }
        lcg = (lcg * 1103515245 + 12345) & 2147483647;
        double noise = ((double)lcg / 1073741824.0 - 1.0) * 0.06;

        double s0 = sin_turns(p0);
        double tone_l = 0.35 * s0 + 0.28 * sin_turns(p1) + 0.18 * sin_turns(p2)
                        + 0.12 * sin_turns(p3);
        double tone_r = 0.35 * s0 + 0.28 * sin_turns(wrap1(p1 + 0.125))
                        + 0.18 * sin_turns(wrap1(p2 + 0.25))
                        + 0.12 * sin_turns(wrap1(p3 + 0.375));
        double amp = 0.45 + 0.85 * burst;
        double xl = tone_l * amp + noise;
        double xr = tone_r * amp - noise;

        p0 = wrap1(p0 + step0);
        p1 = wrap1(p1 + step1);
        p2 = wrap1(p2 + step2);
        p3 = wrap1(p3 + step3);

        /* Stage 1: 8-Band Parametric Biquad IIR EQ (Stereo TDF-II) */
        for (int b = 0; b < EQ_BANDS; b++) {
            int cb = b * 5;
            int sb = b * 4;
            double b0 = EQ_COEFFS[cb];
            double b1 = EQ_COEFFS[cb + 1];
            double b2 = EQ_COEFFS[cb + 2];
            double a1 = EQ_COEFFS[cb + 3];
            double a2 = EQ_COEFFS[cb + 4];

            double yl = b0 * xl + eq_z[sb];
            eq_z[sb] = b1 * xl - a1 * yl + eq_z[sb + 1];
            eq_z[sb + 1] = b2 * xl - a2 * yl;
            xl = yl;

            double yr = b0 * xr + eq_z[sb + 2];
            eq_z[sb + 2] = b1 * xr - a1 * yr + eq_z[sb + 3];
            eq_z[sb + 3] = b2 * xr - a2 * yr;
            xr = yr;
        }

        /* Stage 2: 4-Comb / 2-Allpass Stereo Schroeder Reverb */
        double rev_l = 0.0;
        double rev_r = 0.0;
        for (int c = 0; c < 4; c++) {
            int pos_l = delay_pos[c];
            int idx_l = DELAY_OFF[c] + pos_l;
            double out_l = delay_buf[idx_l];
            double fl = out_l * COMB_DAMP1 + comb_filt[c] * COMB_DAMP;
            comb_filt[c] = fl;
            delay_buf[idx_l] = xl + fl * COMB_FB;
            int npos_l = pos_l + 1;
            delay_pos[c] = (npos_l == DELAY_LEN[c]) ? 0 : npos_l;
            rev_l = rev_l + out_l;

            int rc = c + 4;
            int pos_r = delay_pos[rc];
            int idx_r = DELAY_OFF[rc] + pos_r;
            double out_r = delay_buf[idx_r];
            double fr = out_r * COMB_DAMP1 + comb_filt[rc] * COMB_DAMP;
            comb_filt[rc] = fr;
            delay_buf[idx_r] = xr + fr * COMB_FB;
            int npos_r = pos_r + 1;
            delay_pos[rc] = (npos_r == DELAY_LEN[rc]) ? 0 : npos_r;
            rev_r = rev_r + out_r;
        }
        rev_l = rev_l * 0.25;
        rev_r = rev_r * 0.25;

        for (int a = 0; a < 2; a++) {
            int la = 8 + a;
            int pos_l = delay_pos[la];
            int idx_l = DELAY_OFF[la] + pos_l;
            double bl = delay_buf[idx_l];
            delay_buf[idx_l] = rev_l + bl * AP_FB;
            rev_l = bl - rev_l;
            int npos_l = pos_l + 1;
            delay_pos[la] = (npos_l == DELAY_LEN[la]) ? 0 : npos_l;

            int ra = 10 + a;
            int pos_r = delay_pos[ra];
            int idx_r = DELAY_OFF[ra] + pos_r;
            double br = delay_buf[idx_r];
            delay_buf[idx_r] = rev_r + br * AP_FB;
            rev_r = br - rev_r;
            int npos_r = pos_r + 1;
            delay_pos[ra] = (npos_r == DELAY_LEN[ra]) ? 0 : npos_r;
        }

        double mix_l = DRY_MIX * xl + WET_MIX * rev_l;
        double mix_r = DRY_MIX * xr + WET_MIX * rev_r;

        /* Stage 3: Stereo-Linked Feed-Forward Dynamic Limiter */
        double al = abs_f64(mix_l);
        double ar = abs_f64(mix_r);
        double peak_in = (al > ar) ? al : ar;
        if (peak_in > lim_env) {
            lim_env = ATT_COEFF * lim_env + att_1m * peak_in;
        } else {
            lim_env = REL_COEFF * lim_env + rel_1m * peak_in;
        }
        double gain = (lim_env > LIM_THRESH) ? (LIM_THRESH / lim_env) : 1.0;
        double out_l = mix_l * gain;
        double out_r = mix_r * gain;

        /* Metering and FNV-1a PCM16 checksum */
        sum_sq = sum_sq + out_l * out_l + out_r * out_r;
        double aol = abs_f64(out_l);
        double aor = abs_f64(out_r);
        double mp = (aol > aor) ? aol : aor;
        if (mp > peak) {
            peak = mp;
        }
        fnv = fnv64_pcm16(fnv, out_l);
        fnv = fnv64_pcm16(fnv, out_r);
    }

    free(delay_buf);

    double rms = sqrt_pure(sum_sq / (double)total_samples);
    int64_t rms_e6 = round_i64(rms * 1000000.0);
    int64_t peak_e6 = round_i64(peak * 1000000.0);

    printf("audio_reverb scale=%d frames=%d samples=%d\n", scale, total_frames, total_samples);
    printf("rms_e6=%lld peak_e6=%lld fnv64=%016llx\n",
           (long long)rms_e6, (long long)peak_e6, (unsigned long long)fnv);
    return 0;
}
