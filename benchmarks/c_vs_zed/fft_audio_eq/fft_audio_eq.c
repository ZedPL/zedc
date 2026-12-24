/*
 * Multi-band Overlap-Add FFT Parametric Audio Equalizer Benchmark (C99 Reference).
 *
 * Radix-2 512-point FFT, dual sqrt-Hann analysis/synthesis window (COLA), 50% hop (256 samples),
 * 5-band smooth Hermitian-symmetric frequency-domain gain shaping, inverse FFT, RMS & peak level
 * metering, and 64-bit FNV-1a checksum over 16-bit little-endian quantized output PCM samples.
 *
 * Pure IEEE-754 f64 arithmetic with table-driven twiddles and polynomial sin/cos/sqrt for
 * bit-exact parity with Pure-Zed (zero libm ULP divergence under -ffp-contract=off).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    FFT_N = 512,
    FFT_HALF = 256,
    FFT_LOG2 = 9,
    HOP = 256,
    BASE_FRAMES = 64
};

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double SAMPLE_RATE = 48000.0;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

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

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static double wrap_pi(double x) {
    int64_t k = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)k * TWO_PI;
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
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double scale = 1.0;
    while (m < 0.25) {
        m = m * 4.0;
        scale = scale * 0.5;
    }
    while (m >= 1.0) {
        m = m * 0.25;
        scale = scale * 2.0;
    }
    double y = 0.5 + 0.5 * m;
    for (int i = 0; i < 8; i++) {
        y = 0.5 * (y + m / y);
    }
    return y * scale;
}

static uint64_t fnv64_byte(uint64_t h, uint64_t b) {
    return (h ^ (b & 255ULL)) * FNV64_PRIME;
}

static void build_bitrev(int rev[FFT_N]) {
    for (int i = 0; i < FFT_N; i++) {
        int x = i;
        int r = 0;
        for (int b = 0; b < FFT_LOG2; b++) {
            r = r * 2 + (x % 2);
            x = x / 2;
        }
        rev[i] = r;
    }
}

static void build_tables(
    double tw_re[FFT_HALF],
    double tw_im[FFT_HALF],
    double hann[FFT_N],
    double sin_lut[FFT_N],
    double eq_gain[FFT_N]
) {
    double inv_n = 1.0 / (double)FFT_N;
    for (int k = 0; k < FFT_HALF; k++) {
        double ang = (0.0 - TWO_PI) * (double)k * inv_n;
        tw_re[k] = cos_t(ang);
        tw_im[k] = sin_t(ang);
    }
    for (int n = 0; n < FFT_N; n++) {
        double ang = TWO_PI * (double)n * inv_n;
        double w = 0.5 * (1.0 - cos_t(ang));
        hann[n] = sqrt_pure(w);
        sin_lut[n] = sin_t(ang);
    }
    double df = SAMPLE_RATE * inv_n;
    for (int k = 0; k <= FFT_HALF; k++) {
        double f = (double)k * df;
        double r1 = f / 120.0;
        double r1_4 = (r1 * r1) * (r1 * r1);
        double b1 = 0.6788 / (1.0 + r1_4);

        double d2 = (f - 320.0) / 180.0;
        double b2 = 0.35 / (1.0 + d2 * d2);

        double d3 = (f - 1100.0) / 420.0;
        double b3 = (0.0 - 0.32) / (1.0 + d3 * d3);

        double d4 = (f - 3800.0) / 1400.0;
        double b4 = 0.48 / (1.0 + d4 * d4);

        double r5 = f / 9500.0;
        double r5_4 = (r5 * r5) * (r5 * r5);
        double b5 = 0.30 * r5_4 / (1.0 + r5_4);

        double g = clamp_f64(1.0 + b1 + b2 + b3 + b4 + b5, 0.25, 2.50);
        eq_gain[k] = g;
        if (k > 0 && k < FFT_HALF) {
            eq_gain[FFT_N - k] = g;
        }
    }
}

static void fft512(
    double re[FFT_N],
    double im[FFT_N],
    const int rev[FFT_N],
    const double tw_re[FFT_HALF],
    const double tw_im[FFT_HALF],
    int inverse
) {
    for (int i = 0; i < FFT_N; i++) {
        int j = rev[i];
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
    for (int blen = 2; blen <= FFT_N; blen = blen * 2) {
        int half = blen / 2;
        int step = FFT_N / blen;
        for (int i = 0; i < FFT_N; i = i + blen) {
            for (int k = 0; k < half; k++) {
                int tw = k * step;
                double wr = tw_re[tw];
                double wi = sign * tw_im[tw];
                int p = i + k;
                int q = p + half;
                double ur = re[p];
                double ui = im[p];
                double qr = re[q];
                double qi = im[q];
                double vr = qr * wr - qi * wi;
                double vi = qr * wi + qi * wr;
                re[p] = ur + vr;
                im[p] = ui + vi;
                re[q] = ur - vr;
                im[q] = ui - vi;
            }
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') {
            acc = acc * 10 + (int64_t)(s[i] - '0');
        } else {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int frames = BASE_FRAMES * scale;
    int total_samples = frames * HOP;

    int rev[FFT_N];
    double tw_re[FFT_HALF];
    double tw_im[FFT_HALF];
    double hann[FFT_N];
    double sin_lut[FFT_N];
    double eq_gain[FFT_N];
    build_bitrev(rev);
    build_tables(tw_re, tw_im, hann, sin_lut, eq_gain);

    double in_buf[FFT_N];
    double fft_re[FFT_N];
    double fft_im[FFT_N];
    double ola[HOP];
    for (int i = 0; i < FFT_N; i++) {
        in_buf[i] = 0.0;
        fft_re[i] = 0.0;
        fft_im[i] = 0.0;
    }
    for (int i = 0; i < HOP; i++) {
        ola[i] = 0.0;
    }

    int64_t lcg = 1337421;
    double sum_sq = 0.0;
    double peak = 0.0;
    uint64_t fnv = FNV64_OFFSET;
    double inv_n = 1.0 / (double)FFT_N;

    for (int f = 0; f < frames; f++) {
        for (int i = 0; i < HOP; i++) {
            in_buf[i] = in_buf[i + HOP];
        }
        int base_s = f * HOP;
        for (int i = 0; i < HOP; i++) {
            int s = base_s + i;
            lcg = (lcg * 1103515245LL + 12345LL) % 2147483648LL;
            double noise = ((double)(lcg % 1024LL) / 512.0 - 1.0) * 0.025;
            double env = 0.65 + 0.35 * sin_lut[(s / 64) % FFT_N];
            double h1 = 0.30 * sin_lut[(s * 1) % FFT_N];
            double h2 = 0.24 * sin_lut[(s * 3 + 17) % FFT_N];
            double h3 = 0.20 * sin_lut[(s * 11 + 43) % FFT_N];
            double h4 = 0.14 * sin_lut[(s * 39 + 89) % FFT_N];
            double h5 = 0.08 * sin_lut[(s * 112 + 13) % FFT_N];
            in_buf[HOP + i] = env * (h1 + h2 + h3 + h4 + h5) + noise;
        }
        for (int i = 0; i < FFT_N; i++) {
            fft_re[i] = in_buf[i] * hann[i];
            fft_im[i] = 0.0;
        }
        fft512(fft_re, fft_im, rev, tw_re, tw_im, 0);
        for (int k = 0; k < FFT_N; k++) {
            fft_re[k] = fft_re[k] * eq_gain[k];
            fft_im[k] = fft_im[k] * eq_gain[k];
        }
        fft512(fft_re, fft_im, rev, tw_re, tw_im, 1);
        for (int i = 0; i < HOP; i++) {
            double y = ola[i] + fft_re[i] * inv_n * hann[i];
            double ay = abs_f64(y);
            sum_sq = sum_sq + y * y;
            if (ay > peak) {
                peak = ay;
            }
            double cy = clamp_f64(y, 0.0 - 1.0, 1.0);
            int64_t q = round_i64(cy * 32767.0);
            if (q < -32768) {
                q = -32768;
            }
            if (q > 32767) {
                q = 32767;
            }
            int64_t u16 = (q < 0) ? (q + 65536) : q;
            fnv = fnv64_byte(fnv, (uint64_t)(u16 % 256));
            fnv = fnv64_byte(fnv, (uint64_t)(u16 / 256));
            ola[i] = fft_re[i + HOP] * inv_n * hann[i + HOP];
        }
    }

    double rms = sqrt_pure(sum_sq / (double)total_samples);
    int64_t rms_e6 = round_i64(rms * 1000000.0);
    int64_t peak_e6 = round_i64(peak * 1000000.0);
    printf("fft_audio_eq scale=%d frames=%d samples=%d\n", scale, frames, total_samples);
    printf("rms_e6=%lld peak_e6=%lld fnv64=%016llx\n",
           (long long)rms_e6, (long long)peak_e6, (unsigned long long)fnv);
    return 0;
}
