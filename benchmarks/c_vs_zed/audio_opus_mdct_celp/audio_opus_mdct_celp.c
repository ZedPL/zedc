/* Deterministic Opus-Style MDCT Filterbank + 12th-Order LPC / CELP Pitch-Lag Audio Codec Kernel */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define M_HOP 256
#define N_WIN 512
#define N_FFT 128
#define LPC_ORD 12
#define PITCH_MIN 32
#define PITCH_MAX 159
#define HIST_E (160 + M_HOP)
#define HIST_X (LPC_ORD + M_HOP)
#define FRAMES_PER_SCALE 384
#define TWO_PI 6.28318530717958647692
#define M32 4294967295ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    double w[N_WIN];
    double ham[M_HOP];
    double tr[N_FFT];
    double ti[N_FFT];
    double fr[N_FFT];
    double fi[N_FFT];
    int br[N_FFT];
} Tables;

typedef struct {
    double ana[N_WIN];
    double ola[M_HOP];
    double prev_x[M_HOP];
    double x_hist[HIST_X];
    double e_hist[HIST_E];
    double d_hist[HIST_E];
    double s_hist[HIST_X];
} CodecState;

static double abs_f(double x) { return x < 0.0 ? 0.0 - x : x; }

static int64_t qround(double x, double sc) {
    double y = x * sc;
    return (int64_t)(y >= 0.0 ? y + 0.5 : y - 0.5);
}

static double sin_a(double x) {
    double pi = TWO_PI * 0.5;
    double hp = TWO_PI * 0.25;
    double r = x - (double)((int64_t)(x / TWO_PI)) * TWO_PI;
    while (r > pi || r < 0.0 - pi) {
        r = r > pi ? r - TWO_PI : r + TWO_PI;
    }
    double s = r < 0.0 ? -1.0 : 1.0;
    double r3 = abs_f(r);
    double r4 = r3 > hp ? pi - r3 : r3;
    if (r4 <= hp * 0.5) {
        double t2 = r4 * r4;
        double p = 0.0 - 1.0 / 39916800.0 + t2 * (1.0 / 6227020800.0);
        double p2 = 0.0 - 1.0 / 5040.0 + t2 * (1.0 / 362880.0 + t2 * p);
        return s * (r4 * (1.0 + t2 * (0.0 - 1.0 / 6.0 + t2 * (1.0 / 120.0 + t2 * p2))));
    } else {
        double t = hp - r4;
        double t2 = t * t;
        double p = 0.0 - 1.0 / 3628800.0 + t2 * (1.0 / 479001600.0);
        double p2 = 0.0 - 1.0 / 720.0 + t2 * (1.0 / 40320.0 + t2 * p);
        return s * (1.0 + t2 * (0.0 - 0.5 + t2 * (1.0 / 24.0 + t2 * p2)));
    }
}

static U64 fnv_b(U64 h, uint64_t b) {
    uint64_t lo = (h.lo & M32) ^ (b & 255ULL);
    uint64_t lp = lo * 435ULL;
    U64 out;
    out.hi = ((h.hi & M32) * 435ULL + lo * 256ULL + (lp >> 32)) & M32;
    out.lo = lp & M32;
    return out;
}

static U64 fnv_u32(U64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_b(h, u);
    h = fnv_b(h, u >> 8);
    h = fnv_b(h, u >> 16);
    return fnv_b(h, u >> 24);
}

static void init_tables(Tables *tb) {
    double pi = TWO_PI * 0.5;
    double hp = TWO_PI * 0.25;
    for (int n = 0; n < N_WIN; n++) {
        double s = sin_a(pi * ((double)n + 0.5) / 512.0);
        tb->w[n] = sin_a(hp * s * s);
    }
    for (int n = 0; n < M_HOP; n++) {
        tb->ham[n] = 0.54 - 0.46 * sin_a(TWO_PI * (double)n / 255.0 + hp);
    }
    for (int j = 0; j < N_FFT; j++) {
        double ang = (0.0 - pi) * (((double)j + 0.125) / 256.0);
        tb->tr[j] = sin_a(ang + hp);
        tb->ti[j] = sin_a(ang);
    }
    for (int k = 0; k < N_FFT; k++) {
        double ang = (0.0 - TWO_PI) * ((double)k / 128.0);
        tb->fr[k] = sin_a(ang + hp);
        tb->fi[k] = sin_a(ang);
    }
    for (int i = 0; i < N_FFT; i++) {
        int r = 0;
        for (int b = 0; b < 7; b++) {
            r = (r << 1) | ((i >> b) & 1);
        }
        tb->br[i] = r;
    }
}

static void fft_128(const Tables *tb, const double *re0, const double *im0, double *re, double *im) {
    for (int i = 0; i < N_FFT; i++) {
        re[i] = re0[tb->br[i]];
        im[i] = im0[tb->br[i]];
    }
    for (int half = 1; half < N_FFT; half <<= 1) {
        int step = half << 1;
        int tws = N_FFT / step;
        for (int base = 0; base < N_FFT; base += step) {
            for (int k = 0; k < half; k++) {
                double wr = tb->fr[k * tws];
                double wi = tb->fi[k * tws];
                int i0 = base + k;
                int i1 = i0 + half;
                double vr = re[i1] * wr - im[i1] * wi;
                double vi = re[i1] * wi + im[i1] * wr;
                double r0 = re[i0];
                double m0 = im[i0];
                re[i0] = r0 + vr;
                re[i1] = r0 - vr;
                im[i0] = m0 + vi;
                im[i1] = m0 - vi;
            }
        }
    }
}

static void dct4_256(const Tables *tb, const double *u, double *out) {
    double re0[N_FFT], im0[N_FFT], re1[N_FFT], im1[N_FFT];
    for (int j = 0; j < N_FFT; j++) {
        double u0 = u[2 * j];
        double u1 = u[255 - 2 * j];
        re0[j] = u0 * tb->tr[j] - u1 * tb->ti[j];
        im0[j] = u0 * tb->ti[j] + u1 * tb->tr[j];
    }
    fft_128(tb, re0, im0, re1, im1);
    for (int r = 0; r < N_FFT; r++) {
        double zr = re1[r];
        double zi = im1[r];
        double wr = tb->tr[r];
        double wi = tb->ti[r];
        out[2 * r] = zr * wr - zi * wi;
        out[255 - 2 * r] = 0.0 - (zr * wi + zi * wr);
    }
}

static void gen_frame(int f, int64_t *seed, double *ph, double *x) {
    double dphi = TWO_PI / (56.0 + 28.0 * sin_a((double)f * 0.19));
    int is_burst = (f % 13) == 5;
    int64_t s = *seed;
    double p = *ph;
    for (int i = 0; i < M_HOP; i++) {
        s = ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
        double ns = ((double)((s >> 16) & 32767LL) / 16384.0 - 1.0) * 0.035;
        double env = 0.70 + 0.25 * sin_a((double)(f * M_HOP + i) * 0.0021 + 1.57079632679489661923);
        double harm = 0.58 * sin_a(p)
            + 0.27 * sin_a(p * 2.0 + 0.35)
            + 0.14 * sin_a(p * 3.0 + 1.05)
            + 0.06 * sin_a(p * 4.0 + 1.9);
        double tr = 0.0;
        if (is_burst && i >= 48 && i < 112) {
            tr = 0.45 * (1.0 - (double)(i - 48) / 64.0) * sin_a((double)i * 0.92);
        }
        x[i] = env * harm + ns + tr;
        p = p + dphi;
        if (p >= TWO_PI) {
            p = p - TWO_PI;
        }
    }
    *seed = s;
    *ph = p;
}

static U64 mdct_ola_step(const Tables *tb, CodecState *st, const double *x, int f, U64 h, double *mdct_err) {
    for (int i = 0; i < M_HOP; i++) {
        st->ana[i] = st->ana[M_HOP + i];
        st->ana[M_HOP + i] = x[i];
    }
    double xw[N_WIN];
    for (int n = 0; n < N_WIN; n++) {
        xw[n] = st->ana[n] * tb->w[n];
    }
    double u[M_HOP];
    for (int k = 0; k < 128; k++) {
        u[k] = 0.0 - xw[383 - k] - xw[384 + k];
        u[128 + k] = xw[k] - xw[255 - k];
    }
    double spec[M_HOP];
    dct4_256(tb, u, spec);
    for (int b = 0; b < 8; b++) {
        double be = 0.0;
        for (int j = 0; j < 32; j++) {
            double v = spec[b * 32 + j];
            be += v * v;
        }
        h = fnv_u32(h, qround(sqrt(be / 32.0), 1024.0));
    }
    double yd[M_HOP];
    dct4_256(tb, spec, yd);
    double inv_sc = 1.0 / 128.0;
    for (int i = 0; i < M_HOP; i++) {
        yd[i] = yd[i] * inv_sc;
    }
    double y[N_WIN];
    for (int k = 0; k < 128; k++) {
        y[k] = yd[128 + k] * tb->w[k];
        y[128 + k] = (0.0 - yd[255 - k]) * tb->w[128 + k];
        y[256 + k] = (0.0 - yd[127 - k]) * tb->w[256 + k];
        y[384 + k] = (0.0 - yd[k]) * tb->w[384 + k];
    }
    if (f > 0) {
        double err = 0.0;
        for (int i = 0; i < M_HOP; i++) {
            double diff = st->ola[i] + y[i] - st->prev_x[i];
            err += diff * diff;
        }
        *mdct_err += err;
    }
    for (int i = 0; i < M_HOP; i++) {
        st->ola[i] = y[M_HOP + i];
        st->prev_x[i] = x[i];
    }
    return h;
}

static U64 lpc_analyze_12(const Tables *tb, const double *x, double *a, double *gain_out, U64 h) {
    double xh[M_HOP];
    for (int i = 0; i < M_HOP; i++) {
        xh[i] = x[i] * tb->ham[i];
    }
    double r[LPC_ORD + 1];
    for (int k = 0; k <= LPC_ORD; k++) {
        double s = 0.0;
        for (int n = 0; n < M_HOP - k; n++) {
            s += xh[n] * xh[n + k];
        }
        r[k] = s;
    }
    r[0] = r[0] * 1.0001 + 1.0e-9;
    double err = r[0];
    for (int i = 0; i <= LPC_ORD; i++) {
        a[i] = 0.0;
    }
    a[0] = 1.0;
    for (int m = 1; m <= LPC_ORD; m++) {
        double acc = r[m];
        for (int j = 1; j < m; j++) {
            acc += a[j] * r[m - j];
        }
        double km = (0.0 - acc) / err;
        if (km > 0.99) {
            km = 0.99;
        } else if (km < -0.99) {
            km = -0.99;
        }
        double an[LPC_ORD + 1];
        an[0] = 1.0;
        for (int j = 1; j < m; j++) {
            an[j] = a[j] + km * a[m - j];
        }
        an[m] = km;
        for (int j = 1; j <= m; j++) {
            a[j] = an[j];
        }
        err = err * (1.0 - km * km);
        h = fnv_u32(h, qround(km, 512.0));
    }
    *gain_out = r[0] / (err + 1.0e-12);
    return h;
}

static void pitch_search(const double *eh, int *best_lag, double *best_gain) {
    double e0 = 0.0;
    for (int i = 0; i < M_HOP; i++) {
        double v = eh[160 + i];
        e0 += v * v;
    }
    int bl = PITCH_MIN;
    double br = -2.0;
    double bg = 0.0;
    for (int lag = PITCH_MIN; lag <= PITCH_MAX; lag++) {
        double xy = 0.0;
        double yy = 0.0;
        for (int i = 0; i < M_HOP; i++) {
            double cur = eh[160 + i];
            double del = eh[160 + i - lag];
            xy += cur * del;
            yy += del * del;
        }
        double corr = xy / sqrt(e0 * yy + 1.0e-12);
        if (corr > br) {
            br = corr;
            bl = lag;
            double g = xy / (yy + 1.0e-9);
            if (g < 0.0) {
                g = 0.0;
            } else if (g > 0.95) {
                g = 0.95;
            }
            bg = g;
        }
    }
    *best_lag = bl;
    *best_gain = bg;
}

static U64 code_subframes(const double *eh, int lag, double gp_q, double *d_hat, U64 h) {
    for (int i = 0; i < M_HOP; i++) {
        d_hat[i] = 0.0;
    }
    for (int sf = 0; sf < 4; sf++) {
        int base = sf * 64;
        double dsub[64];
        double esub = 0.0;
        for (int i = 0; i < 64; i++) {
            double v = eh[160 + base + i] - gp_q * eh[160 + base + i - lag];
            dsub[i] = v;
            esub += v * v;
        }
        h = fnv_u32(h, qround(sqrt(esub / 64.0), 1024.0));
        int pos[8];
        int sgn[8];
        double dot = 0.0;
        int64_t packed = 0;
        for (int t = 0; t < 8; t++) {
            int bp = 0;
            double ba = -1.0;
            for (int p = 0; p < 8; p++) {
                double av = abs_f(dsub[t + 8 * p]);
                if (av > ba) {
                    ba = av;
                    bp = p;
                }
            }
            double val = dsub[t + 8 * bp];
            int sg = val >= 0.0 ? 1 : -1;
            pos[t] = bp;
            sgn[t] = sg;
            dot += (double)sg * val;
            int64_t code = (int64_t)bp * 2 + (sg > 0 ? 1 : 0);
            packed = ((packed & 268435455LL) << 4) | code;
        }
        int64_t amp_i = qround(dot / 8.0, 1024.0);
        double amp_q = (double)amp_i / 1024.0;
        h = fnv_u32(fnv_u32(h, packed), amp_i);
        for (int t = 0; t < 8; t++) {
            d_hat[base + t + 8 * pos[t]] = (double)sgn[t] * amp_q;
        }
    }
    return h;
}

static U64 celp_step(
    const Tables *tb,
    CodecState *st,
    const double *x,
    U64 h,
    double *lpc_gain_sum,
    int64_t *pitch_lag_sum,
    double *sig_sum,
    double *celp_err_sum
) {
    double a[LPC_ORD + 1];
    double lpc_gain = 0.0;
    h = lpc_analyze_12(tb, x, a, &lpc_gain, h);
    *lpc_gain_sum += lpc_gain;
    for (int i = 0; i < LPC_ORD; i++) {
        st->x_hist[i] = st->x_hist[M_HOP + i];
    }
    for (int i = 0; i < M_HOP; i++) {
        st->x_hist[LPC_ORD + i] = x[i];
    }
    for (int i = 0; i < 160; i++) {
        st->e_hist[i] = st->e_hist[M_HOP + i];
        st->d_hist[i] = st->d_hist[M_HOP + i];
    }
    for (int i = 0; i < M_HOP; i++) {
        double s = st->x_hist[LPC_ORD + i];
        for (int j = 1; j <= LPC_ORD; j++) {
            s += a[j] * st->x_hist[LPC_ORD + i - j];
        }
        st->e_hist[160 + i] = s;
    }
    int lag = PITCH_MIN;
    double gp = 0.0;
    pitch_search(st->e_hist, &lag, &gp);
    *pitch_lag_sum += (int64_t)lag;
    int64_t gp_q_i = qround(gp, 128.0);
    double gp_q = (double)gp_q_i / 128.0;
    h = fnv_u32(h, (int64_t)(lag * 256) + gp_q_i);
    double d_hat[M_HOP];
    h = code_subframes(st->e_hist, lag, gp_q, d_hat, h);
    for (int i = 0; i < LPC_ORD; i++) {
        st->s_hist[i] = st->s_hist[M_HOP + i];
    }
    double sig = 0.0;
    double err = 0.0;
    for (int i = 0; i < M_HOP; i++) {
        double eh_dec = d_hat[i] + gp_q * st->d_hist[160 + i - lag];
        st->d_hist[160 + i] = eh_dec;
        double sx = eh_dec;
        for (int j = 1; j <= LPC_ORD; j++) {
            sx -= a[j] * st->s_hist[LPC_ORD + i - j];
        }
        st->s_hist[LPC_ORD + i] = sx;
        double diff = x[i] - sx;
        sig += x[i] * x[i];
        err += diff * diff;
    }
    *sig_sum += sig;
    *celp_err_sum += err;
    return h;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0 && v <= 1000000) {
            scale = v;
        }
    }
    int nf = FRAMES_PER_SCALE * scale;
    Tables tb;
    init_tables(&tb);
    CodecState st;
    for (int i = 0; i < N_WIN; i++) { st.ana[i] = 0.0; }
    for (int i = 0; i < M_HOP; i++) { st.ola[i] = 0.0; st.prev_x[i] = 0.0; }
    for (int i = 0; i < HIST_X; i++) { st.x_hist[i] = 0.0; st.s_hist[i] = 0.0; }
    for (int i = 0; i < HIST_E; i++) { st.e_hist[i] = 0.0; st.d_hist[i] = 0.0; }
    int64_t seed = 246813579LL;
    double ph = 0.0;
    double mdct_err = 0.0;
    double lpc_gain_sum = 0.0;
    int64_t pitch_lag_sum = 0;
    double sig_sum = 0.0;
    double celp_err_sum = 0.0;
    U64 h = {3421674724ULL, 2216829733ULL};
    for (int f = 0; f < nf; f++) {
        double x[M_HOP];
        gen_frame(f, &seed, &ph, x);
        h = mdct_ola_step(&tb, &st, x, f, h, &mdct_err);
        h = celp_step(&tb, &st, x, h, &lpc_gain_sum, &pitch_lag_sum, &sig_sum, &celp_err_sum);
    }
    double mdct_rms = sqrt(mdct_err / (double)((nf - 1) * M_HOP));
    double celp_rms = sqrt(celp_err_sum / (double)(nf * M_HOP));
    double celp_snr = sqrt(sig_sum / (celp_err_sum + 1.0e-12));
    double mean_lpc_gain = lpc_gain_sum / (double)nf;
    int64_t mdct_rms_e15 = qround(mdct_rms, 1.0e15);
    int64_t celp_rms_e6 = qround(celp_rms, 1.0e6);
    int64_t celp_snr_e6 = qround(celp_snr, 1.0e6);
    int64_t lpc_gain_e6 = qround(mean_lpc_gain, 1.0e6);
    h = fnv_u32(h, mdct_rms_e15);
    h = fnv_u32(h, celp_rms_e6);
    h = fnv_u32(h, celp_snr_e6);
    h = fnv_u32(h, lpc_gain_e6);
    h = fnv_u32(h, pitch_lag_sum & (int64_t)M32);
    printf(
        "audio_opus_mdct_celp scale=%d frames=%d mdct_rms_e15=%lld celp_rms_e6=%lld "
        "celp_snr_e6=%lld lpc_gain_e6=%lld pitch_lag_sum=%lld bits_fnv64=%08llx%08llx\n",
        scale,
        nf,
        (long long)mdct_rms_e15,
        (long long)celp_rms_e6,
        (long long)celp_snr_e6,
        (long long)lpc_gain_e6,
        (long long)pitch_lag_sum,
        (unsigned long long)h.hi,
        (unsigned long long)h.lo
    );
    return 0;
}
