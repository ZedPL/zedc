/*
 * Polyphonic Virtual-Analog Audio Synthesizer & Moog Ladder Filter Benchmark (C99 Reference).
 *
 * 8-voice polyphonic DSP synthesizer with band-limited PolyBLEP saw + detuned pulse/square
 * oscillators, dual ADSR amplitude/filter envelopes, 2x-oversampled nonlinear 4-pole
 * Huovilainen/Moog ladder filter, stereo ping-pong delay, and 4-comb/2-allpass stereo
 * Schroeder reverb. Processes N * 16384 stereo frames (256-frame DSP blocks, 48 kHz)
 * with strict IEEE-754 f64 arithmetic, deterministic sequencer, RMS/peak metering, and
 * 64-bit FNV-1a checksum over little-endian quantized PCM16 output.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int BLOCK_N = 256;
static const int BLOCKS_PER_UNIT = 64;
static const int N_VOICES = 8;

static const double INV_SR = 1.0 / 48000.0;
static const double INV_SR2 = 1.0 / 96000.0;
static const double PI_VAL = 3.14159265358979323846;

static const double ATT_STEP = 1.0 / 480.0;
static const double DEC_STEP = 0.35 / 4800.0;
static const double SUS_LVL = 0.65;
static const double REL_MUL = 0.99945;
static const double FLT_DEC_MUL = 0.9997;

static const double COMB_FB = 0.79;
static const double COMB_DAMP = 0.28;
static const double COMB_DAMP1 = 0.72;
static const double AP_FB = 0.5;
static const double DLY_FB = 0.34;
static const double DLY_DAMP = 0.35;
static const double DLY_DAMP1 = 0.65;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

/* 24-note musical pitch table (Hz): C2..B3 (A minor / C major & chromatic passing tones) */
static const double NOTE_HZ[24] = {
    65.40639132514966,  73.41619197935188,  82.40688922821750,  87.30705785825097,
    97.99885899543733,  110.00000000000000, 123.47082531403103, 130.81278265029930,
    146.83238395870380, 164.81377845643496, 174.61411571650194, 195.99771799087463,
    220.00000000000000, 246.94165062806206, 261.62556530059860, 293.66476791740760,
    329.62755691286990, 349.22823143300390, 391.99543598174927, 440.00000000000000,
    493.88330125612410, 523.25113060119720, 587.32953583481510, 659.25511382573980
};

/* Delay lines 0..11: Schroeder reverb (11574); 12..13: stereo ping-pong delay (3600 + 5400) */
static const int DELAY_TOTAL = 20574;

static const int DELAY_OFF[14] = {
    0, 1116, 2304, 3581, 4937, 6076, 7287, 8587, 9966, 10191, 10747, 10995, 11574, 15174
};

static const int DELAY_LEN[14] = {
    1116, 1188, 1277, 1356, 1139, 1211, 1300, 1379, 225, 556, 248, 579, 3600, 5400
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

static inline double tanh_pade(double x) {
    if (x < -3.0) {
        return -1.0;
    }
    if (x > 3.0) {
        return 1.0;
    }
    double x2 = x * x;
    return x * (27.0 + x2) / (27.0 + 9.0 * x2);
}

static inline double poly_blep(double t, double dt) {
    if (t < dt) {
        double u = t / dt;
        return u + u - u * u - 1.0;
    }
    if (t > 1.0 - dt) {
        double u = (t - 1.0) / dt;
        return u * u + u + u + 1.0;
    }
    return 0.0;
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
    int64_t q0 = round_i64(cs * 32767.0);
    int64_t q = q0 < -32768 ? -32768 : (q0 > 32767 ? 32767 : q0);
    uint32_t u = (uint32_t)(q < 0 ? (q + 65536) : q);
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    return h;
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & 0x7FFFFFFFu) * 1103515245ULL + 12345ULL) & 0x7FFFFFFFu);
}

static void trigger_note(int *vi, double *vf, int v, int note_idx, uint32_t r1, uint32_t r2) {
    int bi = v * 2;
    int bf = v * 16;
    double hz = NOTE_HZ[note_idx % 24];
    double detune = 1.004 + (double)(r1 & 255u) * (0.006 / 255.0);
    double pw = 0.28 + (double)((r1 >> 8) & 255u) * (0.44 / 255.0);
    double vel = 0.55 + (double)((r1 >> 16) & 255u) * (0.45 / 255.0);
    double pan = (double)(v) / 7.0;
    double cut = 260.0 + (double)(r2 & 255u) * (1400.0 / 255.0);
    double res = 1.4 + (double)((r2 >> 8) & 255u) * (1.8 / 255.0);
    int gate = 3072 + (int)((r2 >> 16) & 15u) * 512;

    vi[bi] = 1;
    vi[bi + 1] = gate;
    vf[bf + 0] = 0.0;
    vf[bf + 1] = 0.25;
    vf[bf + 2] = hz * INV_SR;
    vf[bf + 3] = hz * detune * INV_SR;
    vf[bf + 4] = pw;
    vf[bf + 5] = 0.0;
    vf[bf + 6] = 0.0;
    vf[bf + 7] = vel;
    vf[bf + 8] = 1.0 - 0.65 * pan;
    vf[bf + 9] = 0.35 + 0.65 * pan;
    vf[bf + 10] = cut;
    vf[bf + 11] = res;
    vf[bf + 12] = 0.0;
    vf[bf + 13] = 0.0;
    vf[bf + 14] = 0.0;
    vf[bf + 15] = 0.0;
}

static void render_voice_block(int *vi, double *vf, int v, double *bl, double *br) {
    int bi = v * 2;
    int stage = vi[bi];
    if (stage == 0) {
        return;
    }
    int bf = v * 16;
    int gate = vi[bi + 1];
    double p1 = vf[bf + 0];
    double p2 = vf[bf + 1];
    double dt1 = vf[bf + 2];
    double dt2 = vf[bf + 3];
    double pw = vf[bf + 4];
    double amp_env = vf[bf + 5];
    double flt_env = vf[bf + 6];
    double vel = vf[bf + 7];
    double pan_l = vf[bf + 8];
    double pan_r = vf[bf + 9];
    double cut_base = vf[bf + 10];
    double res = vf[bf + 11];
    double s0 = vf[bf + 12];
    double s1 = vf[bf + 13];
    double s2 = vf[bf + 14];
    double s3 = vf[bf + 15];

    for (int i = 0; i < BLOCK_N; i++) {
        if (stage == 1) {
            amp_env = amp_env + ATT_STEP;
            flt_env = flt_env + ATT_STEP;
            if (amp_env >= 1.0) {
                amp_env = 1.0;
                flt_env = 1.0;
                stage = 2;
            }
        } else if (stage == 2) {
            amp_env = amp_env - DEC_STEP;
            flt_env = flt_env * FLT_DEC_MUL;
            if (amp_env <= SUS_LVL) {
                amp_env = SUS_LVL;
                stage = 3;
            }
        } else if (stage == 3) {
            flt_env = flt_env * FLT_DEC_MUL;
            gate = gate - 1;
            if (gate <= 0) {
                stage = 4;
            }
        } else if (stage == 4) {
            amp_env = amp_env * REL_MUL;
            flt_env = flt_env * REL_MUL;
            if (amp_env < 1.0e-5) {
                amp_env = 0.0;
                flt_env = 0.0;
                stage = 0;
            }
        }

        if (stage != 0) {
            double saw = 2.0 * p1 - 1.0 - poly_blep(p1, dt1);
            double sq_raw = p2 < pw ? 1.0 : -1.0;
            double sq = sq_raw + poly_blep(p2, dt2) - poly_blep(wrap1(p2 + 1.0 - pw), dt2);
            p1 = wrap1(p1 + dt1);
            p2 = wrap1(p2 + dt2);

            double inp = 0.55 * saw + 0.45 * sq;
            double fc = clamp_f64(cut_base + flt_env * 3800.0, 80.0, 14000.0);
            double w = PI_VAL * fc * INV_SR2;
            double g = clamp_f64((2.0 * w) / (1.0 + w), 0.002, 0.72);

            /* 2x-oversampled nonlinear 4-pole Huovilainen/Moog ladder filter */
            for (int sub = 0; sub < 2; sub++) {
                double tin = tanh_pade((inp - res * s3) * 0.9);
                double t0 = tanh_pade(s0);
                s0 = s0 + g * (tin - t0);
                double t1 = tanh_pade(s1);
                s1 = s1 + g * (t0 - t1);
                double t2 = tanh_pade(s2);
                s2 = s2 + g * (t1 - t2);
                double t3 = tanh_pade(s3);
                s3 = s3 + g * (t2 - t3);
            }

            double out = s3 * amp_env * vel * 0.32;
            bl[i] = bl[i] + out * pan_l;
            br[i] = br[i] + out * pan_r;
        }
    }

    vi[bi] = stage;
    vi[bi + 1] = gate;
    vf[bf + 0] = p1;
    vf[bf + 1] = p2;
    vf[bf + 5] = amp_env;
    vf[bf + 6] = flt_env;
    vf[bf + 12] = s0;
    vf[bf + 13] = s1;
    vf[bf + 14] = s2;
    vf[bf + 15] = s3;
}

static void stereo_delay_block(
    double *bl, double *br, double *dbuf, int *dpos, double *dl_lp, double *dr_lp
) {
    int pos_l = dpos[12];
    int pos_r = dpos[13];
    double fl = *dl_lp;
    double fr = *dr_lp;
    for (int i = 0; i < BLOCK_N; i++) {
        int idx_l = DELAY_OFF[12] + pos_l;
        int idx_r = DELAY_OFF[13] + pos_r;
        double dl = dbuf[idx_l];
        double dr = dbuf[idx_r];
        fl = dl * DLY_DAMP1 + fl * DLY_DAMP;
        fr = dr * DLY_DAMP1 + fr * DLY_DAMP;
        double in_l = bl[i];
        double in_r = br[i];
        dbuf[idx_l] = in_l + fr * DLY_FB;
        dbuf[idx_r] = in_r + fl * DLY_FB;
        bl[i] = in_l + 0.22 * dl;
        br[i] = in_r + 0.22 * dr;
        pos_l = pos_l + 1;
        if (pos_l == DELAY_LEN[12]) {
            pos_l = 0;
        }
        pos_r = pos_r + 1;
        if (pos_r == DELAY_LEN[13]) {
            pos_r = 0;
        }
    }
    dpos[12] = pos_l;
    dpos[13] = pos_r;
    *dl_lp = fl;
    *dr_lp = fr;
}

static void reverb_channel_block(
    const double *inp, double *wet, double *dbuf, int *dpos, double *cfilt, int c_base, int a_base
) {
    for (int c = 0; c < 4; c++) {
        int k = c_base + c;
        int off = DELAY_OFF[k];
        int len = DELAY_LEN[k];
        int pos = dpos[k];
        double cf = cfilt[k];
        for (int i = 0; i < BLOCK_N; i++) {
            int idx = off + pos;
            double out = dbuf[idx];
            cf = out * COMB_DAMP1 + cf * COMB_DAMP;
            dbuf[idx] = inp[i] + cf * COMB_FB;
            wet[i] = (c == 0) ? out : (wet[i] + out);
            pos = pos + 1;
            if (pos == len) {
                pos = 0;
            }
        }
        dpos[k] = pos;
        cfilt[k] = cf;
    }
    for (int a = 0; a < 2; a++) {
        int k = a_base + a;
        int off = DELAY_OFF[k];
        int len = DELAY_LEN[k];
        int pos = dpos[k];
        double sc = (a == 0) ? 0.25 : 1.0;
        for (int i = 0; i < BLOCK_N; i++) {
            int idx = off + pos;
            double x = wet[i] * sc;
            double b = dbuf[idx];
            dbuf[idx] = x + b * AP_FB;
            wet[i] = b - x;
            pos = pos + 1;
            if (pos == len) {
                pos = 0;
            }
        }
        dpos[k] = pos;
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) {
            scale = v;
        }
    }

    int total_blocks = scale * BLOCKS_PER_UNIT;
    int total_frames = total_blocks * BLOCK_N;
    int total_samples = total_frames * 2;

    int vi[16] = {0};
    double vf[128] = {0.0};
    double bl[256];
    double br[256];
    double wl[256];
    double wr[256];
    double cfilt[8] = {0.0};
    int dpos[14] = {0};
    double *dbuf = (double *)calloc((size_t)DELAY_TOTAL, sizeof(double));
    if (!dbuf) {
        return 1;
    }

    double dl_lp = 0.0;
    double dr_lp = 0.0;
    uint32_t rng = 1337421u;
    int notes_triggered = 0;
    double sum_sq = 0.0;
    double peak = 0.0;
    uint64_t fnv = FNV64_OFFSET;

    for (int blk = 0; blk < total_blocks; blk++) {
        if ((blk & 3) == 0) {
            int v = (blk >> 2) & 7;
            rng = lcg_next(rng);
            uint32_t r1 = rng;
            rng = lcg_next(rng);
            uint32_t r2 = rng;
            int note_idx = (int)((r1 >> 24) & 31u) % 24;
            trigger_note(vi, vf, v, note_idx, r1, r2);
            notes_triggered = notes_triggered + 1;
        }

        for (int i = 0; i < BLOCK_N; i++) {
            bl[i] = 0.0;
            br[i] = 0.0;
        }
        for (int v = 0; v < N_VOICES; v++) {
            render_voice_block(vi, vf, v, bl, br);
        }

        stereo_delay_block(bl, br, dbuf, dpos, &dl_lp, &dr_lp);
        reverb_channel_block(bl, wl, dbuf, dpos, cfilt, 0, 8);
        reverb_channel_block(br, wr, dbuf, dpos, cfilt, 4, 10);

        for (int i = 0; i < BLOCK_N; i++) {
            double out_l = tanh_pade((0.72 * bl[i] + 0.28 * wl[i]) * 0.95);
            double out_r = tanh_pade((0.72 * br[i] + 0.28 * wr[i]) * 0.95);
            sum_sq = sum_sq + out_l * out_l + out_r * out_r;
            double al = abs_f64(out_l);
            double ar = abs_f64(out_r);
            double mp = al > ar ? al : ar;
            if (mp > peak) {
                peak = mp;
            }
            fnv = fnv64_pcm16(fnv, out_l);
            fnv = fnv64_pcm16(fnv, out_r);
        }
    }

    free(dbuf);

    double rms = sqrt_pure(sum_sq / (double)total_samples);
    int64_t rms_e6 = round_i64(rms * 1000000.0);
    int64_t peak_e6 = round_i64(peak * 1000000.0);

    printf("synth_poly_dsp scale=%d frames=%d samples=%d notes=%d\n",
           scale, total_frames, total_samples, notes_triggered);
    printf("rms_e6=%lld peak_e6=%lld fnv64=%016llx\n",
           (long long)rms_e6, (long long)peak_e6, (unsigned long long)fnv);
    return 0;
}
