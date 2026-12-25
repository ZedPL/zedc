/*
 * 16-Voice 4-Operator FM Polyphonic Synthesizer & Schroeder Reverb Benchmark (C99 Reference).
 *
 * Implements 16-voice 4-operator FM synthesis (4 carrier/modulator topologies + op4 self-feedback)
 * with 1024-entry linearly-interpolated phase-modulated sine wavetables, per-operator ADSR envelopes,
 * per-voice dynamic RBJ resonant lowpass biquad filters, and 4-comb/2-allpass stereo Schroeder reverb
 * over `scale * 16384` stereo frames (256-frame blocks, 48 kHz). Prints RMS energy, peak sample, and
 * quantized PCM16 FNV-1a 64-bit checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_VOICES 16
#define N_OPS 4
#define BLOCK_N 256
#define SINE_N 1024
#define SINE_MASK 1023
#define SR 48000.0
#define PI_VAL 3.14159265358979323846
#define TWO_PI 6.28318530717958647692
#define HALF_PI 1.57079632679489661923

#define VI_STRIDE 8
#define VF_STRIDE 32
#define VFLT_STRIDE 4
#define REVERB_BUF_LEN 13874

static const double NOTE_HZ[24] = {
    130.8127826502993,  138.59131548843604, 146.8323839587038,  155.56349186104046,
    164.81377845643496, 174.61411571650194, 184.9972113558172,  195.99771799087463,
    207.65234878997256, 220.0,              233.08188075904496, 246.94165062806206,
    261.6255653005986,  277.1826309768721,  293.6647679174076,  311.1269837220809,
    329.6275569128699,  349.2282314330039,  369.9944227116344,  391.99543598174927,
    415.3046975799451,  440.0,              466.1637615180899,  493.8833012561241
};

static const double OP_RATIOS[16] = {
    1.0, 2.0,   3.0,   4.0,
    1.0, 1.003, 2.0,   7.0,
    1.0, 2.0,   0.5,   3.5,
    1.0, 1.414, 2.756, 5.19
};

static const int DELAY_OFF[12] = {
    0, 1557, 3174, 4665, 6087, 7667, 9307, 10821, 12266, 12491, 13047, 13295
};

static const int DELAY_LEN[12] = {
    1557, 1617, 1491, 1422, 1580, 1640, 1514, 1445, 225, 556, 248, 579
};

static double abs_f64(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static int64_t f64_to_i64(double x) {
    return (int64_t)x;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double wrap01(double p) {
    int64_t k = f64_to_i64(p);
    double f = p - (double)k;
    double r = f < 0.0 ? f + 1.0 : f;
    return r >= 1.0 ? 0.0 : r;
}

static double sin_poly_unit(double u) {
    double x = wrap01(u) * TWO_PI;
    double t = x;
    if (t > PI_VAL) {
        t = t - TWO_PI;
    }
    if (t > HALF_PI) {
        t = PI_VAL - t;
    } else if (t < 0.0 - HALF_PI) {
        t = 0.0 - PI_VAL - t;
    }
    double t2 = t * t;
    double p = 1.0 / 362880.0 - t2 * (1.0 / 39916800.0 - t2 * (1.0 / 6227020800.0));
    double q = 1.0 / 6.0 - t2 * (1.0 / 120.0 - t2 * (1.0 / 5040.0 - t2 * p));
    return t * (1.0 - t2 * q);
}

static double cos_poly_unit(double u) {
    return sin_poly_unit(u + 0.25);
}

static double sine_lookup(const double *tbl, double phase) {
    double p = wrap01(phase) * (double)SINE_N;
    int idx = (int)f64_to_i64(p);
    double frac = p - (double)idx;
    int i0 = idx & SINE_MASK;
    int i1 = (idx + 1) & SINE_MASK;
    return tbl[i0] + (tbl[i1] - tbl[i0]) * frac;
}

static double tanh_pade(double x) {
    if (x < -3.0) return -1.0;
    if (x > 3.0) return 1.0;
    double x2 = x * x;
    return x * (27.0 + x2) / (27.0 + 9.0 * x2);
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
    double cur = 0.5 + 0.5 * m;
    for (int i = 0; i < 8; i++) {
        cur = 0.5 * (cur + m / cur);
    }
    return cur * sc;
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & 2147483647u) * 1103515245ull + 12345ull) & 2147483647ull);
}

static uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 255u)) * 1099511628211ull;
}

static uint32_t pcm16_u16(double sample) {
    int64_t q0 = round_i64(clamp_f64(sample, -1.0, 1.0) * 32767.0);
    int64_t q = q0 < -32768 ? -32768 : (q0 > 32767 ? 32767 : q0);
    return (uint32_t)(q < 0 ? q + 65536 : q);
}

static void step_env(int *st, double *lv, double atk, double dec, double sus, double rel) {
    int s = *st;
    double e = *lv;
    if (s == 1) {
        e = e + atk;
        if (e >= 1.0) {
            e = 1.0;
            s = 2;
        }
    } else if (s == 2) {
        e = sus + (e - sus) * dec;
        if (e <= sus + 1.0e-4) {
            e = sus;
            s = 3;
        }
    } else if (s == 4) {
        e = e * rel;
        if (e < 1.0e-5) {
            e = 0.0;
            s = 0;
        }
    }
    *st = s;
    *lv = e;
}

static void trigger_note(int *vi, double *vf, double *vflt, int v, int note_idx, uint32_t r1, uint32_t r2) {
    int bi = v * VI_STRIDE;
    int bf = v * VF_STRIDE;
    int bfl = v * VFLT_STRIDE;
    int alg = (int)(r1 & 3u);
    double base_hz = NOTE_HZ[note_idx];
    double vel = 0.45 + 0.45 * ((double)((r1 >> 8) & 255u) / 255.0);
    double pan = 0.15 + 0.70 * ((double)((r2 >> 8) & 255u) / 255.0);

    vi[bi + 0] = 1;
    vi[bi + 1] = alg;
    vi[bi + 2] = 2400 + (int)((r2 & 255u) * 16u);
    vi[bi + 3] = note_idx;

    for (int k = 0; k < N_OPS; k++) {
        vi[bi + 4 + k] = 1;
        vf[bf + k] = 0.0;
        vf[bf + 4 + k] = (base_hz * OP_RATIOS[alg * 4 + k]) / SR;
        vf[bf + 8 + k] = 0.0;
        double is_carrier = (k == 0 || (alg == 1 && k == 2)) ? 1.0 : 0.0;
        double mod_idx = 0.35 + 0.18 * (double)k + 0.25 * ((double)((r1 >> 16) & 63u) / 63.0);
        vf[bf + 12 + k] = is_carrier > 0.5 ? (vel * 0.22) : mod_idx;
        vf[bf + 16 + k] = 0.0025 + 0.0015 * (double)k;
        vf[bf + 20 + k] = 0.9992 - 0.00015 * (double)k;
        vf[bf + 24 + k] = is_carrier > 0.5 ? 0.62 : (0.28 + 0.06 * (double)k);
    }

    vf[bf + 28] = 0.0;
    vf[bf + 29] = 0.12 + 0.24 * ((double)((r2 >> 16) & 63u) / 63.0);
    vf[bf + 30] = 1.0 - pan * 0.5;
    vf[bf + 31] = 0.5 + pan * 0.5;

    vflt[bfl + 0] = 0.0;
    vflt[bfl + 1] = 0.0;
    vflt[bfl + 2] = 900.0 + 3200.0 * ((double)((r2 >> 22) & 63u) / 63.0);
    vflt[bfl + 3] = 1.2 + 1.6 * ((double)((r1 >> 22) & 31u) / 31.0);
}

static void render_voice_block(
    const double *sine_tbl,
    int *vi,
    double *vf,
    double *vflt,
    int v,
    double *bl,
    double *br
) {
    int bi = v * VI_STRIDE;
    if (vi[bi + 0] == 0) return;

    int bf = v * VF_STRIDE;
    int bfl = v * VFLT_STRIDE;
    int alg = vi[bi + 1];
    int gate = vi[bi + 2];
    int s0 = vi[bi + 4], s1 = vi[bi + 5], s2 = vi[bi + 6], s3 = vi[bi + 7];

    double p0 = vf[bf + 0], p1 = vf[bf + 1], p2 = vf[bf + 2], p3 = vf[bf + 3];
    double i0 = vf[bf + 4], i1 = vf[bf + 5], i2 = vf[bf + 6], i3 = vf[bf + 7];
    double e0 = vf[bf + 8], e1 = vf[bf + 9], e2 = vf[bf + 10], e3 = vf[bf + 11];
    double l0 = vf[bf + 12], l1 = vf[bf + 13], l2 = vf[bf + 14], l3 = vf[bf + 15];
    double a0_r = vf[bf + 16], a1_r = vf[bf + 17], a2_r = vf[bf + 18], a3_r = vf[bf + 19];
    double d0_r = vf[bf + 20], d1_r = vf[bf + 21], d2_r = vf[bf + 22], d3_r = vf[bf + 23];
    double u0 = vf[bf + 24], u1 = vf[bf + 25], u2 = vf[bf + 26], u3 = vf[bf + 27];
    double op4_prev = vf[bf + 28];
    double fb_amt = vf[bf + 29];
    double pan_l = vf[bf + 30];
    double pan_r = vf[bf + 31];

    double z1 = vflt[bfl + 0];
    double z2 = vflt[bfl + 1];
    double fc_base = vflt[bfl + 2];
    double q_res = vflt[bfl + 3];

    double fc = clamp_f64(fc_base * (0.45 + 1.45 * e0), 180.0, 14000.0);
    double w_unit = fc / SR;
    double cw = cos_poly_unit(w_unit);
    double sw = sin_poly_unit(w_unit);
    double alpha = sw / (2.0 * q_res);
    double inv_a0 = 1.0 / (1.0 + alpha);
    double b0 = ((1.0 - cw) * 0.5) * inv_a0;
    double b1 = (1.0 - cw) * inv_a0;
    double b2 = b0;
    double a1 = (-2.0 * cw) * inv_a0;
    double a2 = (1.0 - alpha) * inv_a0;

    for (int i = 0; i < BLOCK_N; i++) {
        if (gate > 0) {
            gate = gate - 1;
            if (gate == 0) {
                if (s0 > 0) s0 = 4;
                if (s1 > 0) s1 = 4;
                if (s2 > 0) s2 = 4;
                if (s3 > 0) s3 = 4;
            }
        }
        step_env(&s0, &e0, a0_r, d0_r, u0, 0.9993);
        step_env(&s1, &e1, a1_r, d1_r, u1, 0.9991);
        step_env(&s2, &e2, a2_r, d2_r, u2, 0.9990);
        step_env(&s3, &e3, a3_r, d3_r, u3, 0.9988);

        p0 = p0 + i0;
        if (p0 >= 1.0) p0 = p0 - 1.0;
        p1 = p1 + i1;
        if (p1 >= 1.0) p1 = p1 - 1.0;
        p2 = p2 + i2;
        if (p2 >= 1.0) p2 = p2 - 1.0;
        p3 = p3 + i3;
        if (p3 >= 1.0) p3 = p3 - 1.0;

        double o4 = sine_lookup(sine_tbl, p3 + fb_amt * op4_prev) * e3 * l3;
        op4_prev = 0.5 * (op4_prev + o4);

        double out = 0.0;
        if (alg == 0) {
            double o3 = sine_lookup(sine_tbl, p2 + o4) * e2 * l2;
            double o2 = sine_lookup(sine_tbl, p1 + o3) * e1 * l1;
            out = sine_lookup(sine_tbl, p0 + o2) * e0 * l0;
        } else if (alg == 1) {
            double o3 = sine_lookup(sine_tbl, p2 + o4) * e2 * l2;
            double o2 = sine_lookup(sine_tbl, p1) * e1 * l1;
            double o1 = sine_lookup(sine_tbl, p0 + o2) * e0 * l0;
            out = (o1 + o3) * 0.5;
        } else if (alg == 2) {
            double o3 = sine_lookup(sine_tbl, p2) * e2 * l2;
            double o2 = sine_lookup(sine_tbl, p1 + o4 + o3) * e1 * l1;
            out = sine_lookup(sine_tbl, p0 + o2) * e0 * l0;
        } else {
            double o3 = sine_lookup(sine_tbl, p2) * e2 * l2;
            double o2 = sine_lookup(sine_tbl, p1) * e1 * l1;
            out = sine_lookup(sine_tbl, p0 + o4 + o3 + o2) * e0 * l0;
        }

        double y = b0 * out + z1;
        z1 = b1 * out - a1 * y + z2;
        z2 = b2 * out - a2 * y;

        bl[i] = bl[i] + y * pan_l;
        br[i] = br[i] + y * pan_r;
    }

    int still_active = (alg == 1) ? ((s0 > 0 || s2 > 0) ? 1 : 0) : (s0 > 0 ? 1 : 0);
    vi[bi + 0] = still_active;
    vi[bi + 2] = gate;
    vi[bi + 4] = s0;
    vi[bi + 5] = s1;
    vi[bi + 6] = s2;
    vi[bi + 7] = s3;

    vf[bf + 0] = p0;
    vf[bf + 1] = p1;
    vf[bf + 2] = p2;
    vf[bf + 3] = p3;
    vf[bf + 8] = e0;
    vf[bf + 9] = e1;
    vf[bf + 10] = e2;
    vf[bf + 11] = e3;
    vf[bf + 28] = op4_prev;

    vflt[bfl + 0] = z1;
    vflt[bfl + 1] = z2;
}

static void reverb_channel_block(
    const double *in_b,
    double *out_b,
    double *dbuf,
    int *dpos,
    double *cfilt,
    int ch
) {
    int c_base = ch * 4;
    int a_base = 8 + ch * 2;
    for (int i = 0; i < BLOCK_N; i++) {
        out_b[i] = 0.0;
    }
    for (int c = 0; c < 4; c++) {
        int k = c_base + c;
        int off = DELAY_OFF[k];
        int len = DELAY_LEN[k];
        int pos = dpos[k];
        double fs = cfilt[k];
        for (int i = 0; i < BLOCK_N; i++) {
            double d = dbuf[off + pos];
            fs = d * 0.75 + fs * 0.25;
            dbuf[off + pos] = in_b[i] * 0.25 + fs * 0.80;
            pos = pos + 1;
            if (pos >= len) pos = 0;
            out_b[i] = out_b[i] + d;
        }
        dpos[k] = pos;
        cfilt[k] = fs;
    }
    for (int a = 0; a < 2; a++) {
        int k = a_base + a;
        int off = DELAY_OFF[k];
        int len = DELAY_LEN[k];
        int pos = dpos[k];
        for (int i = 0; i < BLOCK_N; i++) {
            double x = out_b[i];
            double d = dbuf[off + pos];
            double y = d - x * 0.5;
            dbuf[off + pos] = x + d * 0.5;
            pos = pos + 1;
            if (pos >= len) pos = 0;
            out_b[i] = y;
        }
        dpos[k] = pos;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        if (acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int total_blocks = scale * 64;
    int total_frames = total_blocks * BLOCK_N;
    int total_samples = total_frames * 2;

    double sine_tbl[SINE_N];
    for (int i = 0; i < SINE_N; i++) {
        sine_tbl[i] = sin_poly_unit((double)i / (double)SINE_N);
    }

    int vi[N_VOICES * VI_STRIDE];
    double vf[N_VOICES * VF_STRIDE];
    double vflt[N_VOICES * VFLT_STRIDE];
    double bl[BLOCK_N], br[BLOCK_N], wl[BLOCK_N], wr[BLOCK_N];
    double cfilt[8];
    int dpos[12];
    double *dbuf = (double *)calloc(REVERB_BUF_LEN, sizeof(double));
    if (!dbuf) return 1;

    for (int i = 0; i < N_VOICES * VI_STRIDE; i++) vi[i] = 0;
    for (int i = 0; i < N_VOICES * VF_STRIDE; i++) vf[i] = 0.0;
    for (int i = 0; i < N_VOICES * VFLT_STRIDE; i++) vflt[i] = 0.0;
    for (int i = 0; i < 8; i++) cfilt[i] = 0.0;
    for (int i = 0; i < 12; i++) dpos[i] = 0;

    uint32_t rng = 1337421u;
    double sum_sq = 0.0;
    double peak = 0.0;
    uint64_t fnv = 14695981039346656037ull;
    int notes_triggered = 0;

    for (int blk = 0; blk < total_blocks; blk++) {
        if ((blk & 1) == 0) {
            int v = (blk >> 1) & 15;
            rng = lcg_next(rng);
            uint32_t r1 = rng;
            rng = lcg_next(rng);
            uint32_t r2 = rng;
            int note_idx = (int)((r1 >> 24) & 31u) % 24;
            trigger_note(vi, vf, vflt, v, note_idx, r1, r2);
            notes_triggered = notes_triggered + 1;
        }

        for (int i = 0; i < BLOCK_N; i++) {
            bl[i] = 0.0;
            br[i] = 0.0;
        }
        for (int v = 0; v < N_VOICES; v++) {
            render_voice_block(sine_tbl, vi, vf, vflt, v, bl, br);
        }

        reverb_channel_block(bl, wl, dbuf, dpos, cfilt, 0);
        reverb_channel_block(br, wr, dbuf, dpos, cfilt, 1);

        for (int i = 0; i < BLOCK_N; i++) {
            double out_l = tanh_pade((0.75 * bl[i] + 0.25 * wl[i]) * 0.85);
            double out_r = tanh_pade((0.75 * br[i] + 0.25 * wr[i]) * 0.85);
            sum_sq = sum_sq + out_l * out_l + out_r * out_r;
            double al = abs_f64(out_l);
            double ar = abs_f64(out_r);
            double mp = al > ar ? al : ar;
            if (mp > peak) peak = mp;
            uint32_t ul = pcm16_u16(out_l);
            uint32_t ur = pcm16_u16(out_r);
            fnv = fnv64_byte(fnv, ul & 255u);
            fnv = fnv64_byte(fnv, (ul >> 8) & 255u);
            fnv = fnv64_byte(fnv, ur & 255u);
            fnv = fnv64_byte(fnv, (ur >> 8) & 255u);
        }
    }

    free(dbuf);

    double rms = sqrt_pure(sum_sq / (double)total_samples);
    int64_t rms_e6 = round_i64(rms * 1000000.0);
    int64_t peak_e6 = round_i64(peak * 1000000.0);

    printf("audio_fm_poly_synth scale=%d voices=%d ops=%d frames=%d samples=%d notes=%d\n",
           scale, N_VOICES, N_OPS, total_frames, total_samples, notes_triggered);
    printf("rms_e6=%lld peak_e6=%lld fnv64=%016llx\n",
           (long long)rms_e6, (long long)peak_e6, (unsigned long long)fnv);
    return 0;
}
