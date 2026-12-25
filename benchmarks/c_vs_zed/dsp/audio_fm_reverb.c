/*
 * Deterministic 16-Voice 4-Operator FM Synthesizer + Per-Voice Resonant Biquad
 * Lowpass Filter + Stereo Schroeder/Freeverb Comb+Allpass Reverb DSP Benchmark.
 *
 * Pipeline (48 kHz stereo, 128-sample audio blocks):
 *   1. Deterministic block-rate polyphonic note scheduler cycling 16 voices
 *      across a 2-octave C minor 9 / Dorian harmonic progression with staggered
 *      note-on and note-off events.
 *   2. 16-voice 4-operator FM synthesizer (64 operators total) supporting 4
 *      classic DX-style FM algorithms (serial stack, dual-mod stack, dual
 *      carrier, 3-mod carrier), operator-3 two-sample self-feedback, and
 *      per-operator 4-stage ADSR envelopes (Attack, Decay, Sustain, Release).
 *   3. Per-voice Direct-Form II Transposed (DF-II-T) resonant lowpass biquad
 *      filter with block-rate RBJ Audio EQ Cookbook coefficient updates driven
 *      by carrier envelope + LFO cutoff modulation and stereo panning.
 *   4. Stereo Jezar Freeverb reverb network scaled to 48 kHz: 8 parallel
 *      lowpass-feedback comb filters (LBCF) + 4 series Schroeder allpass
 *      filters per stereo channel (+23 sample stereo spread on right channel),
 *      followed by stereo wet/dry cross-mix.
 *   5. Stereo RMS energy, peak amplitude, and 64-bit FNV-1a PCM digest over
 *      quantized stereo output samples.
 *
 * Uses strict IEEE-754 double + hardware sqrt() only (deterministic polynomial
 * sin/cos, zero libm trig) for 100% bit-exact parity with
 * benchmarks/c_vs_zed/dsp/audio_fm_reverb.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_VOICES 16
#define N_OPS 4
#define TOTAL_OPS 64
#define BLOCK_SIZE 128
#define BLOCKS_PER_SCALE 960
#define N_COMBS 8
#define N_ALLPASS 4
#define TOTAL_COMBS 16
#define TOTAL_ALLPASS 8
#define COMB_BUF_TOTAL 24184
#define AP_BUF_TOTAL 3494

#define SR 48000.0
#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923

#define ENV_OFF 0
#define ENV_ATK 1
#define ENV_DEC 2
#define ENV_SUS 3
#define ENV_REL 4

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    double op_ph[TOTAL_OPS];
    double op_inc[TOTAL_OPS];
    double op_lvl[TOTAL_OPS];
    int64_t env_st[TOTAL_OPS];
    double env_val[TOTAL_OPS];
    double env_atk[TOTAL_OPS];
    double env_dec[TOTAL_OPS];
    double env_sus[TOTAL_OPS];
    double env_rel[TOTAL_OPS];
    double fb1[N_VOICES];
    double fb2[N_VOICES];
    double bq_z1[N_VOICES];
    double bq_z2[N_VOICES];
    double pan_l[N_VOICES];
    double pan_r[N_VOICES];
    double lfo_ph;
} SynthState;

typedef struct {
    double comb_buf[COMB_BUF_TOTAL];
    int64_t comb_off[TOTAL_COMBS];
    int64_t comb_len[TOTAL_COMBS];
    int64_t comb_idx[TOTAL_COMBS];
    double comb_fs[TOTAL_COMBS];
    double ap_buf[AP_BUF_TOTAL];
    int64_t ap_off[TOTAL_ALLPASS];
    int64_t ap_len[TOTAL_ALLPASS];
    int64_t ap_idx[TOTAL_ALLPASS];
} ReverbState;

typedef struct {
    double ssq_l;
    double ssq_r;
    double peak_l;
    double peak_r;
    Hash64 hash;
} BenchAgg;

static const double NOTE_HZ[16] = {
    130.8127826502993,  /* C3  */
    146.8323839587038,  /* D3  */
    155.56349186104046, /* Eb3 */
    174.61411571650194, /* F3  */
    195.99771799087463, /* G3  */
    220.0000000000000,  /* A3  */
    233.08188075904496, /* Bb3 */
    261.6255653005986,  /* C4  */
    293.6647679174076,  /* D4  */
    311.1269837220809,  /* Eb4 */
    349.2282314330039,  /* F4  */
    391.99543598174927, /* G4  */
    440.0000000000000,  /* A4  */
    466.1637615180899,  /* Bb4 */
    523.2511306011972,  /* C5  */
    587.3295358348151   /* D5  */
};

static const int64_t COMB_LENS[TOTAL_COMBS] = {
    1215, 1293, 1390, 1476, 1548, 1623, 1695, 1760,
    1238, 1316, 1413, 1499, 1571, 1646, 1718, 1783
};

static const int64_t AP_LENS[TOTAL_ALLPASS] = {
    605, 480, 371, 245,
    628, 503, 394, 268
};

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
    for (int64_t k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255);
    }
    return h;
}

static void fmt_fixed6(double v, char *buf) {
    int64_t q = round_i64(v * 1000000.0);
    int64_t whole = q / 1000000;
    int64_t frac = q - whole * 1000000;
    snprintf(buf, 32, "%lld.%06lld", (long long)whole, (long long)frac);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

static double op_ratio(int64_t alg, int64_t op) {
    if (op == 0) return 1.0;
    if (op == 1) return (alg == 0) ? 2.0 : ((alg == 1) ? 3.0 : ((alg == 2) ? 1.005 : 2.0));
    if (op == 2) return (alg == 0) ? 3.0 : ((alg == 1) ? 4.0 : ((alg == 2) ? 2.0 : 3.5));
    return (alg == 0) ? 5.0 : ((alg == 1) ? 7.0 : ((alg == 2) ? 3.0 : 5.0));
}

static double op_base_level(int64_t alg, int64_t op) {
    if (op == 0) return 1.0;
    if (op == 1) return (alg == 2) ? 0.72 : 1.35;
    if (op == 2) return (alg == 2) ? 1.25 : 0.95;
    return 0.75;
}

static void trigger_voice(SynthState *st, int64_t v, int64_t note_idx, double vel) {
    int64_t alg = v & 3;
    double freq = NOTE_HZ[note_idx & 15];
    for (int64_t op = 0; op < N_OPS; op++) {
        int64_t idx = v * N_OPS + op;
        double ratio = op_ratio(alg, op);
        double detune = 1.0 + 0.0008 * (double)(v - 8) * (double)(op + 1);
        st->op_inc[idx] = TWO_PI_D * freq * ratio * detune / SR;
        st->op_lvl[idx] = op_base_level(alg, op) * vel;
        st->env_st[idx] = ENV_ATK;
        st->env_val[idx] = 0.001;
        st->env_atk[idx] = 1.0 / (220.0 + 95.0 * (double)op + 18.0 * (double)v);
        st->env_dec[idx] = 0.99945 - 0.00012 * (double)op;
        st->env_sus[idx] = 0.62 - 0.10 * (double)op;
        st->env_rel[idx] = 0.99925 - 0.00008 * (double)op;
    }
}

static void release_voice(SynthState *st, int64_t v) {
    for (int64_t op = 0; op < N_OPS; op++) {
        int64_t idx = v * N_OPS + op;
        if (st->env_st[idx] != ENV_OFF) {
            st->env_st[idx] = ENV_REL;
        }
    }
}

static void init_synth(SynthState *st) {
    for (int64_t i = 0; i < TOTAL_OPS; i++) {
        st->op_ph[i] = 0.0;
        st->op_inc[i] = 0.0;
        st->op_lvl[i] = 0.0;
        st->env_st[i] = ENV_OFF;
        st->env_val[i] = 0.0;
        st->env_atk[i] = 0.002;
        st->env_dec[i] = 0.9995;
        st->env_sus[i] = 0.5;
        st->env_rel[i] = 0.9992;
    }
    for (int64_t v = 0; v < N_VOICES; v++) {
        st->fb1[v] = 0.0;
        st->fb2[v] = 0.0;
        st->bq_z1[v] = 0.0;
        st->bq_z2[v] = 0.0;
        double pan = (double)v / 15.0;
        double ang = pan * HALF_PI_D;
        st->pan_l[v] = cos_a(ang);
        st->pan_r[v] = sin_a(ang);
    }
    st->lfo_ph = 0.0;
    for (int64_t v = 0; v < 8; v++) {
        double vel = 0.68 + 0.04 * (double)(v & 3);
        trigger_voice(st, v, (v * 3 + 2) & 15, vel);
    }
}

static void init_reverb(ReverbState *rv) {
    for (int64_t i = 0; i < COMB_BUF_TOTAL; i++) {
        rv->comb_buf[i] = 0.0;
    }
    int64_t off = 0;
    for (int64_t c = 0; c < TOTAL_COMBS; c++) {
        rv->comb_off[c] = off;
        rv->comb_len[c] = COMB_LENS[c];
        rv->comb_idx[c] = 0;
        rv->comb_fs[c] = 0.0;
        off += COMB_LENS[c];
    }
    for (int64_t i = 0; i < AP_BUF_TOTAL; i++) {
        rv->ap_buf[i] = 0.0;
    }
    off = 0;
    for (int64_t a = 0; a < TOTAL_ALLPASS; a++) {
        rv->ap_off[a] = off;
        rv->ap_len[a] = AP_LENS[a];
        rv->ap_idx[a] = 0;
        off += AP_LENS[a];
    }
}

static void step_env(int64_t *stage, double *val, double atk, double dec, double sus, double rel) {
    int64_t s = *stage;
    double v = *val;
    if (s == ENV_ATK) {
        v = v + atk;
        if (v >= 1.0) {
            v = 1.0;
            s = ENV_DEC;
        }
    } else if (s == ENV_DEC) {
        v = sus + (v - sus) * dec;
        if (v <= sus + 0.0005) {
            v = sus;
            s = ENV_SUS;
        }
    } else if (s == ENV_REL) {
        v = v * rel;
        if (v <= 0.0001) {
            v = 0.0;
            s = ENV_OFF;
        }
    }
    *stage = s;
    *val = v;
}

static double advance_phase(double ph, double inc) {
    double nph = ph + inc;
    return nph >= TWO_PI_D ? (nph - TWO_PI_D) : nph;
}

static void render_voice_block(SynthState *st, int64_t v, double lfo_val,
                               double *dry_l, double *dry_r) {
    int64_t b = v * N_OPS;
    int64_t alg = v & 3;
    int64_t st0 = st->env_st[b];
    int64_t st1 = st->env_st[b + 1];
    int64_t st2 = st->env_st[b + 2];
    int64_t st3 = st->env_st[b + 3];
    if (st0 == ENV_OFF && st1 == ENV_OFF && st2 == ENV_OFF && st3 == ENV_OFF) {
        return;
    }

    double ph0 = st->op_ph[b];
    double ph1 = st->op_ph[b + 1];
    double ph2 = st->op_ph[b + 2];
    double ph3 = st->op_ph[b + 3];
    double inc0 = st->op_inc[b];
    double inc1 = st->op_inc[b + 1];
    double inc2 = st->op_inc[b + 2];
    double inc3 = st->op_inc[b + 3];
    double lvl0 = st->op_lvl[b];
    double lvl1 = st->op_lvl[b + 1];
    double lvl2 = st->op_lvl[b + 2];
    double lvl3 = st->op_lvl[b + 3];

    double ev0 = st->env_val[b];
    double ev1 = st->env_val[b + 1];
    double ev2 = st->env_val[b + 2];
    double ev3 = st->env_val[b + 3];
    double atk0 = st->env_atk[b];
    double atk1 = st->env_atk[b + 1];
    double atk2 = st->env_atk[b + 2];
    double atk3 = st->env_atk[b + 3];
    double dec0 = st->env_dec[b];
    double dec1 = st->env_dec[b + 1];
    double dec2 = st->env_dec[b + 2];
    double dec3 = st->env_dec[b + 3];
    double sus0 = st->env_sus[b];
    double sus1 = st->env_sus[b + 1];
    double sus2 = st->env_sus[b + 2];
    double sus3 = st->env_sus[b + 3];
    double rel0 = st->env_rel[b];
    double rel1 = st->env_rel[b + 1];
    double rel2 = st->env_rel[b + 2];
    double rel3 = st->env_rel[b + 3];

    double fb1 = st->fb1[v];
    double fb2 = st->fb2[v];
    double z1 = st->bq_z1[v];
    double z2 = st->bq_z2[v];
    double pl = st->pan_l[v] * 0.125;
    double pr = st->pan_r[v] * 0.125;
    double fb_amt = 0.22 + 0.06 * (double)alg;

    /* Block-rate RBJ resonant lowpass biquad coefficients */
    double fc = clamp_d(680.0 + 3600.0 * ev0 + 420.0 * lfo_val, 300.0, 12000.0);
    double q_val = 1.35 + 0.18 * (double)alg;
    double w0 = TWO_PI_D * fc / SR;
    double cs = cos_a(w0);
    double sn = sin_a(w0);
    double alpha = sn / (2.0 * q_val);
    double inv_a0 = 1.0 / (1.0 + alpha);
    double b0 = ((1.0 - cs) * 0.5) * inv_a0;
    double b1 = (1.0 - cs) * inv_a0;
    double b2 = b0;
    double a1 = (0.0 - 2.0 * cs) * inv_a0;
    double a2 = (1.0 - alpha) * inv_a0;

    for (int64_t s = 0; s < BLOCK_SIZE; s++) {
        step_env(&st0, &ev0, atk0, dec0, sus0, rel0);
        step_env(&st1, &ev1, atk1, dec1, sus1, rel1);
        step_env(&st2, &ev2, atk2, dec2, sus2, rel2);
        step_env(&st3, &ev3, atk3, dec3, sus3, rel3);

        double o3 = sin_a(ph3 + fb_amt * 0.5 * (fb1 + fb2)) * ev3 * lvl3;
        fb2 = fb1;
        fb1 = o3;

        double sample = 0.0;
        if (alg == 0) {
            double o2 = sin_a(ph2 + o3) * ev2 * lvl2;
            double o1 = sin_a(ph1 + o2) * ev1 * lvl1;
            sample = sin_a(ph0 + o1) * ev0 * lvl0;
        } else if (alg == 1) {
            double o2 = sin_a(ph2) * ev2 * lvl2;
            double o1 = sin_a(ph1 + o2 + o3) * ev1 * lvl1;
            sample = sin_a(ph0 + o1) * ev0 * lvl0;
        } else if (alg == 2) {
            double o2 = sin_a(ph2 + o3) * ev2 * lvl2;
            double o1 = sin_a(ph1) * ev1 * lvl1;
            double o0 = sin_a(ph0 + o1) * ev0 * lvl0;
            sample = 0.55 * (o0 + o2);
        } else {
            double o2 = sin_a(ph2) * ev2 * lvl2;
            double o1 = sin_a(ph1) * ev1 * lvl1;
            sample = sin_a(ph0 + o1 + o2 + o3) * ev0 * lvl0;
        }

        ph0 = advance_phase(ph0, inc0);
        ph1 = advance_phase(ph1, inc1);
        ph2 = advance_phase(ph2, inc2);
        ph3 = advance_phase(ph3, inc3);

        double y = b0 * sample + z1;
        z1 = b1 * sample - a1 * y + z2;
        z2 = b2 * sample - a2 * y;

        dry_l[s] += y * pl;
        dry_r[s] += y * pr;
    }

    st->op_ph[b] = ph0;
    st->op_ph[b + 1] = ph1;
    st->op_ph[b + 2] = ph2;
    st->op_ph[b + 3] = ph3;
    st->env_st[b] = st0;
    st->env_st[b + 1] = st1;
    st->env_st[b + 2] = st2;
    st->env_st[b + 3] = st3;
    st->env_val[b] = ev0;
    st->env_val[b + 1] = ev1;
    st->env_val[b + 2] = ev2;
    st->env_val[b + 3] = ev3;
    st->fb1[v] = fb1;
    st->fb2[v] = fb2;
    st->bq_z1[v] = z1;
    st->bq_z2[v] = z2;
}

static void process_comb_block(ReverbState *rv, int64_t c, const double *rev_in, double *wet_out) {
    int64_t off = rv->comb_off[c];
    int64_t len = rv->comb_len[c];
    int64_t idx = rv->comb_idx[c];
    double fs = rv->comb_fs[c];
    const double feedback = 0.84;
    const double damp1 = 0.25;
    const double damp2 = 0.75;

    for (int64_t s = 0; s < BLOCK_SIZE; s++) {
        int64_t pos = off + idx;
        double out = rv->comb_buf[pos];
        fs = out * damp2 + fs * damp1;
        rv->comb_buf[pos] = rev_in[s] + fs * feedback;
        idx++;
        if (idx >= len) idx = 0;
        wet_out[s] += out;
    }
    rv->comb_idx[c] = idx;
    rv->comb_fs[c] = fs;
}

static void process_allpass_block(ReverbState *rv, int64_t a, double *wet_buf) {
    int64_t off = rv->ap_off[a];
    int64_t len = rv->ap_len[a];
    int64_t idx = rv->ap_idx[a];

    for (int64_t s = 0; s < BLOCK_SIZE; s++) {
        int64_t pos = off + idx;
        double x = wet_buf[s];
        double bufout = rv->ap_buf[pos];
        wet_buf[s] = bufout - x;
        rv->ap_buf[pos] = x + bufout * 0.5;
        idx++;
        if (idx >= len) idx = 0;
    }
    rv->ap_idx[a] = idx;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_blocks = BLOCKS_PER_SCALE * scale;
    int64_t total_frames = n_blocks * BLOCK_SIZE;

    SynthState *st = (SynthState *)calloc(1, sizeof(SynthState));
    ReverbState *rv = (ReverbState *)calloc(1, sizeof(ReverbState));
    if (!st || !rv) {
        free(st);
        free(rv);
        return 1;
    }
    init_synth(st);
    init_reverb(rv);

    BenchAgg agg;
    agg.ssq_l = 0.0;
    agg.ssq_r = 0.0;
    agg.peak_l = 0.0;
    agg.peak_r = 0.0;
    agg.hash.hi = 3421674724LL;
    agg.hash.lo = 2216829733LL;

    double dry_l[BLOCK_SIZE];
    double dry_r[BLOCK_SIZE];
    double rev_in[BLOCK_SIZE];
    double wet_l[BLOCK_SIZE];
    double wet_r[BLOCK_SIZE];

    const double wet1 = 0.45 * (0.85 * 0.5 + 0.5);
    const double wet2 = 0.45 * ((1.0 - 0.85) * 0.5);
    const double dry_gain = 0.75;
    const double rev_gain = 0.015;

    for (int64_t blk = 0; blk < n_blocks; blk++) {
        if ((blk % 12) == 0) {
            int64_t slot = (blk / 12) & 15;
            int64_t rel_slot = (slot + 10) & 15;
            release_voice(st, rel_slot);
            int64_t note_idx = (blk / 12 * 5 + 3) & 15;
            double vel = 0.62 + 0.05 * (double)((blk / 12) & 7);
            trigger_voice(st, slot, note_idx, vel);
        }

        double lfo_val = sin_a(st->lfo_ph);
        st->lfo_ph = advance_phase(st->lfo_ph, TWO_PI_D * 1.75 * (double)BLOCK_SIZE / SR);

        for (int64_t s = 0; s < BLOCK_SIZE; s++) {
            dry_l[s] = 0.0;
            dry_r[s] = 0.0;
            wet_l[s] = 0.0;
            wet_r[s] = 0.0;
        }

        for (int64_t v = 0; v < N_VOICES; v++) {
            render_voice_block(st, v, lfo_val, dry_l, dry_r);
        }

        for (int64_t s = 0; s < BLOCK_SIZE; s++) {
            rev_in[s] = (dry_l[s] + dry_r[s]) * rev_gain;
        }

        for (int64_t c = 0; c < N_COMBS; c++) {
            process_comb_block(rv, c, rev_in, wet_l);
            process_comb_block(rv, c + N_COMBS, rev_in, wet_r);
        }

        for (int64_t a = 0; a < N_ALLPASS; a++) {
            process_allpass_block(rv, a, wet_l);
            process_allpass_block(rv, a + N_ALLPASS, wet_r);
        }

        for (int64_t s = 0; s < BLOCK_SIZE; s++) {
            double ol = wet_l[s] * wet1 + wet_r[s] * wet2 + dry_l[s] * dry_gain;
            double or_ = wet_r[s] * wet1 + wet_l[s] * wet2 + dry_r[s] * dry_gain;
            double al = abs_d(ol);
            double ar = abs_d(or_);
            agg.ssq_l += ol * ol;
            agg.ssq_r += or_ * or_;
            if (al > agg.peak_l) agg.peak_l = al;
            if (ar > agg.peak_r) agg.peak_r = ar;
            int64_t ql = round_i64(clamp_d(ol, -2.0, 2.0) * 32768.0);
            int64_t qr = round_i64(clamp_d(or_, -2.0, 2.0) * 32768.0);
            agg.hash = fnv64_i64(agg.hash, ql);
            agg.hash = fnv64_i64(agg.hash, qr);
        }
    }

    double rms_l = sqrt(agg.ssq_l / (double)total_frames);
    double rms_r = sqrt(agg.ssq_r / (double)total_frames);
    double peak = agg.peak_l > agg.peak_r ? agg.peak_l : agg.peak_r;

    char buf_rl[32], buf_rr[32], buf_pk[32];
    fmt_fixed6(rms_l, buf_rl);
    fmt_fixed6(rms_r, buf_rr);
    fmt_fixed6(peak, buf_pk);

    printf("audio_fm_reverb scale=%lld voices=%d ops=%d blocks=%lld frames=%lld "
           "rms_l=%s rms_r=%s peak=%s fnv64=%08llx%08llx\n",
           (long long)scale, N_VOICES, N_OPS, (long long)n_blocks, (long long)total_frames,
           buf_rl, buf_rr, buf_pk,
           (unsigned long long)agg.hash.hi, (unsigned long long)agg.hash.lo);

    free(st);
    free(rv);
    return 0;
}
