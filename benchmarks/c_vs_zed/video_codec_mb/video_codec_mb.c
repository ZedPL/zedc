/*
 * H.264-Style Video Macroblock Codec Benchmark (C99 Reference).
 *
 * Encodes and reconstructs N * 2 deterministic 128x128 8-bit luma frames
 * (1x: N=1 -> 2 frames, 8x: N=8 -> 16 frames; exact O(N) scaling) across
 * 16x16 macroblocks / 4x4 sub-blocks:
 *   - 4x4 Intra Prediction (DC, Horizontal, Vertical, Diagonal Down-Right; min-SAD)
 *   - Exact H.264 4x4 Integer Core Forward/Inverse Transform
 *   - Exact H.264 4x4 Hadamard DC Transform + Deadzone Quantization/Dequantization
 *   - 32-Context Adaptive Binary Range Coder (encode + decode round-trip verified)
 *   - Exact H.264 2-Pass In-Loop Deblocking Filter (bS = 1, 2, 4)
 *   - Reconstructed PSNR-numerator SSE & 64-bit FNV-1a digest
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    W = 128,
    H = 128,
    NPIX = W * H,
    NBLK = 1024,
    MB_Q = 272,
    NQ = 64 * MB_Q,
    NCTX = 32
};

static const uint32_t RC_TOP = 16777216u;
static const uint32_t RC_BOT = 65536u;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const int ZIG[16] = {
    0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15
};

static const int MF[18] = {
    13107, 5243, 8066,
    11916, 4660, 7490,
    10082, 4194, 6554,
     9362, 3647, 5825,
     8192, 3355, 5243,
     7282, 2893, 4559
};

static const int V_SC[18] = {
    10, 16, 13,
    11, 18, 14,
    13, 20, 16,
    14, 23, 18,
    16, 25, 20,
    18, 29, 23
};

static inline int abs_i(int x) { return x < 0 ? -x : x; }

static inline int clip_i(int x, int lo, int hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int pos_type(int pos) {
    int re = (pos >> 2) & 1;
    int ce = pos & 1;
    return (re == ce) ? re : 2;
}

static inline int quant_one(int v, int mf, int f_dz, int qbits) {
    int av = abs_i(v);
    int q = (int)(((int64_t)av * (int64_t)mf + (int64_t)f_dz) >> qbits);
    return (v < 0) ? -q : q;
}

static inline uint64_t fnv64_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV64_PRIME;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static void gen_frame(int *orig, int fid) {
    int cx = 32 + ((fid * 13) & 63);
    int cy = 32 + ((fid * 11 + 17) & 63);
    for (int i = 0; i < NPIX; i++) {
        int y = i >> 7;
        int x = i & 127;
        int ux = (x + fid * 7) & 127;
        int uy = (y + fid * 5) & 127;
        int wx = (ux < 64) ? ux : (127 - ux);
        int wy = (uy < 64) ? uy : (127 - uy);
        int dx = x - cx;
        int dy = y - cy;
        int r2 = dx * dx + dy * dy;
        int disk = (r2 < 400) ? (48 - (r2 >> 4)) : 0;
        int pat;
        if (y < 64 && x < 64) {
            pat = (((y + fid * 3) & 15) < 8) ? 22 : -18;
        } else if (y < 64) {
            pat = (((x + fid * 3) & 15) < 8) ? 20 : -20;
        } else if (x < 64) {
            int d = (x - y + fid * 9 + 256) & 63;
            pat = (d < 32) ? d : (63 - d);
        } else {
            int h = ((x * 37 + y * 59 + fid * 97) & 31) - 16;
            int chk = (((x >> 2) ^ (y >> 2)) & 1) ? 10 : -10;
            pat = h + chk;
        }
        orig[i] = clip_i(40 + wx + wy + disk + pat, 0, 255);
    }
}

static void load_refs(const int *rec, int ym, int xm, int sr, int sc, int rf[17]) {
    int y0 = ym + sr * 4;
    int x0 = xm + sc * 4;
    int ht = ym > 0;
    int hl = xm > 0;
    int sl = 0, st = 0;
    rf[4] = (ht && hl) ? rec[(ym - 1) * W + xm - 1] : 128;
    for (int i = 0; i < 4; i++) {
        int lv = hl ? rec[(y0 + i) * W + xm - 1] : 128;
        int tv = ht ? rec[(ym - 1) * W + x0 + i] : 128;
        rf[3 - i] = lv;
        rf[5 + i] = tv;
        sl += lv;
        st += tv;
    }
    rf[16] = (ht && hl) ? ((st + sl + 4) >> 3)
           : (ht ? ((st + 2) >> 2) : (hl ? ((sl + 2) >> 2) : 128));
    for (int k = 0; k < 7; k++) {
        rf[9 + k] = (rf[k] + 2 * rf[k + 1] + rf[k + 2] + 2) >> 2;
    }
}

static inline int pred_at(const int rf[17], int mode, int r, int c) {
    if (mode == 0) return rf[16];
    if (mode == 1) return rf[3 - r];
    if (mode == 2) return rf[5 + c];
    return rf[12 + c - r];
}

static int pick_mode(const int *orig, const int rf[17], int y0, int x0, int *best_sad_out) {
    int s0 = 0, s1 = 0, s2 = 0, s3 = 0;
    int dc = rf[16];
    for (int i = 0; i < 16; i++) {
        int r = i >> 2;
        int c = i & 3;
        int p = orig[(y0 + r) * W + x0 + c];
        s0 += abs_i(p - dc);
        s1 += abs_i(p - rf[3 - r]);
        s2 += abs_i(p - rf[5 + c]);
        s3 += abs_i(p - rf[12 + c - r]);
    }
    int bm = 0, bs = s0;
    if (s1 < bs) { bs = s1; bm = 1; }
    if (s2 < bs) { bs = s2; bm = 2; }
    if (s3 < bs) { bs = s3; bm = 3; }
    *best_sad_out = bs;
    return bm;
}

static void tx4x4(int b[16], int kind) {
    for (int pass = 0; pass < 2; pass++) {
        int st = (pass == 0) ? 1 : 4;
        int step = (pass == 0) ? 4 : 1;
        for (int k = 0; k < 4; k++) {
            int base = k * step;
            int x0 = b[base];
            int x1 = b[base + st];
            int x2 = b[base + 2 * st];
            int x3 = b[base + 3 * st];
            if (kind == 2) {
                int e0 = x0 + x2;
                int e1 = x0 - x2;
                int o0 = (x1 >> 1) - x3;
                int o1 = x1 + (x3 >> 1);
                b[base] = e0 + o1;
                b[base + st] = e1 + o0;
                b[base + 2 * st] = e1 - o0;
                b[base + 3 * st] = e0 - o1;
            } else {
                int s0 = x0 + x3;
                int s1 = x1 + x2;
                int d0 = x0 - x3;
                int d1 = x1 - x2;
                b[base] = s0 + s1;
                b[base + st] = (kind == 0) ? (2 * d0 + d1) : (d0 + d1);
                b[base + 2 * st] = s0 - s1;
                b[base + 3 * st] = (kind == 0) ? (d0 - 2 * d1) : (d0 - d1);
            }
        }
    }
}

static void recon_mb(int *rec, int *nz, const int *modes, const int *qbuf, int mb) {
    int my = mb >> 3;
    int mx = mb & 7;
    int qr = my % 6;
    int dc_scale = V_SC[qr * 3] * 4;
    int qb = mb * MB_Q;

    int dc[16];
    for (int k = 0; k < 16; k++) dc[ZIG[k]] = qbuf[qb + k];
    tx4x4(dc, 1);

    int tx[16];
    int rf[17];
    for (int sb = 0; sb < 16; sb++) {
        int sr = sb >> 2;
        int sc = sb & 3;
        int by = my * 4 + sr;
        int bx = mx * 4 + sc;
        int dcv = dc[sb] * dc_scale;
        int has_nz = (dcv != 0);
        tx[0] = dcv;
        int off = qb + 16 + sb * 16;
        for (int k = 1; k < 16; k++) {
            int pos = ZIG[k];
            int qv = qbuf[off + k];
            if (qv != 0) has_nz = 1;
            tx[pos] = qv * V_SC[qr * 3 + pos_type(pos)] * 16;
        }
        tx4x4(tx, 2);
        load_refs(rec, my * 16, mx * 16, sr, sc, rf);
        int mode = modes[by * 32 + bx];
        for (int i = 0; i < 16; i++) {
            int r = i >> 2;
            int c = i & 3;
            rec[(by * 4 + r) * W + bx * 4 + c] = clip_i(pred_at(rf, mode, r, c) + ((tx[i] + 32) >> 6), 0, 255);
        }
        if (nz) nz[by * 32 + bx] = has_nz;
    }
}

typedef struct {
    uint32_t low;
    uint32_t rng;
    int probs[NCTX];
    uint8_t *out;
    size_t len;
    size_t cap;
} CabacEnc;

typedef struct {
    uint32_t low;
    uint32_t rng;
    uint32_t code;
    size_t pos;
    int probs[NCTX];
    const uint8_t *in;
    size_t len;
} CabacDec;

static void enc_push(CabacEnc *e, uint8_t b) {
    if (e->len == e->cap) {
        e->cap = (e->cap == 0) ? 4096 : (e->cap * 2);
        e->out = (uint8_t *)realloc(e->out, e->cap);
    }
    e->out[e->len++] = b;
}

static void enc_bit(CabacEnc *e, int ctx, int bit) {
    int p = e->probs[ctx];
    uint32_t split = (e->rng >> 12) * (uint32_t)p;
    if (bit == 0) {
        e->rng = split;
        e->probs[ctx] = p + ((4096 - p) >> 5);
    } else {
        e->low += split;
        e->rng -= split;
        e->probs[ctx] = p - (p >> 5);
    }
    while (((e->low ^ (e->low + e->rng)) < RC_TOP) || (e->rng < RC_BOT)) {
        if ((e->low ^ (e->low + e->rng)) >= RC_TOP) {
            e->rng = (0u - e->low) & (RC_BOT - 1u);
        }
        enc_push(e, (uint8_t)(e->low >> 24));
        e->rng <<= 8;
        e->low <<= 8;
    }
}

static void enc_eg0(CabacEnc *e, int cb, int v) {
    int u = v + 1;
    int n = 0;
    while ((1 << (n + 1)) <= u) {
        enc_bit(e, cb + ((n < 4) ? n : 4), 1);
        n++;
    }
    enc_bit(e, cb + ((n < 4) ? n : 4), 0);
    for (int i = n - 1; i >= 0; i--) enc_bit(e, cb + 5, (u >> i) & 1);
}

static inline int mpm_at(const int *md, int by, int bx) {
    int lm = (bx > 0) ? md[by * 32 + bx - 1] : 0;
    int tm = (by > 0) ? md[(by - 1) * 32 + bx] : 0;
    return (lm < tm) ? lm : tm;
}

static void cabac_encode(CabacEnc *e, const int *modes, const int *qbuf) {
    e->low = 0u;
    e->rng = 0xFFFFFFFFu;
    for (int c = 0; c < NCTX; c++) e->probs[c] = 2048;
    e->out = NULL;
    e->len = 0;
    e->cap = 0;

    for (int bi = 0; bi < NBLK; bi++) {
        int by = bi >> 5;
        int bx = bi & 31;
        int delta = modes[bi] ^ mpm_at(modes, by, bx);
        if (delta == 0) {
            enc_bit(e, 0, 1);
        } else {
            enc_bit(e, 0, 0);
            enc_bit(e, 1, delta >> 1);
            if (delta >= 2) enc_bit(e, 2, delta & 1);
        }
    }
    int pc = 0;
    for (int b = 0; b < 1088; b++) {
        int sub = b % 17;
        int k0 = (sub == 0) ? 0 : 1;
        int c0 = k0 * 13;
        int off = b * 16;
        int lnz = -1;
        for (int k = k0; k < 16; k++) {
            if (qbuf[off + k] != 0) lnz = k;
        }
        int cbf = (lnz >= 0) ? 1 : 0;
        enc_bit(e, (sub == 0) ? 3 : (15 + pc), cbf);
        if (cbf) {
            for (int k = k0; k <= lnz; k++) {
                int v = qbuf[off + k];
                enc_bit(e, 4 + c0 + (k >> 2), v != 0 ? 1 : 0);
                if (v != 0) {
                    enc_bit(e, 8 + c0, v < 0 ? 1 : 0);
                    enc_eg0(e, 9 + c0, abs_i(v) - 1);
                    if (k < 15) enc_bit(e, 28 + (k >> 2), k == lnz ? 1 : 0);
                }
            }
        }
        if (sub > 0) pc = cbf;
    }
    for (int k = 0; k < 4; k++) {
        enc_push(e, (uint8_t)(e->low >> 24));
        e->low <<= 8;
    }
}

static int dec_bit(CabacDec *d, int ctx) {
    int p = d->probs[ctx];
    uint32_t split = (d->rng >> 12) * (uint32_t)p;
    int bit;
    if ((d->code - d->low) < split) {
        bit = 0;
        d->rng = split;
        d->probs[ctx] = p + ((4096 - p) >> 5);
    } else {
        bit = 1;
        d->low += split;
        d->rng -= split;
        d->probs[ctx] = p - (p >> 5);
    }
    while (((d->low ^ (d->low + d->rng)) < RC_TOP) || (d->rng < RC_BOT)) {
        if ((d->low ^ (d->low + d->rng)) >= RC_TOP) {
            d->rng = (0u - d->low) & (RC_BOT - 1u);
        }
        uint32_t b = (d->pos < d->len) ? (uint32_t)d->in[d->pos++] : 0u;
        d->code = (d->code << 8) | b;
        d->rng <<= 8;
        d->low <<= 8;
    }
    return bit;
}

static int dec_eg0(CabacDec *d, int cb) {
    int n = 0;
    while (dec_bit(d, cb + ((n < 4) ? n : 4)) == 1) n++;
    int rem = 0;
    for (int i = 0; i < n; i++) rem = (rem << 1) | dec_bit(d, cb + 5);
    return (1 << n) + rem - 1;
}

static void cabac_decode(const uint8_t *in, size_t len, int *modes, int *qbuf) {
    CabacDec d;
    d.low = 0u;
    d.rng = 0xFFFFFFFFu;
    d.code = 0u;
    d.pos = 0;
    d.in = in;
    d.len = len;
    for (int c = 0; c < NCTX; c++) d.probs[c] = 2048;
    for (int k = 0; k < 4; k++) {
        uint32_t b = (d.pos < d.len) ? (uint32_t)d.in[d.pos++] : 0u;
        d.code = (d.code << 8) | b;
    }

    for (int bi = 0; bi < NBLK; bi++) {
        int by = bi >> 5;
        int bx = bi & 31;
        int delta = 0;
        if (!dec_bit(&d, 0)) {
            delta = dec_bit(&d, 1) ? (2 + dec_bit(&d, 2)) : 1;
        }
        modes[bi] = mpm_at(modes, by, bx) ^ delta;
    }
    int pc = 0;
    for (int b = 0; b < 1088; b++) {
        int sub = b % 17;
        int k0 = (sub == 0) ? 0 : 1;
        int c0 = k0 * 13;
        int off = b * 16;
        int cbf = dec_bit(&d, (sub == 0) ? 3 : (15 + pc));
        if (cbf) {
            for (int k = k0; k < 16; k++) {
                if (dec_bit(&d, 4 + c0 + (k >> 2))) {
                    int sgn = dec_bit(&d, 8 + c0);
                    int mag = dec_eg0(&d, 9 + c0) + 1;
                    qbuf[off + k] = sgn ? -mag : mag;
                    if (k < 15 && dec_bit(&d, 28 + (k >> 2))) break;
                }
            }
        }
        if (sub > 0) pc = cbf;
    }
}

static void deblock_edge(int *rec, int idx, int st, int bs, int a, int b, int tc0) {
    int p2 = rec[idx - 3 * st];
    int p1 = rec[idx - 2 * st];
    int p0 = rec[idx - st];
    int q0 = rec[idx];
    int q1 = rec[idx + st];
    int q2 = rec[idx + 2 * st];
    if (abs_i(p0 - q0) >= a || abs_i(p1 - p0) >= b || abs_i(q1 - q0) >= b) return;
    int ap = abs_i(p2 - p0) < b;
    int aq = abs_i(q2 - q0) < b;
    if (bs == 4) {
        int sg = abs_i(p0 - q0) < ((a >> 2) + 2);
        int p3 = rec[idx - 4 * st];
        int q3 = rec[idx + 3 * st];
        if (ap && sg) {
            rec[idx - st] = (p2 + 2 * p1 + 2 * p0 + 2 * q0 + q1 + 4) >> 3;
            rec[idx - 2 * st] = (p2 + p1 + p0 + q0 + 2) >> 2;
            rec[idx - 3 * st] = (2 * p3 + 3 * p2 + p1 + p0 + q0 + 4) >> 3;
        } else {
            rec[idx - st] = (2 * p1 + p0 + q1 + 2) >> 2;
        }
        if (aq && sg) {
            rec[idx] = (p1 + 2 * p0 + 2 * q0 + 2 * q1 + q2 + 4) >> 3;
            rec[idx + st] = (p0 + q0 + q1 + q2 + 2) >> 2;
            rec[idx + 2 * st] = (2 * q3 + 3 * q2 + q1 + q0 + p0 + 4) >> 3;
        } else {
            rec[idx] = (2 * q1 + q0 + p1 + 2) >> 2;
        }
    } else {
        int tc = tc0 + (ap ? 1 : 0) + (aq ? 1 : 0);
        int dl = clip_i((((q0 - p0) * 4) + (p1 - q1) + 4) >> 3, -tc, tc);
        int av = (p0 + q0 + 1) >> 1;
        rec[idx - st] = clip_i(p0 + dl, 0, 255);
        rec[idx] = clip_i(q0 - dl, 0, 255);
        if (ap) rec[idx - 2 * st] = p1 + clip_i((p2 + av - 2 * p1) >> 1, -tc0, tc0);
        if (aq) rec[idx + st] = q1 + clip_i((q2 + av - 2 * q1) >> 1, -tc0, tc0);
    }
}

static void deblock_frame(int *rec, const int *nz) {
    static const int db_a[6] = { 12, 13, 15, 17, 20, 22 };
    for (int dir = 0; dir < 2; dir++) {
        int st = (dir == 0) ? 1 : W;
        for (int b = 1; b < 32; b++) {
            int is_mb = (b & 3) == 0;
            int qi_h = ((24 + (((b - 1) >> 2) % 6) + 24 + ((b >> 2) % 6) + 1) >> 1) - 24;
            for (int t = 0; t < 128; t++) {
                int idx = (dir == 0) ? (t * W + b * 4) : (b * 512 + t);
                int qi = (dir == 0) ? ((t >> 4) % 6) : qi_h;
                int p_bi = (dir == 0) ? ((t >> 2) * 32 + b - 1) : ((b - 1) * 32 + (t >> 2));
                int q_bi = (dir == 0) ? ((t >> 2) * 32 + b) : (b * 32 + (t >> 2));
                int bs = is_mb ? 4 : ((nz[p_bi] || nz[q_bi]) ? 2 : 1);
                int bv = (qi < 2) ? 4 : ((qi < 4) ? 6 : 7);
                int tc0 = (bs == 4) ? 0 : ((bs == 2 && qi >= 4) ? 2 : 1);
                deblock_edge(rec, idx, st, bs, db_a[qi], bv, tc0);
            }
        }
    }
}

static int64_t count_diff(const int *a, const int *b, int n) {
    int64_t mm = 0;
    for (int i = 0; i < n; i++) {
        if (a[i] != b[i]) mm++;
    }
    return mm;
}

typedef struct {
    int64_t sad;
    int64_t bits;
    int64_t sse;
    int64_t mm;
    uint64_t fnv;
} FrameRes;

static FrameRes process_frame(int fid, uint64_t fnv_in) {
    int orig[NPIX], rec[NPIX], dec_rec[NPIX];
    int nz[NBLK], enc_modes[NBLK], dec_modes[NBLK];
    int enc_q[NQ], dec_q[NQ];
    for (int i = 0; i < NPIX; i++) { rec[i] = 0; dec_rec[i] = 0; }
    for (int i = 0; i < NBLK; i++) { nz[i] = 0; enc_modes[i] = 0; dec_modes[i] = 0; }
    for (int i = 0; i < NQ; i++) { enc_q[i] = 0; dec_q[i] = 0; }

    gen_frame(orig, fid);

    int64_t total_sad = 0;
    int rf[17], tx[16], dc[16];
    for (int mb = 0; mb < 64; mb++) {
        int my = mb >> 3;
        int mx = mb & 7;
        int qr = my % 6;
        int qb = mb * MB_Q;
        for (int sb = 0; sb < 16; sb++) {
            int sr = sb >> 2;
            int sc = sb & 3;
            int by = my * 4 + sr;
            int bx = mx * 4 + sc;
            load_refs(rec, my * 16, mx * 16, sr, sc, rf);
            int bsad = 0;
            int m = pick_mode(orig, rf, by * 4, bx * 4, &bsad);
            total_sad += bsad;
            enc_modes[by * 32 + bx] = m;
            for (int i = 0; i < 16; i++) {
                int r = i >> 2;
                int c = i & 3;
                tx[i] = orig[(by * 4 + r) * W + bx * 4 + c] - pred_at(rf, m, r, c);
            }
            tx4x4(tx, 0);
            dc[sb] = tx[0];
            int off = qb + 16 + sb * 16;
            for (int k = 1; k < 16; k++) {
                int pos = ZIG[k];
                enc_q[off + k] = quant_one(tx[pos], MF[qr * 3 + pos_type(pos)], 174762, 19);
            }
        }
        tx4x4(dc, 1);
        for (int k = 0; k < 16; k++) {
            enc_q[qb + k] = quant_one(dc[ZIG[k]] >> 1, MF[qr * 3], 349525, 20);
        }
        recon_mb(rec, NULL, enc_modes, enc_q, mb);
    }

    CabacEnc enc;
    cabac_encode(&enc, enc_modes, enc_q);
    cabac_decode(enc.out, enc.len, dec_modes, dec_q);

    for (int mb = 0; mb < 64; mb++) {
        recon_mb(dec_rec, nz, dec_modes, dec_q, mb);
    }

    int64_t mm = count_diff(dec_modes, enc_modes, NBLK)
               + count_diff(dec_q, enc_q, NQ)
               + count_diff(dec_rec, rec, NPIX);

    deblock_frame(dec_rec, nz);

    uint64_t h = fnv_in;
    for (size_t i = 0; i < enc.len; i++) h = fnv64_byte(h, (int)enc.out[i]);
    int64_t sse = 0;
    for (int i = 0; i < NPIX; i++) {
        int diff = orig[i] - dec_rec[i];
        sse += (int64_t)diff * (int64_t)diff;
        h = fnv64_byte(h, dec_rec[i]);
    }

    FrameRes res;
    res.sad = total_sad;
    res.bits = (int64_t)enc.len * 8;
    res.sse = sse;
    res.mm = mm;
    res.fnv = h;
    free(enc.out);
    return res;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int frames = scale * 2;
    int64_t total_sad = 0, total_bits = 0, total_sse = 0, total_mm = 0;
    uint64_t fnv = FNV64_OFFSET;
    for (int f = 0; f < frames; f++) {
        FrameRes r = process_frame(f, fnv);
        total_sad += r.sad;
        total_bits += r.bits;
        total_sse += r.sse;
        total_mm += r.mm;
        fnv = r.fnv;
    }
    printf("video_codec_mb scale=%d frames=%d width=%d height=%d\n", scale, frames, W, H);
    printf("result total_sad=%lld compressed_bits=%lld sse=%lld mismatches=%lld fnv64=%016llx\n",
           (long long)total_sad,
           (long long)total_bits,
           (long long)total_sse,
           (long long)total_mm,
           (unsigned long long)fnv);
    return total_mm == 0 ? 0 : 1;
}
