/* AV1-style 8x8 Integer DCT/IDCT Butterfly + Directional CDEF Deringing Filter
 * + Diamond Block SAD Motion Estimation Benchmark (C99 Reference).
 * Pure deterministic integer computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FRAME_W 192
#define FRAME_H 192
#define N_PIX (FRAME_W * FRAME_H)
#define BLK 8
#define NBX (FRAME_W / BLK)
#define NBY (FRAME_H / BLK)
#define N_BLKS (NBX * NBY)
#define SEARCH_R 16

/* AV1 12-bit fixed-point cosine constants: round(cos(k * pi / 16) * 4096) */
#define COSPI_1_16 4017
#define COSPI_2_16 3784
#define COSPI_3_16 3406
#define COSPI_4_16 2896
#define COSPI_5_16 2276
#define COSPI_6_16 1567
#define COSPI_7_16 799

typedef struct {
    int64_t ref_frm[N_PIX];
    int64_t cur_frm[N_PIX];
    int64_t rec_frm[N_PIX];
    int64_t cdef_frm[N_PIX];
    int64_t mvx[N_BLKS];
    int64_t mvy[N_BLKS];
    int64_t blk[64];
    int64_t tmp[64];
    int64_t lines[15];
    int64_t costs[8];
    int64_t st[10];
    uint64_t mv_fnv;
    uint64_t dct_fnv;
    uint64_t frame_fnv;
} Av1State;

static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

static inline int64_t clamp64(int64_t v, int64_t lo, int64_t hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int64_t rshift_floor(int64_t y, int sh) {
    if (y >= 0) return y >> sh;
    return -(((-y) + ((1LL << sh) - 1)) >> sh);
}

static inline int64_t rshift12(int64_t x) { return rshift_floor(x + 2048, 12); }

static inline int64_t rshift5(int64_t x) { return rshift_floor(x + 16, 5); }

static inline int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & 4294967295LL;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int64_t floor_log2_pos(int64_t v) {
    int64_t r = 0;
    while (v >= 2) {
        v >>= 1;
        r++;
    }
    return r;
}

static inline int64_t cdef_constrain(int64_t diff, int64_t threshold, int64_t damping) {
    if (threshold <= 0) return 0;
    int64_t sh = damping - floor_log2_pos(threshold);
    if (sh < 0) sh = 0;
    int64_t adiff = iabs64(diff);
    int64_t v = threshold - (adiff >> sh);
    if (v < 0) v = 0;
    int64_t mag = adiff < v ? adiff : v;
    return diff < 0 ? -mag : mag;
}

static inline int64_t cdef_dy(int dir, int k) {
    if (k == 1) {
        if (dir == 0) return -1;
        if (dir == 1 || dir == 2 || dir == 3) return 0;
        return 1;
    }
    if (dir == 0) return -2;
    if (dir == 1) return -1;
    if (dir == 2) return 0;
    if (dir == 3) return 1;
    return 2;
}

static inline int64_t cdef_dx(int dir, int k) {
    if (k == 1) {
        if (dir <= 4) return 1;
        return 0;
    }
    if (dir <= 4) return 2;
    if (dir == 5) return 1;
    if (dir == 6) return 0;
    return -1;
}

static void init_ref_frame(Av1State *s) {
    int64_t rng = 123456789LL;
    for (int y = 0; y < FRAME_H; y++) {
        for (int x = 0; x < FRAME_W; x++) {
            rng = lcg_next(rng);
            int64_t noise = ((rng >> 16) & 15) - 7;
            int64_t base = 36 + (x * 110) / FRAME_W + (y * 80) / FRAME_H;
            if (x >= 28 && x < 84 && y >= 24 && y < 88) base += 48;
            if (x >= 104 && x < 168 && y >= 40 && y < 120) base -= 38;
            int64_t diag1 = (x + y) & 31;
            if (diag1 < 10) base += 26;
            int64_t diag2 = (x - y + 256) & 23;
            if (diag2 < 6 && y >= 112) base -= 30;
            if ((x & 15) == 0 || (y & 15) == 0) base += 18;
            s->ref_frm[y * FRAME_W + x] = clamp64(base + noise, 0, 255);
        }
    }
}

static void synth_cur_frame(Av1State *s, int f) {
    int64_t rng = (int64_t)(987654321LL + (int64_t)f * 2654435761LL) & 4294967295LL;
    int64_t gdx = ((f * 3 + 5) % 13) - 6;
    int64_t gdy = ((f * 5 + 2) % 11) - 5;
    int64_t illum = ((f & 3) - 1) * 2;
    for (int y = 0; y < FRAME_H; y++) {
        for (int x = 0; x < FRAME_W; x++) {
            int64_t dx = gdx;
            int64_t dy = gdy;
            if (x < 96 && y < 96) {
                dx += 3;
                dy -= 2;
            } else if (x >= 96 && y >= 96) {
                dx -= 4;
                dy += 3;
            }
            int64_t sx = clamp64(x + dx, 0, FRAME_W - 1);
            int64_t sy = clamp64(y + dy, 0, FRAME_H - 1);
            rng = lcg_next(rng);
            int64_t jitter = ((rng >> 17) & 7) - 3;
            s->cur_frm[y * FRAME_W + x] =
                clamp64(s->ref_frm[sy * FRAME_W + sx] + jitter + illum, 0, 255);
        }
    }
}

static int64_t block_sad(const int64_t *cur, const int64_t *ref, int x0, int y0, int rx, int ry) {
    int64_t sad = 0;
    for (int r = 0; r < BLK; r++) {
        int co = (y0 + r) * FRAME_W + x0;
        int ro = (ry + r) * FRAME_W + rx;
        for (int c = 0; c < BLK; c++) {
            sad += iabs64(cur[co + c] - ref[ro + c]);
        }
    }
    return sad;
}

static void diamond_me_block(Av1State *s, int bx, int by, int64_t *out_mvx, int64_t *out_mvy,
                             int64_t *out_sad, int64_t *out_steps) {
    static const int ldsp_ox[8] = {0, 1, 2, 1, 0, -1, -2, -1};
    static const int ldsp_oy[8] = {-2, -1, 0, 1, 2, 1, 0, -1};
    static const int sdsp_ox[4] = {0, 1, 0, -1};
    static const int sdsp_oy[4] = {-1, 0, 1, 0};
    static const int coarse_ox[4] = {-8, 8, 0, 0};
    static const int coarse_oy[4] = {0, 0, -8, 8};

    int x0 = bx * BLK;
    int y0 = by * BLK;
    int cx = 0;
    int cy = 0;
    int64_t best = block_sad(s->cur_frm, s->ref_frm, x0, y0, x0, y0);

    if (bx > 0) {
        int px = (int)s->mvx[by * NBX + (bx - 1)];
        int py = (int)s->mvy[by * NBX + (bx - 1)];
        if (x0 + px >= 0 && x0 + px <= FRAME_W - BLK && y0 + py >= 0 && y0 + py <= FRAME_H - BLK) {
            int64_t d = block_sad(s->cur_frm, s->ref_frm, x0, y0, x0 + px, y0 + py);
            if (d < best) {
                best = d;
                cx = px;
                cy = py;
            }
        }
    }
    if (by > 0) {
        int px = (int)s->mvx[(by - 1) * NBX + bx];
        int py = (int)s->mvy[(by - 1) * NBX + bx];
        if (x0 + px >= 0 && x0 + px <= FRAME_W - BLK && y0 + py >= 0 && y0 + py <= FRAME_H - BLK) {
            int64_t d = block_sad(s->cur_frm, s->ref_frm, x0, y0, x0 + px, y0 + py);
            if (d < best) {
                best = d;
                cx = px;
                cy = py;
            }
        }
    }
    for (int i = 0; i < 4; i++) {
        int nx = coarse_ox[i];
        int ny = coarse_oy[i];
        if (x0 + nx >= 0 && x0 + nx <= FRAME_W - BLK && y0 + ny >= 0 && y0 + ny <= FRAME_H - BLK) {
            int64_t d = block_sad(s->cur_frm, s->ref_frm, x0, y0, x0 + nx, y0 + ny);
            if (d < best) {
                best = d;
                cx = nx;
                cy = ny;
            }
        }
    }

    int64_t steps = 0;
    for (int iter = 0; iter < 12; iter++) {
        int bx_c = cx;
        int by_c = cy;
        int improved = 0;
        for (int k = 0; k < 8; k++) {
            int nx = cx + ldsp_ox[k];
            int ny = cy + ldsp_oy[k];
            if (nx < -SEARCH_R || nx > SEARCH_R || ny < -SEARCH_R || ny > SEARCH_R) continue;
            if (x0 + nx < 0 || x0 + nx > FRAME_W - BLK || y0 + ny < 0 || y0 + ny > FRAME_H - BLK) {
                continue;
            }
            int64_t d = block_sad(s->cur_frm, s->ref_frm, x0, y0, x0 + nx, y0 + ny);
            if (d < best) {
                best = d;
                bx_c = nx;
                by_c = ny;
                improved = 1;
            }
        }
        if (!improved) break;
        cx = bx_c;
        cy = by_c;
        steps++;
    }

    int bx_s = cx;
    int by_s = cy;
    for (int k = 0; k < 4; k++) {
        int nx = cx + sdsp_ox[k];
        int ny = cy + sdsp_oy[k];
        if (nx < -SEARCH_R || nx > SEARCH_R || ny < -SEARCH_R || ny > SEARCH_R) continue;
        if (x0 + nx < 0 || x0 + nx > FRAME_W - BLK || y0 + ny < 0 || y0 + ny > FRAME_H - BLK) {
            continue;
        }
        int64_t d = block_sad(s->cur_frm, s->ref_frm, x0, y0, x0 + nx, y0 + ny);
        if (d < best) {
            best = d;
            bx_s = nx;
            by_s = ny;
        }
    }
    *out_mvx = bx_s;
    *out_mvy = by_s;
    *out_sad = best;
    *out_steps = steps;
}

static void fdct8_1d(const int64_t *in, int in_off, int in_str, int64_t *out, int out_off,
                     int out_str) {
    int64_t x0 = in[in_off + 0 * in_str];
    int64_t x1 = in[in_off + 1 * in_str];
    int64_t x2 = in[in_off + 2 * in_str];
    int64_t x3 = in[in_off + 3 * in_str];
    int64_t x4 = in[in_off + 4 * in_str];
    int64_t x5 = in[in_off + 5 * in_str];
    int64_t x6 = in[in_off + 6 * in_str];
    int64_t x7 = in[in_off + 7 * in_str];

    int64_t s0 = x0 + x7, s7 = x0 - x7;
    int64_t s1 = x1 + x6, s6 = x1 - x6;
    int64_t s2 = x2 + x5, s5 = x2 - x5;
    int64_t s3 = x3 + x4, s4 = x3 - x4;

    int64_t e0 = s0 + s3, e3 = s0 - s3;
    int64_t e1 = s1 + s2, e2 = s1 - s2;

    out[out_off + 0 * out_str] = rshift12((e0 + e1) * COSPI_4_16);
    out[out_off + 4 * out_str] = rshift12((e0 - e1) * COSPI_4_16);
    out[out_off + 2 * out_str] = rshift12(e3 * COSPI_2_16 + e2 * COSPI_6_16);
    out[out_off + 6 * out_str] = rshift12(e3 * COSPI_6_16 - e2 * COSPI_2_16);

    int64_t t5 = rshift12((s6 - s5) * COSPI_4_16);
    int64_t t6 = rshift12((s6 + s5) * COSPI_4_16);
    int64_t u4 = s4 + t5, u5 = s4 - t5;
    int64_t u7 = s7 + t6, u6 = s7 - t6;

    out[out_off + 1 * out_str] = rshift12(u7 * COSPI_1_16 + u4 * COSPI_7_16);
    out[out_off + 7 * out_str] = rshift12(u7 * COSPI_7_16 - u4 * COSPI_1_16);
    out[out_off + 3 * out_str] = rshift12(u6 * COSPI_3_16 - u5 * COSPI_5_16);
    out[out_off + 5 * out_str] = rshift12(u6 * COSPI_5_16 + u5 * COSPI_3_16);
}

static void idct8_1d(const int64_t *in, int in_off, int in_str, int64_t *out, int out_off,
                     int out_str) {
    int64_t y0 = in[in_off + 0 * in_str];
    int64_t y1 = in[in_off + 1 * in_str];
    int64_t y2 = in[in_off + 2 * in_str];
    int64_t y3 = in[in_off + 3 * in_str];
    int64_t y4 = in[in_off + 4 * in_str];
    int64_t y5 = in[in_off + 5 * in_str];
    int64_t y6 = in[in_off + 6 * in_str];
    int64_t y7 = in[in_off + 7 * in_str];

    int64_t e0 = rshift12((y0 + y4) * COSPI_4_16);
    int64_t e1 = rshift12((y0 - y4) * COSPI_4_16);
    int64_t e3 = rshift12(y2 * COSPI_2_16 + y6 * COSPI_6_16);
    int64_t e2 = rshift12(y2 * COSPI_6_16 - y6 * COSPI_2_16);

    int64_t s0 = e0 + e3, s3 = e0 - e3;
    int64_t s1 = e1 + e2, s2 = e1 - e2;

    int64_t u7 = rshift12(y1 * COSPI_1_16 + y7 * COSPI_7_16);
    int64_t u4 = rshift12(y1 * COSPI_7_16 - y7 * COSPI_1_16);
    int64_t u6 = rshift12(y3 * COSPI_3_16 + y5 * COSPI_5_16);
    int64_t u5 = rshift12(y5 * COSPI_3_16 - y3 * COSPI_5_16);

    int64_t t7 = u7 + u6, t6 = u7 - u6;
    int64_t t4 = u4 + u5, t5 = u4 - u5;

    int64_t s6 = rshift12((t6 + t5) * COSPI_4_16);
    int64_t s5 = rshift12((t6 - t5) * COSPI_4_16);

    out[out_off + 0 * out_str] = s0 + t7;
    out[out_off + 7 * out_str] = s0 - t7;
    out[out_off + 1 * out_str] = s1 + s6;
    out[out_off + 6 * out_str] = s1 - s6;
    out[out_off + 2 * out_str] = s2 + s5;
    out[out_off + 5 * out_str] = s2 - s5;
    out[out_off + 3 * out_str] = s3 + t4;
    out[out_off + 4 * out_str] = s3 - t4;
}

static void encode_decode_block(Av1State *s, int bx, int by, int q_base) {
    int x0 = bx * BLK;
    int y0 = by * BLK;
    int bid = by * NBX + bx;
    int64_t mvx = 0, mvy = 0, sad = 0, steps = 0;
    diamond_me_block(s, bx, by, &mvx, &mvy, &sad, &steps);
    s->mvx[bid] = mvx;
    s->mvy[bid] = mvy;
    s->st[0] += sad;
    s->st[1] += iabs64(mvx) + iabs64(mvy);
    s->st[2] += steps;
    if (mvx == 0 && mvy == 0) s->st[3]++;
    s->mv_fnv = fnv64_step(s->mv_fnv, ((mvx + 32) << 24) ^ ((mvy + 32) << 16) ^ sad);

    int rx = x0 + (int)mvx;
    int ry = y0 + (int)mvy;
    for (int r = 0; r < BLK; r++) {
        int co = (y0 + r) * FRAME_W + x0;
        int ro = (ry + r) * FRAME_W + rx;
        for (int c = 0; c < BLK; c++) {
            s->blk[r * BLK + c] = (s->cur_frm[co + c] - s->ref_frm[ro + c]) * 2;
        }
    }

    for (int r = 0; r < BLK; r++) {
        fdct8_1d(s->blk, r * BLK, 1, s->tmp, r * BLK, 1);
    }
    for (int c = 0; c < BLK; c++) {
        fdct8_1d(s->tmp, c, BLK, s->blk, c, BLK);
    }

    int64_t blk_sig = 0;
    for (int r = 0; r < BLK; r++) {
        for (int c = 0; c < BLK; c++) {
            int idx = r * BLK + c;
            int64_t v = s->blk[idx];
            int64_t qstep = q_base + (r + c) * 2;
            int64_t av = iabs64(v);
            int64_t qmag = (av + qstep / 3) / qstep;
            int64_t qv = v < 0 ? -qmag : qmag;
            if (qv != 0) s->st[4]++;
            s->st[5] += qmag;
            blk_sig = (blk_sig * 131LL + qv + 512LL) & 4294967295LL;
            s->blk[idx] = qv * qstep;
        }
    }
    s->dct_fnv = fnv64_step(s->dct_fnv, blk_sig);

    for (int c = 0; c < BLK; c++) {
        idct8_1d(s->blk, c, BLK, s->tmp, c, BLK);
    }
    for (int r = 0; r < BLK; r++) {
        idct8_1d(s->tmp, r * BLK, 1, s->blk, r * BLK, 1);
    }

    for (int r = 0; r < BLK; r++) {
        int ro = (ry + r) * FRAME_W + rx;
        int wo = (y0 + r) * FRAME_W + x0;
        for (int c = 0; c < BLK; c++) {
            int64_t pred = s->ref_frm[ro + c];
            int64_t res = rshift5(s->blk[r * BLK + c]);
            s->rec_frm[wo + c] = clamp64(pred + res, 0, 255);
        }
    }
}

static inline int64_t div_weight(int len) {
    if (len == 1) return 840;
    if (len == 2) return 420;
    if (len == 3) return 280;
    if (len == 4) return 210;
    if (len == 5) return 168;
    if (len == 6) return 140;
    if (len == 7) return 120;
    return 105;
}

static void cdef_find_dir(Av1State *s, int x0, int y0, int *out_dir, int64_t *out_var) {
    for (int d = 0; d < 8; d++) {
        for (int i = 0; i < 15; i++) s->lines[i] = 0;
        for (int r = 0; r < BLK; r++) {
            int row_off = (y0 + r) * FRAME_W + x0;
            for (int c = 0; c < BLK; c++) {
                int64_t x = s->rec_frm[row_off + c] - 128;
                int li = 0;
                if (d == 0) li = r + c;
                else if (d == 1) li = r + (c >> 1);
                else if (d == 2) li = r;
                else if (d == 3) li = 3 + r - (c >> 1);
                else if (d == 4) li = 7 + r - c;
                else if (d == 5) li = 3 - (r >> 1) + c;
                else if (d == 6) li = c;
                else li = (r >> 1) + c;
                s->lines[li] += x;
            }
        }
        int64_t cost = 0;
        if (d == 2 || d == 6) {
            for (int i = 0; i < 8; i++) cost += s->lines[i] * s->lines[i] * 105;
        } else if (d == 0 || d == 4) {
            for (int i = 0; i < 15; i++) {
                int len = i < 8 ? (i + 1) : (15 - i);
                cost += s->lines[i] * s->lines[i] * div_weight(len);
            }
        } else {
            for (int i = 0; i < 11; i++) {
                int len = 8;
                if (i == 0 || i == 10) len = 2;
                else if (i == 1 || i == 9) len = 4;
                else if (i == 2 || i == 8) len = 6;
                cost += s->lines[i] * s->lines[i] * div_weight(len);
            }
        }
        s->costs[d] = cost;
    }

    int best_d = 0;
    int64_t best_c = s->costs[0];
    for (int d = 1; d < 8; d++) {
        if (s->costs[d] > best_c) {
            best_c = s->costs[d];
            best_d = d;
        }
    }
    int64_t diff = best_c - s->costs[(best_d + 4) & 7];
    int64_t var = diff > 0 ? (diff >> 10) : 0;
    *out_dir = best_d;
    *out_var = var;
}

static inline void cdef_tap(const int64_t *rec, int py, int px, int64_t dy, int64_t dx,
                            int64_t p0, int64_t cstr, int64_t damp, int64_t w,
                            int64_t *acc, int64_t *pmin, int64_t *pmax) {
    int64_t ty = clamp64(py + dy, 0, FRAME_H - 1);
    int64_t tx = clamp64(px + dx, 0, FRAME_W - 1);
    int64_t t = rec[ty * FRAME_W + tx];
    if (t < *pmin) *pmin = t;
    if (t > *pmax) *pmax = t;
    *acc += w * cdef_constrain(t - p0, cstr, damp);
}

static void cdef_filter_block(Av1State *s, int bx, int by) {
    int x0 = bx * BLK;
    int y0 = by * BLK;
    int dir = 0;
    int64_t var = 0;
    cdef_find_dir(s, x0, y0, &dir, &var);
    s->st[6] += (int64_t)dir;
    s->st[7] += var;

    int64_t pri_str = (16 * clamp64(var, 0, 64) + 32) >> 6;
    if (pri_str < 4) pri_str = 4;
    int64_t sec_str = 4;
    int64_t damp = 4;
    int dir_s1 = (dir + 2) & 7;
    int dir_s2 = (dir + 6) & 7;

    int64_t pdy1 = cdef_dy(dir, 1), pdx1 = cdef_dx(dir, 1);
    int64_t pdy2 = cdef_dy(dir, 2), pdx2 = cdef_dx(dir, 2);
    int64_t s1dy1 = cdef_dy(dir_s1, 1), s1dx1 = cdef_dx(dir_s1, 1);
    int64_t s1dy2 = cdef_dy(dir_s1, 2), s1dx2 = cdef_dx(dir_s1, 2);
    int64_t s2dy1 = cdef_dy(dir_s2, 1), s2dx1 = cdef_dx(dir_s2, 1);
    int64_t s2dy2 = cdef_dy(dir_s2, 2), s2dx2 = cdef_dx(dir_s2, 2);

    for (int r = 0; r < BLK; r++) {
        int py = y0 + r;
        for (int c = 0; c < BLK; c++) {
            int px = x0 + c;
            int64_t p0 = s->rec_frm[py * FRAME_W + px];
            int64_t pmin = p0;
            int64_t pmax = p0;
            int64_t acc = 0;

            cdef_tap(s->rec_frm, py, px, pdy1, pdx1, p0, pri_str, damp, 4, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, -pdy1, -pdx1, p0, pri_str, damp, 4, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, pdy2, pdx2, p0, pri_str, damp, 2, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, -pdy2, -pdx2, p0, pri_str, damp, 2, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, s1dy1, s1dx1, p0, sec_str, damp, 2, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, -s1dy1, -s1dx1, p0, sec_str, damp, 2, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, s1dy2, s1dx2, p0, sec_str, damp, 1, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, -s1dy2, -s1dx2, p0, sec_str, damp, 1, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, s2dy1, s2dx1, p0, sec_str, damp, 2, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, -s2dy1, -s2dx1, p0, sec_str, damp, 2, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, s2dy2, s2dx2, p0, sec_str, damp, 1, &acc, &pmin, &pmax);
            cdef_tap(s->rec_frm, py, px, -s2dy2, -s2dx2, p0, sec_str, damp, 1, &acc, &pmin, &pmax);

            int64_t adj = rshift_floor(acc + (acc < 0 ? 7 : 8), 4);
            int64_t out = clamp64(p0 + adj, pmin, pmax);
            s->cdef_frm[py * FRAME_W + px] = out;
            s->st[8] += iabs64(out - p0);
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = 6 * scale;
    Av1State *s = (Av1State *)calloc(1, sizeof(Av1State));
    if (!s) return 1;

    s->mv_fnv = 14695981039346656037ULL;
    s->dct_fnv = 14695981039346656037ULL;
    s->frame_fnv = 14695981039346656037ULL;

    init_ref_frame(s);

    for (int f = 0; f < frames; f++) {
        synth_cur_frame(s, f);
        int q_base = 16 + (f & 3) * 4;
        for (int by = 0; by < NBY; by++) {
            for (int bx = 0; bx < NBX; bx++) {
                encode_decode_block(s, bx, by, q_base);
            }
        }
        for (int by = 0; by < NBY; by++) {
            for (int bx = 0; bx < NBX; bx++) {
                cdef_filter_block(s, bx, by);
            }
        }
        for (int p = 0; p < N_PIX; p++) {
            int64_t cdef_p = s->cdef_frm[p];
            int64_t err = s->cur_frm[p] - cdef_p;
            s->st[9] += err * err;
            s->ref_frm[p] = cdef_p;
            s->frame_fnv = fnv64_step(s->frame_fnv, cdef_p);
        }
    }

    printf("video_av1_cdef_dct8x8 scale=%d res=%dx%d blk=%dx%d frames=%d blocks=%d\n",
           scale, FRAME_W, FRAME_H, BLK, BLK, frames, N_BLKS * frames);
    printf("motion sad=%lld mv_l1=%lld ldsp_steps=%lld zero_mv=%lld\n",
           (long long)s->st[0], (long long)s->st[1], (long long)s->st[2], (long long)s->st[3]);
    printf("codec nz_coeffs=%lld coeff_l1=%lld cdef_dir_sum=%lld cdef_var_sum=%lld cdef_delta=%lld sse=%lld\n",
           (long long)s->st[4], (long long)s->st[5], (long long)s->st[6], (long long)s->st[7],
           (long long)s->st[8], (long long)s->st[9]);
    printf("result mv_fnv64=%016llx dct_fnv64=%016llx frame_fnv64=%016llx\n",
           (unsigned long long)s->mv_fnv, (unsigned long long)s->dct_fnv,
           (unsigned long long)s->frame_fnv);

    free(s);
    return 0;
}
