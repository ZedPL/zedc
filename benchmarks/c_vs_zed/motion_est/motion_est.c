/*
 * Video Codec 16x16 Macroblock Diamond/Full-Search SAD Motion Estimation
 * + Half-Pel Bilinear Interpolation Benchmark (C99 Reference).
 *
 * Synthesizes deterministic 128x128 luma reference and shifted-noisy current
 * frames over N * 4 frame pairs (1x: N=1 -> 4 pairs, 8x: N=8 -> 32 pairs),
 * runs hybrid LDSP/SDSP Diamond Search (even MBs) and Full Search (odd MBs)
 * with 16x16 SAD, refines all macroblocks via 8-neighbor half-pel bilinear
 * interpolation, and reports residual SAD energy, MV magnitude, and FNV-1a.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int FRAME_W = 128;
static const int FRAME_H = 128;
static const int FRAME_PIXELS = 16384;
static const int MB_SIZE = 16;
static const int MB_COLS = 8;
static const int MB_ROWS = 8;
static const int FRAMES_PER_SCALE = 4;
static const int DIAMOND_RANGE = 8;
static const int DIAMOND_STEPS = 8;
static const int FULL_RANGE = 6;
static const int INF_SAD = 1000000000;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline int iabs_val(int v) {
    return v < 0 ? -v : v;
}

static inline int clamp_val(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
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

static void fill_ref_frame(int *ref, int frame_idx) {
    for (int y = 0; y < FRAME_H; y++) {
        int row_off = y * FRAME_W;
        int gy = (y * 5 + frame_idx * 7) & 255;
        for (int x = 0; x < FRAME_W; x++) {
            int gx = (x * 3 + frame_idx * 11) & 255;
            int wave = (((x ^ y) * 7) + ((x * y) >> 4) + frame_idx * 19) & 63;
            int edge = (((x + frame_idx * 3) & 31) < 16) ? 28 : 0;
            int v = ((gx >> 1) + (gy >> 2) + wave + edge) & 255;
            ref[row_off + x] = v;
        }
    }
}

static void fill_cur_frame(int *cur, const int *ref, int frame_idx) {
    for (int mby = 0; mby < MB_ROWS; mby++) {
        int y0 = mby * MB_SIZE;
        for (int mbx = 0; mbx < MB_COLS; mbx++) {
            int x0 = mbx * MB_SIZE;
            int seed = frame_idx * 97 + mby * 13 + mbx * 7;
            int tdx = (((seed * 5 + 3) & 7) + ((seed * 3 + 1) & 3)) - 5;
            int tdy = (((seed * 7 + 5) & 7) + ((seed * 5 + 2) & 3)) - 5;
            int hp_x = (seed & 1);
            int hp_y = ((seed >> 1) & 1);
            for (int py = 0; py < MB_SIZE; py++) {
                int y = y0 + py;
                int ry0 = clamp_val(y + tdy, 0, FRAME_H - 1);
                int ry1 = clamp_val(y + tdy + hp_y, 0, FRAME_H - 1);
                int row_cur = y * FRAME_W;
                int row_r0 = ry0 * FRAME_W;
                int row_r1 = ry1 * FRAME_W;
                for (int px = 0; px < MB_SIZE; px++) {
                    int x = x0 + px;
                    int rx0 = clamp_val(x + tdx, 0, FRAME_W - 1);
                    int rx1 = clamp_val(x + tdx + hp_x, 0, FRAME_W - 1);
                    int p00 = ref[row_r0 + rx0];
                    int p10 = ref[row_r0 + rx1];
                    int p01 = ref[row_r1 + rx0];
                    int p11 = ref[row_r1 + rx1];
                    int pred = (p00 + p10 + p01 + p11 + 2) >> 2;
                    int noise = ((x * 37 + y * 53 + frame_idx * 89) & 7) - 3;
                    cur[row_cur + x] = clamp_val(pred + noise, 0, 255);
                }
            }
        }
    }
}

static int sad_int_pel(const int *cur, const int *ref, int x0, int y0, int rx0, int ry0) {
    int sad = 0;
    for (int py = 0; py < MB_SIZE; py++) {
        int c_row = (y0 + py) * FRAME_W + x0;
        int r_row = (ry0 + py) * FRAME_W + rx0;
        for (int px = 0; px < MB_SIZE; px++) {
            sad += iabs_val(cur[c_row + px] - ref[r_row + px]);
        }
    }
    return sad;
}

static int sad_half_pel(const int *cur, const int *ref, int x0, int y0,
                        int rx0, int ry0, int fx, int fy) {
    int sad = 0;
    if (fx == 1 && fy == 0) {
        for (int py = 0; py < MB_SIZE; py++) {
            int c_row = (y0 + py) * FRAME_W + x0;
            int r_row = (ry0 + py) * FRAME_W + rx0;
            for (int px = 0; px < MB_SIZE; px++) {
                int pred = (ref[r_row + px] + ref[r_row + px + 1] + 1) >> 1;
                sad += iabs_val(cur[c_row + px] - pred);
            }
        }
    } else if (fx == 0 && fy == 1) {
        for (int py = 0; py < MB_SIZE; py++) {
            int c_row = (y0 + py) * FRAME_W + x0;
            int r0 = (ry0 + py) * FRAME_W + rx0;
            int r1 = r0 + FRAME_W;
            for (int px = 0; px < MB_SIZE; px++) {
                int pred = (ref[r0 + px] + ref[r1 + px] + 1) >> 1;
                sad += iabs_val(cur[c_row + px] - pred);
            }
        }
    } else {
        for (int py = 0; py < MB_SIZE; py++) {
            int c_row = (y0 + py) * FRAME_W + x0;
            int r0 = (ry0 + py) * FRAME_W + rx0;
            int r1 = r0 + FRAME_W;
            for (int px = 0; px < MB_SIZE; px++) {
                int pred = (ref[r0 + px] + ref[r0 + px + 1] +
                            ref[r1 + px] + ref[r1 + px + 1] + 2) >> 2;
                sad += iabs_val(cur[c_row + px] - pred);
            }
        }
    }
    return sad;
}

typedef struct {
    int dx;
    int dy;
    int sad;
} MvResult;

static MvResult diamond_search(const int *cur, const int *ref, int x0, int y0) {
    static const int LDSP_DX[8] = {0, 1, 2, 1, 0, -1, -2, -1};
    static const int LDSP_DY[8] = {-2, -1, 0, 1, 2, 1, 0, -1};
    static const int SDSP_DX[4] = {0, 1, 0, -1};
    static const int SDSP_DY[4] = {-1, 0, 1, 0};

    int cx = 0;
    int cy = 0;
    int best_sad = sad_int_pel(cur, ref, x0, y0, x0, y0);

    for (int step = 0; step < DIAMOND_STEPS; step++) {
        int next_x = cx;
        int next_y = cy;
        int next_sad = best_sad;
        for (int k = 0; k < 8; k++) {
            int cand_x = cx + LDSP_DX[k];
            int cand_y = cy + LDSP_DY[k];
            if (cand_x < -DIAMOND_RANGE || cand_x > DIAMOND_RANGE ||
                cand_y < -DIAMOND_RANGE || cand_y > DIAMOND_RANGE) {
                continue;
            }
            int rx = x0 + cand_x;
            int ry = y0 + cand_y;
            if (rx < 0 || rx + MB_SIZE > FRAME_W || ry < 0 || ry + MB_SIZE > FRAME_H) {
                continue;
            }
            int s = sad_int_pel(cur, ref, x0, y0, rx, ry);
            if (s < next_sad) {
                next_sad = s;
                next_x = cand_x;
                next_y = cand_y;
            }
        }
        if (next_x == cx && next_y == cy) {
            break;
        }
        cx = next_x;
        cy = next_y;
        best_sad = next_sad;
    }

    int fin_x = cx;
    int fin_y = cy;
    int fin_sad = best_sad;
    for (int k = 0; k < 4; k++) {
        int cand_x = cx + SDSP_DX[k];
        int cand_y = cy + SDSP_DY[k];
        if (cand_x < -DIAMOND_RANGE || cand_x > DIAMOND_RANGE ||
            cand_y < -DIAMOND_RANGE || cand_y > DIAMOND_RANGE) {
            continue;
        }
        int rx = x0 + cand_x;
        int ry = y0 + cand_y;
        if (rx < 0 || rx + MB_SIZE > FRAME_W || ry < 0 || ry + MB_SIZE > FRAME_H) {
            continue;
        }
        int s = sad_int_pel(cur, ref, x0, y0, rx, ry);
        if (s < fin_sad) {
            fin_sad = s;
            fin_x = cand_x;
            fin_y = cand_y;
        }
    }

    MvResult res;
    res.dx = fin_x;
    res.dy = fin_y;
    res.sad = fin_sad;
    return res;
}

static MvResult full_search(const int *cur, const int *ref, int x0, int y0) {
    int best_dx = 0;
    int best_dy = 0;
    int best_sad = INF_SAD;
    for (int dy = -FULL_RANGE; dy <= FULL_RANGE; dy++) {
        int ry = y0 + dy;
        if (ry < 0 || ry + MB_SIZE > FRAME_H) {
            continue;
        }
        for (int dx = -FULL_RANGE; dx <= FULL_RANGE; dx++) {
            int rx = x0 + dx;
            if (rx < 0 || rx + MB_SIZE > FRAME_W) {
                continue;
            }
            int s = sad_int_pel(cur, ref, x0, y0, rx, ry);
            if (s < best_sad) {
                best_sad = s;
                best_dx = dx;
                best_dy = dy;
            }
        }
    }
    MvResult res;
    res.dx = best_dx;
    res.dy = best_dy;
    res.sad = best_sad;
    return res;
}

static MvResult refine_half_pel(const int *cur, const int *ref, int x0, int y0, MvResult base) {
    static const int HP_DX[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    static const int HP_DY[8] = {-1, -1, -1, 0, 0, 1, 1, 1};

    int best_hvx = base.dx * 2;
    int best_hvy = base.dy * 2;
    int best_sad = base.sad;

    for (int k = 0; k < 8; k++) {
        int hdx = HP_DX[k];
        int hdy = HP_DY[k];
        int ox = (hdx < 0) ? -1 : 0;
        int oy = (hdy < 0) ? -1 : 0;
        int fx = (hdx == 0) ? 0 : 1;
        int fy = (hdy == 0) ? 0 : 1;
        int rx0 = x0 + base.dx + ox;
        int ry0 = y0 + base.dy + oy;
        if (rx0 < 0 || rx0 + MB_SIZE + fx > FRAME_W ||
            ry0 < 0 || ry0 + MB_SIZE + fy > FRAME_H) {
            continue;
        }
        int s = sad_half_pel(cur, ref, x0, y0, rx0, ry0, fx, fy);
        if (s < best_sad) {
            best_sad = s;
            best_hvx = base.dx * 2 + hdx;
            best_hvy = base.dy * 2 + hdy;
        }
    }

    MvResult res;
    res.dx = best_hvx;
    res.dy = best_hvy;
    res.sad = best_sad;
    return res;
}

typedef struct {
    int64_t total_sad;
    int64_t int_sad;
    int64_t hp_improved;
    int64_t mv_abs;
    uint64_t fnv64;
} BenchStats;

static BenchStats run_motion_est(int total_frames) {
    int *ref = (int *)malloc((size_t)FRAME_PIXELS * sizeof(int));
    int *cur = (int *)malloc((size_t)FRAME_PIXELS * sizeof(int));
    if (!ref || !cur) {
        free(ref);
        free(cur);
        BenchStats empty = {0, 0, 0, 0, 0};
        return empty;
    }

    int64_t total_sad = 0;
    int64_t int_sad = 0;
    int64_t hp_improved = 0;
    int64_t mv_abs = 0;
    uint64_t h = FNV64_OFFSET;

    for (int f = 0; f < total_frames; f++) {
        fill_ref_frame(ref, f);
        fill_cur_frame(cur, ref, f);
        for (int mby = 0; mby < MB_ROWS; mby++) {
            int y0 = mby * MB_SIZE;
            for (int mbx = 0; mbx < MB_COLS; mbx++) {
                int x0 = mbx * MB_SIZE;
                MvResult base = (((mbx + mby + f) & 1) == 0)
                                    ? diamond_search(cur, ref, x0, y0)
                                    : full_search(cur, ref, x0, y0);
                MvResult fin = refine_half_pel(cur, ref, x0, y0, base);
                int_sad += (int64_t)base.sad;
                total_sad += (int64_t)fin.sad;
                if (fin.sad < base.sad) {
                    hp_improved++;
                }
                mv_abs += (int64_t)(iabs_val(fin.dx) + iabs_val(fin.dy));
                h = fnv64_byte(h, (uint32_t)(fin.dx + 64));
                h = fnv64_byte(h, (uint32_t)(fin.dy + 64));
                h = fnv64_u32(h, (uint32_t)fin.sad);
            }
        }
    }

    free(ref);
    free(cur);

    BenchStats st;
    st.total_sad = total_sad;
    st.int_sad = int_sad;
    st.hp_improved = hp_improved;
    st.mv_abs = mv_abs;
    st.fnv64 = h;
    return st;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_frames = scale * FRAMES_PER_SCALE;
    int total_mbs = total_frames * MB_COLS * MB_ROWS;

    BenchStats st = run_motion_est(total_frames);
    printf("motion_est scale=%d frames=%d width=%d height=%d mbs=%d\n",
           scale, total_frames, FRAME_W, FRAME_H, total_mbs);
    printf("result total_sad=%lld int_sad=%lld hp_improved=%lld mv_abs=%lld fnv64=%016llx\n",
           (long long)st.total_sad,
           (long long)st.int_sad,
           (long long)st.hp_improved,
           (long long)st.mv_abs,
           (unsigned long long)st.fnv64);
    return 0;
}
