/*
 * LZW GIF 2D Scene Rasterizer & Codec Benchmark (C99)
 *
 * Deterministic procedural 2D indexed-color scene rasterizer (ordered Bayer 4x4
 * dithered sky gradient, perspective checkerboard floor, half-space filled
 * triangles, shaded discs, and Bresenham wireframe segments) + GIF89a header,
 * Global Color Table, variable-width LSB-first LZW encoder (9..12 bits with
 * table clears and 255-byte sub-block framing) + full round-trip GIF/LZW
 * decoder verification and FNV-1a 32-bit checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 256
#define IMG_H 192
#define NPIX (IMG_W * IMG_H)
#define MIN_CODE_SIZE 8
#define CLEAR_CODE 256
#define EOI_CODE 257
#define FIRST_CODE 258
#define MAX_TABLE 4096
#define HASH_SIZE 8192
#define HASH_MASK (HASH_SIZE - 1)

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_init(IntVec *v, int cap) {
    v->len = 0;
    v->cap = cap > 0 ? cap : 64;
    v->data = (int *)malloc((size_t)v->cap * sizeof(int));
    if (!v->data) exit(2);
}

static void iv_push(IntVec *v, int val) {
    if (v->len >= v->cap) {
        v->cap = v->cap * 2;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
        if (!v->data) exit(2);
    }
    v->data[v->len++] = val;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static int clamp_i(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static int abs_i(int v) { return v < 0 ? -v : v; }

static int min3_i(int a, int b, int c) {
    int m = a < b ? a : b;
    return c < m ? c : m;
}

static int max3_i(int a, int b, int c) {
    int m = a > b ? a : b;
    return c > m ? c : m;
}

static uint32_t fnv1a_update(uint32_t h, const int *buf, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint32_t)(buf[i] & 255);
        h *= 16777619u;
    }
    return h;
}

static int bayer4(int x, int y) {
    int bx0 = x & 1;
    int bx1 = (x >> 1) & 1;
    int by0 = y & 1;
    int by1 = (y >> 1) & 1;
    return ((bx0 ^ by0) << 3) | (by0 << 2) | ((bx1 ^ by1) << 1) | by1;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static void raster_bg_and_floor(int *fb, int frame_id) {
    int horizon = 114 + ((frame_id * 5) & 15) - 8;
    for (int y = 0; y < IMG_H; y++) {
        int row = y * IMG_W;
        for (int x = 0; x < IMG_W; x++) {
            int bv = bayer4(x, y);
            if (y < horizon) {
                int num = (y * 62 + ((x + frame_id * 7) & 31)) * 16;
                int idx = (num / (horizon * 16)) + ((bv > 7) ? 1 : 0);
                fb[row + x] = clamp_i(idx, 0, 63);
            } else {
                int dy = y - horizon + 4;
                int u = ((x - IMG_W / 2) * 48) / dy + frame_id * 6;
                int v = (512 / dy) + frame_id * 5;
                int chk = ((u >> 3) ^ (v >> 3)) & 1;
                int band = clamp_i((dy * 24) / (IMG_H - horizon + 4), 0, 28);
                int idx = 64 + chk * 32 + band + (bv >> 2);
                fb[row + x] = clamp_i(idx, 64, 127);
            }
        }
    }
}

static void draw_tri(int *fb, int x0, int y0, int x1, int y1, int x2, int y2, int base_c) {
    int area = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0);
    if (area == 0) return;
    if (area < 0) {
        int tx = x1, ty = y1;
        x1 = x2; y1 = y2; x2 = tx; y2 = ty;
        area = -area;
    }
    int min_x = clamp_i(min3_i(x0, x1, x2), 0, IMG_W - 1);
    int max_x = clamp_i(max3_i(x0, x1, x2), 0, IMG_W - 1);
    int min_y = clamp_i(min3_i(y0, y1, y2), 0, IMG_H - 1);
    int max_y = clamp_i(max3_i(y0, y1, y2), 0, IMG_H - 1);
    for (int y = min_y; y <= max_y; y++) {
        int row = y * IMG_W;
        for (int x = min_x; x <= max_x; x++) {
            int w0 = (x1 - x0) * (y - y0) - (y1 - y0) * (x - x0);
            int w1 = (x2 - x1) * (y - y1) - (y2 - y1) * (x - x1);
            int w2 = (x0 - x2) * (y - y2) - (y0 - y2) * (x - x2);
            if (w0 >= 0 && w1 >= 0 && w2 >= 0) {
                int shade = ((w0 * 12) / area) + ((w1 * 8) / area) + (bayer4(x, y) >> 3);
                fb[row + x] = 128 + ((base_c + shade) & 63);
            }
        }
    }
}

static void draw_disc(int *fb, int cx, int cy, int r, int base_c) {
    int r2 = r * r;
    int min_x = clamp_i(cx - r, 0, IMG_W - 1);
    int max_x = clamp_i(cx + r, 0, IMG_W - 1);
    int min_y = clamp_i(cy - r, 0, IMG_H - 1);
    int max_y = clamp_i(cy + r, 0, IMG_H - 1);
    for (int y = min_y; y <= max_y; y++) {
        int dy = y - cy;
        int row = y * IMG_W;
        for (int x = min_x; x <= max_x; x++) {
            int dx = x - cx;
            int d2 = dx * dx + dy * dy;
            if (d2 <= r2) {
                int hl = (dx + r / 3) * (dx + r / 3) + (dy + r / 3) * (dy + r / 3);
                int sh = clamp_i((hl * 15) / (r2 + 1), 0, 15);
                fb[row + x] = 192 + ((base_c + sh + (bayer4(x, y) >> 3)) % 48);
            }
        }
    }
}

static void draw_line(int *fb, int x0, int y0, int x1, int y1, int col) {
    int dx = abs_i(x1 - x0);
    int dy = abs_i(y1 - y0);
    int sx = x0 < x1 ? 1 : -1;
    int sy = y0 < y1 ? 1 : -1;
    int err = dx - dy;
    int x = x0, y = y0;
    int steps = dx + dy + 1;
    for (int s = 0; s < steps; s++) {
        if (x >= 0 && x < IMG_W && y >= 0 && y < IMG_H) {
            fb[y * IMG_W + x] = col;
        }
        if (x == x1 && y == y1) break;
        int e2 = err * 2;
        if (e2 > -dy) { err -= dy; x += sx; }
        if (e2 < dx) { err += dx; y += sy; }
    }
}

static void draw_border(int *fb, int col0, int col1) {
    for (int x = 0; x < IMG_W; x++) {
        fb[x] = col0;
        fb[IMG_W + x] = col1;
        fb[(IMG_H - 2) * IMG_W + x] = col1;
        fb[(IMG_H - 1) * IMG_W + x] = col0;
    }
    for (int y = 0; y < IMG_H; y++) {
        fb[y * IMG_W] = col0;
        fb[y * IMG_W + 1] = col1;
        fb[y * IMG_W + (IMG_W - 2)] = col1;
        fb[y * IMG_W + (IMG_W - 1)] = col0;
    }
}

static void rasterize_scene(int *fb, int frame_id) {
    raster_bg_and_floor(fb, frame_id);
    int64_t seed = 135792468LL + (int64_t)frame_id * 26544357LL;
    for (int t = 0; t < 7; t++) {
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        int cx = 24 + (int)(s1 % (IMG_W - 48));
        int cy = 22 + (int)(s2 % (IMG_H - 44));
        int sz = 16 + (int)(s3 % 26);
        int skew = (int)(s4 % 17) - 8;
        draw_tri(fb, cx, cy - sz, cx - sz + skew, cy + sz, cx + sz + skew, cy + (sz >> 1), t * 9);
        seed = s4;
    }
    for (int d = 0; d < 6; d++) {
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int cx = 22 + (int)(s1 % (IMG_W - 44));
        int cy = 20 + (int)(s2 % (IMG_H - 40));
        int r = 11 + (int)(s3 % 18);
        draw_disc(fb, cx, cy, r, d * 7);
        seed = s3;
    }
    for (int l = 0; l < 8; l++) {
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        int x0 = (int)(s1 % IMG_W);
        int y0 = (int)(s2 % IMG_H);
        int x1 = (int)(s3 % IMG_W);
        int y1 = (int)(s4 % IMG_H);
        draw_line(fb, x0, y0, x1, y1, 240 + (l & 15));
        seed = s4;
    }
    draw_border(fb, 255, 244);
}

static void append_gif_header(IntVec *gif) {
    static const int hdr[13] = {
        71, 73, 70, 56, 57, 97,
        IMG_W & 255, (IMG_W >> 8) & 255,
        IMG_H & 255, (IMG_H >> 8) & 255,
        0xF7, 0, 0
    };
    for (int i = 0; i < 13; i++) iv_push(gif, hdr[i]);
    for (int i = 0; i < 256; i++) {
        int r, g, b;
        if (i < 64) {
            r = 16 + i * 2;
            g = 32 + i * 3;
            b = 96 + i * 2;
        } else if (i < 128) {
            int k = i - 64;
            r = 40 + (k & 31) * 5;
            g = 60 + (k >> 5) * 80 + (k & 31) * 3;
            b = 48 + (k & 31) * 4;
        } else if (i < 192) {
            int k = i - 128;
            r = 120 + (k * 2);
            g = 48 + ((k * 3) & 127);
            b = 32 + ((k * 5) & 127);
        } else {
            int k = i - 192;
            r = 64 + (k * 3);
            g = 96 + ((k * 2) & 127);
            b = 128 + (k * 2);
        }
        iv_push(gif, clamp_i(r, 0, 255));
        iv_push(gif, clamp_i(g, 0, 255));
        iv_push(gif, clamp_i(b, 0, 255));
    }
    static const int idesc[11] = {
        0x2C, 0, 0, 0, 0,
        IMG_W & 255, (IMG_W >> 8) & 255,
        IMG_H & 255, (IMG_H >> 8) & 255,
        0, MIN_CODE_SIZE
    };
    for (int i = 0; i < 11; i++) iv_push(gif, idesc[i]);
}

static void emit_code(IntVec *raw, int *bit_buf, int *bit_cnt, int code, int width) {
    *bit_buf |= (code << (*bit_cnt));
    *bit_cnt += width;
    while (*bit_cnt >= 8) {
        iv_push(raw, (*bit_buf) & 255);
        *bit_buf >>= 8;
        *bit_cnt -= 8;
    }
}

typedef struct {
    int codes;
    int clears;
    int subblocks;
    int max_bits;
} LzwStats;

static LzwStats gif_lzw_encode(const int *pix, int n, IntVec *gif) {
    append_gif_header(gif);
    IntVec raw;
    iv_init(&raw, n / 2 + 64);

    int *ht_gen = (int *)calloc(HASH_SIZE, sizeof(int));
    int *ht_key = (int *)calloc(HASH_SIZE, sizeof(int));
    int *ht_val = (int *)calloc(HASH_SIZE, sizeof(int));
    if (!ht_gen || !ht_key || !ht_val) exit(2);

    int gen = 1;
    int code_size = MIN_CODE_SIZE + 1;
    int next_code = FIRST_CODE;
    int bit_buf = 0;
    int bit_cnt = 0;
    int codes = 0;
    int clears = 1;
    int max_bits = code_size;

    emit_code(&raw, &bit_buf, &bit_cnt, CLEAR_CODE, code_size);
    codes++;

    int prefix = pix[0] & 255;
    for (int i = 1; i < n; i++) {
        int ch = pix[i] & 255;
        int key = (prefix << 8) | ch;
        int slot = ((prefix * 257 + ch * 131) ^ (prefix >> 3)) & HASH_MASK;
        int found = -1;
        while (ht_gen[slot] == gen) {
            if (ht_key[slot] == key) {
                found = ht_val[slot];
                break;
            }
            slot = (slot + 1) & HASH_MASK;
        }
        if (found >= 0) {
            prefix = found;
        } else {
            emit_code(&raw, &bit_buf, &bit_cnt, prefix, code_size);
            codes++;
            if (next_code < MAX_TABLE) {
                ht_gen[slot] = gen;
                ht_key[slot] = key;
                ht_val[slot] = next_code;
                if (next_code == (1 << code_size) && code_size < 12) {
                    code_size++;
                    if (code_size > max_bits) max_bits = code_size;
                }
                next_code++;
            } else {
                emit_code(&raw, &bit_buf, &bit_cnt, CLEAR_CODE, code_size);
                codes++;
                clears++;
                gen++;
                next_code = FIRST_CODE;
                code_size = MIN_CODE_SIZE + 1;
            }
            prefix = ch;
        }
    }
    emit_code(&raw, &bit_buf, &bit_cnt, prefix, code_size);
    emit_code(&raw, &bit_buf, &bit_cnt, EOI_CODE, code_size);
    codes += 2;
    if (bit_cnt > 0) iv_push(&raw, bit_buf & 255);

    int subblocks = 0;
    int pos = 0;
    while (pos < raw.len) {
        int chunk = raw.len - pos;
        if (chunk > 255) chunk = 255;
        iv_push(gif, chunk);
        for (int k = 0; k < chunk; k++) iv_push(gif, raw.data[pos + k]);
        pos += chunk;
        subblocks++;
    }
    iv_push(gif, 0);
    iv_push(gif, 0x3B);

    free(ht_gen);
    free(ht_key);
    free(ht_val);
    iv_free(&raw);

    LzwStats st = { codes, clears, subblocks, max_bits };
    return st;
}

static int gif_lzw_decode(const IntVec *gif, IntVec *out_pix) {
    int gct_end = 13 + 768;
    int data_off = gct_end + 11;
    if (gif->len < data_off + 2) return 0;
    if (gif->data[0] != 71 || gif->data[1] != 73 || gif->data[2] != 70 ||
        gif->data[3] != 56 || gif->data[4] != 57 || gif->data[5] != 97) return 0;
    if (gif->data[gct_end] != 0x2C || gif->data[gct_end + 10] != MIN_CODE_SIZE) return 0;

    IntVec raw;
    iv_init(&raw, gif->len - data_off + 16);
    int p = data_off;
    while (p < gif->len) {
        int sz = gif->data[p++];
        if (sz == 0) break;
        for (int k = 0; k < sz && p < gif->len; k++) iv_push(&raw, gif->data[p++]);
    }
    int trailer_ok = (p < gif->len && gif->data[p] == 0x3B) ? 1 : 0;

    int dec_prefix[MAX_TABLE];
    int dec_suffix[MAX_TABLE];
    int dec_first[MAX_TABLE];
    int stack[MAX_TABLE];
    for (int i = 0; i < 256; i++) {
        dec_prefix[i] = -1;
        dec_suffix[i] = i;
        dec_first[i] = i;
    }

    int code_size = MIN_CODE_SIZE + 1;
    int next_code = FIRST_CODE;
    int old_code = -1;
    int bit_pos = 0;
    int total_bits = raw.len * 8;

    while (bit_pos + code_size <= total_bits) {
        int bi = bit_pos >> 3;
        int b0 = bi < raw.len ? raw.data[bi] : 0;
        int b1 = (bi + 1) < raw.len ? raw.data[bi + 1] : 0;
        int b2 = (bi + 2) < raw.len ? raw.data[bi + 2] : 0;
        int word = b0 | (b1 << 8) | (b2 << 16);
        int code = (word >> (bit_pos & 7)) & ((1 << code_size) - 1);
        bit_pos += code_size;

        if (code == CLEAR_CODE) {
            code_size = MIN_CODE_SIZE + 1;
            next_code = FIRST_CODE;
            old_code = -1;
        } else if (code == EOI_CODE) {
            break;
        } else if (old_code < 0) {
            iv_push(out_pix, code & 255);
            old_code = code;
        } else {
            int sp = 0;
            int cur = code;
            if (code == next_code) {
                stack[sp++] = dec_first[old_code];
                cur = old_code;
            }
            while (cur >= 256) {
                stack[sp++] = dec_suffix[cur];
                cur = dec_prefix[cur];
            }
            int fc = cur;
            stack[sp++] = fc;
            for (int k = sp - 1; k >= 0; k--) iv_push(out_pix, stack[k]);

            if (next_code < MAX_TABLE) {
                dec_prefix[next_code] = old_code;
                dec_suffix[next_code] = fc;
                dec_first[next_code] = dec_first[old_code];
                next_code++;
                if (next_code == (1 << code_size) && code_size < 12) {
                    code_size++;
                }
            }
            old_code = code;
        }
    }

    iv_free(&raw);
    return trailer_ok;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int *fb = (int *)malloc((size_t)NPIX * sizeof(int));
    if (!fb) return 2;

    int64_t orig_px = 0;
    int64_t gif_bytes = 0;
    int64_t total_codes = 0;
    int64_t total_clears = 0;
    int64_t total_subblocks = 0;
    int max_bits = 0;
    int64_t mismatches = 0;
    int hdr_ok_all = 0;
    uint32_t h_pix = 2166136261u;
    uint32_t h_gif = 2166136261u;
    uint32_t h_dec = 2166136261u;

    for (int f = 0; f < scale; f++) {
        rasterize_scene(fb, f);
        IntVec gif;
        iv_init(&gif, NPIX / 2 + 1024);
        LzwStats st = gif_lzw_encode(fb, NPIX, &gif);

        IntVec dec;
        iv_init(&dec, NPIX + 16);
        int ok = gif_lzw_decode(&gif, &dec);
        hdr_ok_all += ok;

        int mm = (dec.len != NPIX) ? 1 : 0;
        if (mm == 0) {
            for (int i = 0; i < NPIX; i++) {
                if (fb[i] != dec.data[i]) mm++;
            }
        }
        orig_px += NPIX;
        gif_bytes += gif.len;
        total_codes += st.codes;
        total_clears += st.clears;
        total_subblocks += st.subblocks;
        if (st.max_bits > max_bits) max_bits = st.max_bits;
        mismatches += mm;
        h_pix = fnv1a_update(h_pix, fb, NPIX);
        h_gif = fnv1a_update(h_gif, gif.data, gif.len);
        h_dec = fnv1a_update(h_dec, dec.data, dec.len);

        iv_free(&gif);
        iv_free(&dec);
    }

    free(fb);
    printf("lzw_gif_raster_codec scale=%d frames=%d dims=%dx%d orig_px=%lld gif_bytes=%lld\n",
           scale, scale, IMG_W, IMG_H, (long long)orig_px, (long long)gif_bytes);
    printf("lzw codes=%lld clears=%lld subblocks=%lld max_bits=%d\n",
           (long long)total_codes, (long long)total_clears, (long long)total_subblocks, max_bits);
    printf("verify mismatches=%lld h_pix=%08x h_gif=%08x h_dec=%08x\n",
           (long long)mismatches, h_pix, h_gif, h_dec);
    return (mismatches == 0 && h_pix == h_dec && hdr_ok_all == scale) ? 0 : 1;
}
