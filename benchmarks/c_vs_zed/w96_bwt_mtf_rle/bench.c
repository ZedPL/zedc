/*
 * Bit-Exact C99 Benchmark: Burrows-Wheeler Transform + Move-To-Front +
 * Run-Length Encoding (PackBits) Pipeline with Lossless Round-Trip Verification
 * on Deterministic 16,384-Byte Structured Text.
 *
 * Bit-exact counterpart to `bench.zed` (`PortCaps = []`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BYTES = 16384,
    N_MASK = 16383,
    ALPHA = 256,
    MAX_RLE = 32768,
    MAX_RUN = 128,
    LCG_MASK = 2147483647,
    SEED_TEXT = 135792468
};

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static int emit_str(int *buf, int pos, const char *s) {
    for (int i = 0; s[i] != '\0' && pos < N_BYTES; ++i) {
        buf[pos++] = (unsigned char)s[i];
    }
    return pos;
}

static int emit_dec(int *buf, int pos, int val, int width) {
    int div = 1;
    for (int k = 1; k < width; ++k) {
        div *= 10;
    }
    for (int k = 0; k < width && pos < N_BYTES; ++k) {
        int d = (val / div) % 10;
        buf[pos++] = 48 + d;
        div /= 10;
    }
    return pos;
}

static const char *level_str(int idx) {
    if (idx == 0) return "[INFO] ";
    if (idx == 1) return "[WARN] ";
    if (idx == 2) return "[STAT] ";
    return "[SYNC] ";
}

static const char *op_str(int idx) {
    if (idx == 0) return "bwt_sort";
    if (idx == 1) return "mtf_move";
    if (idx == 2) return "rle_pack";
    if (idx == 3) return "crc_hash";
    if (idx == 4) return "seg_load";
    if (idx == 5) return "buf_swap";
    if (idx == 6) return "idx_scan";
    return "chk_sync";
}

static void generate_text(int *text) {
    int pos = 0;
    int rec = 0;
    int64_t sd = SEED_TEXT;
    while (pos < N_BYTES) {
        sd = lcg_next(sd);
        int hr = (int)((sd >> 16) % 24);
        sd = lcg_next(sd);
        int mn = (int)((sd >> 16) % 60);
        sd = lcg_next(sd);
        int sc = (int)((sd >> 16) % 60);
        sd = lcg_next(sd);
        int lvl = (int)((sd >> 16) & 3);
        int blk = (rec * 7 + (int)((sd >> 20) & 31)) % 64;
        sd = lcg_next(sd);
        int op = (int)((sd >> 16) & 7);
        int val = (int)((sd >> 12) & 255);

        pos = emit_str(text, pos, "2026-12-26T");
        pos = emit_dec(text, pos, hr, 2);
        pos = emit_str(text, pos, ":");
        pos = emit_dec(text, pos, mn, 2);
        pos = emit_str(text, pos, ":");
        pos = emit_dec(text, pos, sc, 2);
        pos = emit_str(text, pos, "Z ");
        pos = emit_str(text, pos, level_str(lvl));
        pos = emit_str(text, pos, "blk=");
        pos = emit_dec(text, pos, blk, 4);
        pos = emit_str(text, pos, " op=");
        pos = emit_str(text, pos, op_str(op));
        pos = emit_str(text, pos, " n=");
        pos = emit_dec(text, pos, val, 3);
        pos = emit_str(text, pos, "\n");
        rec += 1;
    }
}

static int bwt_encode(const int *text, int *bwt_out) {
    int *sa = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *tmp = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *rk = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *nrk = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *cnt = (int *)malloc((size_t)N_BYTES * sizeof(int));

    for (int i = 0; i < N_BYTES; ++i) {
        sa[i] = i;
        rk[i] = text[i];
    }

    int max_rk = ALPHA;
    for (int step = 1; step < N_BYTES; step <<= 1) {
        for (int c = 0; c < max_rk; ++c) cnt[c] = 0;
        for (int i = 0; i < N_BYTES; ++i) {
            cnt[rk[(i + step) & N_MASK]] += 1;
        }
        int sum = 0;
        for (int c = 0; c < max_rk; ++c) {
            int old = cnt[c];
            cnt[c] = sum;
            sum += old;
        }
        for (int i = 0; i < N_BYTES; ++i) {
            int k = rk[(i + step) & N_MASK];
            int p = cnt[k];
            tmp[p] = i;
            cnt[k] = p + 1;
        }

        for (int c = 0; c < max_rk; ++c) cnt[c] = 0;
        for (int i = 0; i < N_BYTES; ++i) {
            cnt[rk[tmp[i]]] += 1;
        }
        sum = 0;
        for (int c = 0; c < max_rk; ++c) {
            int old = cnt[c];
            cnt[c] = sum;
            sum += old;
        }
        for (int i = 0; i < N_BYTES; ++i) {
            int idx = tmp[i];
            int k = rk[idx];
            int p = cnt[k];
            sa[p] = idx;
            cnt[k] = p + 1;
        }

        nrk[sa[0]] = 0;
        int classes = 1;
        for (int i = 1; i < N_BYTES; ++i) {
            int cur = sa[i];
            int prev = sa[i - 1];
            int diff = (rk[cur] != rk[prev]) ||
                       (rk[(cur + step) & N_MASK] != rk[(prev + step) & N_MASK]);
            if (diff) classes += 1;
            nrk[cur] = classes - 1;
        }
        for (int i = 0; i < N_BYTES; ++i) rk[i] = nrk[i];
        max_rk = classes;
        if (classes == N_BYTES) break;
    }

    int primary = 0;
    for (int i = 0; i < N_BYTES; ++i) {
        int s = sa[i];
        bwt_out[i] = text[(s + N_BYTES - 1) & N_MASK];
        if (s == 0) primary = i;
    }

    free(sa);
    free(tmp);
    free(rk);
    free(nrk);
    free(cnt);
    return primary;
}

static void mtf_encode(const int *in, int *out) {
    int sym[ALPHA];
    for (int k = 0; k < ALPHA; ++k) sym[k] = k;

    for (int i = 0; i < N_BYTES; ++i) {
        int b = in[i];
        int pos = 0;
        while (pos < ALPHA && sym[pos] != b) pos += 1;
        out[i] = pos;
        for (int j = pos; j > 0; --j) sym[j] = sym[j - 1];
        sym[0] = b;
    }
}

static int run_len_at(const int *in, int i) {
    int v = in[i];
    int r = 1;
    while (i + r < N_BYTES && r < MAX_RUN && in[i + r] == v) r += 1;
    return r;
}

static int is_run_worthy(const int *in, int i) {
    int r = run_len_at(in, i);
    return (r >= 3) || (in[i] == 0 && r >= 2);
}

static int rle_encode(const int *in, int *out) {
    int i = 0;
    int o = 0;
    while (i < N_BYTES) {
        if (is_run_worthy(in, i)) {
            int r = run_len_at(in, i);
            out[o++] = 128 + (r - 1);
            out[o++] = in[i];
            i += r;
        } else {
            int start = i;
            int lit = 0;
            while (i < N_BYTES && lit < MAX_RUN && !is_run_worthy(in, i)) {
                i += 1;
                lit += 1;
            }
            out[o++] = lit - 1;
            for (int k = 0; k < lit; ++k) out[o++] = in[start + k];
        }
    }
    return o;
}

static int rle_decode(const int *in, int in_len, int *out) {
    int i = 0;
    int o = 0;
    while (i < in_len) {
        int ctrl = in[i++];
        if (ctrl >= 128) {
            int r = (ctrl - 128) + 1;
            int v = in[i++];
            for (int k = 0; k < r && o < N_BYTES; ++k) out[o++] = v;
        } else {
            int lit = ctrl + 1;
            for (int k = 0; k < lit && i < in_len && o < N_BYTES; ++k) {
                out[o++] = in[i++];
            }
        }
    }
    return o;
}

static void mtf_decode(const int *in, int *out) {
    int sym[ALPHA];
    for (int k = 0; k < ALPHA; ++k) sym[k] = k;

    for (int i = 0; i < N_BYTES; ++i) {
        int pos = in[i];
        int b = sym[pos];
        out[i] = b;
        for (int j = pos; j > 0; --j) sym[j] = sym[j - 1];
        sym[0] = b;
    }
}

static void bwt_decode(const int *bwt, int primary, int *out) {
    int freq[ALPHA];
    int c_off[ALPHA];
    for (int c = 0; c < ALPHA; ++c) freq[c] = 0;
    for (int i = 0; i < N_BYTES; ++i) freq[bwt[i]] += 1;
    int sum = 0;
    for (int c = 0; c < ALPHA; ++c) {
        c_off[c] = sum;
        sum += freq[c];
    }

    int *lf = (int *)malloc((size_t)N_BYTES * sizeof(int));
    for (int i = 0; i < N_BYTES; ++i) {
        int b = bwt[i];
        lf[i] = c_off[b];
        c_off[b] += 1;
    }

    int cur = primary;
    for (int k = N_BYTES - 1; k >= 0; --k) {
        out[k] = bwt[cur];
        cur = lf[cur];
    }
    free(lf);
}

static uint64_t fnv1a_bytes(const int *buf, int len) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < len; ++i) {
        h ^= (uint64_t)(buf[i] & 255);
        h *= 1099511628211ULL;
    }
    return h;
}

int main(void) {
    int *text = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *bwt = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *mtf = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *rle = (int *)malloc((size_t)MAX_RLE * sizeof(int));
    int *dec_mtf = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *dec_bwt = (int *)malloc((size_t)N_BYTES * sizeof(int));
    int *dec_text = (int *)malloc((size_t)N_BYTES * sizeof(int));

    generate_text(text);
    int primary = bwt_encode(text, bwt);
    mtf_encode(bwt, mtf);
    int encoded_bytes = rle_encode(mtf, rle);

    int dec_len = rle_decode(rle, encoded_bytes, dec_mtf);
    mtf_decode(dec_mtf, dec_bwt);
    bwt_decode(dec_bwt, primary, dec_text);

    int ok = (dec_len == N_BYTES);
    for (int i = 0; i < N_BYTES && ok; ++i) {
        if (dec_text[i] != text[i]) ok = 0;
    }

    uint64_t chk = fnv1a_bytes(rle, encoded_bytes);
    printf("w96_bwt_mtf_rle input_bytes=%d primary_idx=%d encoded_bytes=%d roundtrip_ok=%d fnv1a=%016llx\n",
           N_BYTES, primary, encoded_bytes, ok, (unsigned long long)chk);

    free(text);
    free(bwt);
    free(mtf);
    free(rle);
    free(dec_mtf);
    free(dec_bwt);
    free(dec_text);
    return ok ? 0 : 1;
}
