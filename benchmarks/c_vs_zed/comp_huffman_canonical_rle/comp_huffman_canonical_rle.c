/*
 * Deterministic Canonical Huffman (12-bit Length-Limited Kraft Code Builder +
 * 4096-entry Fast Lookup-Table Decoder) + Bijective Delta-RLE Roundtrip Benchmark.
 *
 * Pure deterministic C99, zero UB, bit-exact match with Pure-Zed implementation.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 128,
    BLOCK_LEN = 32768,
    NUM_SYMS = 258,
    RUNA = 256,
    RUNB = 257,
    MAX_BITS = 12,
    KRAFT_MAX = 1 << MAX_BITS,
    LUT_SIZE = 1 << MAX_BITS,
    MAX_NODES = NUM_SYMS * 2
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint32_t byte_v = (uint32_t)((uv >> (k * 8)) & 255U);
        uint32_t x = h.lo ^ byte_v;
        uint64_t p = (uint64_t)x * 435ULL;
        uint32_t nlo = (uint32_t)(p & 0xffffffffULL);
        uint32_t nhi = (uint32_t)(((uint64_t)h.hi * 435ULL + (p >> 32) +
                                   ((uint64_t)(x & 0xffffffU) << 8)) &
                                  0xffffffffULL);
        h.hi = nhi;
        h.lo = nlo;
    }
    return h;
}

static int lcg_next(int s) {
    int64_t v = ((int64_t)(s & 0x7fffffff) * 1103515245LL + 12345LL) & 0x7fffffffLL;
    return (int)v;
}

static int gen_byte(int reg, int idx, int rng, int prev, const int *dict) {
    int r = (rng >> 12) & 1023;
    if (reg == 0) {
        /* Smooth sensor waveform: heavy zero-delta runs + small deltas */
        if (r < 560) {
            return prev;
        }
        if (r < 920) {
            int d = (r & 7) - 3;
            return (prev + d) & 255;
        }
        return (rng >> 4) & 255;
    }
    if (reg == 1) {
        /* Skewed structured text/JSON-like alphabet */
        if (r < 740) {
            return dict[r & 31];
        }
        if (r < 950) {
            return 97 + (r % 26);
        }
        return (rng >> 4) & 255;
    }
    if (reg == 2) {
        /* Quantized scanline ramp with plateaus and edges */
        if (r < 420) {
            return prev;
        }
        if (r < 840) {
            return (prev + 1 + (r & 3)) & 255;
        }
        if (r < 960) {
            return (prev + 255 - (r & 3)) & 255;
        }
        return (idx * 7 + (rng >> 8)) & 255;
    }
    /* Mixed bursts: 64-byte runs alternating with full-byte noise */
    if (((idx >> 6) & 1) == 0) {
        if (r < 680) {
            return prev;
        }
        return (prev + ((r & 15) - 7)) & 255;
    }
    return (rng >> 4) & 255;
}

static void gen_block(int blk, int *raw, const int *dict) {
    int reg = blk & 3;
    int rng = lcg_next((0x5a3c9e1 + blk * 2654435) & 0x7fffffff);
    int prev = (blk * 37 + 19) & 255;
    for (int i = 0; i < BLOCK_LEN; i++) {
        rng = lcg_next(rng);
        int b = gen_byte(reg, i, rng, prev, dict);
        raw[i] = b;
        prev = b;
    }
}

static int flush_zero_run(int *syms, int pos, int run) {
    int k = run;
    while (k > 0) {
        if ((k & 1) != 0) {
            syms[pos++] = RUNA;
            k = (k - 1) >> 1;
        } else {
            syms[pos++] = RUNB;
            k = (k - 2) >> 1;
        }
    }
    return pos;
}

static int delta_rle_encode(const int *raw, int *syms) {
    int prev = 0;
    int run = 0;
    int pos = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        int b = raw[i];
        int d = (b - prev) & 255;
        prev = b;
        if (d == 0) {
            run++;
        } else {
            if (run > 0) {
                pos = flush_zero_run(syms, pos, run);
                run = 0;
            }
            syms[pos++] = d;
        }
    }
    if (run > 0) {
        pos = flush_zero_run(syms, pos, run);
    }
    return pos;
}

static int delta_rle_decode(const int *syms, int sym_len, int *out_raw) {
    int prev = 0;
    int out_pos = 0;
    int run = 0;
    int power = 1;
    for (int i = 0; i < sym_len; i++) {
        int s = syms[i];
        if (s == RUNA) {
            run += power;
            power <<= 1;
        } else if (s == RUNB) {
            run += power * 2;
            power <<= 1;
        } else {
            while (run > 0 && out_pos < BLOCK_LEN) {
                out_raw[out_pos++] = prev;
                run--;
            }
            power = 1;
            prev = (prev + s) & 255;
            if (out_pos < BLOCK_LEN) {
                out_raw[out_pos++] = prev;
            }
        }
    }
    while (run > 0 && out_pos < BLOCK_LEN) {
        out_raw[out_pos++] = prev;
        run--;
    }
    return out_pos;
}

static int hless(const int *wt, int a, int b) {
    return wt[a] < wt[b] || (wt[a] == wt[b] && a < b);
}

static int hpush(int *heap, int hsz, const int *wt, int node) {
    int i = hsz;
    heap[i] = node;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (hless(wt, heap[i], heap[p])) {
            int tmp = heap[i];
            heap[i] = heap[p];
            heap[p] = tmp;
            i = p;
        } else {
            break;
        }
    }
    return hsz + 1;
}

static int hpop(int *heap, int *hsz_io, const int *wt) {
    int top = heap[0];
    int nsz = *hsz_io - 1;
    heap[0] = heap[nsz];
    int i = 0;
    for (;;) {
        int l = i * 2 + 1;
        int r = l + 1;
        int best = i;
        if (l < nsz && hless(wt, heap[l], heap[best])) {
            best = l;
        }
        if (r < nsz && hless(wt, heap[r], heap[best])) {
            best = r;
        }
        if (best != i) {
            int tmp = heap[i];
            heap[i] = heap[best];
            heap[best] = tmp;
            i = best;
        } else {
            break;
        }
    }
    *hsz_io = nsz;
    return top;
}

typedef struct {
    int clamped;
    int kraft_err;
    int max_len;
} HuffBuildStats;

static HuffBuildStats build_canonical_huffman(const int *syms, int sym_len,
                                              int *code_len, int *code_val) {
    int freq[NUM_SYMS];
    int wt[MAX_NODES];
    int left_ch[MAX_NODES];
    int right_ch[MAX_NODES];
    int depth[MAX_NODES];
    int heap[MAX_NODES];
    int active[NUM_SYMS];
    int bl_count[MAX_BITS + 1];
    int next_code[MAX_BITS + 1];

    memset(freq, 0, sizeof(freq));
    memset(code_len, 0, (size_t)NUM_SYMS * sizeof(int));
    memset(code_val, 0, (size_t)NUM_SYMS * sizeof(int));
    memset(bl_count, 0, sizeof(bl_count));

    for (int i = 0; i < sym_len; i++) {
        freq[syms[i]]++;
    }

    int n_active = 0;
    int hsz = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        if (freq[s] > 0) {
            active[n_active++] = s;
            wt[s] = freq[s];
            left_ch[s] = -1;
            right_ch[s] = -1;
            hsz = hpush(heap, hsz, wt, s);
        }
    }

    HuffBuildStats st;
    st.clamped = 0;
    st.kraft_err = 0;
    st.max_len = 0;

    if (n_active == 0) {
        return st;
    }
    if (n_active == 1) {
        int s0 = active[0];
        code_len[s0] = 1;
        code_val[s0] = 0;
        st.max_len = 1;
        return st;
    }

    int next_node = NUM_SYMS;
    while (hsz > 1) {
        int a = hpop(heap, &hsz, wt);
        int b = hpop(heap, &hsz, wt);
        int nd = next_node++;
        wt[nd] = wt[a] + wt[b];
        left_ch[nd] = a;
        right_ch[nd] = b;
        hsz = hpush(heap, hsz, wt, nd);
    }

    int root = heap[0];
    depth[root] = 0;
    for (int nd = next_node - 1; nd >= NUM_SYMS; nd--) {
        int d = depth[nd] + 1;
        depth[left_ch[nd]] = d;
        depth[right_ch[nd]] = d;
    }

    /* Count raw lengths clamped to MAX_BITS */
    for (int i = 0; i < n_active; i++) {
        int s = active[i];
        int d = depth[s];
        if (d > MAX_BITS) {
            d = MAX_BITS;
            st.clamped++;
        }
        bl_count[d]++;
    }

    /* Exact Kraft sum redistribution to ensure kraft == KRAFT_MAX */
    int kraft = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        kraft += bl_count[b] << (MAX_BITS - b);
    }
    while (kraft > KRAFT_MAX) {
        int moved = 0;
        for (int b = MAX_BITS - 1; b >= 1; b--) {
            if (bl_count[b] > 0) {
                bl_count[b]--;
                bl_count[b + 1]++;
                kraft -= 1 << (MAX_BITS - b - 1);
                moved = 1;
                break;
            }
        }
        if (!moved) {
            break;
        }
    }
    while (kraft < KRAFT_MAX) {
        int moved = 0;
        for (int b = 2; b <= MAX_BITS; b++) {
            int gain = 1 << (MAX_BITS - b);
            if (bl_count[b] > 0 && kraft + gain <= KRAFT_MAX) {
                bl_count[b]--;
                bl_count[b - 1]++;
                kraft += gain;
                moved = 1;
                break;
            }
        }
        if (!moved) {
            break;
        }
    }

    /* Deterministic insertion sort of active symbols by (freq desc, sym asc) */
    for (int i = 1; i < n_active; i++) {
        int key = active[i];
        int kf = freq[key];
        int j = i - 1;
        while (j >= 0 && (freq[active[j]] < kf ||
                          (freq[active[j]] == kf && active[j] > key))) {
            active[j + 1] = active[j];
            j--;
        }
        active[j + 1] = key;
    }

    /* Assign lengths: highest frequency gets shortest length */
    int idx = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        int cnt = bl_count[b];
        for (int c = 0; c < cnt; c++) {
            code_len[active[idx++]] = b;
        }
        if (cnt > 0) {
            st.max_len = b;
        }
    }

    /* Verify Kraft invariant */
    int check_kraft = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        if (code_len[s] > 0) {
            check_kraft += 1 << (MAX_BITS - code_len[s]);
        }
    }
    if (check_kraft != KRAFT_MAX) {
        st.kraft_err = 1;
    }

    /* Canonical MSB-first code assignment */
    int code = 0;
    next_code[0] = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = code_len[s];
        if (l > 0) {
            code_val[s] = next_code[l];
            next_code[l]++;
        }
    }

    return st;
}

static void build_lut12(const int *code_len, const int *code_val, int *lut) {
    memset(lut, 0, (size_t)LUT_SIZE * sizeof(int));
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = code_len[s];
        if (l > 0) {
            int shift = MAX_BITS - l;
            int base = code_val[s] << shift;
            int span = 1 << shift;
            int entry = (s << 4) | l;
            for (int k = 0; k < span; k++) {
                lut[base + k] = entry;
            }
        }
    }
}

static int huff_encode(const int *syms, int sym_len, const int *code_len,
                       const int *code_val, uint32_t *words, int *out_bits) {
    uint64_t bit_buf = 0;
    int n_bits = 0;
    int wp = 0;
    int total_bits = 0;
    for (int i = 0; i < sym_len; i++) {
        int s = syms[i];
        int l = code_len[s];
        int c = code_val[s];
        bit_buf = (bit_buf << l) | (uint64_t)c;
        n_bits += l;
        total_bits += l;
        if (n_bits >= 32) {
            int rem = n_bits - 32;
            words[wp++] = (uint32_t)((bit_buf >> rem) & 0xffffffffULL);
            bit_buf &= (1ULL << rem) - 1ULL;
            n_bits = rem;
        }
    }
    if (n_bits > 0) {
        words[wp++] = (uint32_t)((bit_buf << (32 - n_bits)) & 0xffffffffULL);
    }
    *out_bits = total_bits;
    return wp;
}

static void huff_decode_lut12(const uint32_t *words, int n_words, int sym_len,
                              const int *lut, int *dec_syms) {
    uint64_t bit_buf = 0;
    int n_bits = 0;
    int wp = 0;
    for (int i = 0; i < sym_len; i++) {
        if (n_bits < MAX_BITS) {
            uint64_t mask = (1ULL << n_bits) - 1ULL;
            uint64_t w = (wp < n_words) ? (uint64_t)words[wp] : 0ULL;
            bit_buf = ((bit_buf & mask) << 32) | w;
            n_bits += 32;
            wp++;
        }
        int idx = (int)((bit_buf >> (n_bits - MAX_BITS)) & (uint64_t)(LUT_SIZE - 1));
        int entry = lut[idx];
        int s = entry >> 4;
        int l = entry & 15;
        dec_syms[i] = s;
        n_bits -= l;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9) {
            return def_val;
        }
        acc = acc * 10 + d;
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_blocks = BASE_BLOCKS * scale;

    static const char dict_str[] = " \"{},:0123456789abcdefinorstuhl_";
    int dict[32];
    for (int i = 0; i < 32; i++) {
        dict[i] = (int)(unsigned char)dict_str[i];
    }

    int *raw = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *syms = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *dec_syms = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *out_raw = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    uint32_t *words = (uint32_t *)malloc((size_t)(BLOCK_LEN + 16) * sizeof(uint32_t));
    int code_len[NUM_SYMS];
    int code_val[NUM_SYMS];
    int lut[LUT_SIZE];

    if (!raw || !syms || !dec_syms || !out_raw || !words) {
        free(raw);
        free(syms);
        free(dec_syms);
        free(out_raw);
        free(words);
        return 1;
    }

    int64_t total_raw_bytes = 0;
    int64_t total_rle_syms = 0;
    int64_t total_huff_bits = 0;
    int64_t total_clamped = 0;
    int64_t total_max_len = 0;
    int64_t kraft_err = 0;
    int64_t huff_err = 0;
    int64_t rt_err = 0;
    Hash64 stream_h = fnv_init();
    Hash64 decode_h = fnv_init();

    for (int blk = 0; blk < n_blocks; blk++) {
        gen_block(blk, raw, dict);
        int rle_len = delta_rle_encode(raw, syms);
        HuffBuildStats st = build_canonical_huffman(syms, rle_len, code_len, code_val);
        build_lut12(code_len, code_val, lut);

        int hbits = 0;
        int n_words = huff_encode(syms, rle_len, code_len, code_val, words, &hbits);
        huff_decode_lut12(words, n_words, rle_len, lut, dec_syms);
        int dec_len = delta_rle_decode(dec_syms, rle_len, out_raw);

        int64_t blk_herr = 0;
        for (int i = 0; i < rle_len; i++) {
            if (dec_syms[i] != syms[i]) {
                blk_herr++;
            }
        }
        int64_t blk_rerr = (dec_len != BLOCK_LEN) ? 1 : 0;
        int64_t dec_acc = 0;
        for (int i = 0; i < BLOCK_LEN; i++) {
            if (out_raw[i] != raw[i]) {
                blk_rerr++;
            }
            dec_acc = (dec_acc * 31 + out_raw[i] + 1) & 0x7fffffffLL;
        }
        int64_t w_acc = 0;
        for (int i = 0; i < n_words; i++) {
            w_acc = (w_acc * 131 + (int64_t)words[i]) & 0x7fffffffLL;
        }

        stream_h = fnv_i64(fnv_i64(fnv_i64(stream_h, rle_len), hbits), w_acc);
        decode_h = fnv_i64(fnv_i64(decode_h, dec_acc), st.max_len * 256 + st.clamped);

        total_raw_bytes += BLOCK_LEN;
        total_rle_syms += rle_len;
        total_huff_bits += hbits;
        total_clamped += st.clamped;
        total_max_len += st.max_len;
        kraft_err += st.kraft_err;
        huff_err += blk_herr;
        rt_err += blk_rerr;
    }

    stream_h = fnv_i64(fnv_i64(stream_h, total_rle_syms), total_huff_bits);
    decode_h = fnv_i64(fnv_i64(decode_h, total_clamped), total_max_len);

    printf("comp_huffman_canonical_rle scale=%d blocks=%d block_len=%d max_bits=%d lut_size=%d\n",
           scale, n_blocks, BLOCK_LEN, MAX_BITS, LUT_SIZE);
    printf("pipeline raw_bytes=%lld rle_syms=%lld huff_bits=%lld clamped=%lld max_len_sum=%lld\n",
           (long long)total_raw_bytes, (long long)total_rle_syms, (long long)total_huff_bits,
           (long long)total_clamped, (long long)total_max_len);
    printf("verify kraft_err=%lld huff_err=%lld rt_err=%lld stream_fnv64=%08llx%08llx "
           "decode_fnv64=%08llx%08llx\n",
           (long long)kraft_err, (long long)huff_err, (long long)rt_err,
           (unsigned long long)stream_h.hi, (unsigned long long)stream_h.lo,
           (unsigned long long)decode_h.hi, (unsigned long long)decode_h.lo);

    free(raw);
    free(syms);
    free(dec_syms);
    free(out_raw);
    free(words);
    return 0;
}
