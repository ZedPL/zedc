/*
 * Canonical Huffman Code Construction + Bitstream Encode & Fast LUT Decode Benchmark (C99).
 *
 * Exercises deterministic multi-regime byte generation, exact frequency histograms, binary
 * min-heap Huffman tree construction with deterministic tie-breaking, 12-bit length-limiting
 * via Kraft budget redistribution, RFC 1951 canonical code assignment, MSB-first 32-bit word
 * bitstream packing, 4096-entry direct fast lookup-table decoding, and bit-exact round-trip
 * verification with a 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`comp_huffman_canonical_bitstream.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 64,
    BLOCK_LEN = 16384,
    NUM_SYMS = 256,
    MAX_BITS = 12,
    KRAFT_MAX = 1 << MAX_BITS,
    LUT_SIZE = 1 << MAX_BITS,
    MAX_NODES = NUM_SYMS * 2
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t clamped;
    int64_t kraft_err;
    int64_t max_len;
    int64_t code_digest;
} HuffStats;

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t gen_byte(int64_t reg, int64_t idx, int64_t rng, int64_t prev, const int64_t *dict) {
    int64_t r = (rng >> 10) & 4095LL;
    if (reg == 0) {
        /* Heavy-tailed Zipf-like distribution that triggers >12-bit unconstrained depths. */
        if (r < 2200) {
            return (r & 3);
        }
        if (r < 3400) {
            return 4 + (r & 15);
        }
        if (r < 3920) {
            return 20 + (r & 31);
        }
        if (r < 4060) {
            return 52 + (r & 63);
        }
        return 116 + ((rng >> 3) % 140);
    }
    if (reg == 1) {
        /* Bimodal structured text + rare escape bytes. */
        if (r < 3100) {
            return dict[r & 31];
        }
        if (r < 3850) {
            return 97 + (r % 26);
        }
        return (rng >> 4) & 255;
    }
    if (reg == 2) {
        /* Markov-1 correlated byte stream with local bursts. */
        if (r < 2100) {
            return prev;
        }
        if (r < 3500) {
            return (prev + (r & 7) - 3) & 255;
        }
        if (r < 3950) {
            return (prev + ((r & 31) - 15)) & 255;
        }
        return (idx * 13 + (rng >> 6)) & 255;
    }
    /* Near-uniform high-entropy payload with periodic spikes. */
    if ((idx & 15) == 0 && r < 2400) {
        return dict[r & 15];
    }
    return (rng >> 4) & 255;
}

static void gen_block(int64_t blk, int64_t *raw, const int64_t *dict) {
    int64_t reg = blk & 3;
    int64_t rng = lcg_next((123456789LL + blk * 2654435LL) & 2147483647LL);
    int64_t prev = (blk * 53 + 17) & 255;
    for (int64_t i = 0; i < BLOCK_LEN; i++) {
        rng = lcg_next(rng);
        int64_t b = gen_byte(reg, i, rng, prev, dict);
        raw[i] = b;
        prev = b;
    }
}

static int heap_less(const int64_t *weight, int64_t a, int64_t b) {
    if (weight[a] != weight[b]) {
        return weight[a] < weight[b];
    }
    return a < b;
}

static int64_t heap_push(int64_t *heap, int64_t hsize, int64_t node, const int64_t *weight) {
    int64_t pos = hsize;
    heap[pos] = node;
    while (pos > 0) {
        int64_t par = (pos - 1) >> 1;
        if (heap_less(weight, heap[pos], heap[par])) {
            int64_t tmp = heap[par];
            heap[par] = heap[pos];
            heap[pos] = tmp;
            pos = par;
        } else {
            break;
        }
    }
    return hsize + 1;
}

static int64_t heap_pop(int64_t *heap, int64_t *hsize_ptr, const int64_t *weight) {
    int64_t top = heap[0];
    int64_t n = *hsize_ptr - 1;
    *hsize_ptr = n;
    if (n > 0) {
        heap[0] = heap[n];
        int64_t pos = 0;
        for (;;) {
            int64_t l = (pos << 1) + 1;
            int64_t r = l + 1;
            int64_t best = pos;
            if (l < n && heap_less(weight, heap[l], heap[best])) {
                best = l;
            }
            if (r < n && heap_less(weight, heap[r], heap[best])) {
                best = r;
            }
            if (best == pos) {
                break;
            }
            int64_t tmp = heap[pos];
            heap[pos] = heap[best];
            heap[best] = tmp;
            pos = best;
        }
    }
    return top;
}

static HuffStats build_canonical_huffman(
    const int64_t *raw,
    int64_t *code_len,
    int64_t *code_val
) {
    int64_t freq[NUM_SYMS];
    int64_t weight[MAX_NODES];
    int64_t left_ch[MAX_NODES];
    int64_t right_ch[MAX_NODES];
    int64_t depth[MAX_NODES];
    int64_t heap[MAX_NODES];
    int64_t bl_count[MAX_BITS + 1];
    int64_t next_code[MAX_BITS + 1];

    for (int64_t s = 0; s < NUM_SYMS; s++) {
        freq[s] = 0;
        code_len[s] = 0;
        code_val[s] = 0;
    }
    for (int64_t i = 0; i < BLOCK_LEN; i++) {
        freq[raw[i]]++;
    }

    int64_t hsize = 0;
    int64_t n_active = 0;
    int64_t only_sym = 0;
    for (int64_t s = 0; s < NUM_SYMS; s++) {
        weight[s] = freq[s];
        left_ch[s] = -1;
        right_ch[s] = -1;
        depth[s] = 0;
        if (freq[s] > 0) {
            hsize = heap_push(heap, hsize, s, weight);
            n_active++;
            only_sym = s;
        }
    }

    HuffStats st;
    st.clamped = 0;
    st.kraft_err = 0;
    st.max_len = 0;
    st.code_digest = 0;

    if (n_active <= 1) {
        if (n_active == 1) {
            code_len[only_sym] = 1;
            code_val[only_sym] = 0;
            st.max_len = 1;
            st.code_digest = (only_sym + 1) * 31;
        }
        return st;
    }

    int64_t next_node = NUM_SYMS;
    while (hsize > 1) {
        int64_t a = heap_pop(heap, &hsize, weight);
        int64_t b = heap_pop(heap, &hsize, weight);
        weight[next_node] = weight[a] + weight[b];
        left_ch[next_node] = a;
        right_ch[next_node] = b;
        depth[next_node] = 0;
        hsize = heap_push(heap, hsize, next_node, weight);
        next_node++;
    }

    /* Parents always have strictly higher node indices than children. */
    for (int64_t u = next_node - 1; u >= NUM_SYMS; u--) {
        int64_t d = depth[u] + 1;
        depth[left_ch[u]] = d;
        depth[right_ch[u]] = d;
    }

    int64_t kraft = 0;
    for (int64_t s = 0; s < NUM_SYMS; s++) {
        if (freq[s] > 0) {
            int64_t l = depth[s];
            if (l > MAX_BITS) {
                l = MAX_BITS;
                st.clamped++;
            }
            code_len[s] = l;
            kraft += 1LL << (MAX_BITS - l);
        }
    }

    /* Resolve Kraft overflow caused by clamping deep leaves. */
    while (kraft > KRAFT_MAX) {
        int64_t found = 0;
        for (int64_t d = MAX_BITS - 1; d >= 1 && !found; d--) {
            for (int64_t s = NUM_SYMS - 1; s >= 0; s--) {
                if (code_len[s] == d) {
                    code_len[s] = d + 1;
                    kraft -= 1LL << (MAX_BITS - (d + 1));
                    found = 1;
                    break;
                }
            }
        }
        if (!found) {
            break;
        }
    }

    /* Tighten Kraft underflow so active >= 2 codes are always complete (K == KRAFT_MAX). */
    while (kraft < KRAFT_MAX) {
        int64_t deficit = KRAFT_MAX - kraft;
        int64_t found = 0;
        for (int64_t d = 2; d <= MAX_BITS && !found; d++) {
            int64_t gain = 1LL << (MAX_BITS - d);
            if (gain <= deficit) {
                for (int64_t s = 0; s < NUM_SYMS; s++) {
                    if (code_len[s] == d) {
                        code_len[s] = d - 1;
                        kraft += gain;
                        found = 1;
                        break;
                    }
                }
            }
        }
        if (!found) {
            break;
        }
    }

    int64_t kraft_check = 0;
    for (int64_t b = 0; b <= MAX_BITS; b++) {
        bl_count[b] = 0;
        next_code[b] = 0;
    }
    for (int64_t s = 0; s < NUM_SYMS; s++) {
        int64_t l = code_len[s];
        if (l > 0) {
            bl_count[l]++;
            kraft_check += 1LL << (MAX_BITS - l);
            if (l > st.max_len) {
                st.max_len = l;
            }
        }
    }
    st.kraft_err = (kraft_check == KRAFT_MAX) ? 0 : 1;

    int64_t code = 0;
    for (int64_t b = 1; b <= MAX_BITS; b++) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }

    int64_t dig = 0;
    for (int64_t s = 0; s < NUM_SYMS; s++) {
        int64_t l = code_len[s];
        if (l > 0) {
            int64_t cv = next_code[l];
            next_code[l] = cv + 1;
            code_val[s] = cv;
            dig = (dig * 131 + s * 17 + l * 4099 + cv) & 2147483647LL;
        }
    }
    st.code_digest = dig;
    return st;
}

static void build_lut12(const int64_t *code_len, const int64_t *code_val, int64_t *lut) {
    for (int64_t s = 0; s < NUM_SYMS; s++) {
        int64_t l = code_len[s];
        if (l > 0) {
            int64_t shift = MAX_BITS - l;
            int64_t base = code_val[s] << shift;
            int64_t span = 1LL << shift;
            int64_t entry = (s << 4) | l;
            for (int64_t k = 0; k < span; k++) {
                lut[base + k] = entry;
            }
        }
    }
}

static int64_t huff_encode(
    const int64_t *raw,
    const int64_t *code_len,
    const int64_t *code_val,
    int64_t *words,
    int64_t *out_bits
) {
    uint64_t bit_buf = 0;
    int64_t n_bits = 0;
    int64_t wp = 0;
    int64_t total_bits = 0;
    for (int64_t i = 0; i < BLOCK_LEN; i++) {
        int64_t s = raw[i];
        int64_t l = code_len[s];
        uint64_t c = (uint64_t)code_val[s];
        bit_buf = (bit_buf << l) | c;
        n_bits += l;
        total_bits += l;
        if (n_bits >= 32) {
            int64_t rem = n_bits - 32;
            uint64_t w = (bit_buf >> rem) & 0xFFFFFFFFULL;
            words[wp++] = (int64_t)w;
            bit_buf &= (1ULL << rem) - 1ULL;
            n_bits = rem;
        }
    }
    if (n_bits > 0) {
        uint64_t w = (bit_buf << (32 - n_bits)) & 0xFFFFFFFFULL;
        words[wp++] = (int64_t)w;
    }
    *out_bits = total_bits;
    return wp;
}

static void huff_decode_lut12(
    const int64_t *words,
    int64_t n_words,
    const int64_t *lut,
    int64_t *dec
) {
    uint64_t bit_buf = 0;
    int64_t n_bits = 0;
    int64_t wp = 0;
    for (int64_t i = 0; i < BLOCK_LEN; i++) {
        if (n_bits < MAX_BITS) {
            uint64_t mask = (1ULL << n_bits) - 1ULL;
            uint64_t w = (wp < n_words) ? (uint64_t)words[wp] : 0ULL;
            bit_buf = ((bit_buf & mask) << 32) | w;
            n_bits += 32;
            wp++;
        }
        int64_t idx = (int64_t)((bit_buf >> (n_bits - MAX_BITS)) & (uint64_t)(LUT_SIZE - 1));
        int64_t entry = lut[idx];
        dec[i] = entry >> 4;
        n_bits -= entry & 15;
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(c - '0');
        if (nxt > 1000000) {
            return def_val;
        }
        acc = nxt;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t val = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            val = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            val = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (val < 1) {
        return 1;
    }
    if (val > 8) {
        return 8;
    }
    return val;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_blocks = BASE_BLOCKS * scale;

    static const char dict_str[33] = " \"{},:0123456789abcdefinorstuhl_";
    int64_t dict[32];
    for (int64_t i = 0; i < 32; i++) {
        dict[i] = (int64_t)(unsigned char)dict_str[i];
    }

    int64_t *raw = (int64_t *)calloc((size_t)BLOCK_LEN, sizeof(int64_t));
    int64_t *dec = (int64_t *)calloc((size_t)BLOCK_LEN, sizeof(int64_t));
    int64_t *words = (int64_t *)calloc((size_t)(BLOCK_LEN + 16), sizeof(int64_t));
    int64_t *lut = (int64_t *)calloc((size_t)LUT_SIZE, sizeof(int64_t));
    int64_t code_len[NUM_SYMS];
    int64_t code_val[NUM_SYMS];
    if (!raw || !dec || !words || !lut) {
        free(raw);
        free(dec);
        free(words);
        free(lut);
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t total_raw = 0;
    int64_t total_bits = 0;
    int64_t total_clamped = 0;
    int64_t total_kraft_err = 0;
    int64_t total_rt_err = 0;
    Hash64 h = fnv_init();

    for (int64_t blk = 0; blk < n_blocks; blk++) {
        gen_block(blk, raw, dict);
        HuffStats st = build_canonical_huffman(raw, code_len, code_val);
        build_lut12(code_len, code_val, lut);
        int64_t enc_bits = 0;
        int64_t n_words = huff_encode(raw, code_len, code_val, words, &enc_bits);
        huff_decode_lut12(words, n_words, lut, dec);

        int64_t blk_err = 0;
        int64_t dec_acc = 0;
        for (int64_t i = 0; i < BLOCK_LEN; i++) {
            int64_t d = dec[i];
            if (d != raw[i]) {
                blk_err++;
            }
            dec_acc = (dec_acc * 31 + d + 1) & 2147483647LL;
        }
        int64_t word_acc = 0;
        for (int64_t i = 0; i < n_words; i++) {
            word_acc = (word_acc * 131 + words[i]) & 2147483647LL;
        }

        h = fnv_step(h, enc_bits);
        h = fnv_step(h, st.code_digest);
        h = fnv_step(h, word_acc);
        h = fnv_step(h, dec_acc);

        total_raw += BLOCK_LEN;
        total_bits += enc_bits;
        total_clamped += st.clamped;
        total_kraft_err += st.kraft_err;
        total_rt_err += blk_err;
    }

    h = fnv_step(h, total_bits);
    h = fnv_step(h, total_clamped);
    h = fnv_step(h, total_kraft_err);
    h = fnv_step(h, total_rt_err);

    printf(
        "comp_huffman_canonical_bitstream scale=%" PRId64 " blocks=%" PRId64
        " raw_bytes=%" PRId64 " enc_bits=%" PRId64 " clamped=%" PRId64
        " kraft_err=%" PRId64 " rt_err=%" PRId64 " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_blocks,
        total_raw,
        total_bits,
        total_clamped,
        total_kraft_err,
        total_rt_err,
        h.hi,
        h.lo
    );

    free(raw);
    free(dec);
    free(words);
    free(lut);
    return 0;
}
