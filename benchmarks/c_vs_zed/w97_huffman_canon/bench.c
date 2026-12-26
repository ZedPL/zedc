/*
 * Canonical Huffman tree construction, bit-stream encoding, and table-driven
 * decoding of a 256 KiB deterministic corpus (C99 reference).
 *
 * Bit-exact C99 counterpart to `bench.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_ROUNDS = 1,
    CORPUS_LEN = 262144,
    ENC_CAP = 262208,
    NUM_SYMS = 256,
    MAX_NODES = 512,
    MAX_CODE_BITS = 15,
    PRIMARY_BITS = 11,
    LUT_SIZE = 2048,
    LUT_MASK = 2047,
    KRAFT_TARGET = 32768,
    BYTE_MAX = 255,
    PERMILLE_SCALE = 1000
};

static const uint64_t FNV_OFFSET = UINT64_C(14695981039346656037);
static const uint64_t FNV_PRIME = UINT64_C(1099511628211);
static const int64_t LCG_MUL = 1103515245;
static const int64_t LCG_INC = 12345;
static const int64_t M31 = 2147483647;
static const int64_t SEED_BASE = 314159265;
static const int64_t SEED_STRIDE = 104729;

static int64_t lcg_next(int64_t s) {
    return (((s & M31) * LCG_MUL) + LCG_INC) & M31;
}

static uint64_t fnv_byte(uint64_t h, int b) {
    h ^= (uint64_t)(b & BYTE_MAX);
    h *= FNV_PRIME;
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (int)((v >> (k * 8)) & BYTE_MAX));
    }
    return h;
}

static uint64_t fnv_bytes(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv_byte(h, (int)buf[i]);
    }
    return h;
}

static uint64_t fnv_ints(uint64_t h, const int *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv_i64(h, (int64_t)buf[i]);
    }
    return h;
}

static void gen_corpus(int round_idx, uint8_t *corpus) {
    for (int i = 0; i < NUM_SYMS; i++) {
        corpus[i] = (uint8_t)i;
    }
    int64_t s = (SEED_BASE + (int64_t)round_idx * SEED_STRIDE) & M31;
    for (int i = NUM_SYMS; i < CORPUS_LEN; i++) {
        s = lcg_next(s);
        int r = (int)((s >> 16) & 1023);
        int b;
        if (r < 420) {
            int m = (int)((s >> 8) & 31);
            if ((m & 7) == 0) {
                b = 32;
            } else if (m == 1) {
                b = 10;
            } else {
                int p = (int)(((s >> 10) & 7) + ((s >> 13) & 7) + ((s >> 6) & 3));
                b = 97 + p;
            }
        } else if (r < 720) {
            b = 48 + (int)((s >> 9) & 15);
        } else if (r < 920) {
            b = (int)(((s >> 8) & 31) & ((s >> 12) & 31));
        } else {
            b = (int)((s >> 8) & BYTE_MAX);
        }
        corpus[i] = (uint8_t)b;
    }
}

static int heap_less(const int *node_freq, int a, int b) {
    int fa = node_freq[a];
    int fb = node_freq[b];
    return fa < fb || (fa == fb && a < b);
}

static void heap_push(int *heap, int *hsize, const int *node_freq, int node) {
    int idx = *hsize;
    heap[idx] = node;
    *hsize = idx + 1;
    while (idx > 0) {
        int par = (idx - 1) >> 1;
        if (heap_less(node_freq, heap[idx], heap[par])) {
            int tmp = heap[idx];
            heap[idx] = heap[par];
            heap[par] = tmp;
            idx = par;
        } else {
            break;
        }
    }
}

static int heap_pop(int *heap, int *hsize, const int *node_freq) {
    int top = heap[0];
    int n = *hsize - 1;
    *hsize = n;
    if (n > 0) {
        heap[0] = heap[n];
        int idx = 0;
        for (;;) {
            int l = idx * 2 + 1;
            int r = l + 1;
            int best = idx;
            if (l < n && heap_less(node_freq, heap[l], heap[best])) {
                best = l;
            }
            if (r < n && heap_less(node_freq, heap[r], heap[best])) {
                best = r;
            }
            if (best != idx) {
                int tmp = heap[idx];
                heap[idx] = heap[best];
                heap[best] = tmp;
                idx = best;
            } else {
                break;
            }
        }
    }
    return top;
}

typedef struct {
    int active_syms;
    int min_len;
    int max_len;
    int kraft;
} TreeMeta;

static TreeMeta build_canonical_huffman(
    const uint8_t *corpus,
    int *code_len,
    int *code_val,
    int *bl_count,
    int *first_code,
    int *max_code,
    int *sym_offset,
    int *sorted_syms,
    int *lut
) {
    int node_freq[MAX_NODES];
    int parent[MAX_NODES];
    int heap[NUM_SYMS];
    int hsize = 0;

    for (int i = 0; i < MAX_NODES; i++) {
        node_freq[i] = 0;
        parent[i] = -1;
    }
    for (int i = 0; i < CORPUS_LEN; i++) {
        node_freq[corpus[i]]++;
    }

    int active_syms = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        code_len[s] = 0;
        code_val[s] = 0;
        if (node_freq[s] > 0) {
            heap_push(heap, &hsize, node_freq, s);
            active_syms++;
        }
    }

    int next_node = NUM_SYMS;
    while (hsize > 1) {
        int a = heap_pop(heap, &hsize, node_freq);
        int b = heap_pop(heap, &hsize, node_freq);
        int nid = next_node++;
        node_freq[nid] = node_freq[a] + node_freq[b];
        parent[a] = nid;
        parent[b] = nid;
        heap_push(heap, &hsize, node_freq, nid);
    }

    if (active_syms == 1) {
        for (int s = 0; s < NUM_SYMS; s++) {
            if (node_freq[s] > 0) {
                code_len[s] = 1;
            }
        }
    } else {
        for (int s = 0; s < NUM_SYMS; s++) {
            if (node_freq[s] > 0) {
                int depth = 0;
                int cur = s;
                while (parent[cur] >= 0) {
                    depth++;
                    cur = parent[cur];
                }
                if (depth > MAX_CODE_BITS) {
                    depth = MAX_CODE_BITS;
                }
                code_len[s] = depth;
            }
        }
    }

    int kraft = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        if (code_len[s] > 0) {
            kraft += 1 << (MAX_CODE_BITS - code_len[s]);
        }
    }

    while (kraft > KRAFT_TARGET) {
        int changed = 0;
        for (int l = MAX_CODE_BITS - 1; l >= 1 && !changed; l--) {
            for (int s = 0; s < NUM_SYMS; s++) {
                if (code_len[s] == l) {
                    code_len[s] = l + 1;
                    kraft -= 1 << (MAX_CODE_BITS - (l + 1));
                    changed = 1;
                    break;
                }
            }
        }
        if (!changed) {
            break;
        }
    }

    for (int l = 0; l <= MAX_CODE_BITS; l++) {
        bl_count[l] = 0;
        first_code[l] = 0;
        max_code[l] = -1;
        sym_offset[l] = 0;
    }

    int min_len = MAX_CODE_BITS;
    int max_len = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = code_len[s];
        if (l > 0) {
            bl_count[l]++;
            if (l < min_len) {
                min_len = l;
            }
            if (l > max_len) {
                max_len = l;
            }
        }
    }

    int code = 0;
    int off = 0;
    for (int l = 1; l <= MAX_CODE_BITS; l++) {
        code = (code + bl_count[l - 1]) << 1;
        first_code[l] = code;
        sym_offset[l] = off;
        if (bl_count[l] > 0) {
            max_code[l] = code + bl_count[l] - 1;
        } else {
            max_code[l] = -1;
        }
        off += bl_count[l];
    }

    int next_code[MAX_CODE_BITS + 1];
    int next_off[MAX_CODE_BITS + 1];
    for (int l = 0; l <= MAX_CODE_BITS; l++) {
        next_code[l] = first_code[l];
        next_off[l] = sym_offset[l];
    }

    for (int s = 0; s < NUM_SYMS; s++) {
        sorted_syms[s] = 0;
    }
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = code_len[s];
        if (l > 0) {
            code_val[s] = next_code[l];
            next_code[l]++;
            sorted_syms[next_off[l]] = s;
            next_off[l]++;
        }
    }

    for (int i = 0; i < LUT_SIZE; i++) {
        lut[i] = 0;
    }
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = code_len[s];
        if (l > 0 && l <= PRIMARY_BITS) {
            int shift = PRIMARY_BITS - l;
            int base = code_val[s] << shift;
            int span = 1 << shift;
            int entry = (l << 8) | s;
            for (int k = 0; k < span; k++) {
                lut[base + k] = entry;
            }
        }
    }

    TreeMeta meta;
    meta.active_syms = active_syms;
    meta.min_len = min_len;
    meta.max_len = max_len;
    meta.kraft = kraft;
    return meta;
}

typedef struct {
    int64_t total_bits;
    int enc_bytes;
} EncRes;

static EncRes huffman_encode(
    const uint8_t *corpus,
    const int *code_len,
    const int *code_val,
    uint8_t *enc_buf
) {
    int64_t bitbuf = 0;
    int nbits = 0;
    int out_pos = 0;
    int64_t total_bits = 0;

    for (int i = 0; i < CORPUS_LEN; i++) {
        int s = (int)corpus[i];
        int cl = code_len[s];
        int cc = code_val[s];
        bitbuf = (bitbuf << cl) | (int64_t)cc;
        nbits += cl;
        total_bits += (int64_t)cl;
        while (nbits >= 8) {
            nbits -= 8;
            enc_buf[out_pos++] = (uint8_t)((bitbuf >> nbits) & BYTE_MAX);
        }
        bitbuf &= ((INT64_C(1) << nbits) - 1);
    }

    if (nbits > 0) {
        enc_buf[out_pos++] = (uint8_t)((bitbuf << (8 - nbits)) & BYTE_MAX);
    }
    for (int p = 0; p < 4; p++) {
        enc_buf[out_pos + p] = 0;
    }

    EncRes res;
    res.total_bits = total_bits;
    res.enc_bytes = out_pos;
    return res;
}

static int64_t huffman_decode(
    const uint8_t *enc_buf,
    int enc_bytes,
    const int *lut,
    const int *first_code,
    const int *max_code,
    const int *sym_offset,
    const int *sorted_syms,
    uint8_t *dec_buf
) {
    int64_t bitbuf = 0;
    int nbits = 0;
    int in_pos = 0;
    int64_t consumed_bits = 0;

    for (int i = 0; i < CORPUS_LEN; i++) {
        while (nbits < MAX_CODE_BITS) {
            int b = in_pos < enc_bytes ? (int)enc_buf[in_pos] : 0;
            bitbuf = (bitbuf << 8) | (int64_t)b;
            nbits += 8;
            in_pos++;
        }

        int idx = (int)((bitbuf >> (nbits - PRIMARY_BITS)) & LUT_MASK);
        int entry = lut[idx];
        int sym = 0;
        int blen = 0;
        if (entry != 0) {
            sym = entry & BYTE_MAX;
            blen = entry >> 8;
        } else {
            for (int l = PRIMARY_BITS + 1; l <= MAX_CODE_BITS; l++) {
                int v = (int)((bitbuf >> (nbits - l)) & ((1 << l) - 1));
                if (max_code[l] >= 0 && v <= max_code[l]) {
                    sym = sorted_syms[sym_offset[l] + (v - first_code[l])];
                    blen = l;
                    break;
                }
            }
        }

        nbits -= blen;
        consumed_bits += (int64_t)blen;
        bitbuf &= ((INT64_C(1) << nbits) - 1);
        dec_buf[i] = (uint8_t)sym;
    }

    return consumed_bits;
}

static int parse_scale(int argc, char **argv) {
    if (argc < 2) {
        return 1;
    }
    const char *s = argv[1];
    int v = 0;
    int i = 0;
    while (s[i] != '\0') {
        if (s[i] < '0' || s[i] > '9') {
            return 1;
        }
        v = v * 10 + (s[i] - '0');
        i++;
    }
    return v > 0 ? v : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_rounds = BASE_ROUNDS * scale;

    uint8_t *corpus = (uint8_t *)malloc((size_t)CORPUS_LEN);
    uint8_t *enc_buf = (uint8_t *)malloc((size_t)ENC_CAP);
    uint8_t *dec_buf = (uint8_t *)malloc((size_t)CORPUS_LEN);
    int *lut = (int *)malloc((size_t)LUT_SIZE * sizeof(int));
    if (!corpus || !enc_buf || !dec_buf || !lut) {
        free(corpus);
        free(enc_buf);
        free(dec_buf);
        free(lut);
        return 1;
    }

    int code_len[NUM_SYMS];
    int code_val[NUM_SYMS];
    int bl_count[MAX_CODE_BITS + 1];
    int first_code[MAX_CODE_BITS + 1];
    int max_code[MAX_CODE_BITS + 1];
    int sym_offset[MAX_CODE_BITS + 1];
    int sorted_syms[NUM_SYMS];

    int64_t total_raw_bytes = 0;
    int64_t total_bits_sum = 0;
    int64_t total_enc_bytes = 0;
    int64_t total_mismatches = 0;
    int64_t bit_errors = 0;
    int64_t kraft_errors = 0;
    int last_active = 0;
    int last_min_len = 0;
    int last_max_len = 0;
    uint64_t h = FNV_OFFSET;

    for (int r = 0; r < total_rounds; r++) {
        gen_corpus(r, corpus);
        TreeMeta meta = build_canonical_huffman(
            corpus,
            code_len,
            code_val,
            bl_count,
            first_code,
            max_code,
            sym_offset,
            sorted_syms,
            lut
        );
        EncRes er = huffman_encode(corpus, code_len, code_val, enc_buf);
        int64_t consumed = huffman_decode(
            enc_buf,
            er.enc_bytes,
            lut,
            first_code,
            max_code,
            sym_offset,
            sorted_syms,
            dec_buf
        );

        int64_t mm = 0;
        for (int i = 0; i < CORPUS_LEN; i++) {
            if (corpus[i] != dec_buf[i]) {
                mm++;
            }
        }

        h = fnv_ints(h, code_len, NUM_SYMS);
        h = fnv_ints(h, code_val, NUM_SYMS);
        h = fnv_i64(h, er.total_bits);
        h = fnv_i64(h, (int64_t)er.enc_bytes);
        h = fnv_bytes(h, enc_buf, er.enc_bytes);
        h = fnv_bytes(h, dec_buf, CORPUS_LEN);

        total_raw_bytes += (int64_t)CORPUS_LEN;
        total_bits_sum += er.total_bits;
        total_enc_bytes += (int64_t)er.enc_bytes;
        total_mismatches += mm;
        if (consumed != er.total_bits) {
            bit_errors++;
        }
        if (meta.kraft != KRAFT_TARGET) {
            kraft_errors++;
        }
        last_active = meta.active_syms;
        last_min_len = meta.min_len;
        last_max_len = meta.max_len;
    }

    h = fnv_i64(h, (int64_t)total_rounds);
    h = fnv_i64(h, total_raw_bytes);
    h = fnv_i64(h, total_bits_sum);
    h = fnv_i64(h, total_enc_bytes);
    h = fnv_i64(h, total_mismatches);

    int64_t ratio_permille = (total_enc_bytes * PERMILLE_SCALE) / total_raw_bytes;
    int ok = total_mismatches == 0
        && bit_errors == 0
        && kraft_errors == 0
        && total_bits_sum > 0
        && total_bits_sum < total_raw_bytes * 8;

    printf(
        "w97_huffman_canon scale=%d rounds=%d corpus_bytes=%lld active_syms=%d"
        " min_len=%d max_len=%d total_bits=%lld enc_bytes=%lld ratio_permille=%lld"
        " mismatches=%lld ok=%d fnv1a=%016llx\n",
        scale,
        total_rounds,
        (long long)total_raw_bytes,
        last_active,
        last_min_len,
        last_max_len,
        (long long)total_bits_sum,
        (long long)total_enc_bytes,
        (long long)ratio_permille,
        (long long)total_mismatches,
        ok ? 1 : 0,
        (unsigned long long)h
    );

    free(corpus);
    free(enc_buf);
    free(dec_buf);
    free(lut);
    return ok ? 0 : 1;
}
