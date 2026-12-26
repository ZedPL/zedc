/*
 * Deterministic Canonical Huffman Tree Build + Bitstream Encode/Decode Round-Trip Benchmark
 * Strict C99 reference implementation for C99-vs-Zed parity (`comp_huffman_canonical`).
 *
 * Stages per 64 KiB structured payload block:
 *   1. 256-symbol frequency histogram.
 *   2. Deterministic binary min-heap Huffman tree construction + leaf depth computation.
 *   3. Kraft-budget length-limiting to MAX_BITS = 12 with exact Kraft sum = 4096.
 *   4. Canonical MSB-first codebook assignment + 128-byte 4-bit-packed header serialization.
 *   5. 64 KiB MSB-first bitstream encoding + independent header unpack + 4096-entry
 *      single-lookup table-driven decoding + byte-for-byte FNV-1a 64-bit verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 4,
    PAYLOAD_SIZE = 65536,
    RECORD_SIZE = 64,
    ALPHA = 256,
    MAX_NODES = 512,
    MAX_BITS = 12,
    LUT_SIZE = 4096,
    LUT_MASK = 4095,
    HDR_BYTES = 128,
    MAX_COMP_BYTES = 98304,
    MAX_SCALE = 1000000
};

static const uint64_t FNV_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV_PRIME = 0x00000100000001b3ULL;

static uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static uint32_t lcg_next(uint32_t s) {
    return s * 1664525U + 1013904223U;
}

/*
 * Generate a deterministic 64 KiB structured payload with skewed symbol frequencies.
 * Block mode `blk % 4 == 3` uses a steep geometric distribution to guarantee that
 * unconstrained Huffman tree depths exceed MAX_BITS = 12, exercising length-limiting.
 */
static void gen_payload(int blk, uint8_t *out) {
    uint32_t st = ((uint32_t)blk * 2654435761U) ^ 0x9e3779b9U;
    int mode = blk & 3;
    if (mode == 3) {
        for (int i = 0; i < PAYLOAD_SIZE; i++) {
            st = lcg_next(st);
            uint32_t r = (st >> 16) & 65535U;
            int sym;
            if (r < 32768U) {
                sym = 32;
            } else if (r < 49152U) {
                sym = 101;
            } else if (r < 57344U) {
                sym = 116;
            } else if (r < 61440U) {
                sym = 97;
            } else if (r < 63488U) {
                sym = 111;
            } else if (r < 64512U) {
                sym = 110;
            } else if (r < 65024U) {
                sym = 105;
            } else if (r < 65280U) {
                sym = 115;
            } else if (r < 65408U) {
                sym = 114;
            } else if (r < 65472U) {
                sym = 104;
            } else if (r < 65504U) {
                sym = 108;
            } else if (r < 65520U) {
                sym = 100;
            } else {
                sym = (int)((st >> 8) & 255U);
            }
            out[i] = (uint8_t)sym;
        }
        return;
    }

    int num_rec = PAYLOAD_SIZE / RECORD_SIZE;
    for (int r = 0; r < num_rec; r++) {
        int base = r * RECORD_SIZE;
        st = lcg_next(st);
        out[base + 0] = (uint8_t)(0x40 + (mode * 4) + (r & 3));
        out[base + 1] = (uint8_t)((r >> 2) & 31);
        out[base + 2] = (uint8_t)(64 + ((st >> 24) & 15));
        out[base + 3] = (uint8_t)(48 + ((st >> 20) & 7));

        for (int j = 4; j < 28; j++) {
            st = lcg_next(st);
            uint32_t v = (st >> 16) & 63U;
            if (v < 36U) {
                out[base + j] = (uint8_t)(97 + (v % 12U));
            } else if (v < 52U) {
                out[base + j] = (uint8_t)(48 + (v - 36U) % 10U);
            } else if (v < 60U) {
                out[base + j] = (uint8_t)95;
            } else {
                out[base + j] = (uint8_t)32;
            }
        }

        for (int j = 28; j < 48; j++) {
            st = lcg_next(st);
            int d = (int)((st >> 18) & 15U) - 8;
            out[base + j] = (uint8_t)(128 + d);
        }

        for (int j = 48; j < 56; j++) {
            out[base + j] = (uint8_t)((j & 1) == 0 ? 0 : 32);
        }

        for (int j = 56; j < RECORD_SIZE; j++) {
            st = lcg_next(st);
            out[base + j] = (uint8_t)((st >> 16) & 255U);
        }
    }
}

static void heap_push(int64_t *heap_key, int *heap_id, int *hsz, int64_t key, int id) {
    int idx = *hsz;
    *hsz = idx + 1;
    heap_key[idx] = key;
    heap_id[idx] = id;
    while (idx > 0) {
        int par = (idx - 1) >> 1;
        if (heap_key[par] <= heap_key[idx]) {
            break;
        }
        int64_t tk = heap_key[par];
        int ti = heap_id[par];
        heap_key[par] = heap_key[idx];
        heap_id[par] = heap_id[idx];
        heap_key[idx] = tk;
        heap_id[idx] = ti;
        idx = par;
    }
}

static int heap_pop(int64_t *heap_key, int *heap_id, int *hsz) {
    int top = heap_id[0];
    int n = *hsz - 1;
    *hsz = n;
    if (n > 0) {
        heap_key[0] = heap_key[n];
        heap_id[0] = heap_id[n];
        int idx = 0;
        for (;;) {
            int l = (idx << 1) + 1;
            int r = l + 1;
            int sm = idx;
            if (l < n && heap_key[l] < heap_key[sm]) {
                sm = l;
            }
            if (r < n && heap_key[r] < heap_key[sm]) {
                sm = r;
            }
            if (sm == idx) {
                break;
            }
            int64_t tk = heap_key[idx];
            int ti = heap_id[idx];
            heap_key[idx] = heap_key[sm];
            heap_id[idx] = heap_id[sm];
            heap_key[sm] = tk;
            heap_id[sm] = ti;
            idx = sm;
        }
    }
    return top;
}

/*
 * Build Huffman tree with deterministic min-heap and enforce MAX_BITS = 12 length limit
 * with exact Kraft sum = 4096. Returns 1 if length-limiting was triggered, else 0.
 */
static int build_code_lengths(const int *hist, int *lengths) {
    int64_t heap_key[MAX_NODES];
    int heap_id[MAX_NODES];
    int node_freq[MAX_NODES];
    int node_parent[MAX_NODES];
    int node_sym[MAX_NODES];
    int node_depth[MAX_NODES];
    int active_syms[ALPHA];

    for (int s = 0; s < ALPHA; s++) {
        lengths[s] = 0;
    }

    int n_active = 0;
    int hsz = 0;
    for (int s = 0; s < ALPHA; s++) {
        if (hist[s] > 0) {
            int id = n_active;
            active_syms[n_active] = s;
            node_freq[id] = hist[s];
            node_parent[id] = -1;
            node_sym[id] = s;
            heap_push(heap_key, heap_id, &hsz, ((int64_t)hist[s] << 10) + (int64_t)id, id);
            n_active++;
        }
    }

    if (n_active == 0) {
        return 0;
    }
    if (n_active == 1) {
        lengths[active_syms[0]] = 1;
        return 0;
    }

    int next_id = n_active;
    while (hsz > 1) {
        int a = heap_pop(heap_key, heap_id, &hsz);
        int b = heap_pop(heap_key, heap_id, &hsz);
        int p = next_id++;
        int f = node_freq[a] + node_freq[b];
        node_freq[p] = f;
        node_parent[p] = -1;
        node_sym[p] = -1;
        node_parent[a] = p;
        node_parent[b] = p;
        heap_push(heap_key, heap_id, &hsz, ((int64_t)f << 10) + (int64_t)p, p);
    }

    for (int i = next_id - 1; i >= 0; i--) {
        int par = node_parent[i];
        node_depth[i] = (par < 0) ? 0 : (node_depth[par] + 1);
    }

    int clamped = 0;
    for (int i = 0; i < n_active; i++) {
        int d = node_depth[i];
        if (d > MAX_BITS) {
            d = MAX_BITS;
            clamped = 1;
        }
        lengths[node_sym[i]] = d;
    }

    if (!clamped) {
        return 0;
    }

    /* Sort active_syms ascending by (freq, sym) via deterministic insertion sort. */
    for (int i = 1; i < n_active; i++) {
        int sym = active_syms[i];
        int f = hist[sym];
        int j = i - 1;
        while (j >= 0 && (hist[active_syms[j]] > f ||
                          (hist[active_syms[j]] == f && active_syms[j] > sym))) {
            active_syms[j + 1] = active_syms[j];
            j--;
        }
        active_syms[j + 1] = sym;
    }

    int kraft = 0;
    for (int i = 0; i < n_active; i++) {
        kraft += 1 << (MAX_BITS - lengths[active_syms[i]]);
    }

    while (kraft > LUT_SIZE) {
        for (int i = 0; i < n_active; i++) {
            int s = active_syms[i];
            if (lengths[s] < MAX_BITS) {
                kraft -= 1 << (MAX_BITS - lengths[s] - 1);
                lengths[s]++;
                break;
            }
        }
    }

    while (kraft < LUT_SIZE) {
        for (int i = n_active - 1; i >= 0; i--) {
            int s = active_syms[i];
            if (lengths[s] > 1) {
                int delta = 1 << (MAX_BITS - lengths[s]);
                if (kraft + delta <= LUT_SIZE) {
                    kraft += delta;
                    lengths[s]--;
                    break;
                }
            }
        }
    }

    return 1;
}

static void assign_canonical_codes(const int *lengths, int *codes) {
    int bl_count[MAX_BITS + 1];
    int next_code[MAX_BITS + 1];
    for (int b = 0; b <= MAX_BITS; b++) {
        bl_count[b] = 0;
        next_code[b] = 0;
    }
    for (int s = 0; s < ALPHA; s++) {
        int l = lengths[s];
        if (l > 0) {
            bl_count[l]++;
        }
        codes[s] = 0;
    }
    int c = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        c = (c + bl_count[b - 1]) << 1;
        next_code[b] = c;
    }
    for (int s = 0; s < ALPHA; s++) {
        int l = lengths[s];
        if (l > 0) {
            codes[s] = next_code[l];
            next_code[l]++;
        }
    }
}

static void pack_header(const int *lengths, uint8_t *hdr) {
    for (int i = 0; i < HDR_BYTES; i++) {
        int lo = lengths[i * 2] & 15;
        int hi = lengths[i * 2 + 1] & 15;
        hdr[i] = (uint8_t)(lo | (hi << 4));
    }
}

static void unpack_header(const uint8_t *hdr, int *lengths) {
    for (int i = 0; i < HDR_BYTES; i++) {
        int b = (int)hdr[i];
        lengths[i * 2] = b & 15;
        lengths[i * 2 + 1] = (b >> 4) & 15;
    }
}

static int build_decode_lut(const int *lengths, const int *codes, int *lut) {
    for (int i = 0; i < LUT_SIZE; i++) {
        lut[i] = 0;
    }
    int filled = 0;
    for (int s = 0; s < ALPHA; s++) {
        int l = lengths[s];
        if (l > 0) {
            int shift = MAX_BITS - l;
            int base = codes[s] << shift;
            int span = 1 << shift;
            int entry = (s << 4) | l;
            for (int k = 0; k < span; k++) {
                lut[base + k] = entry;
            }
            filled += span;
        }
    }
    return filled;
}

static int encode_block(const uint8_t *raw, const int *lengths, const int *codes,
                        uint8_t *comp, int64_t *out_bits) {
    int pos = 0;
    int acc = 0;
    int cnt = 0;
    int64_t total_bits = 0;

    for (int i = 0; i < PAYLOAD_SIZE; i++) {
        int s = (int)raw[i];
        int l = lengths[s];
        acc = (acc << l) | codes[s];
        cnt += l;
        total_bits += (int64_t)l;
        while (cnt >= 8) {
            cnt -= 8;
            comp[pos++] = (uint8_t)((acc >> cnt) & 255);
            acc &= (1 << cnt) - 1;
        }
    }
    if (cnt > 0) {
        comp[pos++] = (uint8_t)((acc << (8 - cnt)) & 255);
    }
    *out_bits = total_bits;
    return pos;
}

static int decode_block(const uint8_t *hdr, const uint8_t *comp, int comp_len, uint8_t *dec) {
    int lengths[ALPHA];
    int codes[ALPHA];
    int lut[LUT_SIZE];
    unpack_header(hdr, lengths);
    assign_canonical_codes(lengths, codes);
    int filled = build_decode_lut(lengths, codes, lut);

    int bpos = 0;
    int acc = 0;
    int cnt = 0;
    for (int i = 0; i < PAYLOAD_SIZE; i++) {
        while (cnt < MAX_BITS) {
            int byte_v = (bpos < comp_len) ? (int)comp[bpos++] : 0;
            acc = (acc << 8) | byte_v;
            cnt += 8;
        }
        int idx = (acc >> (cnt - MAX_BITS)) & LUT_MASK;
        int entry = lut[idx];
        int nb = entry & 15;
        dec[i] = (uint8_t)(entry >> 4);
        cnt -= nb;
        acc &= (1 << cnt) - 1;
    }
    return (filled == LUT_SIZE) ? 1 : 0;
}

static int parse_scale(int argc, char **argv) {
    int sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            long v = strtol(argv[i + 1], NULL, 10);
            if (v < 1) {
                sc = 1;
            } else if (v > MAX_SCALE) {
                sc = MAX_SCALE;
            } else {
                sc = (int)v;
            }
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int num_blocks = BASE_BLOCKS * scale;

    uint8_t *raw = (uint8_t *)malloc((size_t)PAYLOAD_SIZE);
    uint8_t *comp = (uint8_t *)malloc((size_t)MAX_COMP_BYTES);
    uint8_t *dec = (uint8_t *)malloc((size_t)PAYLOAD_SIZE);
    uint8_t hdr[HDR_BYTES];
    int hist[ALPHA];
    int lengths[ALPHA];
    int codes[ALPHA];
    if (!raw || !comp || !dec) {
        free(raw);
        free(comp);
        free(dec);
        return 1;
    }

    uint64_t raw_fnv = FNV_OFFSET;
    uint64_t comp_fnv = FNV_OFFSET;
    uint64_t dec_fnv = FNV_OFFSET;
    int64_t total_comp_bytes = 0;
    int64_t total_comp_bits = 0;
    int blocks_ok = 0;
    int kraft_ok = 0;
    int clamped_blocks = 0;
    int64_t mismatches = 0;

    for (int blk = 0; blk < num_blocks; blk++) {
        gen_payload(blk, raw);
        for (int s = 0; s < ALPHA; s++) {
            hist[s] = 0;
        }
        for (int i = 0; i < PAYLOAD_SIZE; i++) {
            uint8_t b = raw[i];
            raw_fnv = fnv_byte(raw_fnv, b);
            hist[b]++;
        }

        clamped_blocks += build_code_lengths(hist, lengths);
        assign_canonical_codes(lengths, codes);
        pack_header(lengths, hdr);

        int64_t block_bits = 0;
        int comp_len = encode_block(raw, lengths, codes, comp, &block_bits);

        for (int i = 0; i < HDR_BYTES; i++) {
            comp_fnv = fnv_byte(comp_fnv, hdr[i]);
        }
        for (int i = 0; i < comp_len; i++) {
            comp_fnv = fnv_byte(comp_fnv, comp[i]);
        }

        int k_ok = decode_block(hdr, comp, comp_len, dec);
        kraft_ok += k_ok;

        int blk_ok = 1;
        for (int i = 0; i < PAYLOAD_SIZE; i++) {
            dec_fnv = fnv_byte(dec_fnv, dec[i]);
            if (dec[i] != raw[i]) {
                mismatches++;
                blk_ok = 0;
            }
        }
        blocks_ok += blk_ok;
        total_comp_bytes += (int64_t)(HDR_BYTES + comp_len);
        total_comp_bits += block_bits;
    }

    int rt_ok = (blocks_ok == num_blocks && kraft_ok == num_blocks && mismatches == 0 &&
                 raw_fnv == dec_fnv)
                    ? 1
                    : 0;

    printf("comp_huffman_canonical scale=%d blocks=%d payload_bytes=%lld comp_bytes=%lld "
           "comp_bits=%lld max_bits=%d clamped_blocks=%d blocks_ok=%d kraft_ok=%d "
           "roundtrip_ok=%d mismatches=%lld raw_fnv64=%016llx comp_fnv64=%016llx "
           "dec_fnv64=%016llx\n",
           scale, num_blocks, (long long)num_blocks * (long long)PAYLOAD_SIZE,
           (long long)total_comp_bytes, (long long)total_comp_bits, MAX_BITS, clamped_blocks,
           blocks_ok, kraft_ok, rt_ok, (long long)mismatches,
           (unsigned long long)raw_fnv, (unsigned long long)comp_fnv,
           (unsigned long long)dec_fnv);

    free(raw);
    free(comp);
    free(dec);
    return rt_ok == 1 ? 0 : 1;
}
