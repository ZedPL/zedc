/*
 * Burrows-Wheeler Transform (BWT) + Move-To-Front (MTF) + Canonical Huffman
 * Round-Trip Codec Benchmark (C99 Reference).
 *
 * Encodes and decodes N * 4 deterministic 4096-byte structured text blocks
 * (1x: N=1 -> 4 blocks, 8x: N=8 -> 32 blocks), verifying exact byte-for-byte
 * round-trip parity, compressed bit count, and FNV-1a 32-bit digests.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_LEN = 4096,
    BLOCK_MASK = 4095,
    BLOCKS_PER_SCALE = 4,
    ALPHA_SIZE = 256,
    MAX_CODE_BITS = 12,
    LUT_SIZE = 4096,
    LUT_MASK = 4095,
    COMP_CAP = 8192
};

static const uint32_t FNV32_OFFSET = 2166136261u;
static const uint32_t FNV32_PRIME = 16777619u;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MOD = 2147483647LL;

static inline uint32_t fnv1a_byte(uint32_t h, uint32_t b) {
    return (h ^ (b & 0xFFu)) * FNV32_PRIME;
}

static uint32_t fnv1a_slice(uint32_t h, const int *buf, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv1a_byte(h, (uint32_t)buf[i]);
    }
    return h;
}

static const char *phrase_at(int p) {
    switch (p) {
        case 0: return "{\"svc\":\"bwt-codec\",\"lvl\":\"INFO\",\"block\":";
        case 1: return "  record { stream=0x4257, mtf=on, huff_max=12, seq=";
        case 2: return "  metrics: ratio_pct=28, latency_us=142, shard=us-west-";
        default: return "  event: type=FLUSH, status=OK, verify=EXACT, crc=0x";
    }
}

static void generate_block(int *buf, int block_id) {
    int64_t seed = 2463534242LL + (int64_t)block_id * 104729LL;
    int pos = 0;
    while (pos < BLOCK_LEN) {
        seed = (seed * LCG_MUL + LCG_INC) % LCG_MOD;
        const char *ph = phrase_at((int)(seed % 4));
        for (int j = 0; ph[j] != '\0' && pos < BLOCK_LEN; j++) {
            buf[pos++] = (unsigned char)ph[j];
        }
        seed = (seed * LCG_MUL + LCG_INC) % LCG_MOD;
        int n_tail = 3 + (int)(seed % 6);
        int is_num = (int)(seed % 3) != 0;
        for (int k = 0; k < n_tail && pos < BLOCK_LEN; k++) {
            seed = (seed * LCG_MUL + LCG_INC) % LCG_MOD;
            buf[pos++] = is_num ? (48 + (int)(seed % 10)) : 32;
        }
        if (pos < BLOCK_LEN) {
            buf[pos++] = 10;
        }
    }
}

static int bwt_forward(const int *buf, int *sa, int *p2, int *rk, int *rkn, int *cnt, int *bwt) {
    for (int i = 0; i < ALPHA_SIZE; i++) {
        cnt[i] = 0;
    }
    for (int i = 0; i < BLOCK_LEN; i++) {
        cnt[buf[i]]++;
    }
    for (int i = 1; i < ALPHA_SIZE; i++) {
        cnt[i] += cnt[i - 1];
    }
    for (int i = BLOCK_LEN - 1; i >= 0; i--) {
        int b = buf[i];
        cnt[b]--;
        sa[cnt[b]] = i;
    }
    rk[sa[0]] = 0;
    int classes = 1;
    for (int i = 1; i < BLOCK_LEN; i++) {
        if (buf[sa[i]] != buf[sa[i - 1]]) {
            classes++;
        }
        rk[sa[i]] = classes - 1;
    }
    for (int step = 1; step < BLOCK_LEN && classes < BLOCK_LEN; step <<= 1) {
        for (int i = 0; i < BLOCK_LEN; i++) {
            p2[i] = (sa[i] - step + BLOCK_LEN) & BLOCK_MASK;
        }
        for (int i = 0; i < classes; i++) {
            cnt[i] = 0;
        }
        for (int i = 0; i < BLOCK_LEN; i++) {
            cnt[rk[p2[i]]]++;
        }
        for (int i = 1; i < classes; i++) {
            cnt[i] += cnt[i - 1];
        }
        for (int i = BLOCK_LEN - 1; i >= 0; i--) {
            int v = p2[i];
            int r = rk[v];
            cnt[r]--;
            sa[cnt[r]] = v;
        }
        rkn[sa[0]] = 0;
        classes = 1;
        for (int i = 1; i < BLOCK_LEN; i++) {
            int cur = sa[i];
            int prev = sa[i - 1];
            int cur2 = (cur + step) & BLOCK_MASK;
            int prev2 = (prev + step) & BLOCK_MASK;
            if (rk[cur] != rk[prev] || rk[cur2] != rk[prev2]) {
                classes++;
            }
            rkn[cur] = classes - 1;
        }
        int *tmp = rk;
        rk = rkn;
        rkn = tmp;
    }
    int primary = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        int pos = sa[i];
        if (pos == 0) {
            primary = i;
        }
        bwt[i] = buf[(pos + BLOCK_MASK) & BLOCK_MASK];
    }
    return primary;
}

static void bwt_inverse(const int *bwt, int primary, int *cnt, int *lf, int *out) {
    for (int i = 0; i < ALPHA_SIZE; i++) {
        cnt[i] = 0;
    }
    for (int i = 0; i < BLOCK_LEN; i++) {
        cnt[bwt[i]]++;
    }
    int sum = 0;
    for (int i = 0; i < ALPHA_SIZE; i++) {
        int c = cnt[i];
        cnt[i] = sum;
        sum += c;
    }
    for (int i = 0; i < BLOCK_LEN; i++) {
        int b = bwt[i];
        int p = cnt[b];
        lf[i] = p;
        cnt[b] = p + 1;
    }
    int idx = primary;
    for (int k = BLOCK_LEN - 1; k >= 0; k--) {
        out[k] = bwt[idx];
        idx = lf[idx];
    }
}

static void mtf_codec(const int *inp, int *out, int encode) {
    int tbl[ALPHA_SIZE];
    for (int i = 0; i < ALPHA_SIZE; i++) {
        tbl[i] = i;
    }
    for (int i = 0; i < BLOCK_LEN; i++) {
        int pos;
        int b;
        if (encode) {
            b = inp[i];
            pos = 0;
            while (pos < ALPHA_SIZE - 1 && tbl[pos] != b) {
                pos++;
            }
            out[i] = pos;
        } else {
            pos = inp[i];
            b = tbl[pos];
            out[i] = b;
        }
        for (int k = pos; k > 0; k--) {
            tbl[k] = tbl[k - 1];
        }
        tbl[0] = b;
    }
}

static void build_huff_lengths(const int *mtf, int *lens) {
    int freq[ALPHA_SIZE];
    for (int i = 0; i < ALPHA_SIZE; i++) {
        freq[i] = 0;
        lens[i] = 0;
    }
    for (int i = 0; i < BLOCK_LEN; i++) {
        freq[mtf[i]]++;
    }
    int kv[ALPHA_SIZE];
    int m = 0;
    for (int s = 0; s < ALPHA_SIZE; s++) {
        if (freq[s] > 0) {
            kv[m++] = (freq[s] << 8) | s;
        }
    }
    for (int i = 1; i < m; i++) {
        int cur = kv[i];
        int j = i - 1;
        while (j >= 0 && kv[j] > cur) {
            kv[j + 1] = kv[j];
            j--;
        }
        kv[j + 1] = cur;
    }
    if (m == 1) {
        lens[kv[0] & 255] = 1;
        return;
    }
    int nw[ALPHA_SIZE];
    int par[ALPHA_SIZE * 2];
    int dep[ALPHA_SIZE * 2];
    for (int i = 0; i < 2 * m; i++) {
        par[i] = -1;
        dep[i] = 0;
    }
    int qi = 0;
    int qj = 0;
    for (int k = 0; k < m - 1; k++) {
        int n1, w1;
        if (qi < m && (qj >= k || (kv[qi] >> 8) <= nw[qj])) {
            n1 = qi;
            w1 = kv[qi++] >> 8;
        } else {
            n1 = m + qj;
            w1 = nw[qj++];
        }
        int n2, w2;
        if (qi < m && (qj >= k || (kv[qi] >> 8) <= nw[qj])) {
            n2 = qi;
            w2 = kv[qi++] >> 8;
        } else {
            n2 = m + qj;
            w2 = nw[qj++];
        }
        nw[k] = w1 + w2;
        par[n1] = m + k;
        par[n2] = m + k;
    }
    for (int u = 2 * m - 3; u >= 0; u--) {
        dep[u] = dep[par[u]] + 1;
    }
    int kraft = 0;
    for (int t = 0; t < m; t++) {
        int d = dep[t] > MAX_CODE_BITS ? MAX_CODE_BITS : dep[t];
        lens[kv[t] & 255] = d;
        kraft += 1 << (MAX_CODE_BITS - d);
    }
    while (kraft > LUT_SIZE) {
        int best_s = -1;
        int best_l = -1;
        int best_f = 2147483647;
        for (int s = 0; s < ALPHA_SIZE; s++) {
            int l = lens[s];
            int f = freq[s];
            if (l > 0 && l < MAX_CODE_BITS && (l > best_l || (l == best_l && f < best_f))) {
                best_l = l;
                best_f = f;
                best_s = s;
            }
        }
        if (best_s < 0) {
            break;
        }
        lens[best_s] = best_l + 1;
        kraft -= 1 << (MAX_CODE_BITS - 1 - best_l);
    }
}

static void build_canonical_tables(const int *lens, int *codes, int *lut) {
    int bl_cnt[MAX_CODE_BITS + 1];
    int next_code[MAX_CODE_BITS + 1];
    for (int i = 0; i <= MAX_CODE_BITS; i++) {
        bl_cnt[i] = 0;
        next_code[i] = 0;
    }
    for (int s = 0; s < ALPHA_SIZE; s++) {
        codes[s] = 0;
        if (lens[s] > 0) {
            bl_cnt[lens[s]]++;
        }
    }
    int code = 0;
    for (int b = 1; b <= MAX_CODE_BITS; b++) {
        code = (code + bl_cnt[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int i = 0; i < LUT_SIZE; i++) {
        lut[i] = 0;
    }
    for (int s = 0; s < ALPHA_SIZE; s++) {
        int l = lens[s];
        if (l > 0) {
            int c = next_code[l]++;
            codes[s] = c;
            int fill = 1 << (MAX_CODE_BITS - l);
            int base = c << (MAX_CODE_BITS - l);
            int entry = (s << 4) | l;
            for (int k = 0; k < fill; k++) {
                lut[base + k] = entry;
            }
        }
    }
}

static void huff_encode(const int *mtf, const int *lens, const int *codes,
                        int *comp, int *out_bytes, int *out_bits) {
    int acc = 0;
    int nbits = 0;
    int total_bits = 0;
    int out_pos = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        int sym = mtf[i];
        int l = lens[sym];
        int c = codes[sym];
        acc = (acc << l) | c;
        nbits += l;
        total_bits += l;
        while (nbits >= 8) {
            nbits -= 8;
            comp[out_pos++] = (acc >> nbits) & 255;
            acc &= (1 << nbits) - 1;
        }
    }
    if (nbits > 0) {
        comp[out_pos++] = (acc << (8 - nbits)) & 255;
    }
    *out_bytes = out_pos;
    *out_bits = total_bits;
}

static void huff_decode(const int *comp, int comp_bytes, const int *lut, int *mtf_rec) {
    int acc = 0;
    int nbits = 0;
    int pos = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        while (nbits < MAX_CODE_BITS) {
            int b = (pos < comp_bytes) ? comp[pos++] : 0;
            acc = (acc << 8) | b;
            nbits += 8;
        }
        int peek = (acc >> (nbits - MAX_CODE_BITS)) & LUT_MASK;
        int entry = lut[peek];
        int l = entry & 15;
        int sym = entry >> 4;
        mtf_rec[i] = sym;
        nbits -= l;
        acc &= (1 << nbits) - 1;
    }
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

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_blocks = scale * BLOCKS_PER_SCALE;

    int *orig = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *sa = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *p2 = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *rk = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *rkn = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *cnt = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *bwt = (int *)malloc(BLOCK_LEN * sizeof(int));
    int *comp = (int *)malloc(COMP_CAP * sizeof(int));
    int lens[ALPHA_SIZE];
    int codes[ALPHA_SIZE];
    if (!orig || !sa || !p2 || !rk || !rkn || !cnt || !bwt || !comp) {
        return 1;
    }

    int64_t total_bits = 0;
    int64_t total_bytes = 0;
    int64_t mismatches = 0;
    uint32_t orig_hash = FNV32_OFFSET;
    uint32_t comp_hash = FNV32_OFFSET;

    for (int blk = 0; blk < total_blocks; blk++) {
        generate_block(orig, blk);
        int primary = bwt_forward(orig, sa, p2, rk, rkn, cnt, bwt);
        mtf_codec(bwt, p2, 1);
        build_huff_lengths(p2, lens);
        build_canonical_tables(lens, codes, rkn);
        int c_bytes = 0;
        int c_bits = 0;
        huff_encode(p2, lens, codes, comp, &c_bytes, &c_bits);
        huff_decode(comp, c_bytes, rkn, rk);
        mtf_codec(rk, p2, 0);
        bwt_inverse(p2, primary, cnt, sa, rkn);

        for (int i = 0; i < BLOCK_LEN; i++) {
            if (orig[i] != rkn[i]) {
                mismatches++;
            }
        }
        total_bits += (int64_t)c_bits;
        total_bytes += (int64_t)c_bytes;
        orig_hash = fnv1a_slice(orig_hash, orig, BLOCK_LEN);
        comp_hash = fnv1a_byte(comp_hash, (uint32_t)(primary & 255));
        comp_hash = fnv1a_byte(comp_hash, (uint32_t)((primary >> 8) & 255));
        comp_hash = fnv1a_slice(comp_hash, comp, c_bytes);
    }

    printf("bwt_huffman scale=%d blocks=%d block_len=%d raw_bytes=%lld\n",
           scale, total_blocks, BLOCK_LEN, (long long)total_blocks * (long long)BLOCK_LEN);
    printf("result comp_bits=%lld comp_bytes=%lld mismatches=%lld orig_fnv1a=%u comp_fnv1a=%u\n",
           (long long)total_bits,
           (long long)total_bytes,
           (long long)mismatches,
           orig_hash,
           comp_hash);

    free(orig);
    free(sa);
    free(p2);
    free(rk);
    free(rkn);
    free(cnt);
    free(bwt);
    free(comp);
    return mismatches == 0 ? 0 : 1;
}
