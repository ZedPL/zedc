#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    BLOCK_LEN = 32768,
    MAX_BITS = 12,
    LUT_SIZE = 4096,
    NUM_CTX = 16,
    RC_INC = 8,
    RC_MAX_TOT = 16384
};

static const uint32_t RC_TOP = 16777216u;
static const uint32_t RC_BOT = 65536u;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static uint32_t fnv1a_update(uint32_t h, const uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; i++) {
        h ^= (uint32_t)buf[i];
        h *= 16777619u;
    }
    return h;
}

static void generate_block(uint8_t *out, size_t n, int block_id) {
    static const char *phrases[8] = {
        "{\"svc\":\"ingest\",\"lvl\":\"INFO\",\"lat_us\":",
        "    frame_hdr { magic=0x5A45, flags=0, seq=",
        "    entropy_blk: huff_bits=12, order1_rc=on, id=",
        "    if (range < 65536) { renorm_carryless(); }\n",
        "    struct CodecStats { raw: int, enc: int }\n",
        "    loop i { while i < len; acc' = acc + x; }\n",
        "    status=OK region=us-west-2 shard=00",
        "    checksum=fnv1a32 verified=true pad=0000\n"
    };
    int64_t seed = 2463534242LL + (int64_t)block_id * 104729LL;
    size_t pos = 0;
    while (pos < n) {
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        const char *p = phrases[seed % 8];
        size_t plen = strlen(p);
        for (size_t j = 0; j < plen && pos < n; j++) {
            out[pos++] = (uint8_t)p[j];
        }
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t mode = seed % 10;
        if (mode < 5) {
            int64_t digits = 3 + (seed % 6);
            for (int64_t k = 0; k < digits && pos < n; k++) {
                seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
                out[pos++] = (uint8_t)(48 + (seed % 10));
            }
        } else if (mode < 8) {
            int64_t run = 2 + (seed % 7);
            for (int64_t k = 0; k < run && pos < n; k++) {
                out[pos++] = (uint8_t)32;
            }
        } else {
            seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
            out[pos++] = (uint8_t)(128 + (seed % 64));
        }
        if (pos < n) {
            out[pos++] = (uint8_t)'\n';
        }
    }
}

static void build_huff_lengths(const int *freq, int *lens) {
    int syms[256];
    int w[256];
    int m = 0;
    for (int s = 0; s < 256; s++) {
        lens[s] = 0;
        if (freq[s] > 0) {
            syms[m] = s;
            w[m] = freq[s];
            m++;
        }
    }
    if (m == 0) return;
    if (m == 1) {
        lens[syms[0]] = 1;
        return;
    }
    /* Insertion sort by (weight, sym) ascending */
    for (int i = 1; i < m; i++) {
        int ks = syms[i];
        int kw = w[i];
        int j = i - 1;
        while (j >= 0 && (w[j] > kw || (w[j] == kw && syms[j] > ks))) {
            syms[j + 1] = syms[j];
            w[j + 1] = w[j];
            j--;
        }
        syms[j + 1] = ks;
        w[j + 1] = kw;
    }
    int nw[256];
    int parent[512];
    int depth[512];
    for (int i = 0; i < 2 * m; i++) {
        parent[i] = -1;
        depth[i] = 0;
    }
    int qi = 0;
    int qj = 0;
    for (int k = 0; k < m - 1; k++) {
        int n1, w1, n2, w2;
        if (qi < m && (qj >= k || w[qi] <= nw[qj])) {
            n1 = qi;
            w1 = w[qi++];
        } else {
            n1 = m + qj;
            w1 = nw[qj++];
        }
        if (qi < m && (qj >= k || w[qi] <= nw[qj])) {
            n2 = qi;
            w2 = w[qi++];
        } else {
            n2 = m + qj;
            w2 = nw[qj++];
        }
        nw[k] = w1 + w2;
        parent[n1] = m + k;
        parent[n2] = m + k;
    }
    for (int u = 2 * m - 3; u >= 0; u--) {
        depth[u] = depth[parent[u]] + 1;
    }
    int kraft = 0;
    for (int t = 0; t < m; t++) {
        int d = depth[t];
        if (d > MAX_BITS) d = MAX_BITS;
        lens[syms[t]] = d;
        kraft += (1 << (MAX_BITS - d));
    }
    /* Length-limit Kraft repair: increment deepest symbol with len < MAX_BITS */
    while (kraft > LUT_SIZE) {
        int best_s = -1;
        int best_l = -1;
        int best_f = 2147483647;
        for (int s = 0; s < 256; s++) {
            int l = lens[s];
            if (l > 0 && l < MAX_BITS) {
                if (l > best_l || (l == best_l && freq[s] < best_f)) {
                    best_l = l;
                    best_f = freq[s];
                    best_s = s;
                }
            }
        }
        if (best_s < 0) break;
        lens[best_s] = best_l + 1;
        kraft -= (1 << (MAX_BITS - best_l - 1));
    }
}

static void build_canonical_tables(const int *lens, int *codes, int *lut) {
    int bl_count[MAX_BITS + 1];
    int next_code[MAX_BITS + 1];
    for (int b = 0; b <= MAX_BITS; b++) {
        bl_count[b] = 0;
        next_code[b] = 0;
    }
    for (int s = 0; s < 256; s++) {
        codes[s] = 0;
        if (lens[s] > 0) bl_count[lens[s]]++;
    }
    int code = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int i = 0; i < LUT_SIZE; i++) lut[i] = 0;
    for (int s = 0; s < 256; s++) {
        int l = lens[s];
        if (l > 0) {
            int c = next_code[l]++;
            codes[s] = c;
            int shift = MAX_BITS - l;
            int prefix = c << shift;
            int span = 1 << shift;
            int entry = (s << 8) | l;
            for (int k = 0; k < span; k++) {
                lut[prefix + k] = entry;
            }
        }
    }
}

static size_t huff_encode(const uint8_t *in, size_t n, const int *lens, const int *codes,
                          uint8_t *out) {
    uint64_t acc = 0;
    int nbits = 0;
    size_t out_len = 0;
    for (size_t i = 0; i < n; i++) {
        int s = (int)in[i];
        int l = lens[s];
        acc = (acc << l) | (uint64_t)codes[s];
        nbits += l;
        while (nbits >= 8) {
            nbits -= 8;
            out[out_len++] = (uint8_t)((acc >> nbits) & 255u);
            acc &= ((uint64_t)1 << nbits) - 1u;
        }
    }
    if (nbits > 0) {
        out[out_len++] = (uint8_t)((acc << (8 - nbits)) & 255u);
    }
    out[out_len++] = 0u;
    out[out_len++] = 0u;
    return out_len;
}

static void huff_decode(const uint8_t *comp, size_t clen, const int *lut, uint8_t *out, size_t n) {
    uint64_t acc = 0;
    int nbits = 0;
    size_t pos = 0;
    for (size_t i = 0; i < n; i++) {
        while (nbits < MAX_BITS) {
            uint64_t b = (pos < clen) ? (uint64_t)comp[pos++] : 0u;
            acc = (acc << 8) | b;
            nbits += 8;
        }
        int idx = (int)((acc >> (nbits - MAX_BITS)) & (uint64_t)(LUT_SIZE - 1));
        int entry = lut[idx];
        int sym = entry >> 8;
        int l = entry & 255;
        nbits -= l;
        acc &= ((uint64_t)1 << nbits) - 1u;
        out[i] = (uint8_t)sym;
    }
}

static void rc_model_init(int *freq, int *grp, int *tot) {
    for (int i = 0; i < NUM_CTX * 256; i++) freq[i] = 1;
    for (int i = 0; i < NUM_CTX * 16; i++) grp[i] = 16;
    for (int c = 0; c < NUM_CTX; c++) tot[c] = 256;
}

static void rc_model_update(int *freq, int *grp, int *tot, int ctx, int sym) {
    int fbase = ctx * 256;
    int gbase = ctx * 16;
    freq[fbase + sym] += RC_INC;
    grp[gbase + (sym >> 4)] += RC_INC;
    tot[ctx] += RC_INC;
    if (tot[ctx] >= RC_MAX_TOT) {
        int new_tot = 0;
        for (int g = 0; g < 16; g++) {
            int gsum = 0;
            int off = fbase + g * 16;
            for (int j = 0; j < 16; j++) {
                int v = (freq[off + j] + 1) >> 1;
                freq[off + j] = v;
                gsum += v;
            }
            grp[gbase + g] = gsum;
            new_tot += gsum;
        }
        tot[ctx] = new_tot;
    }
}

static size_t rc_encode(const uint8_t *in, size_t n, uint8_t *out) {
    int freq[NUM_CTX * 256];
    int grp[NUM_CTX * 16];
    int tot[NUM_CTX];
    rc_model_init(freq, grp, tot);

    uint32_t low = 0u;
    uint32_t range = 0xFFFFFFFFu;
    size_t out_len = 0;
    int ctx = 0;

    for (size_t i = 0; i < n; i++) {
        int sym = (int)in[i];
        int fbase = ctx * 256;
        int gbase = ctx * 16;
        int sg = sym >> 4;
        int sj = sym & 15;
        int cum = 0;
        for (int g = 0; g < sg; g++) cum += grp[gbase + g];
        int off = fbase + sg * 16;
        for (int j = 0; j < sj; j++) cum += freq[off + j];
        int sf = freq[fbase + sym];

        range /= (uint32_t)tot[ctx];
        low += (uint32_t)cum * range;
        range *= (uint32_t)sf;

        while (((low ^ (low + range)) < RC_TOP) || (range < RC_BOT)) {
            if ((low ^ (low + range)) >= RC_TOP) {
                range = (0u - low) & (RC_BOT - 1u);
            }
            out[out_len++] = (uint8_t)(low >> 24);
            range <<= 8;
            low <<= 8;
        }
        rc_model_update(freq, grp, tot, ctx, sym);
        ctx = sg;
    }
    for (int k = 0; k < 4; k++) {
        out[out_len++] = (uint8_t)(low >> 24);
        low <<= 8;
    }
    return out_len;
}

static void rc_decode(const uint8_t *comp, size_t clen, uint8_t *out, size_t n) {
    int freq[NUM_CTX * 256];
    int grp[NUM_CTX * 16];
    int tot[NUM_CTX];
    rc_model_init(freq, grp, tot);

    uint32_t low = 0u;
    uint32_t range = 0xFFFFFFFFu;
    uint32_t code = 0u;
    size_t pos = 0;
    for (int k = 0; k < 4; k++) {
        uint32_t b = (pos < clen) ? (uint32_t)comp[pos++] : 0u;
        code = (code << 8) | b;
    }
    int ctx = 0;
    for (size_t i = 0; i < n; i++) {
        int fbase = ctx * 256;
        int gbase = ctx * 16;
        range /= (uint32_t)tot[ctx];
        int target = (int)((code - low) / range);

        int cum = 0;
        int sg = 0;
        while (sg < 15 && cum + grp[gbase + sg] <= target) {
            cum += grp[gbase + sg];
            sg++;
        }
        int off = fbase + sg * 16;
        int sj = 0;
        while (sj < 15 && cum + freq[off + sj] <= target) {
            cum += freq[off + sj];
            sj++;
        }
        int sym = sg * 16 + sj;
        int sf = freq[fbase + sym];
        out[i] = (uint8_t)sym;

        low += (uint32_t)cum * range;
        range *= (uint32_t)sf;

        while (((low ^ (low + range)) < RC_TOP) || (range < RC_BOT)) {
            if ((low ^ (low + range)) >= RC_TOP) {
                range = (0u - low) & (RC_BOT - 1u);
            }
            uint32_t b = (pos < clen) ? (uint32_t)comp[pos++] : 0u;
            code = (code << 8) | b;
            range <<= 8;
            low <<= 8;
        }
        rc_model_update(freq, grp, tot, ctx, sym);
        ctx = sg;
    }
}

int main(int argc, char **argv) {
    int num_blocks = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) num_blocks = v;
    }
    uint8_t *orig = (uint8_t *)malloc(BLOCK_LEN);
    uint8_t *huff_comp = (uint8_t *)malloc(BLOCK_LEN * 2 + 16);
    uint8_t *huff_dec = (uint8_t *)malloc(BLOCK_LEN);
    uint8_t *rc_comp = (uint8_t *)malloc(BLOCK_LEN * 2 + 16);
    uint8_t *rc_dec = (uint8_t *)malloc(BLOCK_LEN);
    if (!orig || !huff_comp || !huff_dec || !rc_comp || !rc_dec) return 1;

    int freq[256];
    int lens[256];
    int codes[256];
    int lut[LUT_SIZE];

    size_t total_orig = 0;
    size_t total_huff = 0;
    size_t total_rc = 0;
    int huff_mm = 0;
    int rc_mm = 0;
    uint32_t h_orig = 2166136261u;
    uint32_t h_huff = 2166136261u;
    uint32_t h_rc = 2166136261u;

    int64_t t0 = now_ns();
    for (int b = 0; b < num_blocks; b++) {
        generate_block(orig, BLOCK_LEN, b);
        for (int s = 0; s < 256; s++) freq[s] = 0;
        for (size_t i = 0; i < BLOCK_LEN; i++) freq[orig[i]]++;

        build_huff_lengths(freq, lens);
        build_canonical_tables(lens, codes, lut);
        size_t hlen = huff_encode(orig, BLOCK_LEN, lens, codes, huff_comp);
        huff_decode(huff_comp, hlen, lut, huff_dec, BLOCK_LEN);

        size_t rlen = rc_encode(orig, BLOCK_LEN, rc_comp);
        rc_decode(rc_comp, rlen, rc_dec, BLOCK_LEN);

        for (size_t i = 0; i < BLOCK_LEN; i++) {
            if (orig[i] != huff_dec[i]) huff_mm++;
            if (orig[i] != rc_dec[i]) rc_mm++;
        }
        total_orig += BLOCK_LEN;
        total_huff += hlen;
        total_rc += rlen;
        h_orig = fnv1a_update(h_orig, orig, BLOCK_LEN);
        h_huff = fnv1a_update(h_huff, huff_comp, hlen);
        h_rc = fnv1a_update(h_rc, rc_comp, rlen);
    }
    int64_t t1 = now_ns();

    printf("bench=zstd_huff blocks=%d orig_bytes=%zu huff_bytes=%zu rc_bytes=%zu huff_mm=%d rc_mm=%d\n",
           num_blocks, total_orig, total_huff, total_rc, huff_mm, rc_mm);
    printf("hashes orig=%u huff=%u rc=%u\n", h_orig, h_huff, h_rc);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));

    free(orig);
    free(huff_comp);
    free(huff_dec);
    free(rc_comp);
    free(rc_dec);
    return (huff_mm == 0 && rc_mm == 0) ? 0 : 1;
}
