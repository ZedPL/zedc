/*
 * Deterministic Zstd-style Canonical Huffman (11-bit + 2048-LUT) and Finite-State Entropy
 * (FSE/tANS 10-bit) Table Build, Encode, and Round-Trip Decode Benchmark (strict C99).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_LEN 16384
#define HUFF_SYMS 256
#define HUFF_MAX_BITS 11
#define HUFF_LUT_SIZE 2048
#define FSE_SYMS 64
#define FSE_LOG 10
#define FSE_SIZE 1024
#define FSE_STEP 643
#define M32 4294967295ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    int len[HUFF_SYMS];
    int code[HUFF_SYMS];
    int lut_sym[HUFF_LUT_SIZE];
    int lut_len[HUFF_LUT_SIZE];
    int max_bits;
} HuffTable;

typedef struct {
    int norm[FSE_SYMS];
    int cumul[FSE_SYMS + 1];
    int max_nb[FSE_SYMS];
    int thresh[FSE_SYMS];
    int state_tbl[FSE_SIZE];
    int dec_sym[FSE_SIZE];
    int dec_nb[FSE_SIZE];
    int dec_base[FSE_SIZE];
} FseTable;

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h = {3421674724ULL, 2216829733ULL};
    return h;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = h.lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        uint64_t nhi = (h.hi * 435ULL + (p >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nhi;
        h.lo = p & M32;
    }
    return h;
}

static void gen_block(int blk, int *raw, int *seq) {
    static const int ASCII_DICT[32] = {
        32, 34, 123, 125, 44, 58, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
        97, 98, 99, 100, 101, 102, 105, 110, 111, 114, 115, 116, 117, 104, 108, 95
    };
    int64_t rng = lcg(1234567LL + (int64_t)blk * 7919LL);
    int reg = blk & 3;
    int prev = 32;
    for (int i = 0; i < BLOCK_LEN; i++) {
        rng = lcg(rng);
        int r = (int)((rng >> 12) & 1023);
        int b = 0;
        if (reg == 0) {
            if (r < 768) {
                b = ASCII_DICT[r & 31];
            } else if (r < 960) {
                b = 97 + (r % 26);
            } else {
                b = (int)((rng >> 4) & 255);
            }
        } else if (reg == 1) {
            if (r < 512) {
                b = prev;
            } else if (r < 896) {
                int d = (r & 15) - 7;
                b = (prev + d) & 255;
            } else {
                b = (int)((rng >> 4) & 255);
            }
        } else if (reg == 2) {
            if (r < 860) {
                b = (r % 12) * 19 + 11;
            } else if (r < 992) {
                b = (r % 52) * 4 + 3;
            } else {
                b = (int)((rng >> 4) & 255);
            }
        } else {
            if (((i >> 4) & 1) == 0) {
                b = 32 + (r % 95);
            } else {
                b = 128 + (r & 127);
            }
        }
        raw[i] = b;
        int diff = b - prev;
        int sq = 0;
        if (diff == 0) {
            sq = 0;
        } else if (diff > 0 && diff <= 15) {
            sq = diff;
        } else if (diff < 0 && diff >= -15) {
            sq = 15 - diff;
        } else if ((b & 63) == 63) {
            sq = 63;
        } else {
            sq = 31 + ((b ^ prev) & 31);
        }
        seq[i] = sq;
        prev = b;
    }
}

static int heap_less(const int *wt, int a, int b) {
    return (wt[a] < wt[b]) || (wt[a] == wt[b] && a < b);
}

static void heap_push(int *heap, int *hsz, const int *wt, int node) {
    int i = (*hsz)++;
    heap[i] = node;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (heap_less(wt, heap[i], heap[p])) {
            int t = heap[i];
            heap[i] = heap[p];
            heap[p] = t;
            i = p;
        } else {
            break;
        }
    }
}

static int heap_pop(int *heap, int *hsz, const int *wt) {
    int top = heap[0];
    int n = --(*hsz);
    heap[0] = heap[n];
    int i = 0;
    while (1) {
        int l = (i << 1) + 1;
        int r = l + 1;
        int best = i;
        if (l < n && heap_less(wt, heap[l], heap[best])) best = l;
        if (r < n && heap_less(wt, heap[r], heap[best])) best = r;
        if (best == i) break;
        int t = heap[i];
        heap[i] = heap[best];
        heap[best] = t;
        i = best;
    }
    return top;
}

static void build_huff_table(const int *raw, HuffTable *ht) {
    int freq[HUFF_SYMS];
    int wt[512];
    int left[512];
    int right[512];
    int depth[512];
    int heap[512];
    int hsz = 0;
    memset(freq, 0, sizeof(freq));
    memset(ht->len, 0, sizeof(ht->len));
    memset(ht->code, 0, sizeof(ht->code));
    memset(ht->lut_sym, 0, sizeof(ht->lut_sym));
    memset(ht->lut_len, 0, sizeof(ht->lut_len));

    for (int i = 0; i < BLOCK_LEN; i++) freq[raw[i]]++;

    int active = 0;
    int last_sym = 0;
    for (int s = 0; s < HUFF_SYMS; s++) {
        wt[s] = freq[s];
        left[s] = -1;
        right[s] = -1;
        depth[s] = 0;
        if (freq[s] > 0) {
            heap_push(heap, &hsz, wt, s);
            active++;
            last_sym = s;
        }
    }

    if (active <= 1) {
        ht->len[last_sym] = 1;
    } else {
        int next_id = HUFF_SYMS;
        while (hsz > 1) {
            int a = heap_pop(heap, &hsz, wt);
            int b = heap_pop(heap, &hsz, wt);
            int nid = next_id++;
            wt[nid] = wt[a] + wt[b];
            left[nid] = a;
            right[nid] = b;
            depth[nid] = 0;
            heap_push(heap, &hsz, wt, nid);
        }
        int root = heap[0];
        depth[root] = 0;
        for (int u = root; u >= HUFF_SYMS; u--) {
            int d = depth[u] + 1;
            depth[left[u]] = d;
            depth[right[u]] = d;
        }
        for (int s = 0; s < HUFF_SYMS; s++) {
            if (freq[s] > 0) ht->len[s] = depth[s];
        }
    }

    int kraft = 0;
    for (int s = 0; s < HUFF_SYMS; s++) {
        if (ht->len[s] > HUFF_MAX_BITS) ht->len[s] = HUFF_MAX_BITS;
        if (ht->len[s] > 0) kraft += 1 << (HUFF_MAX_BITS - ht->len[s]);
    }
    while (kraft > HUFF_LUT_SIZE) {
        int best = -1;
        for (int s = 0; s < HUFF_SYMS; s++) {
            int l = ht->len[s];
            if (l > 0 && l < HUFF_MAX_BITS) {
                if (best < 0 || l > ht->len[best] ||
                    (l == ht->len[best] && freq[s] < freq[best]) ||
                    (l == ht->len[best] && freq[s] == freq[best] && s > best)) {
                    best = s;
                }
            }
        }
        if (best < 0) break;
        ht->len[best]++;
        kraft -= 1 << (HUFF_MAX_BITS - ht->len[best]);
    }
    while (kraft < HUFF_LUT_SIZE && active > 1) {
        int best = -1;
        for (int s = 0; s < HUFF_SYMS; s++) {
            int l = ht->len[s];
            if (l > 1) {
                int delta = 1 << (HUFF_MAX_BITS - l);
                if (kraft + delta <= HUFF_LUT_SIZE) {
                    if (best < 0 || l < ht->len[best] ||
                        (l == ht->len[best] && freq[s] > freq[best])) {
                        best = s;
                    }
                }
            }
        }
        if (best < 0) break;
        int delta = 1 << (HUFF_MAX_BITS - ht->len[best]);
        ht->len[best]--;
        kraft += delta;
    }

    int bl_cnt[HUFF_MAX_BITS + 1];
    int next_code[HUFF_MAX_BITS + 1];
    memset(bl_cnt, 0, sizeof(bl_cnt));
    int max_b = 0;
    for (int s = 0; s < HUFF_SYMS; s++) {
        int l = ht->len[s];
        if (l > 0) {
            bl_cnt[l]++;
            if (l > max_b) max_b = l;
        }
    }
    ht->max_bits = max_b;
    int code = 0;
    next_code[0] = 0;
    for (int b = 1; b <= HUFF_MAX_BITS; b++) {
        code = (code + bl_cnt[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int s = 0; s < HUFF_SYMS; s++) {
        int l = ht->len[s];
        if (l > 0) {
            int c = next_code[l]++;
            ht->code[s] = c;
            int pad = HUFF_MAX_BITS - l;
            int base = c << pad;
            int span = 1 << pad;
            for (int k = 0; k < span; k++) {
                ht->lut_sym[base + k] = s;
                ht->lut_len[base + k] = l;
            }
        }
    }
}

static int huff_encode(const int *raw, const HuffTable *ht, int *words, int *out_bits) {
    int bitbuf = 0;
    int nbits = 0;
    int nwords = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        int s = raw[i];
        int l = ht->len[s];
        bitbuf = (bitbuf << l) | ht->code[s];
        nbits += l;
        if (nbits >= 16) {
            nbits -= 16;
            words[nwords++] = (bitbuf >> nbits) & 65535;
            bitbuf &= (1 << nbits) - 1;
        }
    }
    *out_bits = nwords * 16 + nbits;
    if (nbits > 0) {
        words[nwords++] = (bitbuf << (16 - nbits)) & 65535;
    }
    words[nwords++] = 0;
    return nwords;
}

static int huff_decode_verify(const int *words, const HuffTable *ht, const int *raw, Hash64 *h) {
    int bitbuf = 0;
    int nbits = 0;
    int wpos = 0;
    int err = 0;
    int64_t acc = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        if (nbits < HUFF_MAX_BITS) {
            bitbuf = (bitbuf << 16) | words[wpos++];
            nbits += 16;
        }
        int idx = (bitbuf >> (nbits - HUFF_MAX_BITS)) & (HUFF_LUT_SIZE - 1);
        int sym = ht->lut_sym[idx];
        int l = ht->lut_len[idx];
        nbits -= l;
        bitbuf &= (1 << nbits) - 1;
        if (sym != raw[i]) err++;
        acc = (acc * 31 + sym + 1) & 2147483647LL;
    }
    *h = fnv_i64(*h, acc);
    return err;
}

static void build_fse_table(const int *seq, FseTable *ft) {
    int cnt[FSE_SYMS];
    int table_sym[FSE_SIZE];
    int next_occ[FSE_SYMS];
    int sym_pos[FSE_SYMS];
    memset(cnt, 0, sizeof(cnt));
    memset(ft->norm, 0, sizeof(ft->norm));
    memset(ft->max_nb, 0, sizeof(ft->max_nb));
    memset(ft->thresh, 0, sizeof(ft->thresh));

    for (int i = 0; i < BLOCK_LEN; i++) cnt[seq[i]]++;

    int total = 0;
    int max_s = 0;
    for (int s = 0; s < FSE_SYMS; s++) {
        if (cnt[s] > 0) {
            int n = (cnt[s] * FSE_SIZE) / BLOCK_LEN;
            if (n < 1) n = 1;
            ft->norm[s] = n;
            total += n;
            if (cnt[s] > cnt[max_s]) max_s = s;
        }
    }
    if (total < FSE_SIZE) {
        ft->norm[max_s] += (FSE_SIZE - total);
        total = FSE_SIZE;
    }
    while (total > FSE_SIZE) {
        int best = -1;
        for (int s = 0; s < FSE_SYMS; s++) {
            if (ft->norm[s] > 1) {
                if (best < 0 || ft->norm[s] > ft->norm[best]) best = s;
            }
        }
        ft->norm[best]--;
        total--;
    }

    int pos = 0;
    for (int s = 0; s < FSE_SYMS; s++) {
        int n = ft->norm[s];
        for (int c = 0; c < n; c++) {
            table_sym[pos] = s;
            pos = (pos + FSE_STEP) & (FSE_SIZE - 1);
        }
    }

    ft->cumul[0] = 0;
    for (int s = 0; s < FSE_SYMS; s++) {
        int n = ft->norm[s];
        ft->cumul[s + 1] = ft->cumul[s] + n;
        next_occ[s] = n;
        sym_pos[s] = ft->cumul[s];
        if (n > 0) {
            int k = 0;
            while ((1 << (k + 1)) <= n) k++;
            int mb = FSE_LOG - k;
            ft->max_nb[s] = mb;
            ft->thresh[s] = n << mb;
        }
    }

    for (int u = 0; u < FSE_SIZE; u++) {
        int s = table_sym[u];
        int x = next_occ[s]++;
        int nb = 0;
        int st = x;
        while (st < FSE_SIZE) {
            st <<= 1;
            nb++;
        }
        ft->dec_sym[u] = s;
        ft->dec_nb[u] = nb;
        ft->dec_base[u] = st - FSE_SIZE;
        ft->state_tbl[sym_pos[s]++] = u;
    }
}

static int fse_encode(const int *seq, const FseTable *ft, int *words,
                      int *out_state, int *out_rem, int *out_bits) {
    int state = 0;
    int bitbuf = 0;
    int nbits = 0;
    int nwords = 0;
    for (int i = BLOCK_LEN - 1; i >= 0; i--) {
        int s = seq[i];
        int y = state + FSE_SIZE;
        int nb = ft->max_nb[s];
        if (y < ft->thresh[s]) nb--;
        if (nb > 0) {
            int bits = y & ((1 << nb) - 1);
            bitbuf |= bits << nbits;
            nbits += nb;
            if (nbits >= 16) {
                words[nwords++] = bitbuf & 65535;
                bitbuf >>= 16;
                nbits -= 16;
            }
        }
        int x = y >> nb;
        state = ft->state_tbl[ft->cumul[s] + x - ft->norm[s]];
    }
    *out_bits = nwords * 16 + nbits;
    words[nwords++] = bitbuf;
    *out_state = state;
    *out_rem = nbits;
    return nwords;
}

static int fse_decode_verify(const int *words, int nwords, int init_state, int rem_bits,
                             const FseTable *ft, const int *seq, Hash64 *h) {
    int state = init_state;
    int wpos = nwords - 1;
    int bitbuf = words[wpos--];
    int nbits = rem_bits;
    int err = 0;
    int64_t acc = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        int s = ft->dec_sym[state];
        int nb = ft->dec_nb[state];
        int base = ft->dec_base[state];
        int bits = 0;
        if (nb > 0) {
            if (nbits < nb) {
                int w = (wpos >= 0) ? words[wpos--] : 0;
                bitbuf = (bitbuf << 16) | w;
                nbits += 16;
            }
            bits = (bitbuf >> (nbits - nb)) & ((1 << nb) - 1);
            nbits -= nb;
            bitbuf &= (1 << nbits) - 1;
        }
        state = base + bits;
        if (s != seq[i]) err++;
        acc = (acc * 31 + s + 1) & 2147483647LL;
    }
    *h = fnv_i64(*h, acc);
    return err;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000LL) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000LL) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_blocks = 12 * scale;
    int *raw = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *seq = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *hwords = (int *)malloc((size_t)(BLOCK_LEN + 16) * sizeof(int));
    int *fwords = (int *)malloc((size_t)(BLOCK_LEN + 16) * sizeof(int));
    HuffTable ht;
    FseTable ft;

    int64_t total_raw_bits = 0;
    int64_t total_huff_bits = 0;
    int64_t total_fse_bits = 0;
    int64_t max_bits_sum = 0;
    int64_t huff_err = 0;
    int64_t fse_err = 0;
    Hash64 h = fnv_init();

    for (int blk = 0; blk < n_blocks; blk++) {
        gen_block(blk, raw, seq);
        build_huff_table(raw, &ht);
        int hbits = 0;
        int hnw = huff_encode(raw, &ht, hwords, &hbits);
        huff_err += huff_decode_verify(hwords, &ht, raw, &h);

        build_fse_table(seq, &ft);
        int fstate = 0, frem = 0, fbits = 0;
        int fnw = fse_encode(seq, &ft, fwords, &fstate, &frem, &fbits);
        fse_err += fse_decode_verify(fwords, fnw, fstate, frem, &ft, seq, &h);

        int64_t cw = 0;
        for (int i = 0; i < hnw; i++) cw = (cw * 131 + hwords[i]) & 2147483647LL;
        for (int i = 0; i < fnw; i++) cw = (cw * 131 + fwords[i]) & 2147483647LL;
        h = fnv_i64(fnv_i64(fnv_i64(h, hbits), fbits), cw);

        total_raw_bits += (int64_t)BLOCK_LEN * 8LL;
        total_huff_bits += hbits;
        total_fse_bits += fbits;
        max_bits_sum += ht.max_bits;
    }

    h = fnv_i64(fnv_i64(fnv_i64(h, total_huff_bits), total_fse_bits), max_bits_sum);
    printf("comp_zstd_huffman_fse scale=%d blocks=%d block_len=%d huff_max=%d fse_size=%d\n",
           scale, n_blocks, BLOCK_LEN, HUFF_MAX_BITS, FSE_SIZE);
    printf("entropy raw_bits=%lld huff_bits=%lld fse_bits=%lld max_bits_sum=%lld "
           "huff_err=%lld fse_err=%lld fnv64=%08llx%08llx\n",
           (long long)total_raw_bits, (long long)total_huff_bits, (long long)total_fse_bits,
           (long long)max_bits_sum, (long long)huff_err, (long long)fse_err,
           (unsigned long long)h.hi, (unsigned long long)h.lo);

    free(raw);
    free(seq);
    free(hwords);
    free(fwords);
    return 0;
}
