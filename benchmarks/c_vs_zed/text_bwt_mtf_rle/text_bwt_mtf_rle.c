/*
 * Bit-Exact C99 Reference: Burrows-Wheeler Transform (Suffix-Array Sort)
 * + Move-to-Front + Bijective Zero-Run RLE Encode & Inverse Decode Checksum
 * over a Deterministic Pseudo-English Byte Stream.
 *
 * Build: gcc -O3 -ffp-contract=off text_bwt_mtf_rle.c -o c.bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 32,
    BLOCK_LEN = 8192,
    SENTINEL_LEN = BLOCK_LEN + 1,
    ALPHABET = 256,
    MAX_RLE_LEN = SENTINEL_LEN * 2,
    NUM_WORDS = 80
};

static const uint32_t M31 = 2147483647u;

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static const char *const VOCAB[NUM_WORDS] = {
    "the", "of", "and", "to", "in", "a", "is", "that",
    "for", "it", "as", "was", "with", "be", "by", "on",
    "not", "he", "this", "are", "from", "or", "have", "an",
    "they", "which", "one", "you", "were", "all", "her", "she",
    "there", "would", "their", "we", "him", "been", "has", "when",
    "who", "will", "more", "no", "if", "out", "so", "said",
    "what", "up", "its", "about", "into", "than", "them", "can",
    "only", "other", "new", "some", "could", "time", "these", "two",
    "language", "compiler", "transform", "sequence",
    "memory", "buffer", "stream", "encode",
    "decode", "pattern", "entropy", "context",
    "symbol", "window", "prefix", "suffix"
};

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((((uint64_t)(s & M31)) * 1103515245ULL + 12345ULL) & (uint64_t)M31);
}

static inline uint64_t fnv_u8(uint64_t h, int v) {
    h ^= (uint64_t)((uint32_t)v & 255u);
    return h * FNV_PRIME;
}

static inline uint64_t fnv_i32(uint64_t h, int v) {
    uint32_t u = (uint32_t)v;
    h = fnv_u8(h, (int)(u & 255u));
    h = fnv_u8(h, (int)((u >> 8) & 255u));
    h = fnv_u8(h, (int)((u >> 16) & 255u));
    h = fnv_u8(h, (int)((u >> 24) & 255u));
    return h;
}

typedef struct {
    int *bytes;
    int *offs;
    int *lens;
} VocabTable;

static void build_vocab(VocabTable *vt) {
    int total = 0;
    for (int i = 0; i < NUM_WORDS; i++) {
        total += (int)strlen(VOCAB[i]);
    }
    vt->bytes = (int *)malloc((size_t)total * sizeof(int));
    vt->offs = (int *)malloc((size_t)NUM_WORDS * sizeof(int));
    vt->lens = (int *)malloc((size_t)NUM_WORDS * sizeof(int));
    int pos = 0;
    for (int i = 0; i < NUM_WORDS; i++) {
        int len = (int)strlen(VOCAB[i]);
        vt->offs[i] = pos;
        vt->lens[i] = len;
        for (int j = 0; j < len; j++) {
            vt->bytes[pos++] = (unsigned char)VOCAB[i][j];
        }
    }
}

static void free_vocab(VocabTable *vt) {
    free(vt->bytes);
    free(vt->offs);
    free(vt->lens);
}

static void gen_pseudo_english_block(int block_idx, const VocabTable *vt, int *raw) {
    uint32_t seed = (uint32_t)((((uint64_t)(block_idx + 1)) * 1664525ULL + 1013904223ULL) & (uint64_t)M31);
    uint32_t s = lcg_next(seed);
    int pos = 0;
    int word_in_sent = 0;
    int sent_in_para = 0;

    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int r = (int)((s >> 16) & 127u);
        int u = (int)((s >> 8) & 63u);
        int w;
        if (r < 64) {
            w = u & 15;
        } else if (r < 104) {
            w = 16 + (u & 31);
        } else if (r < 120) {
            w = 48 + (u & 15);
        } else {
            w = 64 + (u & 15);
        }

        int off = vt->offs[w];
        int len = vt->lens[w];
        for (int j = 0; j < len && pos < BLOCK_LEN; j++) {
            int ch = vt->bytes[off + j];
            if (j == 0 && word_in_sent == 0) {
                ch -= 32;
            }
            raw[pos++] = ch;
        }

        s = lcg_next(s);
        int p = (int)((s >> 16) & 31u);
        if (word_in_sent >= 10 || (word_in_sent >= 5 && p < 5)) {
            if (pos < BLOCK_LEN) {
                int end_ch = (p == 0) ? '?' : ((p == 1) ? '!' : '.');
                raw[pos++] = end_ch;
            }
            sent_in_para++;
            if (pos < BLOCK_LEN) {
                if (sent_in_para >= 4) {
                    raw[pos++] = '\n';
                    sent_in_para = 0;
                } else {
                    raw[pos++] = ' ';
                }
            }
            word_in_sent = 0;
        } else if (word_in_sent >= 3 && p == 6) {
            if (pos < BLOCK_LEN) raw[pos++] = ',';
            if (pos < BLOCK_LEN) raw[pos++] = ' ';
            word_in_sent++;
        } else if (word_in_sent >= 4 && p == 7) {
            if (pos < BLOCK_LEN) raw[pos++] = ';';
            if (pos < BLOCK_LEN) raw[pos++] = ' ';
            word_in_sent++;
        } else {
            if (pos < BLOCK_LEN) raw[pos++] = ' ';
            word_in_sent++;
        }
    }
    raw[BLOCK_LEN] = 0;
}

typedef struct {
    int *sa;
    int *sa2;
    int *rk;
    int *rk2;
    int *cnt;
} SaBufs;

static void bwt_encode(
    const int *raw,
    int *bwt,
    SaBufs *sb,
    int *out_primary,
    int *out_rounds
) {
    const int n = SENTINEL_LEN;
    int *sa = sb->sa;
    int *sa2 = sb->sa2;
    int *rk = sb->rk;
    int *rk2 = sb->rk2;
    int *cnt = sb->cnt;

    for (int i = 0; i < ALPHABET; i++) cnt[i] = 0;
    for (int i = 0; i < n; i++) cnt[raw[i]]++;
    for (int i = 1; i < ALPHABET; i++) cnt[i] += cnt[i - 1];
    for (int i = n - 1; i >= 0; i--) {
        int c = raw[i];
        cnt[c]--;
        sa[cnt[c]] = i;
    }

    rk[sa[0]] = 0;
    int classes = 1;
    for (int i = 1; i < n; i++) {
        if (raw[sa[i]] != raw[sa[i - 1]]) {
            classes++;
        }
        rk[sa[i]] = classes - 1;
    }

    int rounds = 0;
    for (int k = 1; k < n && classes < n; k <<= 1) {
        for (int i = 0; i < n; i++) {
            int p = sa[i] - k;
            if (p < 0) p += n;
            sa2[i] = p;
        }
        for (int i = 0; i < classes; i++) cnt[i] = 0;
        for (int i = 0; i < n; i++) cnt[rk[sa2[i]]]++;
        for (int i = 1; i < classes; i++) cnt[i] += cnt[i - 1];
        for (int i = n - 1; i >= 0; i--) {
            int p = sa2[i];
            int c = rk[p];
            cnt[c]--;
            sa[cnt[c]] = p;
        }

        rk2[sa[0]] = 0;
        int nclasses = 1;
        for (int i = 1; i < n; i++) {
            int cur = sa[i];
            int prev = sa[i - 1];
            int cur2 = cur + k;
            if (cur2 >= n) cur2 -= n;
            int prev2 = prev + k;
            if (prev2 >= n) prev2 -= n;
            if (rk[cur] != rk[prev] || rk[cur2] != rk[prev2]) {
                nclasses++;
            }
            rk2[cur] = nclasses - 1;
        }
        int *tmp = rk;
        rk = rk2;
        rk2 = tmp;
        classes = nclasses;
        rounds++;
    }
    sb->rk = rk;
    sb->rk2 = rk2;

    int primary = 0;
    for (int i = 0; i < n; i++) {
        int s = sa[i];
        if (s == 0) {
            primary = i;
            bwt[i] = raw[n - 1];
        } else {
            bwt[i] = raw[s - 1];
        }
    }
    *out_primary = primary;
    *out_rounds = rounds;
}

static int mtf_encode(const int *bwt, int *mtf, int *tbl) {
    for (int i = 0; i < ALPHABET; i++) tbl[i] = i;
    int zeros = 0;
    for (int i = 0; i < SENTINEL_LEN; i++) {
        int b = bwt[i];
        if (tbl[0] == b) {
            mtf[i] = 0;
            zeros++;
        } else {
            int pos = 1;
            while (tbl[pos] != b) pos++;
            mtf[i] = pos;
            for (int j = pos; j > 0; j--) {
                tbl[j] = tbl[j - 1];
            }
            tbl[0] = b;
        }
    }
    return zeros;
}

static int rle_encode(const int *mtf, int *rle, int *out_zruns, int *out_max_zrun) {
    int rle_len = 0;
    int zrun = 0;
    int zruns = 0;
    int max_zr = 0;

    for (int i = 0; i < SENTINEL_LEN; i++) {
        int v = mtf[i];
        if (v == 0) {
            zrun++;
        } else {
            if (zrun > 0) {
                zruns++;
                if (zrun > max_zr) max_zr = zrun;
                int r = zrun;
                while (r > 0) {
                    r--;
                    rle[rle_len++] = r & 1;
                    r >>= 1;
                }
                zrun = 0;
            }
            rle[rle_len++] = v + 1;
        }
    }
    if (zrun > 0) {
        zruns++;
        if (zrun > max_zr) max_zr = zrun;
        int r = zrun;
        while (r > 0) {
            r--;
            rle[rle_len++] = r & 1;
            r >>= 1;
        }
    }

    *out_zruns = zruns;
    *out_max_zrun = max_zr;
    return rle_len;
}

static int rle_decode(const int *rle, int rle_len, int *dec_mtf) {
    int out_len = 0;
    int run = 0;
    int power = 1;

    for (int i = 0; i < rle_len; i++) {
        int tok = rle[i];
        if (tok <= 1) {
            run += (tok + 1) * power;
            power <<= 1;
        } else {
            while (run > 0) {
                dec_mtf[out_len++] = 0;
                run--;
            }
            power = 1;
            dec_mtf[out_len++] = tok - 1;
        }
    }
    while (run > 0) {
        dec_mtf[out_len++] = 0;
        run--;
    }
    return out_len;
}

static void mtf_decode(const int *dec_mtf, int *dec_bwt, int *tbl) {
    for (int i = 0; i < ALPHABET; i++) tbl[i] = i;
    for (int i = 0; i < SENTINEL_LEN; i++) {
        int pos = dec_mtf[i];
        int b = tbl[pos];
        dec_bwt[i] = b;
        if (pos > 0) {
            for (int j = pos; j > 0; j--) {
                tbl[j] = tbl[j - 1];
            }
            tbl[0] = b;
        }
    }
}

static void bwt_decode(const int *dec_bwt, int *dec_raw, int *cnt, int *lf) {
    const int n = SENTINEL_LEN;
    for (int i = 0; i < ALPHABET; i++) cnt[i] = 0;
    for (int i = 0; i < n; i++) cnt[dec_bwt[i]]++;
    int sum = 0;
    for (int i = 0; i < ALPHABET; i++) {
        int t = cnt[i];
        cnt[i] = sum;
        sum += t;
    }
    for (int i = 0; i < n; i++) {
        int c = dec_bwt[i];
        lf[i] = cnt[c];
        cnt[c]++;
    }
    int p = 0;
    for (int k = BLOCK_LEN - 1; k >= 0; k--) {
        dec_raw[k] = dec_bwt[p];
        p = lf[p];
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 10000) return 10000;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_blocks = BASE_BLOCKS * scale;

    VocabTable vt;
    build_vocab(&vt);

    SaBufs sb;
    sb.sa = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    sb.sa2 = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    sb.rk = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    sb.rk2 = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    sb.cnt = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));

    int *raw = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    int *bwt = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    int *mtf = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    int *rle = (int *)malloc((size_t)MAX_RLE_LEN * sizeof(int));
    int *dec_mtf = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    int *dec_bwt = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    int *dec_raw = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *lf = (int *)malloc((size_t)SENTINEL_LEN * sizeof(int));
    int *tbl = (int *)malloc((size_t)ALPHABET * sizeof(int));

    int64_t total_rle_tokens = 0;
    int64_t total_mtf_zeros = 0;
    int64_t total_zero_runs = 0;
    int64_t total_sa_rounds = 0;
    int max_zrun = 0;
    int blocks_ok = 0;
    int64_t mismatches = 0;

    uint64_t raw_fnv = FNV_OFFSET;
    uint64_t bwt_fnv = FNV_OFFSET;
    uint64_t rle_fnv = FNV_OFFSET;
    uint64_t dec_fnv = FNV_OFFSET;

    for (int blk = 0; blk < num_blocks; blk++) {
        gen_pseudo_english_block(blk, &vt, raw);

        int primary = 0;
        int rounds = 0;
        bwt_encode(raw, bwt, &sb, &primary, &rounds);

        int zeros = mtf_encode(bwt, mtf, tbl);

        int zruns = 0;
        int bmax = 0;
        int rle_len = rle_encode(mtf, rle, &zruns, &bmax);

        int dec_len = rle_decode(rle, rle_len, dec_mtf);
        mtf_decode(dec_mtf, dec_bwt, tbl);
        bwt_decode(dec_bwt, dec_raw, sb.cnt, lf);

        int64_t blk_mm = (dec_len == SENTINEL_LEN) ? 0 : 1;
        for (int i = 0; i < BLOCK_LEN; i++) {
            raw_fnv = fnv_u8(raw_fnv, raw[i]);
            dec_fnv = fnv_u8(dec_fnv, dec_raw[i]);
            if (raw[i] != dec_raw[i]) blk_mm++;
        }
        bwt_fnv = fnv_i32(bwt_fnv, primary);
        for (int i = 0; i < SENTINEL_LEN; i++) {
            bwt_fnv = fnv_u8(bwt_fnv, bwt[i]);
        }
        rle_fnv = fnv_i32(rle_fnv, rle_len);
        for (int i = 0; i < rle_len; i++) {
            rle_fnv = fnv_i32(rle_fnv, rle[i]);
        }

        total_rle_tokens += rle_len;
        total_mtf_zeros += zeros;
        total_zero_runs += zruns;
        total_sa_rounds += rounds;
        if (bmax > max_zrun) max_zrun = bmax;
        mismatches += blk_mm;
        if (blk_mm == 0) blocks_ok++;
    }

    int64_t raw_bytes = (int64_t)num_blocks * BLOCK_LEN;
    int64_t milli_ratio = (total_rle_tokens * 1000) / raw_bytes;
    int rt_ok = (blocks_ok == num_blocks && mismatches == 0 && raw_fnv == dec_fnv) ? 1 : 0;

    printf(
        "text_bwt_mtf_rle scale=%d blocks=%d raw_bytes=%lld rle_tokens=%lld "
        "milli_ratio=%lld mtf_zeros=%lld zero_runs=%lld max_zero_run=%d "
        "sa_rounds=%lld blocks_ok=%d roundtrip_ok=%d mismatches=%lld "
        "raw_fnv64=%016llx bwt_fnv64=%016llx rle_fnv64=%016llx dec_fnv64=%016llx\n",
        scale,
        num_blocks,
        (long long)raw_bytes,
        (long long)total_rle_tokens,
        (long long)milli_ratio,
        (long long)total_mtf_zeros,
        (long long)total_zero_runs,
        max_zrun,
        (long long)total_sa_rounds,
        blocks_ok,
        rt_ok,
        (long long)mismatches,
        (unsigned long long)raw_fnv,
        (unsigned long long)bwt_fnv,
        (unsigned long long)rle_fnv,
        (unsigned long long)dec_fnv
    );

    free_vocab(&vt);
    free(sb.sa);
    free(sb.sa2);
    free(sb.rk);
    free(sb.rk2);
    free(sb.cnt);
    free(raw);
    free(bwt);
    free(mtf);
    free(rle);
    free(dec_mtf);
    free(dec_bwt);
    free(dec_raw);
    free(lf);
    free(tbl);
    return rt_ok == 1 ? 0 : 1;
}
