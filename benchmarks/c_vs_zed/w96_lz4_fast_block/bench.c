/*
 * LZ4-style 64 KiB hash-table block compressor and decompressor benchmark (C99).
 *
 * Verifies exact byte-for-byte roundtrip on deterministic mixed pseudo-text +
 * binary 64 KiB blocks and prints compressed length and 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_BLOCKS = 64,
    BLOCK_LEN = 65536,
    TEXT_HALF = 32768,
    COMP_CAP = 70000,
    HASH_LOG = 14,
    HASH_SIZE = 16384,
    HASH_MASK = 16383,
    HASH_SHIFT = 18,
    MIN_MATCH = 4,
    MAX_OFFSET = 65535,
    MFLIMIT = 12,
    LAST_LITERALS = 5,
    SKIP_TRIGGER = 64,
    SKIP_SHIFT = 6,
    RUN_MASK = 15,
    BYTE_MAX = 255,
    WORD_SHIFT_1 = 8,
    WORD_SHIFT_2 = 16,
    WORD_SHIFT_3 = 24,
    LCG_MOD_MASK = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 1664525,
    PERMILLE_SCALE = 1000
};

static const uint32_t LZ4_HASH_MUL = 2654435761U;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    int comp_len;
    int seqs;
    int lit_bytes;
    int match_bytes;
} CompStats;

static inline int lcg_next(int s) {
    int64_t v = (int64_t)(s & LCG_MOD_MASK) * (int64_t)LCG_MUL + (int64_t)LCG_INC;
    return (int)(v & (int64_t)LCG_MOD_MASK);
}

static inline uint64_t fnv_bytes(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = (h ^ (uint64_t)buf[i]) * FNV_PRIME;
    }
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = (h ^ ((u >> (k * 8)) & 255ULL)) * FNV_PRIME;
    }
    return h;
}

static inline int hash4(const uint8_t *src, int pos) {
    uint32_t w = (uint32_t)src[pos]
        | ((uint32_t)src[pos + 1] << WORD_SHIFT_1)
        | ((uint32_t)src[pos + 2] << WORD_SHIFT_2)
        | ((uint32_t)src[pos + 3] << WORD_SHIFT_3);
    return (int)(((w * LZ4_HASH_MUL) >> HASH_SHIFT) & (uint32_t)HASH_MASK);
}

static inline int eq4(const uint8_t *src, int a, int b) {
    return src[a] == src[b]
        && src[a + 1] == src[b + 1]
        && src[a + 2] == src[b + 2]
        && src[a + 3] == src[b + 3];
}

static int gen_text_phrase_byte(int phrase, int idx) {
    int base = (phrase * 7 + idx) & 31;
    if (idx == 0) {
        return 91;
    }
    if (idx == 1) {
        return 76 + (phrase & 3);
    }
    if (idx == 2) {
        return 79 + ((phrase >> 2) & 3);
    }
    if (idx == 3) {
        return 71;
    }
    if (idx == 4) {
        return 93;
    }
    if (idx == 5 || idx == 12 || idx == 19) {
        return 32;
    }
    if (idx == 9 || idx == 16) {
        return 61;
    }
    if (idx == 23) {
        return 10;
    }
    if (idx >= 10 && idx <= 11) {
        return 48 + ((phrase + idx) % 10);
    }
    if (idx >= 17 && idx <= 18) {
        return 48 + ((phrase * 3 + idx) % 10);
    }
    return 97 + (base % 26);
}

static void gen_block(int blk, uint8_t *raw) {
    int s = (SEED_BASE + blk * SEED_STRIDE) & LCG_MOD_MASK;
    int pos = 0;

    /* First 32 KiB: deterministic pseudo-text with repeated log lines and bursts. */
    while (pos < TEXT_HALF) {
        s = lcg_next(s);
        int mode = (s >> 16) & 7;
        if (mode < 5) {
            int phrase = (s >> 8) & 15;
            int reps = 1 + ((s >> 4) & 3);
            for (int r = 0; r < reps && pos < TEXT_HALF; r++) {
                for (int k = 0; k < 24 && pos < TEXT_HALF; k++) {
                    raw[pos++] = (uint8_t)gen_text_phrase_byte(phrase, k);
                }
            }
        } else if (mode < 7 && pos >= 64) {
            int dist = 24 + ((s >> 6) & 255);
            if (dist > pos) {
                dist = pos;
            }
            int span = 12 + ((s >> 12) & 63);
            for (int k = 0; k < span && pos < TEXT_HALF; k++) {
                raw[pos] = raw[pos - dist];
                pos++;
            }
        } else {
            int span = 8 + ((s >> 8) & 31);
            for (int k = 0; k < span && pos < TEXT_HALF; k++) {
                s = lcg_next(s);
                raw[pos++] = (uint8_t)(32 + ((s >> 16) % 95));
            }
        }
    }

    /* Second 32 KiB: deterministic binary payload (RLE runs, structs, entropy). */
    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int kind = (s >> 16) & 7;
        if (kind < 2) {
            uint8_t fill = (uint8_t)((s >> 8) & 255);
            int run = 8 + ((s >> 2) & 63);
            for (int k = 0; k < run && pos < BLOCK_LEN; k++) {
                raw[pos++] = fill;
            }
        } else if (kind < 4 && pos >= 128) {
            int period = 1 + ((s >> 8) & 7);
            int span = 16 + ((s >> 11) & 63);
            for (int k = 0; k < span && pos < BLOCK_LEN; k++) {
                raw[pos] = raw[pos - period];
                pos++;
            }
        } else if (kind < 6 && pos >= 512) {
            int dist = 32 + ((s >> 6) & 511);
            int span = 16 + ((s >> 15) & 47);
            for (int k = 0; k < span && pos < BLOCK_LEN; k++) {
                raw[pos] = raw[pos - dist];
                pos++;
            }
        } else {
            int span = 12 + ((s >> 8) & 47);
            for (int k = 0; k < span && pos < BLOCK_LEN; k++) {
                s = lcg_next(s);
                raw[pos++] = (uint8_t)((s >> 15) & 255);
            }
        }
    }
}

static int emit_ext_len(uint8_t *dst, int op, int rem) {
    while (rem >= BYTE_MAX) {
        dst[op++] = (uint8_t)BYTE_MAX;
        rem -= BYTE_MAX;
    }
    dst[op++] = (uint8_t)rem;
    return op;
}

static CompStats lz4_compress_block(
    const uint8_t *src,
    int src_len,
    uint8_t *dst,
    int *htab
) {
    for (int i = 0; i < HASH_SIZE; i++) {
        htab[i] = -1;
    }

    int ip = 0;
    int anchor = 0;
    int op = 0;
    int seqs = 0;
    int lit_total = 0;
    int match_total = 0;
    int mflimit = src_len - MFLIMIT;
    int match_limit = src_len - LAST_LITERALS;
    int miss = SKIP_TRIGGER;

    if (src_len >= MFLIMIT + 1) {
        htab[hash4(src, 0)] = 0;
        ip = 1;
    }

    while (ip < mflimit) {
        int h = hash4(src, ip);
        int ref = htab[h];
        htab[h] = ip;

        int dist = ip - ref;
        if (ref >= 0 && dist > 0 && dist <= MAX_OFFSET && eq4(src, ref, ip)) {
            int lit_len = ip - anchor;
            int mlen = MIN_MATCH;
            while (ip + mlen < match_limit && src[ref + mlen] == src[ip + mlen]) {
                mlen++;
            }

            int lit_tok = lit_len < RUN_MASK ? lit_len : RUN_MASK;
            int m_extra = mlen - MIN_MATCH;
            int m_tok = m_extra < RUN_MASK ? m_extra : RUN_MASK;
            dst[op++] = (uint8_t)((lit_tok << 4) | m_tok);

            if (lit_len >= RUN_MASK) {
                op = emit_ext_len(dst, op, lit_len - RUN_MASK);
            }
            for (int k = 0; k < lit_len; k++) {
                dst[op++] = src[anchor + k];
            }

            dst[op++] = (uint8_t)(dist & BYTE_MAX);
            dst[op++] = (uint8_t)((dist >> WORD_SHIFT_1) & BYTE_MAX);

            if (m_extra >= RUN_MASK) {
                op = emit_ext_len(dst, op, m_extra - RUN_MASK);
            }

            seqs++;
            lit_total += lit_len;
            match_total += mlen;

            ip += mlen;
            anchor = ip;
            miss = SKIP_TRIGGER;
            if (ip < mflimit && ip >= 2) {
                htab[hash4(src, ip - 2)] = ip - 2;
            }
        } else {
            int step = miss >> SKIP_SHIFT;
            if (step < 1) {
                step = 1;
            }
            ip += step;
            miss++;
        }
    }

    int last_lits = src_len - anchor;
    int last_tok = last_lits < RUN_MASK ? last_lits : RUN_MASK;
    dst[op++] = (uint8_t)(last_tok << 4);
    if (last_lits >= RUN_MASK) {
        op = emit_ext_len(dst, op, last_lits - RUN_MASK);
    }
    for (int k = 0; k < last_lits; k++) {
        dst[op++] = src[anchor + k];
    }
    lit_total += last_lits;

    CompStats res;
    res.comp_len = op;
    res.seqs = seqs;
    res.lit_bytes = lit_total;
    res.match_bytes = match_total;
    return res;
}

static int lz4_decompress_block(
    const uint8_t *src,
    int comp_len,
    uint8_t *dst,
    int dst_cap,
    int *err_out
) {
    int ip = 0;
    int op = 0;
    int err = 0;

    while (ip < comp_len && err == 0) {
        int tok = (int)src[ip++];
        int lit_len = (tok >> 4) & RUN_MASK;
        if (lit_len == RUN_MASK) {
            int more = BYTE_MAX;
            while (more == BYTE_MAX) {
                if (ip >= comp_len) {
                    err = 1;
                    break;
                }
                more = (int)src[ip++];
                lit_len += more;
            }
        }
        if (err != 0 || ip + lit_len > comp_len || op + lit_len > dst_cap) {
            err = 1;
            break;
        }
        for (int k = 0; k < lit_len; k++) {
            dst[op++] = src[ip++];
        }
        if (ip >= comp_len) {
            break;
        }
        if (ip + 2 > comp_len) {
            err = 1;
            break;
        }
        int offset = (int)src[ip] | ((int)src[ip + 1] << WORD_SHIFT_1);
        ip += 2;
        if (offset <= 0 || offset > op) {
            err = 1;
            break;
        }
        int mlen = (tok & RUN_MASK) + MIN_MATCH;
        if ((tok & RUN_MASK) == RUN_MASK) {
            int more = BYTE_MAX;
            while (more == BYTE_MAX) {
                if (ip >= comp_len) {
                    err = 1;
                    break;
                }
                more = (int)src[ip++];
                mlen += more;
            }
        }
        if (err != 0 || op + mlen > dst_cap) {
            err = 1;
            break;
        }
        int mpos = op - offset;
        for (int k = 0; k < mlen; k++) {
            dst[op++] = dst[mpos + k];
        }
    }

    *err_out = err;
    return op;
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
    int total_blocks = BASE_BLOCKS * scale;

    uint8_t *raw = (uint8_t *)malloc((size_t)BLOCK_LEN);
    uint8_t *comp = (uint8_t *)malloc((size_t)COMP_CAP);
    uint8_t *rec = (uint8_t *)malloc((size_t)BLOCK_LEN);
    int *htab = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    if (!raw || !comp || !rec || !htab) {
        free(raw);
        free(comp);
        free(rec);
        free(htab);
        return 1;
    }

    int64_t raw_bytes = 0;
    int64_t comp_bytes = 0;
    int64_t sequences = 0;
    int64_t lit_bytes = 0;
    int64_t match_bytes = 0;
    int64_t mismatches = 0;
    int64_t dec_errors = 0;
    uint64_t h = FNV_OFFSET;

    for (int blk = 0; blk < total_blocks; blk++) {
        gen_block(blk, raw);
        CompStats cs = lz4_compress_block(raw, BLOCK_LEN, comp, htab);
        int dec_err = 0;
        int dec_len = lz4_decompress_block(comp, cs.comp_len, rec, BLOCK_LEN, &dec_err);
        int64_t mm = 0;
        for (int i = 0; i < BLOCK_LEN; i++) {
            if (raw[i] != rec[i]) {
                mm++;
            }
        }
        h = fnv_i64(h, cs.comp_len);
        h = fnv_bytes(h, comp, cs.comp_len);
        h = fnv_bytes(h, rec, BLOCK_LEN);

        raw_bytes += BLOCK_LEN;
        comp_bytes += cs.comp_len;
        sequences += cs.seqs;
        lit_bytes += cs.lit_bytes;
        match_bytes += cs.match_bytes;
        mismatches += mm;
        if (dec_len != BLOCK_LEN || dec_err != 0) {
            dec_errors++;
        }
    }

    h = fnv_i64(h, total_blocks);
    h = fnv_i64(h, raw_bytes);
    h = fnv_i64(h, comp_bytes);
    h = fnv_i64(h, sequences);
    h = fnv_i64(h, lit_bytes);
    h = fnv_i64(h, match_bytes);

    int64_t ratio_permille = (comp_bytes * PERMILLE_SCALE) / raw_bytes;
    int ok = mismatches == 0
        && dec_errors == 0
        && comp_bytes > 0
        && comp_bytes < raw_bytes
        && sequences > 0;

    printf(
        "w96_lz4_fast_block scale=%d blocks=%d raw_bytes=%lld comp_bytes=%lld"
        " ratio_permille=%lld sequences=%lld lit_bytes=%lld match_bytes=%lld"
        " mismatches=%lld ok=%d fnv1a=%016llx\n",
        scale,
        total_blocks,
        (long long)raw_bytes,
        (long long)comp_bytes,
        (long long)ratio_permille,
        (long long)sequences,
        (long long)lit_bytes,
        (long long)match_bytes,
        (long long)mismatches,
        ok ? 1 : 0,
        (unsigned long long)h
    );

    free(raw);
    free(comp);
    free(rec);
    free(htab);
    return ok ? 0 : 1;
}
