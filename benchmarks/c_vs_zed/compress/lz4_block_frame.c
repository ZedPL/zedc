/* Deterministic LZ4 4-Way Hash-Table Block + Frame Compressor & Decompressor Round-Trip Benchmark.
 * Compresses and decompresses a 256 KB mixed structured/text/binary buffer across 16 rounds,
 * verifying LZ4 Frame v1.6.1 XXH32 checksums and exact byte-for-byte round-trip parity.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BUF_LEN 262144
#define ROUNDS 16
#define BLOCK_MAX 65536
#define CHUNK_LEN 4096
#define HASH_LOG 12
#define HASH_SIZE (1 << HASH_LOG)
#define HASH_MASK (HASH_SIZE - 1)
#define HASH_WAYS 4
#define HT_LEN (HASH_SIZE * HASH_WAYS)
#define MIN_MATCH 4
#define MFLIMIT 12
#define LAST_LITERALS 5
#define MAX_DIST 65535

#define LZ4_MAGIC 0x184D2204U
#define LZ4_FLG 0x7CU
#define LZ4_BD 0x40U
#define UNCOMP_FLAG 0x80000000U
#define BSIZE_MASK 0x7FFFFFFFU

#define XXH_P1 2654435761U
#define XXH_P2 2246822519U
#define XXH_P3 3266489917U
#define XXH_P4 668265263U
#define XXH_P5 374761393U

#define FNV_INIT 0xcbf29ce484222325ULL
#define FNV_PRIME 0x00000100000001b3ULL

static const uint8_t BIN_MOTIF[16] = {
    90, 69, 68, 52, 16, 32, 48, 64, 170, 85, 15, 240, 19, 55, 66, 153
};

static uint32_t rotl32(uint32_t v, int r) {
    return (v << r) | (v >> (32 - r));
}

static uint32_t read_u32_le(const uint8_t *buf, int off) {
    return (uint32_t)buf[off]
        | ((uint32_t)buf[off + 1] << 8)
        | ((uint32_t)buf[off + 2] << 16)
        | ((uint32_t)buf[off + 3] << 24);
}

static void write_u32_le(uint8_t *buf, int *pos, uint32_t v) {
    int p = *pos;
    buf[p] = (uint8_t)(v & 0xFFU);
    buf[p + 1] = (uint8_t)((v >> 8) & 0xFFU);
    buf[p + 2] = (uint8_t)((v >> 16) & 0xFFU);
    buf[p + 3] = (uint8_t)((v >> 24) & 0xFFU);
    *pos = p + 4;
}

static uint32_t xxh32_buf(const uint8_t *buf, int off, int len, uint32_t seed) {
    uint32_t h32;
    int p = off;
    int end = off + len;
    if (len >= 16) {
        uint32_t v1 = seed + XXH_P1 + XXH_P2;
        uint32_t v2 = seed + XXH_P2;
        uint32_t v3 = seed;
        uint32_t v4 = seed - XXH_P1;
        int limit = end - 16;
        while (p <= limit) {
            v1 = rotl32(v1 + read_u32_le(buf, p) * XXH_P2, 13) * XXH_P1;
            v2 = rotl32(v2 + read_u32_le(buf, p + 4) * XXH_P2, 13) * XXH_P1;
            v3 = rotl32(v3 + read_u32_le(buf, p + 8) * XXH_P2, 13) * XXH_P1;
            v4 = rotl32(v4 + read_u32_le(buf, p + 12) * XXH_P2, 13) * XXH_P1;
            p += 16;
        }
        h32 = rotl32(v1, 1) + rotl32(v2, 7) + rotl32(v3, 12) + rotl32(v4, 18);
    } else {
        h32 = seed + XXH_P5;
    }
    h32 += (uint32_t)len;
    while (p + 4 <= end) {
        h32 = rotl32(h32 + read_u32_le(buf, p) * XXH_P3, 17) * XXH_P4;
        p += 4;
    }
    while (p < end) {
        h32 = rotl32(h32 + (uint32_t)buf[p] * XXH_P5, 11) * XXH_P1;
        p += 1;
    }
    h32 ^= h32 >> 15;
    h32 *= XXH_P2;
    h32 ^= h32 >> 13;
    h32 *= XXH_P3;
    h32 ^= h32 >> 16;
    return h32;
}

static uint32_t lcg_next(uint32_t s) {
    return s * 1664525U + 1013904223U;
}

static void emit_str(uint8_t *buf, int *pos, int end, const char *s, int slen) {
    int p = *pos;
    for (int i = 0; i < slen && p < end; i++) {
        buf[p++] = (uint8_t)s[i];
    }
    *pos = p;
}

static void emit_u32_dec(uint8_t *buf, int *pos, int end, uint32_t val, int width) {
    uint8_t tmp[12];
    int n = 0;
    uint32_t v = val;
    for (int i = 0; i < width; i++) {
        tmp[n++] = (uint8_t)('0' + (v % 10U));
        v /= 10U;
    }
    int p = *pos;
    for (int i = n - 1; i >= 0 && p < end; i--) {
        buf[p++] = tmp[i];
    }
    *pos = p;
}

static uint32_t fill_structured_chunk(uint8_t *buf, int start, int end, uint32_t rng, int seq0) {
    static const char *const SVCS[4] = { "ingest", "router", "worker", "ledger" };
    static const char *const LVLS[4] = { "INFO", "WARN", "PERF", "SYNC" };
    int p = start;
    int seq = seq0;
    while (p < end) {
        rng = lcg_next(rng);
        int svc = (int)((rng >> 16) & 3U);
        int lvl = (int)((rng >> 18) & 3U);
        uint32_t lat = ((rng >> 8) & 255U) + 10U;
        uint32_t code = ((rng >> 20) & 7U) == 0U ? 503U : 200U;
        emit_str(buf, &p, end, "{\"seq\":", 7);
        emit_u32_dec(buf, &p, end, (uint32_t)seq, 5);
        emit_str(buf, &p, end, ",\"svc\":\"", 8);
        emit_str(buf, &p, end, SVCS[svc], 6);
        emit_str(buf, &p, end, "\",\"lvl\":\"", 9);
        emit_str(buf, &p, end, LVLS[lvl], 4);
        emit_str(buf, &p, end, "\",\"code\":", 9);
        emit_u32_dec(buf, &p, end, code, 3);
        emit_str(buf, &p, end, ",\"us\":", 6);
        emit_u32_dec(buf, &p, end, lat, 3);
        emit_str(buf, &p, end, "}\n", 2);
        seq++;
    }
    return rng;
}

static uint32_t fill_text_chunk(uint8_t *buf, int start, int end, uint32_t rng) {
    static const char *const PHRASES[8] = {
        "the lz4 block codec compresses structured frames quickly; ",
        "hash tables locate four byte prefixes in constant time. ",
        "overlapping match copies expand short repeating motifs! ",
        "deterministic round trip checks guarantee zero corruption. ",
        "packet streams combine telemetry headers with binary runs: ",
        "memory bandwidth and branch prediction dominate throughput. ",
        "frame checksums validate both block payloads and content. ",
        "streaming buffers align cleanly across sixty four kb slabs.\n"
    };
    static const int PLENS[8] = { 58, 56, 56, 59, 59, 60, 58, 60 };
    int p = start;
    while (p < end) {
        rng = lcg_next(rng);
        int idx = (int)((rng >> 17) & 7U);
        emit_str(buf, &p, end, PHRASES[idx], PLENS[idx]);
    }
    return rng;
}

static uint32_t fill_rle_binary_chunk(uint8_t *buf, int start, int end, uint32_t rng) {
    int p = start;
    while (p < end) {
        rng = lcg_next(rng);
        int kind = (int)((rng >> 16) & 3U);
        int run = (int)((rng >> 8) & 31U) + 8;
        if (p + run > end) {
            run = end - p;
        }
        if (kind == 0) {
            uint8_t b = (uint8_t)((rng >> 24) & 0xFFU);
            for (int i = 0; i < run; i++) {
                buf[p++] = b;
            }
        } else if (kind == 1) {
            uint8_t b0 = (uint8_t)((rng >> 20) & 0xFFU);
            uint8_t b1 = (uint8_t)((rng >> 12) & 0xFFU);
            for (int i = 0; i < run; i++) {
                buf[p++] = (i & 1) == 0 ? b0 : b1;
            }
        } else if (kind == 2) {
            int off = (int)((rng >> 18) & 15U);
            for (int i = 0; i < run; i++) {
                buf[p++] = BIN_MOTIF[(off + i) & 15];
            }
        } else {
            for (int i = 0; i < run; i++) {
                rng = lcg_next(rng);
                buf[p++] = (uint8_t)((rng >> 24) & 0xFFU);
            }
        }
    }
    return rng;
}

static uint32_t fill_mixed_binary_chunk(uint8_t *buf, int start, int end, uint32_t rng) {
    int p = start;
    while (p < end) {
        rng = lcg_next(rng);
        int mode = (int)((rng >> 20) & 7U);
        if (mode < 3) {
            int k = (int)((rng >> 12) & 15U) + 4;
            int moff = (int)((rng >> 16) & 15U);
            for (int i = 0; i < k && p < end; i++) {
                buf[p++] = (uint8_t)(BIN_MOTIF[(moff + i) & 15] ^ (uint8_t)(mode * 17));
            }
        } else {
            int k = (int)((rng >> 12) & 15U) + 4;
            for (int i = 0; i < k && p < end; i++) {
                rng = lcg_next(rng);
                buf[p++] = (uint8_t)((rng >> 23) & 0xFFU);
            }
        }
    }
    return rng;
}

static void gen_mixed_buffer(uint8_t *buf, int len, int round) {
    uint32_t rng = 0x9E3779B9U ^ ((uint32_t)(round + 1) * 0x85EBCA6BU);
    int n_chunks = len / CHUNK_LEN;
    for (int c = 0; c < n_chunks; c++) {
        int start = c * CHUNK_LEN;
        int end = start + CHUNK_LEN;
        int kind = (c + round) & 3;
        if (kind == 0) {
            rng = fill_structured_chunk(buf, start, end, rng, round * 1000 + c * 16);
        } else if (kind == 1) {
            rng = fill_text_chunk(buf, start, end, rng);
        } else if (kind == 2) {
            rng = fill_rle_binary_chunk(buf, start, end, rng);
        } else {
            rng = fill_mixed_binary_chunk(buf, start, end, rng);
        }
    }
}

static void write_ext_len(uint8_t *out, int *op, int rem) {
    int p = *op;
    while (rem >= 255) {
        out[p++] = 255;
        rem -= 255;
    }
    out[p++] = (uint8_t)rem;
    *op = p;
}

static void ht_insert(int *ht, uint32_t val, int pos) {
    int base = (int)(((val * XXH_P1) >> (32 - HASH_LOG)) & HASH_MASK) * HASH_WAYS;
    ht[base + 3] = ht[base + 2];
    ht[base + 2] = ht[base + 1];
    ht[base + 1] = ht[base + 0];
    ht[base + 0] = pos;
}

typedef struct {
    int out_len;
    int64_t literals;
    int64_t matches;
} BlockStats;

static BlockStats lz4_compress_block(
    const uint8_t *src,
    int src_off,
    int src_len,
    uint8_t *dst,
    int dst_off,
    int *ht
) {
    for (int i = 0; i < HT_LEN; i++) {
        ht[i] = -1;
    }
    int op = dst_off;
    int ip = 0;
    int anchor = 0;
    int mflimit = src_len - MFLIMIT;
    int matchlimit = src_len - LAST_LITERALS;
    int64_t lit_total = 0;
    int64_t match_total = 0;

    if (src_len >= MFLIMIT + 1) {
        ht_insert(ht, read_u32_le(src, src_off), 0);
        ip = 1;
        while (ip < mflimit) {
            uint32_t cur = read_u32_le(src, src_off + ip);
            int base = (int)(((cur * XXH_P1) >> (32 - HASH_LOG)) & HASH_MASK) * HASH_WAYS;
            int best_len = 0;
            int best_ref = -1;
            for (int w = 0; w < HASH_WAYS; w++) {
                int cand = ht[base + w];
                if (cand >= 0 && (ip - cand) <= MAX_DIST
                    && read_u32_le(src, src_off + cand) == cur) {
                    int mlen = MIN_MATCH;
                    while (ip + mlen < matchlimit
                        && src[src_off + ip + mlen] == src[src_off + cand + mlen]) {
                        mlen++;
                    }
                    if (mlen > best_len) {
                        best_len = mlen;
                        best_ref = cand;
                    }
                }
            }
            ht[base + 3] = ht[base + 2];
            ht[base + 2] = ht[base + 1];
            ht[base + 1] = ht[base + 0];
            ht[base + 0] = ip;
            if (best_ref < 0) {
                ip++;
                continue;
            }
            int lit_len = ip - anchor;
            int off = ip - best_ref;
            int tok_lit = lit_len < 15 ? lit_len : 15;
            int tok_mat = (best_len - MIN_MATCH) < 15 ? (best_len - MIN_MATCH) : 15;
            dst[op++] = (uint8_t)((tok_lit << 4) | tok_mat);
            if (lit_len >= 15) {
                write_ext_len(dst, &op, lit_len - 15);
            }
            for (int k = 0; k < lit_len; k++) {
                dst[op++] = src[src_off + anchor + k];
            }
            dst[op++] = (uint8_t)(off & 0xFF);
            dst[op++] = (uint8_t)((off >> 8) & 0xFF);
            if (best_len - MIN_MATCH >= 15) {
                write_ext_len(dst, &op, best_len - MIN_MATCH - 15);
            }
            lit_total += lit_len;
            match_total += 1;
            int next_ip = ip + best_len;
            int ins_end = next_ip < mflimit ? next_ip : mflimit;
            for (int j = ip + 1; j < ins_end; j++) {
                ht_insert(ht, read_u32_le(src, src_off + j), j);
            }
            ip = next_ip;
            anchor = ip;
        }
    }

    int last_lit = src_len - anchor;
    int tok_last = last_lit < 15 ? last_lit : 15;
    dst[op++] = (uint8_t)(tok_last << 4);
    if (last_lit >= 15) {
        write_ext_len(dst, &op, last_lit - 15);
    }
    for (int k = 0; k < last_lit; k++) {
        dst[op++] = src[src_off + anchor + k];
    }
    lit_total += last_lit;

    BlockStats st = { op - dst_off, lit_total, match_total };
    return st;
}

static int lz4_decompress_block(
    const uint8_t *src,
    int src_off,
    int src_len,
    uint8_t *dst,
    int dst_off,
    int dst_cap
) {
    int ip = src_off;
    int iend = src_off + src_len;
    int op = dst_off;
    int oend = dst_off + dst_cap;
    while (ip < iend) {
        int tok = (int)src[ip++];
        int lit_len = tok >> 4;
        if (lit_len == 15) {
            while (ip < iend) {
                int s = (int)src[ip++];
                lit_len += s;
                if (s != 255) {
                    break;
                }
            }
        }
        if (ip + lit_len > iend || op + lit_len > oend) {
            return -1;
        }
        for (int k = 0; k < lit_len; k++) {
            dst[op++] = src[ip++];
        }
        if (ip >= iend) {
            break;
        }
        if (ip + 2 > iend) {
            return -1;
        }
        int off = (int)src[ip] | ((int)src[ip + 1] << 8);
        ip += 2;
        if (off <= 0 || op - off < dst_off) {
            return -1;
        }
        int mlen = (tok & 15) + MIN_MATCH;
        if ((tok & 15) == 15) {
            while (ip < iend) {
                int s = (int)src[ip++];
                mlen += s;
                if (s != 255) {
                    break;
                }
            }
        }
        if (op + mlen > oend) {
            return -1;
        }
        for (int k = 0; k < mlen; k++) {
            dst[op] = dst[op - off];
            op++;
        }
    }
    return op - dst_off;
}

typedef struct {
    int frame_len;
    int blocks;
    int64_t literals;
    int64_t matches;
} FrameEncStats;

static FrameEncStats encode_lz4_frame(
    const uint8_t *raw,
    int raw_len,
    uint8_t *frame,
    uint8_t *scratch,
    int *ht
) {
    int fp = 0;
    write_u32_le(frame, &fp, LZ4_MAGIC);
    frame[fp++] = LZ4_FLG;
    frame[fp++] = LZ4_BD;
    write_u32_le(frame, &fp, (uint32_t)raw_len);
    write_u32_le(frame, &fp, 0U);
    uint32_t hc = (xxh32_buf(frame, 4, 10, 0U) >> 8) & 0xFFU;
    frame[fp++] = (uint8_t)hc;

    int blocks = 0;
    int64_t tot_lits = 0;
    int64_t tot_matches = 0;
    for (int off = 0; off < raw_len; off += BLOCK_MAX) {
        int blen = raw_len - off;
        if (blen > BLOCK_MAX) {
            blen = BLOCK_MAX;
        }
        BlockStats bs = lz4_compress_block(raw, off, blen, scratch, 0, ht);
        if (bs.out_len < blen) {
            write_u32_le(frame, &fp, (uint32_t)bs.out_len);
            int pay_off = fp;
            for (int k = 0; k < bs.out_len; k++) {
                frame[fp++] = scratch[k];
            }
            uint32_t bchk = xxh32_buf(frame, pay_off, bs.out_len, 0U);
            write_u32_le(frame, &fp, bchk);
            tot_lits += bs.literals;
            tot_matches += bs.matches;
        } else {
            write_u32_le(frame, &fp, UNCOMP_FLAG | (uint32_t)blen);
            int pay_off = fp;
            for (int k = 0; k < blen; k++) {
                frame[fp++] = raw[off + k];
            }
            uint32_t bchk = xxh32_buf(frame, pay_off, blen, 0U);
            write_u32_le(frame, &fp, bchk);
            tot_lits += blen;
        }
        blocks++;
    }
    write_u32_le(frame, &fp, 0U);
    uint32_t cchk = xxh32_buf(raw, 0, raw_len, 0U);
    write_u32_le(frame, &fp, cchk);

    FrameEncStats fs = { fp, blocks, tot_lits, tot_matches };
    return fs;
}

static int decode_and_verify_frame(
    const uint8_t *frame,
    int frame_len,
    const uint8_t *expected,
    int exp_len,
    uint8_t *dec
) {
    if (frame_len < 23) {
        return 0;
    }
    if (read_u32_le(frame, 0) != LZ4_MAGIC) {
        return 0;
    }
    if (frame[4] != LZ4_FLG || frame[5] != LZ4_BD) {
        return 0;
    }
    uint32_t csize_lo = read_u32_le(frame, 6);
    uint32_t csize_hi = read_u32_le(frame, 10);
    if (csize_hi != 0U || (int)csize_lo != exp_len) {
        return 0;
    }
    uint32_t hc_exp = (xxh32_buf(frame, 4, 10, 0U) >> 8) & 0xFFU;
    if ((uint32_t)frame[14] != hc_exp) {
        return 0;
    }
    int fp = 15;
    int dp = 0;
    while (fp + 4 <= frame_len) {
        uint32_t bh = read_u32_le(frame, fp);
        fp += 4;
        if (bh == 0U) {
            break;
        }
        int is_uncomp = (bh & UNCOMP_FLAG) != 0U;
        int blen = (int)(bh & BSIZE_MASK);
        if (fp + blen + 4 > frame_len) {
            return 0;
        }
        uint32_t bchk_got = read_u32_le(frame, fp + blen);
        uint32_t bchk_exp = xxh32_buf(frame, fp, blen, 0U);
        if (bchk_got != bchk_exp) {
            return 0;
        }
        if (is_uncomp) {
            if (dp + blen > exp_len) {
                return 0;
            }
            for (int k = 0; k < blen; k++) {
                dec[dp++] = frame[fp + k];
            }
        } else {
            int n = lz4_decompress_block(frame, fp, blen, dec, dp, exp_len - dp);
            if (n < 0) {
                return 0;
            }
            dp += n;
        }
        fp += blen + 4;
    }
    if (dp != exp_len || fp + 4 != frame_len) {
        return 0;
    }
    uint32_t cchk_got = read_u32_le(frame, fp);
    uint32_t cchk_exp = xxh32_buf(dec, 0, exp_len, 0U);
    if (cchk_got != cchk_exp) {
        return 0;
    }
    for (int i = 0; i < exp_len; i++) {
        if (dec[i] != expected[i]) {
            return 0;
        }
    }
    return 1;
}

static uint64_t fnv64_bytes(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint64_t)buf[i];
        h *= FNV_PRIME;
    }
    return h;
}

int main(void) {
    uint8_t *raw = (uint8_t *)malloc((size_t)BUF_LEN);
    uint8_t *dec = (uint8_t *)malloc((size_t)BUF_LEN);
    uint8_t *frame = (uint8_t *)malloc((size_t)(BUF_LEN + 8192));
    uint8_t *scratch = (uint8_t *)malloc((size_t)(BLOCK_MAX + 4096));
    int *ht = (int *)malloc((size_t)HT_LEN * sizeof(int));
    if (!raw || !dec || !frame || !scratch || !ht) {
        return 2;
    }

    int64_t tot_raw = 0;
    int64_t tot_comp = 0;
    int64_t tot_blocks = 0;
    int64_t tot_lits = 0;
    int64_t tot_matches = 0;
    int verified = 0;
    uint64_t fnv = FNV_INIT;

    for (int r = 0; r < ROUNDS; r++) {
        gen_mixed_buffer(raw, BUF_LEN, r);
        FrameEncStats fs = encode_lz4_frame(raw, BUF_LEN, frame, scratch, ht);
        int ok = decode_and_verify_frame(frame, fs.frame_len, raw, BUF_LEN, dec);
        tot_raw += BUF_LEN;
        tot_comp += fs.frame_len;
        tot_blocks += fs.blocks;
        tot_lits += fs.literals;
        tot_matches += fs.matches;
        verified += ok;
        fnv = fnv64_bytes(fnv, frame, fs.frame_len);
    }

    printf(
        "lz4_block_frame rounds=%d bytes=%d raw_bytes=%lld comp_bytes=%lld "
        "blocks=%lld literals=%lld matches=%lld verified=%d/%d fnv64=%016llx\n",
        ROUNDS,
        BUF_LEN,
        (long long)tot_raw,
        (long long)tot_comp,
        (long long)tot_blocks,
        (long long)tot_lits,
        (long long)tot_matches,
        verified,
        ROUNDS,
        (unsigned long long)fnv
    );

    free(raw);
    free(dec);
    free(frame);
    free(scratch);
    free(ht);
    return (verified == ROUNDS) ? 0 : 1;
}
