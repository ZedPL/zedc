/*
 * LZ4-Style Hash-Table Block Compressor + Streaming Decompressor + Round-Trip Benchmark (C99).
 *
 * Generates N * 4 deterministic 16 KiB mixed realistic text/JSON/repetitive-log/RLE blocks
 * (1x: N=1 -> 64 KiB, 8x: N=8 -> 512 KiB, exact O(N) scaling), compresses each block with a
 * 4096-entry 4-byte-prefix multiplicative-hash LZ4 block encoder (token nibbles, 255-byte
 * extended lengths, 2-byte little-endian offset, greedy match-length extension, min match 4),
 * decompresses with a full streaming decoder (handling overlapping RLE copies offset < len),
 * asserts exact byte-for-byte round-trip equality, and reports Adler-32 + FNV-1a-64 checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_SIZE = 16384,
    BLOCKS_PER_SCALE = 4,
    COMP_CAP = 16640,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MIN_MATCH = 4,
    LAST_LITERALS = 5,
    MF_LIMIT = 12,
    MAX_OFFSET = 65535,
    ADLER_MOD = 65521
};

static const uint32_t HASH_MUL = 1640531527u;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline int hash4_bytes(uint32_t b0, uint32_t b1, uint32_t b2, uint32_t b3) {
    uint32_t v = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
    return (int)(((uint32_t)(v * HASH_MUL)) >> 20) & HASH_MASK;
}

static inline uint64_t fnv64_update(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = (h ^ (uint64_t)buf[i]) * FNV64_PRIME;
    }
    return h;
}

typedef struct {
    uint32_t s1;
    uint32_t s2;
    int64_t mismatches;
} VerifyRes;

static VerifyRes verify_and_adler32(
    const uint8_t *raw,
    const uint8_t *dec,
    int len,
    uint32_t s1_0,
    uint32_t s2_0
) {
    uint64_t s1 = (uint64_t)s1_0;
    uint64_t s2 = (uint64_t)s2_0;
    int64_t mm = 0;
    for (int i = 0; i < len; i++) {
        uint8_t d = dec[i];
        if (raw[i] != d) {
            mm++;
        }
        s1 += (uint64_t)d;
        s2 += s1;
    }
    VerifyRes out = {(uint32_t)(s1 % (uint64_t)ADLER_MOD), (uint32_t)(s2 % (uint64_t)ADLER_MOD), mm};
    return out;
}

static const char *phrase_at(int idx) {
    static const char *const phrases[8] = {
        "{\"ts\":1735042800,\"svc\":\"ingest\",\"lvl\":\"INFO\",\"reg\":\"us-w2\",\"ms\":",
        "{\"ts\":1735042801,\"svc\":\"auth\",\"lvl\":\"WARN\",\"reg\":\"eu-c1\",\"code\":",
        "[2026-12-24T11:21:08Z] INFO worker=04 shard=0012 status=OK depth=",
        "[2026-12-24T11:21:09Z] WARN worker=07 shard=0019 status=RETRY ms=",
        "POST /v2/stream/blocks HTTP/1.1 200 16384 \"lz4-cli/1.9\" id=",
        "GET /v2/health/metrics HTTP/1.1 200 4096 \"probe/2.4\" node=",
        "metric.lz4.block.ratio=2.84 host=prod-node-03 env=prod seq=",
        "event=checkpoint_commit wal_lsn=0x004A9F20 dirty=64 tx="
    };
    return phrases[idx & 7];
}

static int append_phrase(uint8_t *buf, int pos, int limit, const char *s) {
    for (int i = 0; s[i] != '\0' && pos < limit; i++) {
        buf[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int append_byte(uint8_t *buf, int pos, int limit, uint8_t b) {
    if (pos < limit) {
        buf[pos++] = b;
    }
    return pos;
}

static int emit_rand_ascii(uint8_t *buf, int pos, int limit, int count, int64_t *seed_io) {
    int64_t sd = *seed_io;
    for (int k = 0; k < count && pos < limit; k++) {
        sd = lcg_next(sd);
        buf[pos++] = (uint8_t)(33 + (int)((sd >> 8) & 63));
    }
    *seed_io = sd;
    return append_byte(buf, pos, limit, (uint8_t)'\n');
}

static int emit_rle_pattern(uint8_t *buf, int pos, int limit, int count, int kind, int block_id) {
    for (int k = 0; k < count && pos < limit; k++) {
        uint8_t b;
        if (kind == 0) {
            b = (uint8_t)'=';
        } else if (kind == 1) {
            b = (k & 1) == 0 ? (uint8_t)'-' : (uint8_t)'=';
        } else if (kind == 2) {
            int r = k % 3;
            b = (r == 0) ? (uint8_t)'=' : ((r == 1) ? (uint8_t)(35 + (block_id & 3)) : (uint8_t)'*');
        } else {
            int r = k & 3;
            b = (r == 0) ? (uint8_t)'l' : ((r == 1) ? (uint8_t)'o' : ((r == 2) ? (uint8_t)'g' : (uint8_t)':'));
        }
        buf[pos++] = b;
    }
    return append_byte(buf, pos, limit, (uint8_t)'\n');
}

static void generate_block(uint8_t *buf, int limit, int block_id) {
    int64_t seed = (246353424LL + (int64_t)block_id * 104729LL) & 2147483647LL;
    int pos = 0;
    int rec = 0;
    while (pos < limit) {
        seed = lcg_next(seed);
        int mode = (int)((seed >> 4) & 15);
        if (rec == 3) {
            pos = emit_rand_ascii(buf, pos, limit, 288, &seed);
        } else if (rec == 7) {
            pos = emit_rle_pattern(buf, pos, limit, 300, 2, block_id);
        } else if (mode < 10) {
            int pidx = (int)((seed >> 8) & 7);
            pos = append_phrase(buf, pos, limit, phrase_at(pidx));
            seed = lcg_next(seed);
            int sub = (int)((seed >> 4) & 7);
            if (sub < 4) {
                int digs = 3 + (int)((seed >> 8) & 7);
                for (int k = 0; k < digs && pos < limit; k++) {
                    seed = lcg_next(seed);
                    buf[pos++] = (uint8_t)(48 + (int)((seed >> 8) % 10));
                }
                if (pidx < 2) {
                    pos = append_byte(buf, pos, limit, (uint8_t)'}');
                }
                pos = append_byte(buf, pos, limit, (uint8_t)'\n');
            } else if (sub < 6) {
                int cnt = 12 + (int)((seed >> 8) & 15);
                for (int k = 0; k < cnt && pos < limit; k++) {
                    seed = lcg_next(seed);
                    buf[pos++] = (uint8_t)(97 + (int)((seed >> 8) & 15));
                }
                pos = append_byte(buf, pos, limit, (uint8_t)'\n');
            } else {
                int run = 10 + (int)((seed >> 8) & 31);
                for (int k = 0; k < run && pos < limit; k++) {
                    buf[pos++] = (uint8_t)' ';
                }
                pos = append_byte(buf, pos, limit, (uint8_t)'\n');
            }
        } else if (mode < 13) {
            seed = lcg_next(seed);
            int kind = (int)((seed >> 4) & 3);
            int cnt = 20 + (int)((seed >> 8) & 31);
            pos = emit_rle_pattern(buf, pos, limit, cnt, kind, block_id);
        } else {
            int cnt = 20 + (int)((seed >> 8) & 31);
            pos = emit_rand_ascii(buf, pos, limit, cnt, &seed);
        }
        rec++;
    }
}

static int emit_ext_len(uint8_t *comp, int op, int rem) {
    while (rem >= 255) {
        comp[op++] = 255u;
        rem -= 255;
    }
    comp[op++] = (uint8_t)rem;
    return op;
}

typedef struct {
    int comp_len;
    int matches;
    int rle_matches;
} CompStats;

static CompStats lz4_compress_block(const uint8_t *src, int src_len, uint8_t *comp, int *ht) {
    for (int i = 0; i < HASH_SIZE; i++) {
        ht[i] = -1;
    }
    int mflimit = src_len - MF_LIMIT;
    int match_limit = src_len - LAST_LITERALS;
    int anchor = 0;
    int ip = 0;
    int op = 0;
    int matches = 0;
    int rle_matches = 0;

    while (ip < mflimit) {
        uint8_t b0 = src[ip];
        uint8_t b1 = src[ip + 1];
        uint8_t b2 = src[ip + 2];
        uint8_t b3 = src[ip + 3];
        int h = hash4_bytes(b0, b1, b2, b3);
        int ref = ht[h];
        ht[h] = ip;
        if (ref >= 0 && (ip - ref) <= MAX_OFFSET
            && src[ref] == b0
            && src[ref + 1] == b1
            && src[ref + 2] == b2
            && src[ref + 3] == b3) {
            int ml = MIN_MATCH;
            while (ip + ml < match_limit && src[ref + ml] == src[ip + ml]) {
                ml++;
            }
            int lit_len = ip - anchor;
            int ml_code = ml - MIN_MATCH;
            int tok_lit = (lit_len < 15) ? lit_len : 15;
            int tok_ml = (ml_code < 15) ? ml_code : 15;
            comp[op++] = (uint8_t)((tok_lit << 4) | tok_ml);
            if (lit_len >= 15) {
                op = emit_ext_len(comp, op, lit_len - 15);
            }
            for (int k = 0; k < lit_len; k++) {
                comp[op++] = src[anchor + k];
            }
            int offset = ip - ref;
            comp[op++] = (uint8_t)(offset & 255);
            comp[op++] = (uint8_t)((offset >> 8) & 255);
            if (ml_code >= 15) {
                op = emit_ext_len(comp, op, ml_code - 15);
            }
            matches++;
            if (offset < ml) {
                rle_matches++;
            }
            ip += ml;
            anchor = ip;
            if (ip < mflimit && ip >= 2) {
                int p2 = ip - 2;
                ht[hash4_bytes(src[p2], src[p2 + 1], src[p2 + 2], src[p2 + 3])] = p2;
            }
        } else {
            ip++;
        }
    }

    int last_lits = src_len - anchor;
    int tok_lit = (last_lits < 15) ? last_lits : 15;
    comp[op++] = (uint8_t)(tok_lit << 4);
    if (last_lits >= 15) {
        op = emit_ext_len(comp, op, last_lits - 15);
    }
    for (int k = 0; k < last_lits; k++) {
        comp[op++] = src[anchor + k];
    }

    CompStats st = {op, matches, rle_matches};
    return st;
}

static int lz4_decompress_block(const uint8_t *comp, int comp_len, uint8_t *dec, int dst_cap) {
    int ip = 0;
    int op = 0;
    while (ip < comp_len) {
        int token = (int)comp[ip++];
        int lit_len = token >> 4;
        if (lit_len == 15) {
            int b = 255;
            while (b == 255 && ip < comp_len) {
                b = (int)comp[ip++];
                lit_len += b;
            }
        }
        if (ip + lit_len > comp_len || op + lit_len > dst_cap) {
            return -1;
        }
        for (int k = 0; k < lit_len; k++) {
            dec[op + k] = comp[ip + k];
        }
        ip += lit_len;
        op += lit_len;
        if (ip >= comp_len) {
            break;
        }
        if (ip + 2 > comp_len) {
            return -1;
        }
        int offset = (int)comp[ip] | ((int)comp[ip + 1] << 8);
        ip += 2;
        if (offset < 1 || offset > op) {
            return -1;
        }
        int ml = token & 15;
        if (ml == 15) {
            int b = 255;
            while (b == 255 && ip < comp_len) {
                b = (int)comp[ip++];
                ml += b;
            }
        }
        int match_len = ml + MIN_MATCH;
        if (op + match_len > dst_cap) {
            return -1;
        }
        int match_pos = op - offset;
        for (int k = 0; k < match_len; k++) {
            dec[op + k] = dec[match_pos + k];
        }
        op += match_len;
    }
    return op;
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
    int num_blocks = scale * BLOCKS_PER_SCALE;

    uint8_t *raw = (uint8_t *)malloc((size_t)BLOCK_SIZE);
    uint8_t *comp = (uint8_t *)malloc((size_t)COMP_CAP);
    uint8_t *dec = (uint8_t *)malloc((size_t)BLOCK_SIZE);
    int *ht = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    if (!raw || !comp || !dec || !ht) {
        free(raw);
        free(comp);
        free(dec);
        free(ht);
        return 1;
    }

    int64_t total_raw = 0;
    int64_t total_comp = 0;
    int64_t total_matches = 0;
    int64_t total_rle = 0;
    int64_t mismatches = 0;
    int bad_blocks = 0;
    uint32_t adler_s1 = 1u;
    uint32_t adler_s2 = 0u;
    uint64_t comp_fnv = FNV64_OFFSET;

    for (int blk = 0; blk < num_blocks; blk++) {
        generate_block(raw, BLOCK_SIZE, blk);
        CompStats cs = lz4_compress_block(raw, BLOCK_SIZE, comp, ht);
        int dec_len = lz4_decompress_block(comp, cs.comp_len, dec, BLOCK_SIZE);
        if (dec_len != BLOCK_SIZE) {
            bad_blocks++;
            mismatches += BLOCK_SIZE;
        } else {
            VerifyRes vr = verify_and_adler32(raw, dec, BLOCK_SIZE, adler_s1, adler_s2);
            adler_s1 = vr.s1;
            adler_s2 = vr.s2;
            mismatches += vr.mismatches;
        }
        total_raw += (int64_t)BLOCK_SIZE;
        total_comp += (int64_t)cs.comp_len;
        total_matches += (int64_t)cs.matches;
        total_rle += (int64_t)cs.rle_matches;
        comp_fnv = fnv64_update(comp_fnv, comp, cs.comp_len);
    }

    uint32_t adler_u32 = (adler_s2 << 16) | adler_s1;
    int64_t ratio_x1000 = (total_comp > 0) ? ((total_raw * 1000LL) / total_comp) : 0;

    printf("lz4_compress scale=%d blocks=%d block_size=%d raw_bytes=%lld\n",
           scale, num_blocks, BLOCK_SIZE, (long long)total_raw);
    printf("result comp_bytes=%lld ratio_x1000=%lld matches=%lld rle_matches=%lld "
           "mismatches=%lld adler32=%08x comp_fnv64=%016llx\n",
           (long long)total_comp,
           (long long)ratio_x1000,
           (long long)total_matches,
           (long long)total_rle,
           (long long)mismatches,
           adler_u32,
           (unsigned long long)comp_fnv);

    free(raw);
    free(comp);
    free(dec);
    free(ht);

    return (mismatches == 0 && bad_blocks == 0) ? 0 : 1;
}
