/*
 * LZ4 4096-Entry Hash-Table Greedy Block Compressor + Decompressor with
 * Exact Byte-for-Byte Round-Trip Verification over 128 KiB Structured Text (C99).
 *
 * Bit-exact C99 counterpart to `comp_lz4_block_roundtrip.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 96,
    BLOCK_LEN = 131072,
    COMP_CAP = 140000,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MIN_MATCH = 4,
    MAX_OFFSET = 65535,
    MFLIMIT = 12,
    LAST_LITERALS = 5,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 1664525
};

static const int64_t HASH_MUL = 1640531527LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t raw_bytes;
    int64_t comp_bytes;
    int64_t sequences;
    int64_t lit_bytes;
    int64_t match_bytes;
    int64_t max_match;
    int64_t mismatches;
    int64_t dec_errors;
    U64 h;
} BenchAcc;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        h.hi = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t write_byte(int64_t *dst, int64_t pos, int64_t b) {
    if (pos < BLOCK_LEN) {
        dst[pos++] = b;
    }
    return pos;
}

static int64_t write_str(int64_t *dst, int64_t pos, const char *s) {
    for (size_t i = 0; s[i] != '\0' && pos < BLOCK_LEN; ++i) {
        dst[pos++] = (int64_t)(unsigned char)s[i];
    }
    return pos;
}

static int64_t write_digits(int64_t *dst, int64_t pos, int64_t v, int64_t n) {
    if (n == 3) {
        pos = write_byte(dst, pos, 48 + (v / 100) % 10);
    }
    pos = write_byte(dst, pos, 48 + (v / 10) % 10);
    return write_byte(dst, pos, 48 + v % 10);
}

static const char *tok4(int64_t kind, int64_t k) {
    static const char *const A[4] = {"INFO", "WARN", "DBUG", "PERF"};
    static const char *const B[4] = {"READ", "SYNC", "SCAN", "PACK"};
    return kind == 0 ? A[k & 3] : B[k & 3];
}

static const char *code_line(int64_t k) {
    static const char *const T[8] = {
        "local compress_step(pos: int) -> int {\n",
        "    if match_len >= 4 { out_pos = emit_seq(out_pos); }\n",
        "    else { ip = ip + 1; }\n",
        "    while ip < limit;\n",
        "    h = bitAnd(shr(word * 1640531527, 20), 4095);\n",
        "    offset = ip - ref_pos;\n",
        "    dec_len = lz4_decode(comp, comp_len, dst);\n",
        "    return out_pos;\n}\n"
    };
    return T[k & 7];
}

static void gen_block(int64_t blk, int64_t *raw) {
    int64_t rng = lcg_next((SEED_BASE + blk * SEED_STRIDE) & M31);
    int64_t pos = 0;
    int64_t rec = 0;
    while (pos < BLOCK_LEN) {
        rng = lcg_next(rng);
        int64_t reg = (blk + (rec >> 5)) & 3;
        if (reg == 0) {
            pos = write_str(raw, pos, "{\"id\":");
            pos = write_digits(raw, pos, 100 + ((rng >> 10) % 900), 3);
            pos = write_str(raw, pos, ",\"svc\":\"node-");
            pos = write_byte(raw, pos, 48 + (rec & 7));
            pos = write_str(raw, pos, "\",\"lvl\":\"");
            pos = write_str(raw, pos, tok4(0, (rng >> 18) & 3));
            pos = write_str(raw, pos, "\",\"ms\":");
            pos = write_digits(raw, pos, 10 + ((rng >> 12) % 89), 2);
            pos = write_str(raw, pos, ",\"tag\":\"");
            int64_t tlen = 6 + ((rng >> 20) & 7);
            for (int64_t k = 0; k < tlen; ++k) {
                pos = write_byte(raw, pos, 97 + ((rec + k * 3 + ((rng >> 8) & 3)) % 12));
            }
            pos = write_str(raw, pos, "\"}\n");
        } else if (reg == 1) {
            pos = write_str(raw, pos, "2026-12-");
            pos = write_digits(raw, pos, 10 + (rec & 15), 2);
            pos = write_str(raw, pos, ",shard-");
            pos = write_byte(raw, pos, 48 + ((rng >> 12) & 7));
            pos = write_str(raw, pos, ",op=");
            pos = write_str(raw, pos, tok4(1, (rng >> 16) & 3));
            pos = write_str(raw, pos, ",bytes=");
            pos = write_digits(raw, pos, 100 + ((rng >> 9) % 900), 3);
            pos = write_byte(raw, pos, 48 + (rec % 10));
            pos = write_str(raw, pos, ",status=OK\n");
        } else if (reg == 2) {
            int64_t ln = (rng >> 14) & 7;
            pos = write_str(raw, pos, code_line(ln));
            if ((rec & 3) == 0) {
                pos = write_str(raw, pos, code_line((ln + 1) & 7));
            }
            if ((rec & 15) == 0) {
                int64_t rlen = 16 + ((rng >> 8) & 15);
                for (int64_t k = 0; k < rlen; ++k) {
                    pos = write_byte(raw, pos, 61);
                }
                pos = write_byte(raw, pos, 10);
            }
        } else {
            pos = write_str(raw, pos, "<entry k=\"");
            pos = write_byte(raw, pos, 97 + ((rec + ((rng >> 10) & 7)) % 16));
            pos = write_byte(raw, pos, 97 + ((rec * 3 + ((rng >> 14) & 7)) % 16));
            pos = write_str(raw, pos, "\">LZ4 block compression matches repeated context strings (");
            pos = write_digits(raw, pos, (blk * 37 + rec) % 1000, 3);
            pos = write_str(raw, pos, ").</entry>\n");
        }
        rec += 1;
    }
}

static int64_t lz4_hash4(const int64_t *src, int64_t pos) {
    int64_t w = src[pos] | (src[pos + 1] << 8) | (src[pos + 2] << 16) | (src[pos + 3] << 24);
    return ((w * HASH_MUL) >> 20) & HASH_MASK;
}

static int64_t emit_extra_len(int64_t *dst, int64_t op, int64_t rem) {
    while (rem >= 255) {
        dst[op++] = 255;
        rem -= 255;
    }
    dst[op++] = rem;
    return op;
}

static int64_t lz4_compress_block(
    const int64_t *src,
    int64_t src_len,
    int64_t *dst,
    int64_t *htab,
    int64_t *out_seqs,
    int64_t *out_lits,
    int64_t *out_matches,
    int64_t *out_max_m
) {
    for (int64_t i = 0; i < HASH_SIZE; ++i) {
        htab[i] = -1;
    }
    int64_t mflimit = src_len - MFLIMIT;
    int64_t match_limit = src_len - LAST_LITERALS;
    int64_t ip = 0;
    int64_t anchor = 0;
    int64_t op = 0;
    int64_t seqs = 0;
    int64_t lits = 0;
    int64_t matches = 0;
    int64_t max_m = 0;

    while (ip < mflimit) {
        int64_t h = lz4_hash4(src, ip);
        int64_t ref = htab[h];
        htab[h] = ip;
        int64_t off = ip - ref;
        if (ref >= 0 && off >= 1 && off <= MAX_OFFSET &&
            src[ref] == src[ip] &&
            src[ref + 1] == src[ip + 1] &&
            src[ref + 2] == src[ip + 2] &&
            src[ref + 3] == src[ip + 3]) {
            int64_t mlen = MIN_MATCH;
            while (ip + mlen < match_limit && src[ref + mlen] == src[ip + mlen]) {
                mlen += 1;
            }
            int64_t lit_len = ip - anchor;
            int64_t ml_code = mlen - MIN_MATCH;
            int64_t tok_lit = lit_len < 15 ? lit_len : 15;
            int64_t tok_ml = ml_code < 15 ? ml_code : 15;
            dst[op++] = (tok_lit << 4) | tok_ml;
            if (lit_len >= 15) {
                op = emit_extra_len(dst, op, lit_len - 15);
            }
            for (int64_t k = 0; k < lit_len; ++k) {
                dst[op++] = src[anchor + k];
            }
            dst[op++] = off & 255;
            dst[op++] = (off >> 8) & 255;
            if (ml_code >= 15) {
                op = emit_extra_len(dst, op, ml_code - 15);
            }
            seqs += 1;
            lits += lit_len;
            matches += mlen;
            if (mlen > max_m) max_m = mlen;
            ip += mlen;
            anchor = ip;
            if (ip < mflimit) {
                htab[lz4_hash4(src, ip - 2)] = ip - 2;
            }
        } else {
            ip += 1;
        }
    }

    int64_t last_lits = src_len - anchor;
    int64_t tok_lit = last_lits < 15 ? last_lits : 15;
    dst[op++] = tok_lit << 4;
    if (last_lits >= 15) {
        op = emit_extra_len(dst, op, last_lits - 15);
    }
    for (int64_t k = 0; k < last_lits; ++k) {
        dst[op++] = src[anchor + k];
    }
    lits += last_lits;

    *out_seqs = seqs;
    *out_lits = lits;
    *out_matches = matches;
    *out_max_m = max_m;
    return op;
}

static int64_t lz4_decompress_block(
    const int64_t *src,
    int64_t src_len,
    int64_t *dst,
    int64_t dst_cap,
    int64_t *out_err
) {
    int64_t ip = 0;
    int64_t op = 0;
    int64_t err = 0;

    while (ip < src_len && err == 0) {
        int64_t tok = src[ip++];
        int64_t lit_len = (tok >> 4) & 15;
        if (lit_len == 15) {
            int64_t b = 255;
            while (b == 255 && ip < src_len) {
                b = src[ip++];
                lit_len += b;
            }
        }
        if (ip + lit_len > src_len || op + lit_len > dst_cap) {
            err = 1;
            break;
        }
        for (int64_t k = 0; k < lit_len; ++k) {
            dst[op++] = src[ip++];
        }
        if (ip >= src_len) {
            break;
        }
        if (ip + 2 > src_len) {
            err = 2;
            break;
        }
        int64_t off = src[ip] | (src[ip + 1] << 8);
        ip += 2;
        if (off <= 0 || off > op) {
            err = 3;
            break;
        }
        int64_t mlen = (tok & 15) + MIN_MATCH;
        if ((tok & 15) == 15) {
            int64_t b = 255;
            while (b == 255 && ip < src_len) {
                b = src[ip++];
                mlen += b;
            }
        }
        if (op + mlen > dst_cap) {
            err = 4;
            break;
        }
        int64_t mpos = op - off;
        for (int64_t k = 0; k < mlen; ++k) {
            dst[op + k] = dst[mpos + k];
        }
        op += mlen;
    }

    *out_err = err;
    return op;
}

static int64_t mix_arr(const int64_t *a, int64_t n) {
    int64_t acc = 1469598103;
    for (int64_t i = 0; i < n; ++i) {
        acc = ((acc ^ a[i]) * 16777619) & M31;
    }
    return acc;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc < 2) return 1;
    const char *s = argv[1];
    int64_t v = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') return 1;
        v = v * 10 + (int64_t)(s[i] - '0');
    }
    return v > 0 ? v : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_blocks = BASE_BLOCKS * scale;
    int64_t *raw = (int64_t *)calloc((size_t)BLOCK_LEN, sizeof(int64_t));
    int64_t *comp = (int64_t *)calloc((size_t)COMP_CAP, sizeof(int64_t));
    int64_t *rec = (int64_t *)calloc((size_t)BLOCK_LEN, sizeof(int64_t));
    int64_t *htab = (int64_t *)calloc((size_t)HASH_SIZE, sizeof(int64_t));
    if (!raw || !comp || !rec || !htab) {
        free(raw);
        free(comp);
        free(rec);
        free(htab);
        return 1;
    }

    BenchAcc acc;
    memset(&acc, 0, sizeof(acc));
    acc.h.hi = FNV_INIT_HI;
    acc.h.lo = FNV_INIT_LO;

    for (int64_t blk = 0; blk < total_blocks; ++blk) {
        gen_block(blk, raw);
        int64_t seqs = 0, lits = 0, matches = 0, max_m = 0, dec_err = 0;
        int64_t comp_len = lz4_compress_block(
            raw, BLOCK_LEN, comp, htab, &seqs, &lits, &matches, &max_m
        );
        int64_t dec_len = lz4_decompress_block(comp, comp_len, rec, BLOCK_LEN, &dec_err);
        int64_t mm = 0;
        for (int64_t i = 0; i < BLOCK_LEN; ++i) {
            mm += (rec[i] != raw[i]);
        }
        int64_t comp_mix = mix_arr(comp, comp_len);
        int64_t rec_mix = mix_arr(rec, BLOCK_LEN);
        acc.h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(acc.h, comp_len), seqs), comp_mix), rec_mix);
        acc.raw_bytes += BLOCK_LEN;
        acc.comp_bytes += comp_len;
        acc.sequences += seqs;
        acc.lit_bytes += lits;
        acc.match_bytes += matches;
        if (max_m > acc.max_match) acc.max_match = max_m;
        acc.mismatches += mm;
        if (dec_len != BLOCK_LEN || dec_err != 0) acc.dec_errors += 1;
    }

    int64_t milli_ratio = (acc.comp_bytes * 1000) / acc.raw_bytes;
    int64_t ok = (acc.mismatches == 0 && acc.dec_errors == 0 && acc.comp_bytes > 0 &&
                  acc.comp_bytes < acc.raw_bytes && acc.sequences > 0) ? 1 : 0;
    U64 h1 = fnv_i64(fnv_i64(fnv_i64(fnv_i64(acc.h, total_blocks), acc.raw_bytes),
                             acc.comp_bytes), acc.sequences);
    U64 hf = fnv_i64(fnv_i64(fnv_i64(h1, acc.lit_bytes), acc.match_bytes), acc.max_match);
    printf("comp_lz4_block_roundtrip scale=%" PRId64 " blocks=%" PRId64 " raw_bytes=%" PRId64
           " comp_bytes=%" PRId64 " milli_ratio=%" PRId64 " sequences=%" PRId64
           " lit_bytes=%" PRId64 " match_bytes=%" PRId64 " max_match=%" PRId64
           " mismatches=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx64 "%08" PRIx64 "\n",
           scale, total_blocks, acc.raw_bytes, acc.comp_bytes, milli_ratio, acc.sequences,
           acc.lit_bytes, acc.match_bytes, acc.max_match, acc.mismatches, ok, hf.hi, hf.lo);

    free(raw);
    free(comp);
    free(rec);
    free(htab);
    return ok ? 0 : 1;
}
