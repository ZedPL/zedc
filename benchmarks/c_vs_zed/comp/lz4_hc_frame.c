/*
 * Deterministic LZ4-HC Hash-Chain Compressor & Full Frame Decompressor with XXHash32 Verification.
 *
 * Generates 4 structured synthetic text/binary corpora per scale cycle (structured JSON logs,
 * pseudo-source code, RLE-rich binary telemetry packets, and mixed/high-entropy binary),
 * encodes standard LZ4 Frame Format v1.6.1 streams (magic 0x184D2204, FLG=0x7C, BD=0x40,
 * 8-byte content size, XXHash32 header checksum, LZ4-HC 4096-bucket hash-chain with 1-step lazy
 * matching, uncompressed-block fallback, per-block XXHash32 checksums, EndMark, and content
 * XXHash32 checksum), fully decodes and verifies all checksums plus byte-for-byte lossless
 * round-trip parity, and prints deterministic checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    FRAMES_PER_SCALE = 4,
    FRAME_LEN = 32768,
    BLOCK_MAX = 16384,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MIN_MATCH = 4,
    LAST_LITERALS = 5,
    MFLIMIT = 12,
    MAX_CHAIN = 48,
    NICE_LEN = 128,
    MAX_DIST = 65535
};

static const uint32_t XXH_P1 = 2654435761U;
static const uint32_t XXH_P2 = 2246822519U;
static const uint32_t XXH_P3 = 3266489917U;
static const uint32_t XXH_P4 = 668265263U;
static const uint32_t XXH_P5 = 374761393U;

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static inline uint32_t rotl32(uint32_t v, int r) {
    return (v << r) | (v >> (32 - r));
}

static inline uint32_t read_u32_le(const uint8_t *buf, int64_t off) {
    return (uint32_t)buf[off] | ((uint32_t)buf[off + 1] << 8) |
           ((uint32_t)buf[off + 2] << 16) | ((uint32_t)buf[off + 3] << 24);
}

static inline uint32_t xxh32_round(uint32_t acc, uint32_t lane) {
    acc += lane * XXH_P2;
    acc = rotl32(acc, 13);
    acc *= XXH_P1;
    return acc;
}

static uint32_t xxh32_slice(const uint8_t *buf, int64_t start, int64_t len) {
    int64_t p = start;
    int64_t end = start + len;
    uint32_t h;
    if (len >= 16) {
        uint32_t v1 = XXH_P1 + XXH_P2;
        uint32_t v2 = XXH_P2;
        uint32_t v3 = 0U;
        uint32_t v4 = 0U - XXH_P1;
        while (p + 16 <= end) {
            v1 = xxh32_round(v1, read_u32_le(buf, p));
            v2 = xxh32_round(v2, read_u32_le(buf, p + 4));
            v3 = xxh32_round(v3, read_u32_le(buf, p + 8));
            v4 = xxh32_round(v4, read_u32_le(buf, p + 12));
            p += 16;
        }
        h = rotl32(v1, 1) + rotl32(v2, 7) + rotl32(v3, 12) + rotl32(v4, 18);
    } else {
        h = XXH_P5;
    }
    h += (uint32_t)len;
    while (p + 4 <= end) {
        h += read_u32_le(buf, p) * XXH_P3;
        h = rotl32(h, 17) * XXH_P4;
        p += 4;
    }
    while (p < end) {
        h += (uint32_t)buf[p] * XXH_P5;
        h = rotl32(h, 11) * XXH_P1;
        p += 1;
    }
    h ^= h >> 15;
    h *= XXH_P2;
    h ^= h >> 13;
    h *= XXH_P3;
    h ^= h >> 16;
    return h;
}

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static inline uint32_t lcg_next(uint32_t s) {
    return s * 1664525U + 1013904223U;
}

static int64_t push_str(uint8_t *dst, int64_t pos, int64_t limit, const char *s) {
    while (*s != '\0' && pos < limit) {
        dst[pos++] = (uint8_t)(*s++);
    }
    return pos;
}

static int64_t push_dec4(uint8_t *dst, int64_t pos, int64_t limit, uint32_t v) {
    uint32_t d0 = (v / 1000U) % 10U;
    uint32_t d1 = (v / 100U) % 10U;
    uint32_t d2 = (v / 10U) % 10U;
    uint32_t d3 = v % 10U;
    if (pos < limit) dst[pos++] = (uint8_t)(48U + d0);
    if (pos < limit) dst[pos++] = (uint8_t)(48U + d1);
    if (pos < limit) dst[pos++] = (uint8_t)(48U + d2);
    if (pos < limit) dst[pos++] = (uint8_t)(48U + d3);
    return pos;
}

static void gen_corpus_json(uint8_t *dst, int64_t len, uint32_t seed) {
    static const char *const LVLS[4] = {"INFO", "WARN", "DEBG", "TRCE"};
    static const char *const EPS[4] = {
        "/api/v2/items/", "/api/v2/orders/", "/api/v2/users/", "/api/v2/stats/"
    };
    int64_t pos = 0;
    uint32_t rec = 0;
    while (pos < len) {
        seed = lcg_next(seed);
        uint32_t lvl = (seed >> 16) & 3U;
        uint32_t ep = (seed >> 18) & 3U;
        uint32_t st = ((seed >> 20) & 7U) == 0U ? 503U : 200U;
        uint32_t lat = (seed >> 8) & 1023U;
        pos = push_str(dst, pos, len, "{\"ts\":1700");
        pos = push_dec4(dst, pos, len, rec);
        pos = push_str(dst, pos, len, ",\"lvl\":\"");
        pos = push_str(dst, pos, len, LVLS[lvl]);
        pos = push_str(dst, pos, len, "\",\"ep\":\"");
        pos = push_str(dst, pos, len, EPS[ep]);
        pos = push_dec4(dst, pos, len, (seed >> 12) & 4095U);
        pos = push_str(dst, pos, len, "\",\"st\":");
        pos = push_dec4(dst, pos, len, st);
        pos = push_str(dst, pos, len, ",\"lat\":");
        pos = push_dec4(dst, pos, len, lat);
        pos = push_str(dst, pos, len, ",\"ok\":true}\n");
        rec++;
    }
}

static void gen_corpus_code(uint8_t *dst, int64_t len, uint32_t seed) {
    static const char *const LINES[4] = {
        "    val = compute_step(acc, idx, delta);\n",
        "    if (val > limit) { acc = mix_hash(acc, val); }\n",
        "    emit_token(out_buf, lit_pos, match_len);\n",
        "    chain_head[bucket] = cur_pos + stride;\n"
    };
    int64_t pos = 0;
    uint32_t fn_id = 0;
    while (pos < len) {
        pos = push_str(dst, pos, len, "local step_fn_");
        pos = push_dec4(dst, pos, len, fn_id & 63U);
        pos = push_str(dst, pos, len, "(acc: int, idx: int) -> int {\n");
        for (int k = 0; k < 4 && pos < len; k++) {
            seed = lcg_next(seed);
            uint32_t li = (seed >> 16) & 3U;
            pos = push_str(dst, pos, len, LINES[li]);
        }
        pos = push_str(dst, pos, len, "    acc\n}\n");
        fn_id++;
    }
}

static void gen_corpus_binary_rle(uint8_t *dst, int64_t len, uint32_t seed) {
    static const uint8_t MOTIF[16] = {
        0x5A, 0x45, 0x44, 0x34, 0x10, 0x20, 0x30, 0x40,
        0xAA, 0x55, 0x0F, 0xF0, 0x13, 0x37, 0x42, 0x99
    };
    int64_t pos = 0;
    uint32_t rec = 0;
    while (pos < len) {
        int64_t r = pos & 63;
        if (r < 4) {
            dst[pos] = MOTIF[r];
        } else if (r == 4) {
            dst[pos] = (uint8_t)(rec & 255U);
        } else if (r == 5) {
            dst[pos] = (uint8_t)((rec >> 8) & 255U);
        } else if (r < 24) {
            dst[pos] = (uint8_t)((rec & 3U) == 0U ? 0U : ((rec & 3U) * 17U));
        } else if (r < 40) {
            dst[pos] = (uint8_t)((MOTIF[(r - 24) & 15] + (rec & 7U)) & 255U);
        } else {
            seed = lcg_next(seed);
            dst[pos] = (uint8_t)((seed >> 20) & 255U);
        }
        pos++;
        if ((pos & 63) == 0) rec++;
    }
}

static void gen_corpus_mixed(uint8_t *dst, int64_t len, uint32_t seed) {
    static const uint8_t MOTIF[16] = {
        0xDE, 0xAD, 0xBE, 0xEF, 0xCA, 0xFE, 0xBA, 0xBE,
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88
    };
    for (int64_t i = 0; i < len; i++) {
        if (i < BLOCK_MAX) {
            int64_t blk = (i / 48) & 1;
            if (blk == 0) {
                dst[i] = MOTIF[i & 15];
            } else {
                seed = lcg_next(seed);
                dst[i] = (uint8_t)((seed >> 20) & 255U);
            }
        } else {
            seed = lcg_next(seed);
            dst[i] = (uint8_t)((seed >> 16) & 255U);
        }
    }
}

static void gen_corpus(uint8_t *dst, int64_t len, int64_t frame_idx) {
    uint32_t seed = XXH_P1 + (uint32_t)frame_idx * XXH_P2;
    int64_t ctype = frame_idx & 3;
    if (ctype == 0) {
        gen_corpus_json(dst, len, seed);
    } else if (ctype == 1) {
        gen_corpus_code(dst, len, seed);
    } else if (ctype == 2) {
        gen_corpus_binary_rle(dst, len, seed);
    } else {
        gen_corpus_mixed(dst, len, seed);
    }
}

typedef struct {
    int64_t best_len;
    int64_t best_off;
} MatchRes;

static inline int64_t hash4(const uint8_t *src, int64_t abs_pos) {
    uint32_t v = read_u32_le(src, abs_pos);
    return (int64_t)((v * XXH_P1) >> 20) & HASH_MASK;
}

static inline void insert_pos(int64_t *head, int64_t *chain, const uint8_t *src,
                              int64_t base, int64_t rel_pos) {
    int64_t h = hash4(src, base + rel_pos);
    chain[rel_pos] = head[h];
    head[h] = rel_pos;
}

static MatchRes find_best_match(const uint8_t *src, int64_t base, int64_t rel_pos,
                                int64_t match_limit, const int64_t *head,
                                const int64_t *chain) {
    int64_t h = hash4(src, base + rel_pos);
    int64_t cand = head[h];
    int64_t best_len = 0;
    int64_t best_off = 0;
    int64_t steps = 0;
    uint8_t b0 = src[base + rel_pos];
    uint8_t b3 = src[base + rel_pos + 3];

    while (cand >= 0 && steps < MAX_CHAIN) {
        int64_t off = rel_pos - cand;
        if (off > 0 && off <= MAX_DIST) {
            int ok = (src[base + cand] == b0 && src[base + cand + 3] == b3);
            if (ok && best_len >= MIN_MATCH && rel_pos + best_len < match_limit) {
                if (src[base + cand + best_len] != src[base + rel_pos + best_len]) {
                    ok = 0;
                }
            }
            if (ok) {
                int64_t ml = 0;
                while (rel_pos + ml < match_limit &&
                       src[base + cand + ml] == src[base + rel_pos + ml]) {
                    ml++;
                }
                if (ml >= MIN_MATCH && ml > best_len) {
                    best_len = ml;
                    best_off = off;
                    if (best_len >= NICE_LEN) break;
                }
            }
        }
        cand = chain[cand];
        steps++;
    }
    MatchRes r = {best_len, best_off};
    return r;
}

typedef struct {
    int64_t out_len;
    int64_t matches;
    int64_t lazy_wins;
} BlockCompRes;

static int64_t emit_ext_len(uint8_t *out, int64_t op, int64_t rem) {
    while (rem >= 255) {
        out[op++] = 255;
        rem -= 255;
    }
    out[op++] = (uint8_t)rem;
    return op;
}

static int64_t emit_sequence(uint8_t *out, int64_t op, const uint8_t *src, int64_t base,
                             int64_t anchor, int64_t lit_len, int64_t mlen, int64_t moff) {
    int64_t lit_tok = lit_len < 15 ? lit_len : 15;
    int64_t m_base = mlen - MIN_MATCH;
    int64_t m_tok = m_base < 15 ? m_base : 15;
    out[op++] = (uint8_t)((lit_tok << 4) | m_tok);
    if (lit_len >= 15) {
        op = emit_ext_len(out, op, lit_len - 15);
    }
    for (int64_t i = 0; i < lit_len; i++) {
        out[op++] = src[base + anchor + i];
    }
    out[op++] = (uint8_t)(moff & 255);
    out[op++] = (uint8_t)((moff >> 8) & 255);
    if (m_base >= 15) {
        op = emit_ext_len(out, op, m_base - 15);
    }
    return op;
}

static BlockCompRes compress_block_hc(const uint8_t *src, int64_t base, int64_t blen,
                                      uint8_t *out, int64_t *head, int64_t *chain) {
    for (int64_t i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int64_t i = 0; i < blen; i++) chain[i] = -1;

    int64_t mflimit = blen - MFLIMIT;
    int64_t match_limit = blen - LAST_LITERALS;
    int64_t anchor = 0;
    int64_t pos = 0;
    int64_t op = 0;
    int64_t matches = 0;
    int64_t lazy_wins = 0;

    while (pos <= mflimit) {
        MatchRes m1 = find_best_match(src, base, pos, match_limit, head, chain);
        insert_pos(head, chain, src, base, pos);
        if (m1.best_len < MIN_MATCH) {
            pos++;
            continue;
        }
        int64_t use_pos = pos;
        int64_t use_len = m1.best_len;
        int64_t use_off = m1.best_off;
        if (pos + 1 <= mflimit && m1.best_len < NICE_LEN) {
            MatchRes m2 = find_best_match(src, base, pos + 1, match_limit, head, chain);
            if (m2.best_len > m1.best_len + 1) {
                insert_pos(head, chain, src, base, pos + 1);
                use_pos = pos + 1;
                use_len = m2.best_len;
                use_off = m2.best_off;
                lazy_wins++;
            }
        }
        op = emit_sequence(out, op, src, base, anchor, use_pos - anchor, use_len, use_off);
        matches++;
        int64_t end_ins = use_pos + use_len - 1;
        if (end_ins > mflimit) end_ins = mflimit;
        for (int64_t p = use_pos + 1; p <= end_ins; p++) {
            insert_pos(head, chain, src, base, p);
        }
        pos = use_pos + use_len;
        anchor = pos;
    }

    int64_t rem = blen - anchor;
    int64_t lit_tok = rem < 15 ? rem : 15;
    out[op++] = (uint8_t)(lit_tok << 4);
    if (rem >= 15) {
        op = emit_ext_len(out, op, rem - 15);
    }
    for (int64_t i = 0; i < rem; i++) {
        out[op++] = src[base + anchor + i];
    }

    BlockCompRes r = {op, matches, lazy_wins};
    return r;
}

static int64_t push_u32_le(uint8_t *dst, int64_t pos, uint32_t v) {
    dst[pos++] = (uint8_t)(v & 255U);
    dst[pos++] = (uint8_t)((v >> 8) & 255U);
    dst[pos++] = (uint8_t)((v >> 16) & 255U);
    dst[pos++] = (uint8_t)((v >> 24) & 255U);
    return pos;
}

typedef struct {
    int64_t frame_bytes;
    int64_t blocks;
    int64_t matches;
    int64_t lazy_wins;
    int64_t raw_blocks;
    uint32_t content_xxh;
} FrameEncRes;

static FrameEncRes encode_lz4_frame(const uint8_t *src, int64_t len, uint8_t *frame_out,
                                    uint8_t *blk_tmp, int64_t *head, int64_t *chain) {
    int64_t op = 0;
    op = push_u32_le(frame_out, op, 0x184D2204U);
    frame_out[op++] = 0x7CU;
    frame_out[op++] = 0x40U;
    op = push_u32_le(frame_out, op, (uint32_t)(len & 0xFFFFFFFFLL));
    op = push_u32_le(frame_out, op, (uint32_t)((len >> 32) & 0xFFFFFFFFLL));
    uint32_t hc = (xxh32_slice(frame_out, 4, 10) >> 8) & 255U;
    frame_out[op++] = (uint8_t)hc;

    int64_t blocks = 0;
    int64_t matches = 0;
    int64_t lazy_wins = 0;
    int64_t raw_blocks = 0;

    for (int64_t off = 0; off < len; off += BLOCK_MAX) {
        int64_t blen = len - off;
        if (blen > BLOCK_MAX) blen = BLOCK_MAX;
        BlockCompRes br = compress_block_hc(src, off, blen, blk_tmp, head, chain);
        blocks++;
        matches += br.matches;
        lazy_wins += br.lazy_wins;
        if (br.out_len < blen) {
            op = push_u32_le(frame_out, op, (uint32_t)br.out_len);
            memcpy(frame_out + op, blk_tmp, (size_t)br.out_len);
            uint32_t bxxh = xxh32_slice(frame_out, op, br.out_len);
            op += br.out_len;
            op = push_u32_le(frame_out, op, bxxh);
        } else {
            raw_blocks++;
            op = push_u32_le(frame_out, op, (uint32_t)blen | 0x80000000U);
            memcpy(frame_out + op, src + off, (size_t)blen);
            uint32_t bxxh = xxh32_slice(frame_out, op, blen);
            op += blen;
            op = push_u32_le(frame_out, op, bxxh);
        }
    }

    op = push_u32_le(frame_out, op, 0U);
    uint32_t cxxh = xxh32_slice(src, 0, len);
    op = push_u32_le(frame_out, op, cxxh);

    FrameEncRes r = {op, blocks, matches, lazy_wins, raw_blocks, cxxh};
    return r;
}

typedef struct {
    int64_t ok;
    int64_t rle_copies;
} FrameDecRes;

static FrameDecRes decode_and_verify_frame(const uint8_t *frame, int64_t flen,
                                           const uint8_t *orig, int64_t orig_len,
                                           uint8_t *dec_out) {
    FrameDecRes fail = {0, 0};
    if (flen < 19) return fail;
    if (read_u32_le(frame, 0) != 0x184D2204U) return fail;
    if (frame[4] != 0x7CU || frame[5] != 0x40U) return fail;
    int64_t csize = (int64_t)read_u32_le(frame, 6) | ((int64_t)read_u32_le(frame, 10) << 32);
    uint32_t hc_exp = (xxh32_slice(frame, 4, 10) >> 8) & 255U;
    if ((uint32_t)frame[14] != hc_exp) return fail;
    if (csize != orig_len) return fail;

    int64_t p = 15;
    int64_t dop = 0;
    int64_t rle_copies = 0;

    while (1) {
        if (p + 4 > flen) return fail;
        uint32_t bhdr = read_u32_le(frame, p);
        p += 4;
        if (bhdr == 0U) break;
        int is_raw = (bhdr & 0x80000000U) != 0U;
        int64_t bsize = (int64_t)(bhdr & 0x7FFFFFFFU);
        if (p + bsize + 4 > flen) return fail;
        uint32_t bxxh_calc = xxh32_slice(frame, p, bsize);
        uint32_t bxxh_stored = read_u32_le(frame, p + bsize);
        if (bxxh_calc != bxxh_stored) return fail;

        if (is_raw) {
            if (dop + bsize > orig_len) return fail;
            memcpy(dec_out + dop, frame + p, (size_t)bsize);
            dop += bsize;
        } else {
            int64_t bp = p;
            int64_t bend = p + bsize;
            while (bp < bend) {
                uint8_t tok = frame[bp++];
                int64_t lit_len = (tok >> 4) & 15;
                if (lit_len == 15) {
                    while (bp < bend) {
                        uint8_t ex = frame[bp++];
                        lit_len += ex;
                        if (ex != 255) break;
                    }
                }
                if (bp + lit_len > bend || dop + lit_len > orig_len) return fail;
                for (int64_t i = 0; i < lit_len; i++) {
                    dec_out[dop++] = frame[bp++];
                }
                if (bp >= bend) break;
                if (bp + 2 > bend) return fail;
                int64_t moff = (int64_t)frame[bp] | ((int64_t)frame[bp + 1] << 8);
                bp += 2;
                if (moff <= 0 || moff > dop) return fail;
                int64_t mlen = (tok & 15) + MIN_MATCH;
                if ((tok & 15) == 15) {
                    while (bp < bend) {
                        uint8_t ex = frame[bp++];
                        mlen += ex;
                        if (ex != 255) break;
                    }
                }
                if (dop + mlen > orig_len) return fail;
                if (moff < mlen) rle_copies++;
                for (int64_t i = 0; i < mlen; i++) {
                    dec_out[dop] = dec_out[dop - moff];
                    dop++;
                }
            }
        }
        p += bsize + 4;
    }

    if (p + 4 != flen || dop != orig_len) return fail;
    uint32_t cxxh_calc = xxh32_slice(dec_out, 0, dop);
    uint32_t cxxh_stored = read_u32_le(frame, p);
    if (cxxh_calc != cxxh_stored) return fail;
    if (memcmp(dec_out, orig, (size_t)orig_len) != 0) return fail;

    FrameDecRes ok_res = {1, rle_copies};
    return ok_res;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    int saw = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c >= 48 && c <= 57) {
            acc = acc * 10 + (int64_t)(c - 48);
            saw = 1;
        } else {
            break;
        }
    }
    return (saw && acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1 ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_frames = scale * FRAMES_PER_SCALE;

    uint8_t *raw = (uint8_t *)malloc((size_t)FRAME_LEN);
    uint8_t *dec = (uint8_t *)malloc((size_t)FRAME_LEN);
    uint8_t *frame = (uint8_t *)malloc((size_t)(FRAME_LEN + 4096));
    uint8_t *blk_tmp = (uint8_t *)malloc((size_t)(BLOCK_MAX + 2048));
    int64_t *head = (int64_t *)malloc((size_t)HASH_SIZE * sizeof(int64_t));
    int64_t *chain = (int64_t *)malloc((size_t)BLOCK_MAX * sizeof(int64_t));

    int64_t tot_raw = 0;
    int64_t tot_comp = 0;
    int64_t tot_blocks = 0;
    int64_t tot_matches = 0;
    int64_t tot_lazy = 0;
    int64_t tot_rle = 0;
    int64_t tot_raw_blocks = 0;
    int64_t tot_ok = 0;
    uint32_t comb_xxh = 0U;
    uint64_t fnv = FNV_OFFSET;

    for (int64_t fi = 0; fi < n_frames; fi++) {
        gen_corpus(raw, FRAME_LEN, fi);
        FrameEncRes er = encode_lz4_frame(raw, FRAME_LEN, frame, blk_tmp, head, chain);
        FrameDecRes dr = decode_and_verify_frame(frame, er.frame_bytes, raw, FRAME_LEN, dec);

        tot_raw += FRAME_LEN;
        tot_comp += er.frame_bytes;
        tot_blocks += er.blocks;
        tot_matches += er.matches;
        tot_lazy += er.lazy_wins;
        tot_rle += dr.rle_copies;
        tot_raw_blocks += er.raw_blocks;
        tot_ok += dr.ok;
        comb_xxh = rotl32(comb_xxh ^ er.content_xxh, 7) + XXH_P1;
        for (int64_t i = 0; i < er.frame_bytes; i++) {
            fnv = fnv_byte(fnv, frame[i]);
        }
    }

    printf("lz4_hc_frame scale=%" PRId64 " frames=%" PRId64 " blocks=%" PRId64
           " raw_bytes=%" PRId64 " comp_bytes=%" PRId64 " matches=%" PRId64
           " lazy_wins=%" PRId64 " rle_copies=%" PRId64 " raw_blocks=%" PRId64
           " verify=%" PRId64 "/%" PRId64 " xxh32=%08" PRIx32 " fnv64=%016" PRIx64 "\n",
           scale, n_frames, tot_blocks, tot_raw, tot_comp, tot_matches, tot_lazy, tot_rle,
           tot_raw_blocks, tot_ok, n_frames, comb_xxh, fnv);

    free(raw);
    free(dec);
    free(frame);
    free(blk_tmp);
    free(head);
    free(chain);
    return 0;
}
