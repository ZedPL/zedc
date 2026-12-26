/*
 * LZ4-HC Block Codec Benchmark (C99 reference)
 *
 * Implements a deterministic LZ4-HC hash-chain match finder with 1-step and
 * 2-step lazy matching, standard LZ4 literal/match token block encoder, and
 * exact roundtrip decoder with overlapping RLE copy support, byte-for-byte
 * verification, and 64-bit FNV-1a checksums across 4 synthetic entropy regimes.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_SIZE 16384
#define BLOCKS_PER_SCALE 8
#define HASH_SIZE 4096
#define HASH_MASK 4095
#define HASH_MUL 2654435761U
#define MIN_MATCH 4
#define LAST_LITERALS 5
#define MF_LIMIT 12
#define MAX_DISTANCE 65535
#define CHAIN_LIMIT 48
#define GOOD_MATCH 128
#define MAX_SCALE 1000000

#define FNV64_OFFSET 0xcbf29ce484222325ULL
#define FNV64_PRIME 0x00000100000001b3ULL

typedef struct {
    int best_len;
    int best_off;
    int steps;
} MatchRes;

typedef struct {
    uint8_t *buf;
    int len;
    int cap;
    int64_t matches;
    int64_t lazy_wins;
    int64_t lazy2_wins;
    int64_t literals;
    int64_t chain_steps;
} CompOut;

static uint32_t next_rng(uint32_t s) {
    return s * 1664525U + 1013904223U;
}

static uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV64_PRIME;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_byte(h, (uint8_t)(v & 0xFFU));
    h = fnv_byte(h, (uint8_t)((v >> 8) & 0xFFU));
    h = fnv_byte(h, (uint8_t)((v >> 16) & 0xFFU));
    h = fnv_byte(h, (uint8_t)((v >> 24) & 0xFFU));
    return h;
}

static int hash4(const uint8_t *src, int p) {
    uint32_t v = (uint32_t)src[p]
        | ((uint32_t)src[p + 1] << 8)
        | ((uint32_t)src[p + 2] << 16)
        | ((uint32_t)src[p + 3] << 24);
    return (int)(((v * HASH_MUL) >> 20) & HASH_MASK);
}

static int push_str(uint8_t *dst, int len, const char *s) {
    for (int i = 0; s[i] != '\0' && len < BLOCK_SIZE; i++) {
        dst[len++] = (uint8_t)s[i];
    }
    return len;
}

static int push_d2(uint8_t *dst, int len, int v) {
    int x = v - (v / 100) * 100;
    if (len < BLOCK_SIZE) dst[len++] = (uint8_t)(48 + x / 10);
    if (len < BLOCK_SIZE) dst[len++] = (uint8_t)(48 + (x - (x / 10) * 10));
    return len;
}

static int push_hex4(uint8_t *dst, int len, uint32_t v) {
    static const char hex[] = "0123456789abcdef";
    for (int k = 3; k >= 0 && len < BLOCK_SIZE; k--) {
        dst[len++] = (uint8_t)hex[(v >> (k * 4)) & 15U];
    }
    return len;
}

static void gen_regime_json(int blk, uint8_t *dst) {
    uint32_t rng = 0x13579BDFU ^ ((uint32_t)blk * 2654435761U);
    int len = 0;
    int rec = 0;
    while (len < BLOCK_SIZE) {
        rng = next_rng(rng);
        int shard = (int)((rng >> 16) & 7U);
        int code = (int)((rng >> 20) & 3U);
        len = push_str(dst, len, "{\"id\":");
        len = push_hex4(dst, len, (uint32_t)((blk * 97 + rec) & 0xFFFF));
        len = push_str(dst, len, ",\"node\":\"edge-0");
        if (len < BLOCK_SIZE) dst[len++] = (uint8_t)(48 + shard);
        len = push_str(dst, len, "\",\"status\":\"");
        if (code == 0) {
            len = push_str(dst, len, "OK\",\"lat_us\":");
        } else if (code == 1) {
            len = push_str(dst, len, "HIT\",\"lat_us\":");
        } else if (code == 2) {
            len = push_str(dst, len, "MISS\",\"lat_us\":");
        } else {
            len = push_str(dst, len, "RETRY\",\"lat_us\":");
        }
        len = push_d2(dst, len, (int)((rng >> 8) % 97U));
        len = push_str(dst, len, ",\"region\":\"us-west-2\"}\n");
        rec++;
    }
}

static void gen_regime_log(int blk, uint8_t *dst) {
    uint32_t rng = 0x2468ACE1U ^ ((uint32_t)blk * 2246822519U);
    int len = 0;
    int line = 0;
    while (len < BLOCK_SIZE) {
        rng = next_rng(rng);
        int lvl = (int)((rng >> 16) & 3U);
        len = push_str(dst, len, "2026-12-25T18:");
        len = push_d2(dst, len, (line / 60) % 60);
        if (len < BLOCK_SIZE) dst[len++] = ':';
        len = push_d2(dst, len, line % 60);
        if (lvl == 0) {
            len = push_str(dst, len, " INFO  worker.codec block_flush bytes=16384 crc=");
        } else if (lvl == 1) {
            len = push_str(dst, len, " DEBUG worker.codec hash_chain probe_depth=48 crc=");
        } else if (lvl == 2) {
            len = push_str(dst, len, " WARN  worker.codec backpressure queue=16 crc=");
        } else {
            len = push_str(dst, len, " INFO  worker.codec lazy_match gain=3 crc=");
        }
        len = push_hex4(dst, len, (rng >> 12) & 0xFFFFU);
        if (len < BLOCK_SIZE) dst[len++] = '\n';
        if ((line & 7) == 5 && len >= 96) {
            int back = 32 + (int)((rng >> 24) & 63U);
            int copy_n = 24 + (int)((rng >> 18) & 31U);
            int src_off = len - back;
            for (int k = 0; k < copy_n && len < BLOCK_SIZE; k++) {
                dst[len++] = dst[src_off + k];
            }
        }
        line++;
    }
}

static void gen_regime_rle(int blk, uint8_t *dst) {
    static const uint8_t pat4[4] = {0x4C, 0x5A, 0x34, 0x48};
    static const uint8_t pat7[7] = {0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70};
    uint32_t rng = 0x55AA33CCU ^ ((uint32_t)blk * 3266489917U);
    int len = 0;
    int seg = 0;
    while (len < BLOCK_SIZE) {
        rng = next_rng(rng);
        int mode = seg & 3;
        int run_len = 16 + (int)((rng >> 16) % 310U);
        if (mode == 0) {
            uint8_t val = (uint8_t)((rng >> 24) & 0xFFU);
            for (int k = 0; k < run_len && len < BLOCK_SIZE; k++) {
                dst[len++] = val;
            }
        } else if (mode == 1) {
            for (int k = 0; k < run_len && len < BLOCK_SIZE; k++) {
                dst[len++] = pat4[k & 3];
            }
        } else if (mode == 2) {
            for (int k = 0; k < run_len && len < BLOCK_SIZE; k++) {
                dst[len++] = pat7[k % 7];
            }
        } else {
            int lit_n = 8 + (int)((rng >> 20) & 31U);
            for (int k = 0; k < lit_n && len < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[len++] = (uint8_t)((rng >> 24) & 0xFFU);
            }
        }
        seg++;
    }
}

static void gen_regime_mixed(int blk, uint8_t *dst) {
    static const uint32_t motifs[8] = {
        0xEFBEADDEU, 0x40302010U, 0xBEBAFECA, 0x88776655U,
        0x99443322U, 0x01EFCDABU, 0x93827160U, 0x98BADCFEU
    };
    uint32_t rng = 0x9E3779B9U ^ ((uint32_t)blk * 668265263U);
    int len = 0;
    while (len < BLOCK_SIZE) {
        rng = next_rng(rng);
        int kind = (int)((rng >> 24) & 7U);
        if (kind < 3) {
            int lit_n = 20 + (int)((rng >> 12) % 300U);
            for (int k = 0; k < lit_n && len < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[len++] = (uint8_t)((rng >> 24) & 0xFFU);
            }
        } else if (kind < 6) {
            int m = (int)((rng >> 16) & 7U);
            int reps = 3 + (int)((rng >> 20) & 7U);
            uint32_t w = motifs[m];
            for (int r = 0; r < reps && len < BLOCK_SIZE; r++) {
                for (int b = 0; b < 4 && len < BLOCK_SIZE; b++) {
                    dst[len++] = (uint8_t)((w >> (b * 8)) & 0xFFU);
                }
            }
        } else {
            if (len >= 128) {
                int back = 16 + (int)((rng >> 12) % (uint32_t)(len < 4096 ? len - 16 : 4080));
                int copy_n = 12 + (int)((rng >> 16) % 64U);
                int src_off = len - back;
                for (int k = 0; k < copy_n && len < BLOCK_SIZE; k++) {
                    dst[len++] = dst[src_off + k];
                }
            } else {
                dst[len++] = (uint8_t)((rng >> 24) & 0xFFU);
            }
        }
    }
}

static void gen_block(int blk, uint8_t *dst) {
    int r = blk & 3;
    if (r == 0) {
        gen_regime_json(blk, dst);
    } else if (r == 1) {
        gen_regime_log(blk, dst);
    } else if (r == 2) {
        gen_regime_rle(blk, dst);
    } else {
        gen_regime_mixed(blk, dst);
    }
}

static void insert_pos(const uint8_t *src, int *head, int *chain, int p) {
    int h = hash4(src, p);
    chain[p] = head[h];
    head[h] = p;
}

static MatchRes find_best_match(
    const uint8_t *src,
    const int *head,
    const int *chain,
    int p,
    int match_limit
) {
    MatchRes res = {0, 0, 0};
    int h = hash4(src, p);
    int cand = head[h];
    int steps = 0;
    int best_len = MIN_MATCH - 1;
    int best_off = 0;
    int max_len = match_limit - p;
    uint8_t b0 = src[p];
    uint8_t b1 = src[p + 1];
    uint8_t b2 = src[p + 2];
    uint8_t b3 = src[p + 3];

    while (cand >= 0 && steps < CHAIN_LIMIT) {
        int dist = p - cand;
        if (dist <= 0 || dist > MAX_DISTANCE) {
            break;
        }
        steps++;
        if (best_len < max_len
            && src[cand + best_len] == src[p + best_len]
            && src[cand] == b0
            && src[cand + 1] == b1
            && src[cand + 2] == b2
            && src[cand + 3] == b3) {
            int mlen = 4;
            while (mlen < max_len && src[cand + mlen] == src[p + mlen]) {
                mlen++;
            }
            if (mlen > best_len) {
                best_len = mlen;
                best_off = dist;
                if (best_len >= GOOD_MATCH) {
                    break;
                }
            }
        }
        cand = chain[cand];
    }

    if (best_len >= MIN_MATCH) {
        res.best_len = best_len;
        res.best_off = best_off;
    }
    res.steps = steps;
    return res;
}

static void comp_push(CompOut *co, uint8_t b) {
    if (co->len >= co->cap) {
        int ncap = co->cap == 0 ? 4096 : co->cap * 2;
        uint8_t *nbuf = (uint8_t *)realloc(co->buf, (size_t)ncap);
        if (!nbuf) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
        co->buf = nbuf;
        co->cap = ncap;
    }
    co->buf[co->len++] = b;
}

static void write_ext_len(CompOut *co, int rem) {
    while (rem >= 255) {
        comp_push(co, 255);
        rem -= 255;
    }
    comp_push(co, (uint8_t)rem);
}

static void emit_sequence(
    CompOut *co,
    const uint8_t *src,
    int anchor,
    int lit_len,
    int match_off,
    int match_len
) {
    int ml_code = match_len - MIN_MATCH;
    int tok_hi = lit_len < 15 ? lit_len : 15;
    int tok_lo = ml_code < 15 ? ml_code : 15;
    comp_push(co, (uint8_t)((tok_hi << 4) | tok_lo));
    if (lit_len >= 15) {
        write_ext_len(co, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        comp_push(co, src[anchor + i]);
    }
    comp_push(co, (uint8_t)(match_off & 0xFF));
    comp_push(co, (uint8_t)((match_off >> 8) & 0xFF));
    if (ml_code >= 15) {
        write_ext_len(co, ml_code - 15);
    }
}

static void emit_last_literals(CompOut *co, const uint8_t *src, int anchor, int lit_len) {
    int tok_hi = lit_len < 15 ? lit_len : 15;
    comp_push(co, (uint8_t)(tok_hi << 4));
    if (lit_len >= 15) {
        write_ext_len(co, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        comp_push(co, src[anchor + i]);
    }
}

static void lz4hc_compress(const uint8_t *src, int *head, int *chain, CompOut *co) {
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < BLOCK_SIZE; i++) chain[i] = -1;

    co->len = 0;
    co->matches = 0;
    co->lazy_wins = 0;
    co->lazy2_wins = 0;
    co->literals = 0;
    co->chain_steps = 0;

    int mflimit = BLOCK_SIZE - MF_LIMIT;
    int match_limit = BLOCK_SIZE - LAST_LITERALS;
    int anchor = 0;
    int p = 0;

    while (p <= mflimit) {
        MatchRes m0 = find_best_match(src, head, chain, p, match_limit);
        co->chain_steps += m0.steps;
        insert_pos(src, head, chain, p);

        if (m0.best_len < MIN_MATCH) {
            p++;
            continue;
        }

        int mp = p;
        int mlen = m0.best_len;
        int moff = m0.best_off;

        if (p + 1 <= mflimit && mlen < GOOD_MATCH) {
            MatchRes m1 = find_best_match(src, head, chain, p + 1, match_limit);
            co->chain_steps += m1.steps;
            insert_pos(src, head, chain, p + 1);
            if (m1.best_len > mlen + 1) {
                mp = p + 1;
                mlen = m1.best_len;
                moff = m1.best_off;
                co->lazy_wins++;

                if (p + 2 <= mflimit && mlen < GOOD_MATCH) {
                    MatchRes m2 = find_best_match(src, head, chain, p + 2, match_limit);
                    co->chain_steps += m2.steps;
                    insert_pos(src, head, chain, p + 2);
                    if (m2.best_len > mlen + 1) {
                        mp = p + 2;
                        mlen = m2.best_len;
                        moff = m2.best_off;
                        co->lazy2_wins++;
                    }
                }
            }
        }

        int lit_len = mp - anchor;
        emit_sequence(co, src, anchor, lit_len, moff, mlen);
        co->matches++;
        co->literals += lit_len;

        int next_p = mp + mlen;
        int ins_start = mp + 1;
        if (ins_start <= p + 1 && p + 1 <= mflimit && m0.best_len < GOOD_MATCH) {
            ins_start = p + 2;
        }
        if (mp == p + 1 && p + 2 <= mflimit && mlen < GOOD_MATCH) {
            ins_start = p + 3;
        }
        if (mp == p + 2) {
            ins_start = p + 3;
        }
        int ins_end = next_p < mflimit + 1 ? next_p : mflimit + 1;
        for (int q = ins_start; q < ins_end; q++) {
            insert_pos(src, head, chain, q);
        }

        anchor = next_p;
        p = next_p;
    }

    int rem_lit = BLOCK_SIZE - anchor;
    emit_last_literals(co, src, anchor, rem_lit);
    co->literals += rem_lit;
}

static int lz4_decode(const uint8_t *comp, int comp_len, uint8_t *dec) {
    int ip = 0;
    int op = 0;

    while (ip < comp_len) {
        uint8_t tok = comp[ip++];
        int lit_len = (int)(tok >> 4);
        int ml_lo = (int)(tok & 15);

        if (lit_len == 15) {
            while (ip < comp_len) {
                uint8_t b = comp[ip++];
                lit_len += (int)b;
                if (b != 255) break;
            }
        }
        if (ip + lit_len > comp_len || op + lit_len > BLOCK_SIZE) {
            return -1;
        }
        for (int i = 0; i < lit_len; i++) {
            dec[op++] = comp[ip++];
        }
        if (ip == comp_len) {
            break;
        }
        if (ip + 2 > comp_len) {
            return -1;
        }
        int off = (int)comp[ip] | ((int)comp[ip + 1] << 8);
        ip += 2;
        if (off <= 0 || off > op) {
            return -1;
        }
        int mlen = ml_lo + MIN_MATCH;
        if (ml_lo == 15) {
            while (ip < comp_len) {
                uint8_t b = comp[ip++];
                mlen += (int)b;
                if (b != 255) break;
            }
        }
        if (op + mlen > BLOCK_SIZE) {
            return -1;
        }
        for (int i = 0; i < mlen; i++) {
            dec[op] = dec[op - off];
            op++;
        }
    }
    return op;
}

static int parse_scale_str(const char *s) {
    int acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int i = 0; ok && s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= MAX_SCALE) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= MAX_SCALE) ? acc : 1;
}

static int parse_cli_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_scale_str(argv[i + 1]);
            i++;
        } else if (i == 1) {
            scale = parse_scale_str(argv[i]);
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int num_blocks = scale * BLOCKS_PER_SCALE;

    uint8_t src[BLOCK_SIZE];
    uint8_t dec[BLOCK_SIZE];
    int head[HASH_SIZE];
    int chain[BLOCK_SIZE];
    CompOut co;
    memset(&co, 0, sizeof(co));

    int64_t raw_bytes = 0;
    int64_t comp_bytes = 0;
    int64_t matches = 0;
    int64_t lazy_wins = 0;
    int64_t lazy2_wins = 0;
    int64_t literals = 0;
    int64_t chain_steps = 0;
    int blocks_ok = 0;
    int64_t mismatches = 0;
    uint64_t raw_fnv = FNV64_OFFSET;
    uint64_t comp_fnv = FNV64_OFFSET;
    uint64_t dec_fnv = FNV64_OFFSET;

    for (int blk = 0; blk < num_blocks; blk++) {
        gen_block(blk, src);
        for (int i = 0; i < BLOCK_SIZE; i++) {
            raw_fnv = fnv_byte(raw_fnv, src[i]);
        }

        lz4hc_compress(src, head, chain, &co);
        comp_fnv = fnv_u32(comp_fnv, (uint32_t)co.len);
        for (int i = 0; i < co.len; i++) {
            comp_fnv = fnv_byte(comp_fnv, co.buf[i]);
        }

        int dec_len = lz4_decode(co.buf, co.len, dec);
        int ok = (dec_len == BLOCK_SIZE);
        for (int i = 0; i < BLOCK_SIZE; i++) {
            uint8_t b = (i < dec_len) ? dec[i] : 0;
            dec_fnv = fnv_byte(dec_fnv, b);
            if (dec_len != BLOCK_SIZE || b != src[i]) {
                ok = 0;
                mismatches++;
            }
        }

        raw_bytes += BLOCK_SIZE;
        comp_bytes += co.len;
        matches += co.matches;
        lazy_wins += co.lazy_wins;
        lazy2_wins += co.lazy2_wins;
        literals += co.literals;
        chain_steps += co.chain_steps;
        if (ok) blocks_ok++;
    }

    free(co.buf);

    int rt_ok = (blocks_ok == num_blocks && mismatches == 0 && raw_fnv == dec_fnv) ? 1 : 0;
    printf(
        "comp_lz4_hc_block_codec scale=%d blocks=%d raw_bytes=%lld comp_bytes=%lld "
        "matches=%lld lazy_wins=%lld lazy2_wins=%lld literals=%lld chain_steps=%lld "
        "blocks_ok=%d rt_ok=%d mismatches=%lld raw_fnv64=%016llx comp_fnv64=%016llx dec_fnv64=%016llx\n",
        scale,
        num_blocks,
        (long long)raw_bytes,
        (long long)comp_bytes,
        (long long)matches,
        (long long)lazy_wins,
        (long long)lazy2_wins,
        (long long)literals,
        (long long)chain_steps,
        blocks_ok,
        rt_ok,
        (long long)mismatches,
        (unsigned long long)raw_fnv,
        (unsigned long long)comp_fnv,
        (unsigned long long)dec_fnv
    );
    return rt_ok == 1 ? 0 : 1;
}
