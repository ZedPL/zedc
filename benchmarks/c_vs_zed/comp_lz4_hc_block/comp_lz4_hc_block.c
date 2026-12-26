/*
 * LZ4-HC Hash-Chain Sliding-Window Block Compressor + Decompressor Benchmark (C99).
 *
 * Implements standard LZ4 block compression with a 64 KiB sliding-window hash-chain
 * match finder (4-byte multiplicative hash, chain depth 48, 1-step lazy matching) and
 * an exact lossless LZ4 block decompressor over deterministic 128 KiB structured
 * text/binary payloads.
 *
 * Bit-exact compressed stream, round-trip verification, and FNV-1a digest parity
 * with Pure Zed (`comp_lz4_hc_block.zed`) across workload scales.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_SIZE 131072
#define COMP_CAP 132096
#define BLOCKS_PER_SCALE 8
#define HASH_SIZE 4096
#define HASH_MASK 4095
#define HASH_MUL 2654435761U
#define WIN_SIZE 65536
#define WIN_MASK 65535
#define MAX_DIST 65535
#define MIN_MATCH 4
#define LAST_LITERALS 5
#define MF_LIMIT 12
#define CHAIN_LIMIT 48
#define GOOD_MATCH 128
#define MAX_SCALE 16

static const uint8_t JSON_PREFIX[] = "{\"seq\":";
static const uint8_t JSON_SVC[] = ",\"svc\":\"edge-";
static const uint8_t JSON_REG[] = "\",\"reg\":\"us-west-";
static const uint8_t JSON_LAT[] = "\",\"ok\":true,\"us\":";
static const uint8_t JSON_END[] = "}\n";
static const uint8_t BIN_MAGIC[4] = {0x4C, 0x5A, 0x34, 0x48};
static const uint32_t MOTIFS[8] = {
    0xEFBEADDEU, 0x40302010U, 0xBEBAFECA, 0x88776655U,
    0x99442211U, 0x01EFCDABU, 0x93827160U, 0x98BADCFEU,
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int best_len;
    int best_off;
    int steps;
} MatchRes;

typedef struct {
    int comp_len;
    int matches;
    int lazy_wins;
    int literals;
    int chain_steps;
} CompStats;

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static inline Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static inline Hash64 fnv_byte(Hash64 h, uint32_t b) {
    uint64_t x = (uint64_t)(h.lo ^ (b & 255U));
    uint64_t p = x * 435ULL;
    uint32_t nh = (uint32_t)((uint64_t)h.hi * 435ULL + (p >> 32) + ((x & 16777215ULL) << 8));
    Hash64 out;
    out.hi = nh;
    out.lo = (uint32_t)p;
    return out;
}

static inline Hash64 fnv_u32(Hash64 h, uint32_t v) {
    h = fnv_byte(h, v);
    h = fnv_byte(h, v >> 8);
    h = fnv_byte(h, v >> 16);
    return fnv_byte(h, v >> 24);
}

static inline int hash4(const int *src, int p) {
    uint32_t v = (uint32_t)src[p]
        | ((uint32_t)src[p + 1] << 8)
        | ((uint32_t)src[p + 2] << 16)
        | ((uint32_t)src[p + 3] << 24);
    return (int)(((v * HASH_MUL) >> 20) & (uint32_t)HASH_MASK);
}

static int emit_bytes(int *buf, int p, const uint8_t *s, int n) {
    for (int i = 0; i < n && p < BLOCK_SIZE; i++) {
        buf[p++] = (int)s[i];
    }
    return p;
}

static int emit_dec4(int *buf, int p, int v) {
    int d3 = (v / 1000) % 10;
    int d2 = (v / 100) % 10;
    int d1 = (v / 10) % 10;
    int d0 = v % 10;
    if (p < BLOCK_SIZE) buf[p++] = 48 + d3;
    if (p < BLOCK_SIZE) buf[p++] = 48 + d2;
    if (p < BLOCK_SIZE) buf[p++] = 48 + d1;
    if (p < BLOCK_SIZE) buf[p++] = 48 + d0;
    return p;
}

static void gen_payload(int *src, int block_idx) {
    uint32_t rng = lcg_next((uint32_t)(block_idx * 2654435 + 1337));
    int p = 0;
    int rec = 0;
    while (p < BLOCK_SIZE) {
        rng = lcg_next(rng);
        int kind = (int)((rng >> 24) & 7U);
        if (kind < 4) {
            p = emit_bytes(src, p, JSON_PREFIX, 7);
            p = emit_dec4(src, p, (rec + block_idx * 17) % 10000);
            p = emit_bytes(src, p, JSON_SVC, 13);
            if (p < BLOCK_SIZE) src[p++] = 48 + (int)((rng >> 16) & 7U);
            p = emit_bytes(src, p, JSON_REG, 17);
            if (p < BLOCK_SIZE) src[p++] = 48 + (int)((rng >> 12) & 3U);
            p = emit_bytes(src, p, JSON_LAT, 17);
            p = emit_dec4(src, p, (int)((rng >> 8) & 1023U));
            p = emit_bytes(src, p, JSON_END, 2);
        } else if (kind < 6) {
            p = emit_bytes(src, p, BIN_MAGIC, 4);
            uint32_t m = MOTIFS[(rng >> 20) & 7U];
            int reps = 2 + (int)((rng >> 16) & 3U);
            for (int r = 0; r < reps && p < BLOCK_SIZE; r++) {
                if (p < BLOCK_SIZE) src[p++] = (int)(m & 255U);
                if (p < BLOCK_SIZE) src[p++] = (int)((m >> 8) & 255U);
                if (p < BLOCK_SIZE) src[p++] = (int)((m >> 16) & 255U);
                if (p < BLOCK_SIZE) src[p++] = (int)((m >> 24) & 255U);
            }
            int run_len = 8 + (int)((rng >> 12) & 15U);
            int pat = (int)((rng >> 8) & 3U);
            int base = (int)((rng >> 4) & 255U);
            for (int k = 0; k < run_len && p < BLOCK_SIZE; k++) {
                src[p++] = (pat == 0) ? base : ((base + (k & 3) * 17) & 255);
            }
        } else {
            int n = 16 + (int)((rng >> 18) & 31U);
            for (int k = 0; k < n && p < BLOCK_SIZE; k++) {
                rng = lcg_next(rng);
                src[p++] = (int)((rng >> 16) & 255U);
            }
        }
        rec++;
    }
}

static int insert_upto(const int *src, int *head, int *chain, int next_ins, int target) {
    int lim = BLOCK_SIZE - MIN_MATCH;
    int stop = target < lim ? target : lim;
    int k = next_ins;
    while (k <= stop) {
        int h = hash4(src, k);
        chain[k & WIN_MASK] = head[h];
        head[h] = k;
        k++;
    }
    return k;
}

static MatchRes find_best_match(
    const int *src,
    const int *head,
    const int *chain,
    int pos,
    int match_limit
) {
    int h = hash4(src, pos);
    int cand = head[h];
    int best_len = 0;
    int best_off = 0;
    int steps = 0;
    int b0 = src[pos];
    int b1 = src[pos + 1];
    int b2 = src[pos + 2];
    int b3 = src[pos + 3];
    while (cand >= 0 && steps < CHAIN_LIMIT) {
        int dist = pos - cand;
        if (dist > MAX_DIST) break;
        steps++;
        int skip = 0;
        if (best_len >= MIN_MATCH && src[cand + best_len] != src[pos + best_len]) {
            skip = 1;
        }
        if (!skip
            && src[cand] == b0
            && src[cand + 1] == b1
            && src[cand + 2] == b2
            && src[cand + 3] == b3) {
            int ml = MIN_MATCH;
            while (pos + ml < match_limit && src[cand + ml] == src[pos + ml]) {
                ml++;
            }
            if (ml > best_len) {
                best_len = ml;
                best_off = dist;
                if (best_len >= GOOD_MATCH) break;
            }
        }
        cand = chain[cand & WIN_MASK];
    }
    MatchRes r;
    r.best_len = best_len;
    r.best_off = best_off;
    r.steps = steps;
    return r;
}

static int write_ext_len(int *dst, int op, int rem) {
    while (rem >= 255) {
        dst[op++] = 255;
        rem -= 255;
    }
    dst[op++] = rem;
    return op;
}

static int emit_sequence(
    const int *src,
    int *dst,
    int op,
    int anchor,
    int lit_len,
    int match_len,
    int match_off
) {
    int tok_lit = lit_len < 15 ? lit_len : 15;
    int m_base = match_len - MIN_MATCH;
    int tok_mat = m_base < 15 ? m_base : 15;
    dst[op++] = (tok_lit << 4) | tok_mat;
    if (lit_len >= 15) {
        op = write_ext_len(dst, op, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        dst[op++] = src[anchor + i];
    }
    dst[op++] = match_off & 255;
    dst[op++] = (match_off >> 8) & 255;
    if (m_base >= 15) {
        op = write_ext_len(dst, op, m_base - 15);
    }
    return op;
}

static int emit_last_literals(const int *src, int *dst, int op, int anchor, int lit_len) {
    int tok_lit = lit_len < 15 ? lit_len : 15;
    dst[op++] = tok_lit << 4;
    if (lit_len >= 15) {
        op = write_ext_len(dst, op, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        dst[op++] = src[anchor + i];
    }
    return op;
}

static CompStats compress_lz4_hc(const int *src, int *dst, int *head, int *chain) {
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < WIN_SIZE; i++) chain[i] = -1;
    int mflimit = BLOCK_SIZE - MF_LIMIT;
    int match_limit = BLOCK_SIZE - LAST_LITERALS;
    int pos = 0;
    int anchor = 0;
    int next_ins = 0;
    int op = 0;
    CompStats st = {0, 0, 0, 0, 0};

    while (pos < mflimit) {
        if (pos > 0) {
            next_ins = insert_upto(src, head, chain, next_ins, pos - 1);
        }
        MatchRes m0 = find_best_match(src, head, chain, pos, match_limit);
        st.chain_steps += m0.steps;
        if (m0.best_len < MIN_MATCH) {
            pos++;
            continue;
        }
        int use_pos = pos;
        int use_len = m0.best_len;
        int use_off = m0.best_off;
        if (use_len < GOOD_MATCH && pos + 1 < mflimit) {
            next_ins = insert_upto(src, head, chain, next_ins, pos);
            MatchRes m1 = find_best_match(src, head, chain, pos + 1, match_limit);
            st.chain_steps += m1.steps;
            if (m1.best_len > use_len) {
                use_pos = pos + 1;
                use_len = m1.best_len;
                use_off = m1.best_off;
                st.lazy_wins++;
            }
        }
        int lit_len = use_pos - anchor;
        op = emit_sequence(src, dst, op, anchor, lit_len, use_len, use_off);
        st.matches++;
        st.literals += lit_len;
        pos = use_pos + use_len;
        anchor = pos;
    }

    int tail_lit = BLOCK_SIZE - anchor;
    op = emit_last_literals(src, dst, op, anchor, tail_lit);
    st.literals += tail_lit;
    st.comp_len = op;
    return st;
}

static int decompress_lz4_block(const int *comp, int comp_len, int *dec) {
    int ip = 0;
    int op = 0;
    while (ip < comp_len) {
        int tok = comp[ip++];
        int lit_len = (tok >> 4) & 15;
        int m_base = tok & 15;
        if (lit_len == 15) {
            int b = 255;
            while (b == 255 && ip < comp_len) {
                b = comp[ip++];
                lit_len += b;
            }
        }
        for (int i = 0; i < lit_len; i++) {
            dec[op++] = comp[ip++];
        }
        if (ip >= comp_len) break;
        int off = comp[ip] | (comp[ip + 1] << 8);
        ip += 2;
        int m_len = m_base + MIN_MATCH;
        if (m_base == 15) {
            int b = 255;
            while (b == 255 && ip < comp_len) {
                b = comp[ip++];
                m_len += b;
            }
        }
        int m_pos = op - off;
        for (int i = 0; i < m_len; i++) {
            dec[op++] = dec[m_pos + i];
        }
    }
    return op;
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || !s[0]) return fallback;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return fallback;
        int nxt = acc * 10 + (s[i] - '0');
        if (nxt > 1000000) return fallback;
        acc = nxt;
    }
    return acc > 0 ? acc : fallback;
}

static int parse_cli_scale(int argc, char **argv) {
    int raw = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            raw = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            raw = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (raw < 1) return 1;
    if (raw > MAX_SCALE) return MAX_SCALE;
    return raw;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int blocks = scale * BLOCKS_PER_SCALE;
    int *src = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *comp = (int *)malloc((size_t)COMP_CAP * sizeof(int));
    int *dec = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *head = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    int *chain = (int *)malloc((size_t)WIN_SIZE * sizeof(int));
    if (!src || !comp || !dec || !head || !chain) {
        free(src);
        free(comp);
        free(dec);
        free(head);
        free(chain);
        return 1;
    }

    int64_t total_raw = 0;
    int64_t total_comp = 0;
    int64_t total_matches = 0;
    int64_t total_lazy = 0;
    int64_t total_lits = 0;
    int64_t total_steps = 0;
    int64_t verify_err = 0;
    Hash64 raw_fnv = fnv_init();
    Hash64 comp_fnv = fnv_init();
    Hash64 dec_fnv = fnv_init();

    for (int b = 0; b < blocks; b++) {
        gen_payload(src, b);
        CompStats st = compress_lz4_hc(src, comp, head, chain);
        int dec_len = decompress_lz4_block(comp, st.comp_len, dec);
        if (dec_len != BLOCK_SIZE) verify_err++;
        for (int i = 0; i < BLOCK_SIZE; i++) {
            raw_fnv = fnv_byte(raw_fnv, (uint32_t)src[i]);
            dec_fnv = fnv_byte(dec_fnv, (uint32_t)dec[i]);
            if (dec[i] != src[i]) verify_err++;
        }
        comp_fnv = fnv_u32(comp_fnv, (uint32_t)st.comp_len);
        for (int i = 0; i < st.comp_len; i++) {
            comp_fnv = fnv_byte(comp_fnv, (uint32_t)comp[i]);
        }
        total_raw += BLOCK_SIZE;
        total_comp += st.comp_len;
        total_matches += st.matches;
        total_lazy += st.lazy_wins;
        total_lits += st.literals;
        total_steps += st.chain_steps;
    }

    if (raw_fnv.hi != dec_fnv.hi || raw_fnv.lo != dec_fnv.lo) verify_err++;
    printf(
        "comp_lz4_hc_block scale=%d blocks=%d block_bytes=%d raw_bytes=%lld comp_bytes=%lld"
        " matches=%lld lazy_wins=%lld literals=%lld chain_steps=%lld verify_err=%lld"
        " raw_fnv=%08x%08x comp_fnv=%08x%08x dec_fnv=%08x%08x\n",
        scale,
        blocks,
        BLOCK_SIZE,
        (long long)total_raw,
        (long long)total_comp,
        (long long)total_matches,
        (long long)total_lazy,
        (long long)total_lits,
        (long long)total_steps,
        (long long)verify_err,
        raw_fnv.hi,
        raw_fnv.lo,
        comp_fnv.hi,
        comp_fnv.lo,
        dec_fnv.hi,
        dec_fnv.lo
    );

    free(src);
    free(comp);
    free(dec);
    free(head);
    free(chain);
    return verify_err == 0 ? 0 : 1;
}
