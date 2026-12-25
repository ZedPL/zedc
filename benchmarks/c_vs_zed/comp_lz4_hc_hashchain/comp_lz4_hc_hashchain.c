#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK_SIZE 16384
#define BLOCKS_PER_SCALE 4
#define HASH_SIZE 4096
#define HASH_MASK 4095
#define HASH_MUL 2654435761u
#define MIN_MATCH 4
#define LAST_LITERALS 5
#define MF_LIMIT 12
#define CHAIN_LIMIT 32
#define GOOD_MATCH 64
#define MAX_COMP_CAP 18432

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

typedef struct {
    int64_t raw_bytes;
    int64_t comp_bytes;
    int64_t blocks_ok;
    int64_t matches;
    int64_t lazy_wins;
    int64_t literals;
    int64_t chain_steps;
    uint64_t fnv;
} BenchAcc;

static inline uint32_t next_rng(uint32_t s) {
    return (uint32_t)(s * 1664525u + 1013904223u);
}

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
    h ^= (uint64_t)b;
    return h * 1099511628211ULL;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_byte(h, (uint8_t)(v & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 8) & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 16) & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 24) & 255u));
    return h;
}

static inline uint32_t hash4(const uint8_t *src, int p) {
    uint32_t v = (uint32_t)src[p] | ((uint32_t)src[p + 1] << 8) |
                 ((uint32_t)src[p + 2] << 16) | ((uint32_t)src[p + 3] << 24);
    return (uint32_t)((v * HASH_MUL) >> 20) & HASH_MASK;
}

static int put_bytes(uint8_t *dst, int pos, const uint8_t *src, int n) {
    for (int i = 0; i < n && pos < BLOCK_SIZE; i++) {
        dst[pos++] = src[i];
    }
    return pos;
}

static int put_d2(uint8_t *dst, int pos, int v) {
    int x = v % 100;
    if (x < 0) x += 100;
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + x / 10);
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + (x % 10));
    return pos;
}

static void gen_mode0(uint8_t *dst, int blk, uint32_t rng) {
    static const uint8_t k0[] = "{\"svc\":\"edge-";
    static const uint8_t k1[] = "\",\"req\":";
    static const uint8_t k2[] = ",\"lat\":";
    static const uint8_t k3[] = ",\"ok\":1,\"reg\":\"us-w";
    static const uint8_t k4[] = ",\"ok\":0,\"reg\":\"eu-c";
    static const uint8_t k5[] = "\"}\n";
    int pos = 0;
    int rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        pos = put_bytes(dst, pos, k0, 13);
        pos = put_d2(dst, pos, (int)((rng >> 16) & 15u));
        pos = put_bytes(dst, pos, k1, 8);
        pos = put_d2(dst, pos, (blk * 7 + rec) % 97);
        pos = put_bytes(dst, pos, k2, 7);
        pos = put_d2(dst, pos, (int)((rng >> 20) & 63u) + 10);
        if ((rng & 7u) != 0u) {
            pos = put_bytes(dst, pos, k3, 19);
        } else {
            pos = put_bytes(dst, pos, k4, 19);
        }
        pos = put_d2(dst, pos, (int)((rng >> 26) & 3u));
        pos = put_bytes(dst, pos, k5, 3);
        rec++;
    }
}

static void gen_mode1(uint8_t *dst, int blk, uint32_t rng) {
    static const uint8_t hdr[16] = {
        0x4c, 0x5a, 0x34, 0x48, 0x00, 0x10, 0x20, 0x30,
        0xaa, 0x55, 0x01, 0x02, 0x03, 0x04, 0x7f, 0x80
    };
    int pos = 0;
    int pkt = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        int kind = (int)((rng >> 18) & 3u);
        if (kind == 0) {
            pos = put_bytes(dst, pos, hdr, 16);
            for (int k = 0; k < 16 && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)((blk * 13 + pkt + k * 3) & 255);
            }
        } else if (kind == 1) {
            int base = (int)((rng >> 22) & 31u);
            for (int k = 0; k < 32 && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)(65 + ((base + (k & 7)) & 31));
            }
        } else if (kind == 2) {
            for (int k = 0; k < 24 && pos < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[pos++] = (uint8_t)((rng >> 24) & 255u);
            }
        } else {
            pos = put_bytes(dst, pos, hdr, 8);
            for (int k = 0; k < 24 && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)((k * 5 + (blk & 7)) & 63);
            }
        }
        pkt++;
    }
}

static void gen_mode2(uint8_t *dst, int blk, uint32_t rng) {
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        int kind = (int)((rng >> 17) & 3u);
        int run = (int)((rng >> 21) & 31u) + 8;
        if (kind == 0) {
            uint8_t val = (uint8_t)((rng >> 10) & 15u);
            for (int k = 0; k < run && pos < BLOCK_SIZE; k++) {
                dst[pos++] = val;
            }
        } else if (kind == 1) {
            int per = (int)((rng >> 12) & 3u) + 2;
            int seed = (int)((rng >> 6) & 63u) + blk;
            for (int k = 0; k < run + 16 && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)((seed + (k % per) * 19) & 255);
            }
        } else if (kind == 2) {
            for (int k = 0; k < 12 && pos < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[pos++] = (uint8_t)((rng >> 24) & 255u);
            }
        } else {
            int start = pos - (int)((rng >> 14) & 63u) - 4;
            if (start < 0) start = 0;
            for (int k = 0; k < run && pos < BLOCK_SIZE; k++) {
                int idx = start + (k & 7);
                uint8_t b = (idx < pos) ? dst[idx] : 0;
                dst[pos++] = b;
            }
        }
    }
}

static void gen_mode3(uint8_t *dst, int blk, uint32_t rng) {
    static const uint8_t motif[32] = {
        0xde, 0xad, 0xbe, 0xef, 0x10, 0x20, 0x30, 0x40,
        0xca, 0xfe, 0xba, 0xbe, 0x55, 0x66, 0x77, 0x88,
        0x13, 0x37, 0x42, 0x99, 0xab, 0xcd, 0xef, 0x01,
        0x90, 0x91, 0x92, 0x93, 0xfe, 0xdc, 0xba, 0x98
    };
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        if ((rng & 3u) == 0u) {
            int m = (int)(((rng >> 16) + (uint32_t)blk) & 3u) * 8;
            int len = (int)((rng >> 20) & 7u) + 8;
            for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                dst[pos++] = motif[(m + k) & 31];
            }
        } else {
            int len = (int)((rng >> 20) & 15u) + 8;
            for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[pos++] = (uint8_t)((rng >> 24) & 255u);
            }
        }
    }
}

static void gen_block(uint8_t *dst, int blk) {
    uint32_t rng = (uint32_t)((uint32_t)(blk + 1) * HASH_MUL + 987654321u);
    int mode = blk & 3;
    if (mode == 0) {
        gen_mode0(dst, blk, rng);
    } else if (mode == 1) {
        gen_mode1(dst, blk, rng);
    } else if (mode == 2) {
        gen_mode2(dst, blk, rng);
    } else {
        gen_mode3(dst, blk, rng);
    }
}

static MatchRes find_best_match(
    const uint8_t *src,
    const int *head,
    const int *chain,
    int pos,
    int match_limit
) {
    MatchRes r = {0, 0, 0};
    uint32_t h = hash4(src, pos);
    int cand = head[h];
    int steps = 0;
    while (cand >= 0 && steps < CHAIN_LIMIT) {
        int off = pos - cand;
        if (off <= 0 || off > 65535) break;
        steps++;
        int ok_tail = (r.best_len == 0) ||
                      (cand + r.best_len < BLOCK_SIZE && pos + r.best_len < match_limit &&
                       src[cand + r.best_len] == src[pos + r.best_len]);
        if (ok_tail && src[cand] == src[pos] && src[cand + 1] == src[pos + 1] &&
            src[cand + 2] == src[pos + 2] && src[cand + 3] == src[pos + 3]) {
            int ml = 4;
            while (pos + ml < match_limit && src[cand + ml] == src[pos + ml]) {
                ml++;
            }
            if (ml > r.best_len) {
                r.best_len = ml;
                r.best_off = off;
                if (ml >= GOOD_MATCH) break;
            }
        }
        cand = chain[cand];
    }
    r.steps = steps;
    return r;
}

static inline void insert_pos(const uint8_t *src, int *head, int *chain, int p) {
    uint32_t h = hash4(src, p);
    chain[p] = head[h];
    head[h] = p;
}

static int emit_ext_len(uint8_t *comp, int op, int rem) {
    while (rem >= 255) {
        comp[op++] = 255;
        rem -= 255;
    }
    comp[op++] = (uint8_t)rem;
    return op;
}

static int emit_sequence(
    uint8_t *comp,
    int op,
    const uint8_t *src,
    int anchor,
    int lit_len,
    int off,
    int match_len
) {
    int ml_code = match_len - MIN_MATCH;
    int tok_hi = lit_len < 15 ? lit_len : 15;
    int tok_lo = ml_code < 15 ? ml_code : 15;
    comp[op++] = (uint8_t)((tok_hi << 4) | tok_lo);
    if (lit_len >= 15) {
        op = emit_ext_len(comp, op, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        comp[op++] = src[anchor + i];
    }
    comp[op++] = (uint8_t)(off & 255);
    comp[op++] = (uint8_t)((off >> 8) & 255);
    if (ml_code >= 15) {
        op = emit_ext_len(comp, op, ml_code - 15);
    }
    return op;
}

static int emit_last_literals(uint8_t *comp, int op, const uint8_t *src, int anchor, int lit_len) {
    int tok_hi = lit_len < 15 ? lit_len : 15;
    comp[op++] = (uint8_t)(tok_hi << 4);
    if (lit_len >= 15) {
        op = emit_ext_len(comp, op, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        comp[op++] = src[anchor + i];
    }
    return op;
}

static CompStats lz4hc_compress(
    const uint8_t *src,
    uint8_t *comp,
    int *head,
    int *chain
) {
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < BLOCK_SIZE; i++) chain[i] = -1;
    int mflimit = BLOCK_SIZE - MF_LIMIT;
    int match_limit = BLOCK_SIZE - LAST_LITERALS;
    int pos = 0;
    int anchor = 0;
    int op = 0;
    int matches = 0;
    int lazy_wins = 0;
    int literals = 0;
    int chain_steps = 0;
    while (pos <= mflimit) {
        MatchRes m1 = find_best_match(src, head, chain, pos, match_limit);
        chain_steps += m1.steps;
        insert_pos(src, head, chain, pos);
        if (m1.best_len < MIN_MATCH) {
            pos++;
            continue;
        }
        int use_pos = pos;
        int use_len = m1.best_len;
        int use_off = m1.best_off;
        if (pos + 1 <= mflimit && m1.best_len < GOOD_MATCH) {
            MatchRes m2 = find_best_match(src, head, chain, pos + 1, match_limit);
            chain_steps += m2.steps;
            if (m2.best_len > m1.best_len + 1) {
                insert_pos(src, head, chain, pos + 1);
                use_pos = pos + 1;
                use_len = m2.best_len;
                use_off = m2.best_off;
                lazy_wins++;
            }
        }
        int lit_len = use_pos - anchor;
        op = emit_sequence(comp, op, src, anchor, lit_len, use_off, use_len);
        literals += lit_len;
        matches++;
        int next_pos = use_pos + use_len;
        int ins_end = next_pos < mflimit + 1 ? next_pos : mflimit + 1;
        for (int p = use_pos + 1; p < ins_end; p++) {
            insert_pos(src, head, chain, p);
        }
        pos = next_pos;
        anchor = next_pos;
    }
    int tail_lits = BLOCK_SIZE - anchor;
    op = emit_last_literals(comp, op, src, anchor, tail_lits);
    literals += tail_lits;
    CompStats st = {op, matches, lazy_wins, literals, chain_steps};
    return st;
}

static int lz4_decode(const uint8_t *comp, int comp_len, uint8_t *dec) {
    int ip = 0;
    int op = 0;
    while (ip < comp_len) {
        int tok = (int)comp[ip++];
        int lit_len = tok >> 4;
        if (lit_len == 15) {
            int b = 255;
            while (b == 255 && ip < comp_len) {
                b = (int)comp[ip++];
                lit_len += b;
            }
        }
        for (int i = 0; i < lit_len && ip < comp_len && op < BLOCK_SIZE; i++) {
            dec[op++] = comp[ip++];
        }
        if (ip >= comp_len) break;
        if (ip + 1 >= comp_len) return -1;
        int off = (int)comp[ip] | ((int)comp[ip + 1] << 8);
        ip += 2;
        if (off <= 0 || off > op) return -1;
        int ml = (tok & 15) + MIN_MATCH;
        if ((tok & 15) == 15) {
            int b = 255;
            while (b == 255 && ip < comp_len) {
                b = (int)comp[ip++];
                ml += b;
            }
        }
        for (int i = 0; i < ml && op < BLOCK_SIZE; i++) {
            dec[op] = dec[op - off];
            op++;
        }
    }
    return op;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return 1;
        int d = s[i] - '0';
        if (acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int nb = scale * BLOCKS_PER_SCALE;
    uint8_t *src = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *comp = (uint8_t *)malloc(MAX_COMP_CAP);
    uint8_t *dec = (uint8_t *)malloc(BLOCK_SIZE);
    int *head = (int *)malloc(HASH_SIZE * sizeof(int));
    int *chain = (int *)malloc(BLOCK_SIZE * sizeof(int));
    if (!src || !comp || !dec || !head || !chain) return 1;

    BenchAcc acc = {0, 0, 0, 0, 0, 0, 0, 14695981039346656037ULL};
    for (int blk = 0; blk < nb; blk++) {
        gen_block(src, blk);
        CompStats st = lz4hc_compress(src, comp, head, chain);
        int dec_len = lz4_decode(comp, st.comp_len, dec);
        int ok = (dec_len == BLOCK_SIZE);
        uint64_t h = fnv_u32(acc.fnv, (uint32_t)st.comp_len);
        for (int i = 0; i < st.comp_len; i++) {
            h = fnv_byte(h, comp[i]);
        }
        for (int i = 0; i < BLOCK_SIZE; i++) {
            if (dec[i] != src[i]) ok = 0;
            h = fnv_byte(h, dec[i]);
        }
        acc.raw_bytes += BLOCK_SIZE;
        acc.comp_bytes += st.comp_len;
        acc.blocks_ok += ok ? 1 : 0;
        acc.matches += st.matches;
        acc.lazy_wins += st.lazy_wins;
        acc.literals += st.literals;
        acc.chain_steps += st.chain_steps;
        acc.fnv = h;
    }

    int rt_match = (acc.blocks_ok == nb) ? 1 : 0;
    printf(
        "comp_lz4_hc_hashchain scale=%d blocks=%d block_size=%d hash_size=%d chain_limit=%d\n",
        scale, nb, BLOCK_SIZE, HASH_SIZE, CHAIN_LIMIT
    );
    printf(
        "result raw_bytes=%lld comp_bytes=%lld rt_match=%d blocks_ok=%lld matches=%lld "
        "lazy_wins=%lld literals=%lld chain_steps=%lld fnv64=%016llx\n",
        (long long)acc.raw_bytes,
        (long long)acc.comp_bytes,
        rt_match,
        (long long)acc.blocks_ok,
        (long long)acc.matches,
        (long long)acc.lazy_wins,
        (long long)acc.literals,
        (long long)acc.chain_steps,
        (unsigned long long)acc.fnv
    );

    free(src);
    free(comp);
    free(dec);
    free(head);
    free(chain);
    return 0;
}
