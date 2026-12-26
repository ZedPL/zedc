/*
 * Deterministic Zstandard-Style Full Block Compression & Bit-Exact Roundtrip Verification Benchmark (C99).
 *
 * Workload over a 128 KiB structured synthetic corpus (4 x 32 KiB blocks per round, 8 rounds per scale=1):
 *   1. Four structured block regimes: JSON/telemetry logs, periodic binary RLE/frame packets,
 *      dictionary-cloned records with mutated payloads, and mixed-entropy motif/random bursts.
 *   2. LZ77 8192-bucket hash-chain match finder (chain_limit=32, good_match=64) with 3-slot Zstd
 *      repeat-offset history and 1-step lazy match evaluation.
 *   3. Canonical 11-bit bounded Huffman literal coding (with RLE and raw fallbacks) + 3-stream
 *      FSE/tANS sequence coding (LL log=6, OF log=5, ML log=6) into a sentinel-terminated reverse bitstream.
 *   4. Self-contained byte-stream parser, Huffman & FSE table reconstruction, bit-exact block
 *      decompression with overlapping copy support, and split-limb 64-bit FNV-1a verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BLOCK_SIZE = 32768,
    CORPUS_BLOCKS = 4,
    ROUNDS_PER_SCALE = 8,
    HASH_SIZE = 8192,
    HASH_MASK = 8191,
    MIN_MATCH = 4,
    MAX_MATCH = 131,
    MAX_DIST = 32767,
    CHAIN_LIMIT = 32,
    GOOD_MATCH = 64,
    HUFF_SYMS = 256,
    HUFF_MAX_BITS = 11,
    HUFF_LUT_SIZE = 2048,
    LL_MAX_SYM = 35,
    LL_LOG = 6,
    LL_SIZE = 64,
    OF_MAX_SYM = 15,
    OF_LOG = 5,
    OF_SIZE = 32,
    ML_MAX_SYM = 52,
    ML_LOG = 6,
    ML_SIZE = 64
};

static const uint64_t HASH_MUL = 2654435761ULL;
static const uint64_t U32_MASK = 0xFFFFFFFFULL;

static const int LL_BASE[36] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 18, 20, 22, 24, 28, 32, 40, 48, 64, 128, 256,
    512, 1024, 2048, 4096, 8192, 16384, 32768, 65536
};

static const int LL_BITS[36] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8,
    9, 10, 11, 12, 13, 14, 15, 16
};

static const int ML_BASE[53] = {
    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 37, 39, 41, 43, 47, 51, 59, 67, 83, 99, 131,
    259, 515, 1027, 2051, 4099, 8195, 16387, 32771, 65539
};

static const int ML_BITS[53] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7,
    8, 9, 10, 11, 12, 13, 14, 15, 16
};

static const int PAT4[4] = {90, 83, 84, 68};
static const int PAT7[7] = {19, 37, 53, 71, 89, 107, 127};
static const uint32_t MOTIFS[8] = {
    0xCAFEBABEU, 0x13579BDFU, 0x2468ACE0U, 0x7F3A19C4U,
    0x91827364U, 0x55AA33CCU, 0xA55A0FF0U, 0xDEAD10CCU
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 hash64_init(void) {
    Hash64 h = {3421674724U, 2216829733U};
    return h;
}

static Hash64 fnv_byte(Hash64 h, int b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t p = x * 435ULL;
    uint64_t nh = ((uint64_t)h.hi * 435ULL + (p >> 32) + ((x & 0xFFFFFFULL) << 8)) & U32_MASK;
    Hash64 out = {(uint32_t)nh, (uint32_t)(p & U32_MASK)};
    return out;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (int)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static uint32_t rng_next(uint32_t s) {
    return (uint32_t)((((uint64_t)s * 1664525ULL) + 1013904223ULL) & U32_MASK);
}

static int hash4(const uint8_t *src, int p) {
    uint64_t lo16 = (uint64_t)src[p] | ((uint64_t)src[p + 1] << 8);
    uint64_t hi16 = (uint64_t)src[p + 2] | ((uint64_t)src[p + 3] << 8);
    uint64_t t0 = lo16 * HASH_MUL;
    uint64_t t1 = ((hi16 * HASH_MUL) & 65535ULL) << 16;
    uint64_t prod = (t0 + t1) & U32_MASK;
    return (int)((prod >> 19) & (uint64_t)HASH_MASK);
}

/* --- Synthetic 4-regime corpus generator --- */

static void push_ascii(uint8_t *dst, int *len, const char *s) {
    for (int i = 0; s[i] != '\0' && *len < BLOCK_SIZE; i++) {
        dst[(*len)++] = (uint8_t)s[i];
    }
}

static void push_hex4(uint8_t *dst, int *len, int v) {
    for (int k = 0; k < 4 && *len < BLOCK_SIZE; k++) {
        int d = (v >> ((3 - k) * 4)) & 15;
        dst[(*len)++] = (uint8_t)(d < 10 ? 48 + d : 87 + d);
    }
}

static void push_dec3(uint8_t *dst, int *len, int v) {
    int x = v % 1000;
    if (*len < BLOCK_SIZE) dst[(*len)++] = (uint8_t)(48 + (x / 100));
    if (*len < BLOCK_SIZE) dst[(*len)++] = (uint8_t)(48 + ((x / 10) % 10));
    if (*len < BLOCK_SIZE) dst[(*len)++] = (uint8_t)(48 + (x % 10));
}

static void gen_block_telemetry(uint8_t *dst, int seed) {
    int len = 0;
    uint32_t s = (uint32_t)(seed * 7919 + 17);
    int rec = 0;
    while (len < BLOCK_SIZE) {
        s = rng_next(s);
        int svc = (int)((s >> 16) & 3U);
        int code = (int)((s >> 20) & 7U);
        push_ascii(dst, &len, "{\"ts\":173517");
        push_dec3(dst, &len, (rec + seed) % 1000);
        push_ascii(dst, &len, ",\"svc\":\"");
        if (svc == 0) push_ascii(dst, &len, "ingest-edge");
        else if (svc == 1) push_ascii(dst, &len, "block-store");
        else if (svc == 2) push_ascii(dst, &len, "query-route");
        else push_ascii(dst, &len, "codec-proxy");
        push_ascii(dst, &len, "\",\"id\":\"0x");
        push_hex4(dst, &len, (int)((s >> 8) & 0xFFFFU));
        push_ascii(dst, &len, "\",\"ok\":");
        push_ascii(dst, &len, code < 6 ? "true" : "false");
        push_ascii(dst, &len, ",\"lat\":");
        push_dec3(dst, &len, (int)((s >> 4) % 500U));
        push_ascii(dst, &len, "}\n");
        rec++;
    }
}

static void gen_block_periodic(uint8_t *dst, int seed) {
    int len = 0;
    uint32_t s = (uint32_t)(seed * 104729 + 31);
    int frame = 0;
    while (len < BLOCK_SIZE) {
        s = rng_next(s);
        int kind = (int)((s >> 16) % 4U);
        int run = 12 + (int)((s >> 20) % 48U);
        if (kind == 0) {
            uint8_t b = (uint8_t)(65 + ((frame + seed) % 16));
            for (int i = 0; i < run && len < BLOCK_SIZE; i++) dst[len++] = b;
        } else if (kind == 1) {
            for (int i = 0; i < run && len < BLOCK_SIZE; i++) dst[len++] = (uint8_t)PAT4[i % 4];
        } else if (kind == 2) {
            for (int i = 0; i < run && len < BLOCK_SIZE; i++) dst[len++] = (uint8_t)PAT7[i % 7];
        } else {
            uint32_t m = MOTIFS[(s >> 24) & 7U];
            for (int i = 0; i < 16 && len < BLOCK_SIZE; i++) {
                dst[len++] = (uint8_t)((m >> ((i & 3) * 8)) & 255U);
            }
        }
        frame++;
    }
}

static void gen_block_clones(uint8_t *dst, int seed) {
    int len = 0;
    uint32_t s = (uint32_t)(seed * 65537 + 99);
    while (len < 2048) {
        s = rng_next(s);
        dst[len++] = (uint8_t)(32 + ((s >> 16) % 90U));
    }
    while (len < BLOCK_SIZE) {
        s = rng_next(s);
        int dist = 16 + (int)((s >> 8) % (uint32_t)(len > 16000 ? 16000 : len - 16));
        int clen = 8 + (int)((s >> 22) % 80U);
        int start = len - dist;
        for (int i = 0; i < clen && len < BLOCK_SIZE; i++) {
            dst[len] = dst[start + i];
            len++;
        }
        int mut = 1 + (int)((s >> 18) & 3U);
        for (int i = 0; i < mut && len < BLOCK_SIZE; i++) {
            s = rng_next(s);
            dst[len++] = (uint8_t)(48 + ((s >> 16) % 74U));
        }
    }
}

static void gen_block_mixed(uint8_t *dst, int seed) {
    int len = 0;
    uint32_t s = (uint32_t)(seed * 31337 + 7);
    int chunk = 0;
    while (len < BLOCK_SIZE) {
        s = rng_next(s);
        int mode = chunk % 3;
        int n = 48 + (int)((s >> 18) % 96U);
        if (mode == 0) {
            for (int i = 0; i < n && len < BLOCK_SIZE; i++) {
                s = rng_next(s);
                int r = (int)((s >> 16) & 31U);
                uint8_t b = (uint8_t)(r < 16 ? 97 + (r & 3) : (r < 26 ? 101 + (r - 16) : 48 + (r - 26)));
                dst[len++] = b;
            }
        } else if (mode == 1) {
            uint32_t m = MOTIFS[(chunk + seed) & 7];
            for (int i = 0; i < n && len < BLOCK_SIZE; i++) {
                dst[len++] = (uint8_t)((m >> ((i & 3) * 8)) & 255U);
            }
        } else {
            for (int i = 0; i < n && len < BLOCK_SIZE; i++) {
                s = rng_next(s);
                dst[len++] = (uint8_t)((s >> 16) & 255U);
            }
        }
        chunk++;
    }
}

static void generate_block(uint8_t *dst, int blk_idx) {
    int regime = blk_idx % CORPUS_BLOCKS;
    int seed = blk_idx + 1;
    if (regime == 0) gen_block_telemetry(dst, seed);
    else if (regime == 1) gen_block_periodic(dst, seed);
    else if (regime == 2) gen_block_clones(dst, seed);
    else gen_block_mixed(dst, seed);
}

/* --- LZ77 Hash-Chain Match Finder with 3-slot Repeat Offsets & Lazy-1 --- */

typedef struct {
    int best_len;
    int best_off;
    int rep_idx; /* 0 = raw offset, 1..3 = rep1..rep3 */
    int steps;
} MatchRes;

static int match_len_at(const uint8_t *src, int n, int a, int b) {
    int max_l = n - b;
    if (max_l > MAX_MATCH) max_l = MAX_MATCH;
    int l = 0;
    while (l < max_l && src[a + l] == src[b + l]) {
        l++;
    }
    return l;
}

static MatchRes find_match(
    const uint8_t *src,
    int n,
    int pos,
    const int *head,
    const int *chain,
    int rep0,
    int rep1,
    int rep2
) {
    MatchRes r = {0, 0, 0, 0};
    if (pos + MIN_MATCH > n) return r;

    int reps[3] = {rep0, rep1, rep2};
    for (int ri = 0; ri < 3; ri++) {
        int off = reps[ri];
        if (off > 0 && off <= pos && off <= MAX_DIST) {
            int l = match_len_at(src, n, pos - off, pos);
            if (l >= MIN_MATCH && l > r.best_len) {
                r.best_len = l;
                r.best_off = off;
                r.rep_idx = ri + 1;
            }
        }
    }

    int h = hash4(src, pos);
    int cand = head[h];
    int steps = 0;
    while (cand >= 0 && steps < CHAIN_LIMIT) {
        int dist = pos - cand;
        if (dist <= 0 || dist > MAX_DIST) break;
        steps++;
        int chk = (r.best_len > 0 && pos + r.best_len < n) ? r.best_len : 0;
        if (src[cand + chk] == src[pos + chk] && src[cand] == src[pos]) {
            int l = match_len_at(src, n, cand, pos);
            if (l >= MIN_MATCH && (l > r.best_len + (r.rep_idx > 0 ? 1 : 0))) {
                r.best_len = l;
                r.best_off = dist;
                r.rep_idx = 0;
                if (l >= GOOD_MATCH) break;
            }
        }
        cand = chain[cand];
    }
    r.steps = steps;
    return r;
}

typedef struct {
    uint8_t lits[BLOCK_SIZE];
    int n_lits;
    int seq_ll[BLOCK_SIZE / 3 + 8];
    int seq_ml[BLOCK_SIZE / 3 + 8];
    int seq_of[BLOCK_SIZE / 3 + 8]; /* Zstd off_val: 1..3 = repeat, >=4 = dist + 3 */
    int n_seqs;
    int lazy_wins;
    int rep_hits;
    int chain_steps;
} LzBlock;

static void lz77_parse_block(const uint8_t *src, int n, LzBlock *out) {
    static int head[HASH_SIZE];
    static int chain[BLOCK_SIZE];
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < n; i++) chain[i] = -1;

    out->n_lits = 0;
    out->n_seqs = 0;
    out->lazy_wins = 0;
    out->rep_hits = 0;
    out->chain_steps = 0;

    int rep0 = 1, rep1 = 4, rep2 = 8;
    int anchor = 0;
    int pos = 0;

    while (pos + MIN_MATCH <= n) {
        MatchRes m = find_match(src, n, pos, head, chain, rep0, rep1, rep2);
        out->chain_steps += m.steps;

        int h0 = hash4(src, pos);
        chain[pos] = head[h0];
        head[h0] = pos;

        if (m.best_len < MIN_MATCH) {
            pos++;
            continue;
        }

        /* Lazy-1 evaluation */
        if (m.best_len < GOOD_MATCH && pos + 1 + MIN_MATCH <= n) {
            MatchRes m2 = find_match(src, n, pos + 1, head, chain, rep0, rep1, rep2);
            out->chain_steps += m2.steps;
            if (m2.best_len > m.best_len + 1) {
                out->lazy_wins++;
                pos++;
                continue;
            }
        }

        int ll = pos - anchor;
        for (int i = 0; i < ll; i++) {
            out->lits[out->n_lits++] = src[anchor + i];
        }

        int off_val = 0;
        if (m.rep_idx == 1) {
            off_val = 1;
            out->rep_hits++;
        } else if (m.rep_idx == 2) {
            off_val = 2;
            int tmp = rep1;
            rep1 = rep0;
            rep0 = tmp;
            out->rep_hits++;
        } else if (m.rep_idx == 3) {
            off_val = 3;
            int tmp = rep2;
            rep2 = rep1;
            rep1 = rep0;
            rep0 = tmp;
            out->rep_hits++;
        } else {
            off_val = m.best_off + 3;
            rep2 = rep1;
            rep1 = rep0;
            rep0 = m.best_off;
        }

        int si = out->n_seqs++;
        out->seq_ll[si] = ll;
        out->seq_ml[si] = m.best_len;
        out->seq_of[si] = off_val;

        int end_p = pos + m.best_len;
        for (int p = pos + 1; p < end_p && p + MIN_MATCH <= n; p++) {
            int hp = hash4(src, p);
            chain[p] = head[hp];
            head[hp] = p;
        }
        pos = end_p;
        anchor = pos;
    }

    while (anchor < n) {
        out->lits[out->n_lits++] = src[anchor++];
    }
}

/* --- Canonical 11-bit Bounded Huffman for Literals --- */

static void build_huff_lengths(const int *freq, int *lens) {
    for (int i = 0; i < HUFF_SYMS; i++) lens[i] = 0;

    int syms[HUFF_SYMS];
    int n_active = 0;
    int total = 0;
    for (int i = 0; i < HUFF_SYMS; i++) {
        if (freq[i] > 0) {
            syms[n_active++] = i;
            total += freq[i];
        }
    }
    if (n_active == 0) return;
    if (n_active == 1) {
        lens[syms[0]] = 1;
        return;
    }

    /* Sort active symbols descending by (freq, -sym) via deterministic insertion sort */
    for (int i = 1; i < n_active; i++) {
        int key = syms[i];
        int kf = freq[key];
        int j = i - 1;
        while (j >= 0 && (freq[syms[j]] < kf || (freq[syms[j]] == kf && syms[j] > key))) {
            syms[j + 1] = syms[j];
            j--;
        }
        syms[j + 1] = key;
    }

    /* Initial length estimate: floor(log2(total / freq[s])) + 1, clamped to [1, HUFF_MAX_BITS] */
    int kraft = 0;
    int budget = 1 << HUFF_MAX_BITS;
    for (int i = 0; i < n_active; i++) {
        int s = syms[i];
        int f = freq[s];
        int l = 1;
        int scaled = f << 1;
        while (l < HUFF_MAX_BITS && scaled < total) {
            l++;
            scaled <<= 1;
        }
        lens[s] = l;
        kraft += 1 << (HUFF_MAX_BITS - l);
    }

    /* If Kraft sum exceeds budget, lengthen least-frequent symbols first */
    while (kraft > budget) {
        int changed = 0;
        for (int i = n_active - 1; i >= 0 && kraft > budget; i--) {
            int s = syms[i];
            if (lens[s] < HUFF_MAX_BITS) {
                int old_w = 1 << (HUFF_MAX_BITS - lens[s]);
                lens[s]++;
                kraft -= old_w >> 1;
                changed = 1;
            }
        }
        if (!changed) break;
    }

    /* Tighten spare Kraft budget on most-frequent symbols (strictly decreasing code length) */
    for (int i = 0; i < n_active && kraft < budget; i++) {
        int s = syms[i];
        while (lens[s] > 1) {
            int add_w = 1 << (HUFF_MAX_BITS - lens[s]);
            if (kraft + add_w <= budget) {
                lens[s]--;
                kraft += add_w;
            } else {
                break;
            }
        }
    }
}

static void build_huff_codes(const int *lens, int *codes) {
    int bl_count[HUFF_MAX_BITS + 1];
    int next_code[HUFF_MAX_BITS + 1];
    for (int i = 0; i <= HUFF_MAX_BITS; i++) bl_count[i] = 0;
    for (int s = 0; s < HUFF_SYMS; s++) {
        if (lens[s] > 0) bl_count[lens[s]]++;
    }
    int code = 0;
    next_code[0] = 0;
    for (int b = 1; b <= HUFF_MAX_BITS; b++) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int s = 0; s < HUFF_SYMS; s++) {
        int l = lens[s];
        codes[s] = (l > 0) ? next_code[l]++ : 0;
    }
}

static void build_huff_lut(const int *lens, const int *codes, int *lut_sym, int *lut_nb) {
    for (int i = 0; i < HUFF_LUT_SIZE; i++) {
        lut_sym[i] = 0;
        lut_nb[i] = 0;
    }
    for (int s = 0; s < HUFF_SYMS; s++) {
        int l = lens[s];
        if (l > 0 && l <= HUFF_MAX_BITS) {
            int shift = HUFF_MAX_BITS - l;
            int base = codes[s] << shift;
            int count = 1 << shift;
            for (int k = 0; k < count; k++) {
                lut_sym[base + k] = s;
                lut_nb[base + k] = l;
            }
        }
    }
}

/* --- FSE / tANS Normalization & Table Builders --- */

static void fse_normalize(const int *freq, int max_sym, int table_log, int *norm) {
    int table_size = 1 << table_log;
    int total = 0;
    int active = 0;
    int max_s = 0;
    int max_f = -1;
    for (int s = 0; s <= max_sym; s++) {
        norm[s] = 0;
        total += freq[s];
        if (freq[s] > 0) {
            active++;
            if (freq[s] > max_f) {
                max_f = freq[s];
                max_s = s;
            }
        }
    }
    if (total == 0) {
        norm[0] = table_size;
        return;
    }
    if (active == 1) {
        norm[max_s] = table_size;
        return;
    }

    int sum = 0;
    for (int s = 0; s <= max_sym; s++) {
        if (freq[s] > 0) {
            int v = (int)(((int64_t)freq[s] * (int64_t)table_size) / (int64_t)total);
            if (v < 1) v = 1;
            norm[s] = v;
            sum += v;
        }
    }

    while (sum < table_size) {
        norm[max_s]++;
        sum++;
    }
    while (sum > table_size) {
        int best_s = -1;
        int best_n = 1;
        for (int s = 0; s <= max_sym; s++) {
            if (norm[s] > best_n) {
                best_n = norm[s];
                best_s = s;
            }
        }
        if (best_s < 0) break;
        norm[best_s]--;
        sum--;
    }
}

static int high_bit32(int v) {
    int b = 0;
    int x = v;
    while (x > 1) {
        x >>= 1;
        b++;
    }
    return b;
}

typedef struct {
    int table_log;
    int table_size;
    int sym_delta_nb[64];
    int sym_delta_fs[64];
    int state_table[64];
} FseCTable;

typedef struct {
    int table_log;
    int table_size;
    int sym[64];
    int nbits[64];
    int new_base[64];
} FseDTable;

static void fse_build_ctable(const int *norm, int max_sym, int table_log, FseCTable *ct) {
    int table_size = 1 << table_log;
    int mask = table_size - 1;
    int step = (table_size >> 1) + (table_size >> 3) + 3;
    int spread[64];
    int cumul[65];

    ct->table_log = table_log;
    ct->table_size = table_size;

    cumul[0] = 0;
    for (int s = 0; s <= max_sym; s++) {
        cumul[s + 1] = cumul[s] + norm[s];
    }

    int pos = 0;
    for (int s = 0; s <= max_sym; s++) {
        for (int k = 0; k < norm[s]; k++) {
            spread[pos] = s;
            pos = (pos + step) & mask;
        }
    }

    int sym_pos[64];
    for (int s = 0; s <= max_sym; s++) sym_pos[s] = cumul[s];
    for (int u = 0; u < table_size; u++) {
        int s = spread[u];
        ct->state_table[sym_pos[s]++] = table_size + u;
    }

    int total = 0;
    for (int s = 0; s <= max_sym; s++) {
        int n = norm[s];
        if (n <= 0) {
            ct->sym_delta_nb[s] = 0;
            ct->sym_delta_fs[s] = 0;
        } else if (n == 1) {
            ct->sym_delta_nb[s] = (table_log << 16) - (1 << table_log);
            ct->sym_delta_fs[s] = total - 1;
            total += 1;
        } else {
            int max_bits_out = table_log - high_bit32(n - 1);
            int min_state_plus = n << max_bits_out;
            ct->sym_delta_nb[s] = (max_bits_out << 16) - min_state_plus;
            ct->sym_delta_fs[s] = total - n;
            total += n;
        }
    }
}

static void fse_build_dtable(const int *norm, int max_sym, int table_log, FseDTable *dt) {
    int table_size = 1 << table_log;
    int mask = table_size - 1;
    int step = (table_size >> 1) + (table_size >> 3) + 3;
    int next_sym[64];

    dt->table_log = table_log;
    dt->table_size = table_size;
    for (int s = 0; s <= max_sym; s++) next_sym[s] = norm[s];

    int pos = 0;
    for (int s = 0; s <= max_sym; s++) {
        for (int k = 0; k < norm[s]; k++) {
            dt->sym[pos] = s;
            pos = (pos + step) & mask;
        }
    }

    for (int u = 0; u < table_size; u++) {
        int s = dt->sym[u];
        int ns = next_sym[s]++;
        int nb = table_log - high_bit32(ns);
        dt->nbits[u] = nb;
        dt->new_base[u] = (ns << nb) - table_size;
    }
}

/* --- Sequence code mappings --- */

static int ll_to_code(int ll) {
    if (ll < 16) return ll;
    for (int c = 16; c < LL_MAX_SYM; c++) {
        if (ll < LL_BASE[c + 1]) return c;
    }
    return LL_MAX_SYM;
}

static int ml_to_code(int ml) {
    int adj = ml - 3;
    if (adj < 32) return adj;
    for (int c = 32; c < ML_MAX_SYM; c++) {
        if (ml < ML_BASE[c + 1]) return c;
    }
    return ML_MAX_SYM;
}

static int of_to_code(int off_val) {
    return high_bit32(off_val);
}

/* --- Bit Writer (LSB-first for FSE reverse stream) & Bit Reader (MSB-first from sentinel) --- */

typedef struct {
    uint8_t *buf;
    int len;
    uint64_t acc;
    int bits;
} BitWriter;

static void bw_put(BitWriter *bw, uint64_t val, int nb) {
    if (nb <= 0) return;
    uint64_t mask = (1ULL << nb) - 1ULL;
    bw->acc |= (val & mask) << bw->bits;
    bw->bits += nb;
    while (bw->bits >= 8) {
        bw->buf[bw->len++] = (uint8_t)(bw->acc & 255ULL);
        bw->acc >>= 8;
        bw->bits -= 8;
    }
}

static void bw_finish_sentinel(BitWriter *bw) {
    bw_put(bw, 1ULL, 1);
    if (bw->bits > 0) {
        bw->buf[bw->len++] = (uint8_t)(bw->acc & 255ULL);
        bw->acc = 0;
        bw->bits = 0;
    }
}

typedef struct {
    const uint8_t *buf;
    int byte_pos;
    uint64_t acc;
    int bits;
} RevBitReader;

static void rbr_init(RevBitReader *br, const uint8_t *buf, int len) {
    br->buf = buf;
    br->byte_pos = len - 1;
    br->acc = 0;
    br->bits = 0;
    if (len <= 0) return;
    uint8_t last = buf[br->byte_pos--];
    int top = high_bit32((int)last);
    /* Discard sentinel bit at position `top`; keep lower `top` bits */
    br->acc = (uint64_t)(last & ((1 << top) - 1));
    br->bits = top;
}

static uint64_t rbr_get(RevBitReader *br, int nb) {
    if (nb <= 0) return 0;
    while (br->bits < nb && br->byte_pos >= 0) {
        br->acc = (br->acc << 8) | (uint64_t)br->buf[br->byte_pos--];
        br->bits += 8;
    }
    br->bits -= nb;
    uint64_t mask = (1ULL << nb) - 1ULL;
    uint64_t res = (br->acc >> br->bits) & mask;
    br->acc &= (1ULL << br->bits) - 1ULL;
    return res;
}

/* --- Full Zstd-Style Block Compressor --- */

static void push_u16le(uint8_t *dst, int *len, int v) {
    dst[(*len)++] = (uint8_t)(v & 255);
    dst[(*len)++] = (uint8_t)((v >> 8) & 255);
}

static int read_u16le(const uint8_t *src, int pos) {
    return (int)src[pos] | ((int)src[pos + 1] << 8);
}

static int compress_block(
    const uint8_t *raw,
    int raw_len,
    uint8_t *comp,
    int *out_seqs,
    int *out_lits,
    int *out_huff_blocks,
    int *out_lazy_wins,
    int *out_rep_hits,
    int *out_chain_steps
) {
    static LzBlock lz;
    lz77_parse_block(raw, raw_len, &lz);
    *out_seqs += lz.n_seqs;
    *out_lits += lz.n_lits;
    *out_lazy_wins += lz.lazy_wins;
    *out_rep_hits += lz.rep_hits;
    *out_chain_steps += lz.chain_steps;

    int cp = 0;
    push_u16le(comp, &cp, raw_len);
    push_u16le(comp, &cp, lz.n_lits);

    /* 1. Literals section: choose RLE (1), Huffman (2), or Raw (0) */
    int freq[HUFF_SYMS];
    for (int i = 0; i < HUFF_SYMS; i++) freq[i] = 0;
    for (int i = 0; i < lz.n_lits; i++) freq[lz.lits[i]]++;
    int distinct = 0;
    int single_sym = 0;
    for (int i = 0; i < HUFF_SYMS; i++) {
        if (freq[i] > 0) {
            distinct++;
            single_sym = i;
        }
    }

    int lit_mode = 0;
    static uint8_t huff_buf[BLOCK_SIZE + 64];
    int huff_len = 0;
    int huff_lens[HUFF_SYMS];
    int huff_codes[HUFF_SYMS];

    if (lz.n_lits > 0 && distinct == 1) {
        lit_mode = 1;
    } else if (lz.n_lits >= 64 && distinct > 1) {
        build_huff_lengths(freq, huff_lens);
        build_huff_codes(huff_lens, huff_codes);
        uint64_t acc = 0;
        int bits = 0;
        for (int i = 0; i < lz.n_lits; i++) {
            int s = lz.lits[i];
            int l = huff_lens[s];
            acc = (acc << l) | (uint64_t)huff_codes[s];
            bits += l;
            while (bits >= 8) {
                bits -= 8;
                huff_buf[huff_len++] = (uint8_t)((acc >> bits) & 255ULL);
                acc &= (1ULL << bits) - 1ULL;
            }
        }
        if (bits > 0) {
            huff_buf[huff_len++] = (uint8_t)((acc << (8 - bits)) & 255ULL);
        }
        if (128 + 2 + huff_len < lz.n_lits) {
            lit_mode = 2;
        }
    }

    comp[cp++] = (uint8_t)lit_mode;
    if (lit_mode == 1) {
        comp[cp++] = (uint8_t)single_sym;
    } else if (lit_mode == 2) {
        (*out_huff_blocks)++;
        for (int i = 0; i < 128; i++) {
            comp[cp++] = (uint8_t)((huff_lens[2 * i] & 15) | ((huff_lens[2 * i + 1] & 15) << 4));
        }
        push_u16le(comp, &cp, huff_len);
        memcpy(comp + cp, huff_buf, (size_t)huff_len);
        cp += huff_len;
    } else {
        memcpy(comp + cp, lz.lits, (size_t)lz.n_lits);
        cp += lz.n_lits;
    }

    /* 2. Sequences section: 3-stream FSE/tANS */
    push_u16le(comp, &cp, lz.n_seqs);
    if (lz.n_seqs == 0) return cp;

    int ll_freq[LL_MAX_SYM + 1];
    int of_freq[OF_MAX_SYM + 1];
    int ml_freq[ML_MAX_SYM + 1];
    for (int i = 0; i <= LL_MAX_SYM; i++) ll_freq[i] = 0;
    for (int i = 0; i <= OF_MAX_SYM; i++) of_freq[i] = 0;
    for (int i = 0; i <= ML_MAX_SYM; i++) ml_freq[i] = 0;

    static int ll_codes[BLOCK_SIZE / 3 + 8];
    static int of_codes[BLOCK_SIZE / 3 + 8];
    static int ml_codes[BLOCK_SIZE / 3 + 8];

    for (int i = 0; i < lz.n_seqs; i++) {
        int lc = ll_to_code(lz.seq_ll[i]);
        int oc = of_to_code(lz.seq_of[i]);
        int mc = ml_to_code(lz.seq_ml[i]);
        ll_codes[i] = lc;
        of_codes[i] = oc;
        ml_codes[i] = mc;
        ll_freq[lc]++;
        of_freq[oc]++;
        ml_freq[mc]++;
    }

    int ll_norm[LL_MAX_SYM + 1];
    int of_norm[OF_MAX_SYM + 1];
    int ml_norm[ML_MAX_SYM + 1];
    fse_normalize(ll_freq, LL_MAX_SYM, LL_LOG, ll_norm);
    fse_normalize(of_freq, OF_MAX_SYM, OF_LOG, of_norm);
    fse_normalize(ml_freq, ML_MAX_SYM, ML_LOG, ml_norm);

    /* Serialize normalized count tables */
    for (int i = 0; i <= LL_MAX_SYM; i++) comp[cp++] = (uint8_t)ll_norm[i];
    for (int i = 0; i <= OF_MAX_SYM; i++) comp[cp++] = (uint8_t)of_norm[i];
    for (int i = 0; i <= ML_MAX_SYM; i++) comp[cp++] = (uint8_t)ml_norm[i];

    FseCTable ct_ll, ct_of, ct_ml;
    fse_build_ctable(ll_norm, LL_MAX_SYM, LL_LOG, &ct_ll);
    fse_build_ctable(of_norm, OF_MAX_SYM, OF_LOG, &ct_of);
    fse_build_ctable(ml_norm, ML_MAX_SYM, ML_LOG, &ct_ml);

    static uint8_t fse_buf[BLOCK_SIZE * 2];
    BitWriter bw = {fse_buf, 0, 0, 0};

    int last = lz.n_seqs - 1;
    int st_ll = 0, st_of = 0, st_ml = 0;
    {
        int s = ll_codes[last];
        int nb = (ct_ll.sym_delta_nb[s] + (1 << 15)) >> 16;
        int val = (nb << 16) - ct_ll.sym_delta_nb[s];
        st_ll = ct_ll.state_table[(val >> nb) + ct_ll.sym_delta_fs[s]];
    }
    {
        int s = of_codes[last];
        int nb = (ct_of.sym_delta_nb[s] + (1 << 15)) >> 16;
        int val = (nb << 16) - ct_of.sym_delta_nb[s];
        st_of = ct_of.state_table[(val >> nb) + ct_of.sym_delta_fs[s]];
    }
    {
        int s = ml_codes[last];
        int nb = (ct_ml.sym_delta_nb[s] + (1 << 15)) >> 16;
        int val = (nb << 16) - ct_ml.sym_delta_nb[s];
        st_ml = ct_ml.state_table[(val >> nb) + ct_ml.sym_delta_fs[s]];
    }

    /* Emit extra bits of last sequence (reverse of decoder read order: LL, ML, OF) */
    bw_put(&bw, (uint64_t)(lz.seq_ll[last] - LL_BASE[ll_codes[last]]), LL_BITS[ll_codes[last]]);
    bw_put(&bw, (uint64_t)(lz.seq_ml[last] - ML_BASE[ml_codes[last]]), ML_BITS[ml_codes[last]]);
    bw_put(&bw, (uint64_t)(lz.seq_of[last] - (1 << of_codes[last])), of_codes[last]);

    for (int i = last - 1; i >= 0; i--) {
        int oc = of_codes[i];
        int mc = ml_codes[i];
        int lc = ll_codes[i];

        /* FSE transitions in reverse of decoder update order (decoder updates LL, ML, OF -> encoder emits OF, ML, LL) */
        int nb_of = (st_of + ct_of.sym_delta_nb[oc]) >> 16;
        bw_put(&bw, (uint64_t)st_of, nb_of);
        st_of = ct_of.state_table[(st_of >> nb_of) + ct_of.sym_delta_fs[oc]];

        int nb_ml = (st_ml + ct_ml.sym_delta_nb[mc]) >> 16;
        bw_put(&bw, (uint64_t)st_ml, nb_ml);
        st_ml = ct_ml.state_table[(st_ml >> nb_ml) + ct_ml.sym_delta_fs[mc]];

        int nb_ll = (st_ll + ct_ll.sym_delta_nb[lc]) >> 16;
        bw_put(&bw, (uint64_t)st_ll, nb_ll);
        st_ll = ct_ll.state_table[(st_ll >> nb_ll) + ct_ll.sym_delta_fs[lc]];

        /* Extra bits (reverse of decoder read order: LL, ML, OF) */
        bw_put(&bw, (uint64_t)(lz.seq_ll[i] - LL_BASE[lc]), LL_BITS[lc]);
        bw_put(&bw, (uint64_t)(lz.seq_ml[i] - ML_BASE[mc]), ML_BITS[mc]);
        bw_put(&bw, (uint64_t)(lz.seq_of[i] - (1 << oc)), oc);
    }

    /* Flush final states in reverse of decoder init order (decoder reads LL, OF, ML -> encoder writes ML, OF, LL) */
    bw_put(&bw, (uint64_t)(st_ml - ML_SIZE), ML_LOG);
    bw_put(&bw, (uint64_t)(st_of - OF_SIZE), OF_LOG);
    bw_put(&bw, (uint64_t)(st_ll - LL_SIZE), LL_LOG);
    bw_finish_sentinel(&bw);

    push_u16le(comp, &cp, bw.len);
    memcpy(comp + cp, fse_buf, (size_t)bw.len);
    cp += bw.len;
    return cp;
}

/* --- Full Zstd-Style Block Decompressor --- */

static int decompress_block(const uint8_t *comp, int comp_len, uint8_t *dec, int *out_len) {
    if (comp_len < 7) return 0;
    int cp = 0;
    int raw_len = read_u16le(comp, cp); cp += 2;
    int n_lits = read_u16le(comp, cp); cp += 2;
    int lit_mode = comp[cp++];

    if (raw_len > BLOCK_SIZE || n_lits > BLOCK_SIZE) return 0;

    static uint8_t lits[BLOCK_SIZE];
    if (lit_mode == 1) {
        if (cp >= comp_len) return 0;
        uint8_t b = comp[cp++];
        for (int i = 0; i < n_lits; i++) lits[i] = b;
    } else if (lit_mode == 2) {
        if (cp + 130 > comp_len) return 0;
        int huff_lens[HUFF_SYMS];
        int huff_codes[HUFF_SYMS];
        for (int i = 0; i < 128; i++) {
            uint8_t packed = comp[cp++];
            huff_lens[2 * i] = packed & 15;
            huff_lens[2 * i + 1] = (packed >> 4) & 15;
        }
        int huff_len = read_u16le(comp, cp); cp += 2;
        if (cp + huff_len > comp_len) return 0;
        build_huff_codes(huff_lens, huff_codes);
        static int lut_sym[HUFF_LUT_SIZE];
        static int lut_nb[HUFF_LUT_SIZE];
        build_huff_lut(huff_lens, huff_codes, lut_sym, lut_nb);

        uint64_t acc = 0;
        int bits = 0;
        int bp = 0;
        for (int i = 0; i < n_lits; i++) {
            while (bits < HUFF_MAX_BITS) {
                uint64_t nxt = (bp < huff_len) ? (uint64_t)comp[cp + bp++] : 0ULL;
                acc = (acc << 8) | nxt;
                bits += 8;
            }
            int idx = (int)((acc >> (bits - HUFF_MAX_BITS)) & (uint64_t)(HUFF_LUT_SIZE - 1));
            int nb = lut_nb[idx];
            if (nb <= 0) return 0;
            lits[i] = (uint8_t)lut_sym[idx];
            bits -= nb;
            acc &= (1ULL << bits) - 1ULL;
        }
        cp += huff_len;
    } else {
        if (cp + n_lits > comp_len) return 0;
        memcpy(lits, comp + cp, (size_t)n_lits);
        cp += n_lits;
    }

    if (cp + 2 > comp_len) return 0;
    int n_seqs = read_u16le(comp, cp); cp += 2;

    int out_p = 0;
    int lit_p = 0;
    if (n_seqs > 0) {
        int tbl_bytes = (LL_MAX_SYM + 1) + (OF_MAX_SYM + 1) + (ML_MAX_SYM + 1);
        if (cp + tbl_bytes + 2 > comp_len) return 0;
        int ll_norm[LL_MAX_SYM + 1];
        int of_norm[OF_MAX_SYM + 1];
        int ml_norm[ML_MAX_SYM + 1];
        for (int i = 0; i <= LL_MAX_SYM; i++) ll_norm[i] = comp[cp++];
        for (int i = 0; i <= OF_MAX_SYM; i++) of_norm[i] = comp[cp++];
        for (int i = 0; i <= ML_MAX_SYM; i++) ml_norm[i] = comp[cp++];

        int fse_len = read_u16le(comp, cp); cp += 2;
        if (cp + fse_len > comp_len) return 0;

        FseDTable dt_ll, dt_of, dt_ml;
        fse_build_dtable(ll_norm, LL_MAX_SYM, LL_LOG, &dt_ll);
        fse_build_dtable(of_norm, OF_MAX_SYM, OF_LOG, &dt_of);
        fse_build_dtable(ml_norm, ML_MAX_SYM, ML_LOG, &dt_ml);

        RevBitReader br;
        rbr_init(&br, comp + cp, fse_len);
        int st_ll = (int)rbr_get(&br, LL_LOG);
        int st_of = (int)rbr_get(&br, OF_LOG);
        int st_ml = (int)rbr_get(&br, ML_LOG);

        int rep0 = 1, rep1 = 4, rep2 = 8;
        for (int i = 0; i < n_seqs; i++) {
            int oc = dt_of.sym[st_of];
            int mc = dt_ml.sym[st_ml];
            int lc = dt_ll.sym[st_ll];

            int off_val = (1 << oc) + (int)rbr_get(&br, oc);
            int ml = ML_BASE[mc] + (int)rbr_get(&br, ML_BITS[mc]);
            int ll = LL_BASE[lc] + (int)rbr_get(&br, LL_BITS[lc]);

            if (i + 1 < n_seqs) {
                st_ll = dt_ll.new_base[st_ll] + (int)rbr_get(&br, dt_ll.nbits[st_ll]);
                st_ml = dt_ml.new_base[st_ml] + (int)rbr_get(&br, dt_ml.nbits[st_ml]);
                st_of = dt_of.new_base[st_of] + (int)rbr_get(&br, dt_of.nbits[st_of]);
            }

            if (lit_p + ll > n_lits || out_p + ll > BLOCK_SIZE) return 0;
            for (int k = 0; k < ll; k++) dec[out_p++] = lits[lit_p++];

            int dist = 0;
            if (off_val == 1) {
                dist = rep0;
            } else if (off_val == 2) {
                dist = rep1;
                rep1 = rep0;
                rep0 = dist;
            } else if (off_val == 3) {
                dist = rep2;
                rep2 = rep1;
                rep1 = rep0;
                rep0 = dist;
            } else {
                dist = off_val - 3;
                rep2 = rep1;
                rep1 = rep0;
                rep0 = dist;
            }

            if (dist <= 0 || dist > out_p || out_p + ml > BLOCK_SIZE) return 0;
            int src_p = out_p - dist;
            for (int k = 0; k < ml; k++) dec[out_p++] = dec[src_p + k];
        }
    }

    int rem = n_lits - lit_p;
    if (rem < 0 || out_p + rem > BLOCK_SIZE) return 0;
    for (int k = 0; k < rem; k++) dec[out_p++] = lits[lit_p++];

    *out_len = out_p;
    return out_p == raw_len ? 1 : 0;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100) return def_val;
        acc = acc * 10 + d;
    }
    return (acc >= 1 && acc <= 64) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int rounds = scale * ROUNDS_PER_SCALE;
    int num_blocks = rounds * CORPUS_BLOCKS;
    int corpus_bytes = CORPUS_BLOCKS * BLOCK_SIZE;

    static uint8_t raw[BLOCK_SIZE];
    static uint8_t comp[BLOCK_SIZE * 2];
    static uint8_t dec[BLOCK_SIZE];

    int64_t raw_bytes = 0;
    int64_t comp_bytes = 0;
    int seqs = 0;
    int lits = 0;
    int huff_blocks = 0;
    int lazy_wins = 0;
    int rep_hits = 0;
    int chain_steps = 0;
    int blocks_ok = 0;
    int mismatches = 0;

    Hash64 raw_fnv = hash64_init();
    Hash64 comp_fnv = hash64_init();
    Hash64 dec_fnv = hash64_init();

    for (int blk = 0; blk < num_blocks; blk++) {
        generate_block(raw, blk);
        int clen = compress_block(
            raw, BLOCK_SIZE, comp,
            &seqs, &lits, &huff_blocks, &lazy_wins, &rep_hits, &chain_steps
        );
        int dlen = 0;
        int dec_ok = decompress_block(comp, clen, dec, &dlen);

        int mm = 0;
        for (int i = 0; i < BLOCK_SIZE; i++) {
            raw_fnv = fnv_byte(raw_fnv, raw[i]);
            int db = (i < dlen) ? dec[i] : 0;
            dec_fnv = fnv_byte(dec_fnv, db);
            if (i >= dlen || raw[i] != dec[i]) mm++;
        }
        for (int i = 0; i < clen; i++) {
            comp_fnv = fnv_byte(comp_fnv, comp[i]);
        }

        raw_bytes += BLOCK_SIZE;
        comp_bytes += clen;
        mismatches += mm;
        if (dec_ok && dlen == BLOCK_SIZE && mm == 0) blocks_ok++;
    }

    int ok = (blocks_ok == num_blocks && mismatches == 0
        && raw_fnv.hi == dec_fnv.hi && raw_fnv.lo == dec_fnv.lo) ? 1 : 0;

    Hash64 h = fnv_i64(fnv_i64(comp_fnv, (int64_t)raw_fnv.hi), (int64_t)raw_fnv.lo);
    h = fnv_i64(fnv_i64(fnv_i64(h, comp_bytes), seqs), lits);
    h = fnv_i64(fnv_i64(fnv_i64(h, huff_blocks), lazy_wins), rep_hits);
    h = fnv_i64(h, chain_steps);

    printf(
        "comp_zstd_full_block_roundtrip scale=%d rounds=%d corpus_bytes=%d blocks=%d"
        " raw_bytes=%lld comp_bytes=%lld seqs=%d lits=%d huff_blocks=%d"
        " lazy_wins=%d rep_hits=%d chain_steps=%d blocks_ok=%d mismatches=%d"
        " ok=%d checksum=%08x%08x\n",
        scale, rounds, corpus_bytes, num_blocks,
        (long long)raw_bytes, (long long)comp_bytes, seqs, lits, huff_blocks,
        lazy_wins, rep_hits, chain_steps, blocks_ok, mismatches,
        ok, h.hi, h.lo
    );
    return ok ? 0 : 1;
}
