/* LZ77 Hash-Chain Match Finder + tANS/FSE Entropy Coder + XXH64 Frame Integrity Roundtrip
 * (C99 Reference Implementation).
 * Pure deterministic computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_SIZE 16384
#define BLOCKS_PER_SCALE 24
#define WIN_SIZE 4096
#define WIN_MASK (WIN_SIZE - 1)
#define HASH_BITS 12
#define HASH_SIZE (1 << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)
#define MAX_CHAIN 16
#define MIN_MATCH 4
#define MAX_MATCH 259
#define LAZY_LIMIT 24

#define FSE_LOG 10
#define FSE_SIZE (1 << FSE_LOG)
#define FSE_MASK (FSE_SIZE - 1)
#define FSE_STEP ((FSE_SIZE >> 1) + (FSE_SIZE >> 3) + 3)

#define LIT_SYMS 256
#define LL_SYMS 22
#define ML_SYMS 16
#define OF_SYMS 16

#define FRAME_MAGIC 0xFD2FB528U
#define XXH_SEED 0x9E3779B185EBCA87ULL
#define XXH_P1 11400714785074694791ULL
#define XXH_P2 14029467366897019727ULL
#define XXH_P3 1609587929392839161ULL
#define XXH_P4 9650029242287828579ULL
#define XXH_P5 2870177450012600261ULL

#define FNV_OFFSET 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

static inline uint64_t rotl64(uint64_t x, int r) {
    int s = r & 63;
    return s == 0 ? x : ((x << s) | (x >> (64 - s)));
}

static inline uint32_t rd_u32_le(const uint8_t *p, int off) {
    return (uint32_t)p[off] | ((uint32_t)p[off + 1] << 8) |
           ((uint32_t)p[off + 2] << 16) | ((uint32_t)p[off + 3] << 24);
}

static inline uint64_t rd_u64_le(const uint8_t *p, int off) {
    return (uint64_t)rd_u32_le(p, off) | ((uint64_t)rd_u32_le(p, off + 4) << 32);
}

static inline uint64_t xxh64_round(uint64_t acc, uint64_t input) {
    acc += input * XXH_P2;
    acc = rotl64(acc, 31);
    acc *= XXH_P1;
    return acc;
}

static inline uint64_t xxh64_merge(uint64_t acc, uint64_t val) {
    val = xxh64_round(0, val);
    acc ^= val;
    acc = acc * XXH_P1 + XXH_P4;
    return acc;
}

static uint64_t xxh64_buf(const uint8_t *buf, int len, uint64_t seed) {
    uint64_t h64;
    int pos = 0;
    if (len >= 32) {
        uint64_t v1 = seed + XXH_P1 + XXH_P2;
        uint64_t v2 = seed + XXH_P2;
        uint64_t v3 = seed;
        uint64_t v4 = seed - XXH_P1;
        while (pos <= len - 32) {
            v1 = xxh64_round(v1, rd_u64_le(buf, pos));
            v2 = xxh64_round(v2, rd_u64_le(buf, pos + 8));
            v3 = xxh64_round(v3, rd_u64_le(buf, pos + 16));
            v4 = xxh64_round(v4, rd_u64_le(buf, pos + 24));
            pos += 32;
        }
        h64 = rotl64(v1, 1) + rotl64(v2, 7) + rotl64(v3, 12) + rotl64(v4, 18);
        h64 = xxh64_merge(h64, v1);
        h64 = xxh64_merge(h64, v2);
        h64 = xxh64_merge(h64, v3);
        h64 = xxh64_merge(h64, v4);
    } else {
        h64 = seed + XXH_P5;
    }
    h64 += (uint64_t)(uint32_t)len;
    while (pos <= len - 8) {
        uint64_t k1 = xxh64_round(0, rd_u64_le(buf, pos));
        h64 ^= k1;
        h64 = rotl64(h64, 27) * XXH_P1 + XXH_P4;
        pos += 8;
    }
    while (pos <= len - 4) {
        h64 ^= (uint64_t)rd_u32_le(buf, pos) * XXH_P1;
        h64 = rotl64(h64, 23) * XXH_P2 + XXH_P3;
        pos += 4;
    }
    while (pos < len) {
        h64 ^= (uint64_t)buf[pos] * XXH_P5;
        h64 = rotl64(h64, 11) * XXH_P1;
        pos++;
    }
    h64 ^= h64 >> 33;
    h64 *= XXH_P2;
    h64 ^= h64 >> 29;
    h64 *= XXH_P3;
    h64 ^= h64 >> 32;
    return h64;
}

static inline uint64_t fnv64_bytes(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint64_t)buf[i];
        h *= FNV_PRIME;
    }
    return h;
}

static inline uint32_t xorshift32(uint32_t *st) {
    uint32_t x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = x;
    return x;
}

static void generate_block(uint8_t *dst, int blk) {
    uint32_t st = (uint32_t)(0x243F6A88U ^ ((uint32_t)(blk + 1) * 0x9E3779B1U));
    if (st == 0) st = 1;
    int regime = blk & 3;
    if (regime == 0) {
        static const char *const k0 = "{\"ts\":";
        static const char *const k1 = ",\"node\":\"srv-";
        static const char *const k2 = "\",\"op\":\"commit\",\"lat\":";
        static const char *const k3 = ",\"ok\":true}\n";
        int pos = 0;
        int seq = blk * 17;
        while (pos < BLOCK_SIZE) {
            uint32_t r = xorshift32(&st);
            int pick = (int)(r & 3U);
            const char *s = pick == 0 ? k0 : (pick == 1 ? k1 : (pick == 2 ? k2 : k3));
            for (int j = 0; s[j] != '\0' && pos < BLOCK_SIZE; j++) {
                dst[pos++] = (uint8_t)s[j];
            }
            if (pos < BLOCK_SIZE) {
                int v = (int)((r >> 4) + (uint32_t)seq) & 255;
                dst[pos++] = (uint8_t)('0' + (v % 10));
                if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)('0' + ((v / 10) % 10));
            }
            seq++;
        }
    } else if (regime == 1) {
        for (int i = 0; i < BLOCK_SIZE; i += 16) {
            uint32_t r = xorshift32(&st);
            int rec = i >> 4;
            dst[i + 0] = 0xAA;
            dst[i + 1] = 0x55;
            dst[i + 2] = (uint8_t)(rec & 7);
            dst[i + 3] = (uint8_t)((rec >> 3) & 3);
            dst[i + 4] = (uint8_t)((r >> 0) & 31);
            dst[i + 5] = (uint8_t)((r >> 5) & 31);
            dst[i + 6] = (uint8_t)(blk & 15);
            dst[i + 7] = (uint8_t)((rec & 15) * 4);
            for (int k = 8; k < 16; k++) {
                uint32_t r2 = xorshift32(&st);
                dst[i + k] = (uint8_t)(((r2 & 15U) < 11U) ? (uint32_t)((rec + k) & 15) : (r2 & 63U));
            }
        }
    } else if (regime == 2) {
        int pos = 0;
        while (pos < BLOCK_SIZE) {
            uint32_t r = xorshift32(&st);
            if ((r & 7U) < 3U && pos >= 64) {
                int off = 16 + (int)((r >> 3) & 255U);
                if (off > pos) off = pos;
                int len = 6 + (int)((r >> 11) & 31U);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos] = dst[pos - off];
                    pos++;
                }
            } else if ((r & 7U) < 5U) {
                uint8_t b = (uint8_t)((r >> 8) & 31U);
                int len = 4 + (int)((r >> 13) & 15U);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos++] = b;
                }
            } else {
                dst[pos++] = (uint8_t)((r >> 4) & 63U);
            }
        }
    } else {
        int pos = 0;
        while (pos < BLOCK_SIZE) {
            uint32_t r = xorshift32(&st);
            if ((r & 15U) == 0 && pos >= 128) {
                int off = 32 + (int)((r >> 4) & 511U);
                if (off > pos) off = pos;
                int len = 5 + (int)((r >> 13) & 15U);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos] = dst[pos - off];
                    pos++;
                }
            } else {
                uint32_t v = (r >> 4) & 255U;
                dst[pos++] = (uint8_t)((v * v) >> 8);
            }
        }
    }
}

static inline int floor_log2_u32(int v) {
    int r = 0;
    while (v >= 2) {
        v >>= 1;
        r++;
    }
    return r;
}

static inline int len_to_code(int val, int *eb, int *ex) {
    if (val < 8) {
        *eb = 0;
        *ex = 0;
        return val;
    }
    int v = val - 6;
    int b = floor_log2_u32(v);
    *eb = b;
    *ex = v - (1 << b);
    return b + 7;
}

static inline int code_to_len_eb(int c) {
    return c < 8 ? 0 : (c - 7);
}

static inline int code_to_len_base(int c) {
    return c < 8 ? c : (6 + (1 << (c - 7)));
}

static inline int hash4(const uint8_t *src, int pos) {
    uint32_t v = rd_u32_le(src, pos);
    return (int)(((v * 2654435761U) >> (32 - HASH_BITS)) & HASH_MASK);
}

typedef struct {
    uint8_t *data;
    int len;
    int cap;
} ByteBuf;

static void bb_init(ByteBuf *b, int cap) {
    b->data = (uint8_t *)malloc((size_t)cap);
    b->len = 0;
    b->cap = cap;
}

static void bb_push(ByteBuf *b, uint8_t v) {
    if (b->len >= b->cap) {
        b->cap *= 2;
        b->data = (uint8_t *)realloc(b->data, (size_t)b->cap);
    }
    b->data[b->len++] = v;
}

static void bb_push_u16(ByteBuf *b, int v) {
    bb_push(b, (uint8_t)(v & 255));
    bb_push(b, (uint8_t)((v >> 8) & 255));
}

static void bb_push_u32(ByteBuf *b, uint32_t v) {
    bb_push(b, (uint8_t)(v & 255U));
    bb_push(b, (uint8_t)((v >> 8) & 255U));
    bb_push(b, (uint8_t)((v >> 16) & 255U));
    bb_push(b, (uint8_t)((v >> 24) & 255U));
}

static void bb_push_u64(ByteBuf *b, uint64_t v) {
    bb_push_u32(b, (uint32_t)(v & 0xFFFFFFFFULL));
    bb_push_u32(b, (uint32_t)(v >> 32));
}

typedef struct {
    int norm[LIT_SYMS];
    int cum[LIT_SYMS];
    int sym_k[LIT_SYMS];
    int sym_thresh[LIT_SYMS];
    int enc_state[FSE_SIZE];
    int dec_sym[FSE_SIZE];
    int dec_nbits[FSE_SIZE];
    int dec_base[FSE_SIZE];
    int num_syms;
} FseTable;

static void fse_normalize(const int *freq, int nsyms, int total, int *norm) {
    for (int s = 0; s < nsyms; s++) norm[s] = 0;
    if (total <= 0) return;
    int sum = 0;
    int max_s = 0;
    int max_f = -1;
    for (int s = 0; s < nsyms; s++) {
        if (freq[s] > 0) {
            int n = (int)(((int64_t)freq[s] * FSE_SIZE) / total);
            if (n < 1) n = 1;
            norm[s] = n;
            sum += n;
            if (freq[s] > max_f) {
                max_f = freq[s];
                max_s = s;
            }
        }
    }
    int diff = FSE_SIZE - sum;
    if (diff > 0) {
        norm[max_s] += diff;
    } else if (diff < 0) {
        int rem = -diff;
        while (rem > 0) {
            int best_s = -1;
            int best_n = 1;
            for (int s = 0; s < nsyms; s++) {
                if (norm[s] > best_n) {
                    best_n = norm[s];
                    best_s = s;
                }
            }
            if (best_s < 0) break;
            int take = best_n - 1;
            if (take > rem) take = rem;
            norm[best_s] -= take;
            rem -= take;
        }
    }
}

static void fse_build_tables(FseTable *t, const int *norm, int nsyms) {
    t->num_syms = nsyms;
    int table_sym[FSE_SIZE];
    int occ[LIT_SYMS];
    int pos = 0;
    int csum = 0;
    for (int s = 0; s < nsyms; s++) {
        int c = norm[s];
        t->norm[s] = c;
        t->cum[s] = csum;
        csum += c;
        occ[s] = c;
        if (c > 0 && c < FSE_SIZE) {
            int k = FSE_LOG - floor_log2_u32(c);
            t->sym_k[s] = k;
            t->sym_thresh[s] = c << k;
        } else {
            t->sym_k[s] = 0;
            t->sym_thresh[s] = FSE_SIZE;
        }
        for (int i = 0; i < c; i++) {
            table_sym[pos] = s;
            pos = (pos + FSE_STEP) & FSE_MASK;
        }
    }
    for (int st = 0; st < FSE_SIZE; st++) {
        int s = table_sym[st];
        t->dec_sym[st] = s;
        if (t->norm[s] == FSE_SIZE) {
            t->dec_nbits[st] = 0;
            t->dec_base[st] = st;
            t->enc_state[st] = st;
        } else {
            int o = occ[s]++;
            int nb = FSE_LOG - floor_log2_u32(o);
            t->dec_nbits[st] = nb;
            t->dec_base[st] = (o << nb) - FSE_SIZE;
            t->enc_state[t->cum[s] + (o - t->norm[s])] = st;
        }
    }
}

typedef struct {
    uint8_t *buf;
    int len;
    int bit_buf;
    int bit_cnt;
} BitWriter;

static inline void bw_init(BitWriter *bw, uint8_t *buf) {
    bw->buf = buf;
    bw->len = 0;
    bw->bit_buf = 0;
    bw->bit_cnt = 0;
}

static inline void bw_write(BitWriter *bw, int val, int nbits) {
    if (nbits == 0) return;
    bw->bit_buf |= (val & ((1 << nbits) - 1)) << bw->bit_cnt;
    bw->bit_cnt += nbits;
    while (bw->bit_cnt >= 8) {
        bw->buf[bw->len++] = (uint8_t)(bw->bit_buf & 255);
        bw->bit_buf >>= 8;
        bw->bit_cnt -= 8;
    }
}

static inline int bw_finish(BitWriter *bw) {
    bw_write(bw, 1, 1);
    if (bw->bit_cnt > 0) {
        bw->buf[bw->len++] = (uint8_t)(bw->bit_buf & 255);
        bw->bit_buf = 0;
        bw->bit_cnt = 0;
    }
    return bw->len;
}

typedef struct {
    const uint8_t *buf;
    int byte_pos;
    int bit_pos;
} BitReader;

static inline void br_init(BitReader *br, const uint8_t *buf, int len) {
    br->buf = buf;
    br->byte_pos = len - 1;
    int top = buf[len - 1];
    int b = 7;
    while (b > 0 && ((top >> b) & 1) == 0) b--;
    br->bit_pos = b - 1;
    if (br->bit_pos < 0) {
        br->byte_pos--;
        br->bit_pos = 7;
    }
}

static inline int br_read(BitReader *br, int nbits) {
    int val = 0;
    for (int i = 0; i < nbits; i++) {
        int bit = (br->buf[br->byte_pos] >> br->bit_pos) & 1;
        val = (val << 1) | bit;
        br->bit_pos--;
        if (br->bit_pos < 0) {
            br->byte_pos--;
            br->bit_pos = 7;
        }
    }
    return val;
}

static inline int fse_enc_step(const FseTable *t, BitWriter *bw, int state, int s) {
    int c = t->norm[s];
    if (c == FSE_SIZE) return state;
    int x = state + FSE_SIZE;
    int k = t->sym_k[s];
    int nb = (x >= t->sym_thresh[s]) ? k : (k - 1);
    bw_write(bw, x & ((1 << nb) - 1), nb);
    int o = x >> nb;
    return t->enc_state[t->cum[s] + (o - c)];
}

static inline int fse_dec_step(const FseTable *t, BitReader *br, int *state) {
    int st = *state;
    int s = t->dec_sym[st];
    int nb = t->dec_nbits[st];
    int bits = br_read(br, nb);
    *state = t->dec_base[st] + bits;
    return s;
}

typedef struct {
    int head[HASH_SIZE];
    int prev[WIN_SIZE];
    uint8_t lits[BLOCK_SIZE];
    int ll_code[BLOCK_SIZE / 4 + 8];
    int ll_eb[BLOCK_SIZE / 4 + 8];
    int ll_ex[BLOCK_SIZE / 4 + 8];
    int ml_code[BLOCK_SIZE / 4 + 8];
    int ml_eb[BLOCK_SIZE / 4 + 8];
    int ml_ex[BLOCK_SIZE / 4 + 8];
    int of_code[BLOCK_SIZE / 4 + 8];
    int of_eb[BLOCK_SIZE / 4 + 8];
    int of_ex[BLOCK_SIZE / 4 + 8];
    uint8_t tmp_lit[BLOCK_SIZE * 2];
    uint8_t tmp_seq[BLOCK_SIZE * 2];
    FseTable ft_lit;
    FseTable ft_ll;
    FseTable ft_ml;
    FseTable ft_of;
} Scratch;

static void find_best_match(const uint8_t *src, int pos, int rep0,
                            const int *head, const int *prev,
                            int *out_len, int *out_off) {
    int max_len = BLOCK_SIZE - pos;
    if (max_len > MAX_MATCH) max_len = MAX_MATCH;
    int best_len = 0;
    int best_off = 0;
    if (rep0 > 0 && rep0 <= pos && pos + MIN_MATCH <= BLOCK_SIZE) {
        int rpos = pos - rep0;
        if (src[rpos] == src[pos] && src[rpos + 1] == src[pos + 1] &&
            src[rpos + 2] == src[pos + 2] && src[rpos + 3] == src[pos + 3]) {
            int l = 4;
            while (l < max_len && src[rpos + l] == src[pos + l]) l++;
            best_len = l;
            best_off = rep0;
        }
    }
    if (best_len < MAX_MATCH && pos + MIN_MATCH <= BLOCK_SIZE) {
        int h = hash4(src, pos);
        int cur = head[h];
        int steps = 0;
        while (cur >= 0 && steps < MAX_CHAIN) {
            int dist = pos - cur;
            if (dist <= 0 || dist > WIN_SIZE) break;
            if (src[cur] == src[pos] && src[cur + 1] == src[pos + 1] &&
                src[cur + 2] == src[pos + 2] && src[cur + 3] == src[pos + 3]) {
                int l = 4;
                while (l < max_len && src[cur + l] == src[pos + l]) l++;
                if (l > best_len) {
                    best_len = l;
                    best_off = dist;
                    if (best_len >= max_len) break;
                }
            }
            int nxt = prev[cur & WIN_MASK];
            if (nxt >= cur) break;
            cur = nxt;
            steps++;
        }
    }
    *out_len = best_len;
    *out_off = best_off;
}

static void write_fse_norm(ByteBuf *out, const int *norm, int nsyms) {
    int nz = 0;
    for (int s = 0; s < nsyms; s++) {
        if (norm[s] > 0) nz++;
    }
    bb_push_u16(out, nz);
    for (int s = 0; s < nsyms; s++) {
        if (norm[s] > 0) {
            bb_push(out, (uint8_t)s);
            bb_push_u16(out, norm[s]);
        }
    }
}

static int read_fse_norm(const uint8_t *in, int pos, int *norm, int nsyms) {
    for (int s = 0; s < nsyms; s++) norm[s] = 0;
    int nz = (int)in[pos] | ((int)in[pos + 1] << 8);
    pos += 2;
    for (int i = 0; i < nz; i++) {
        int s = in[pos];
        int c = (int)in[pos + 1] | ((int)in[pos + 2] << 8);
        norm[s] = c;
        pos += 3;
    }
    return pos;
}

static void compress_block(const uint8_t *src, uint64_t raw_xxh, Scratch *sc, ByteBuf *frame,
                           int64_t *tot_seq, int64_t *tot_lit, int64_t *tot_rep, int64_t *tot_lazy) {
    for (int i = 0; i < HASH_SIZE; i++) sc->head[i] = -1;
    for (int i = 0; i < WIN_SIZE; i++) sc->prev[i] = -1;

    int num_lits = 0;
    int num_seqs = 0;
    int rep0 = 1, rep1 = 4, rep2 = 8;
    int anchor = 0;
    int pos = 0;

    while (pos <= BLOCK_SIZE - MIN_MATCH) {
        int mlen = 0, moff = 0;
        find_best_match(src, pos, rep0, sc->head, sc->prev, &mlen, &moff);
        int h = hash4(src, pos);
        sc->prev[pos & WIN_MASK] = sc->head[h];
        sc->head[h] = pos;

        if (mlen < MIN_MATCH) {
            pos++;
            continue;
        }
        if (mlen < LAZY_LIMIT && pos + 1 <= BLOCK_SIZE - MIN_MATCH) {
            int l2 = 0, o2 = 0;
            find_best_match(src, pos + 1, rep0, sc->head, sc->prev, &l2, &o2);
            if (l2 >= mlen + 2) {
                (*tot_lazy)++;
                pos++;
                continue;
            }
        }

        int lit_len = pos - anchor;
        for (int i = 0; i < lit_len; i++) {
            sc->lits[num_lits++] = src[anchor + i];
        }

        int ll_eb = 0, ll_ex = 0;
        int ll_c = len_to_code(lit_len, &ll_eb, &ll_ex);
        int ml_eb = 0, ml_ex = 0;
        int ml_c = len_to_code(mlen - MIN_MATCH, &ml_eb, &ml_ex);

        int of_c, of_eb, of_ex;
        if (moff == rep0) {
            of_c = 0; of_eb = 0; of_ex = 0;
            (*tot_rep)++;
        } else if (moff == rep1) {
            of_c = 1; of_eb = 0; of_ex = 0;
            rep1 = rep0; rep0 = moff;
            (*tot_rep)++;
        } else if (moff == rep2) {
            of_c = 2; of_eb = 0; of_ex = 0;
            rep2 = rep1; rep1 = rep0; rep0 = moff;
            (*tot_rep)++;
        } else {
            int b = floor_log2_u32(moff);
            of_c = 3 + b;
            of_eb = b;
            of_ex = moff - (1 << b);
            rep2 = rep1; rep1 = rep0; rep0 = moff;
        }

        sc->ll_code[num_seqs] = ll_c;
        sc->ll_eb[num_seqs] = ll_eb;
        sc->ll_ex[num_seqs] = ll_ex;
        sc->ml_code[num_seqs] = ml_c;
        sc->ml_eb[num_seqs] = ml_eb;
        sc->ml_ex[num_seqs] = ml_ex;
        sc->of_code[num_seqs] = of_c;
        sc->of_eb[num_seqs] = of_eb;
        sc->of_ex[num_seqs] = of_ex;
        num_seqs++;

        int end_m = pos + mlen;
        int ins_end = end_m < BLOCK_SIZE - MIN_MATCH + 1 ? end_m : BLOCK_SIZE - MIN_MATCH + 1;
        for (int p = pos + 1; p < ins_end; p++) {
            int hp = hash4(src, p);
            sc->prev[p & WIN_MASK] = sc->head[hp];
            sc->head[hp] = p;
        }
        pos = end_m;
        anchor = pos;
    }

    while (anchor < BLOCK_SIZE) {
        sc->lits[num_lits++] = src[anchor++];
    }

    *tot_seq += num_seqs;
    *tot_lit += num_lits;

    int lit_freq[LIT_SYMS] = {0};
    int ll_freq[LL_SYMS] = {0};
    int ml_freq[ML_SYMS] = {0};
    int of_freq[OF_SYMS] = {0};
    for (int i = 0; i < num_lits; i++) lit_freq[sc->lits[i]]++;
    for (int i = 0; i < num_seqs; i++) {
        ll_freq[sc->ll_code[i]]++;
        ml_freq[sc->ml_code[i]]++;
        of_freq[sc->of_code[i]]++;
    }

    int lit_norm[LIT_SYMS], ll_norm[LL_SYMS], ml_norm[ML_SYMS], of_norm[OF_SYMS];
    fse_normalize(lit_freq, LIT_SYMS, num_lits, lit_norm);
    fse_normalize(ll_freq, LL_SYMS, num_seqs, ll_norm);
    fse_normalize(ml_freq, ML_SYMS, num_seqs, ml_norm);
    fse_normalize(of_freq, OF_SYMS, num_seqs, of_norm);

    int lit_stream_len = 0;
    if (num_lits > 0) {
        fse_build_tables(&sc->ft_lit, lit_norm, LIT_SYMS);
        BitWriter bw;
        bw_init(&bw, sc->tmp_lit);
        int st = 0;
        for (int i = num_lits - 1; i >= 0; i--) {
            st = fse_enc_step(&sc->ft_lit, &bw, st, sc->lits[i]);
        }
        bw_write(&bw, st, FSE_LOG);
        lit_stream_len = bw_finish(&bw);
    }

    int seq_stream_len = 0;
    if (num_seqs > 0) {
        fse_build_tables(&sc->ft_ll, ll_norm, LL_SYMS);
        fse_build_tables(&sc->ft_ml, ml_norm, ML_SYMS);
        fse_build_tables(&sc->ft_of, of_norm, OF_SYMS);
        BitWriter bw;
        bw_init(&bw, sc->tmp_seq);
        int st_ll = 0, st_ml = 0, st_of = 0;
        for (int i = num_seqs - 1; i >= 0; i--) {
            bw_write(&bw, sc->of_ex[i], sc->of_eb[i]);
            bw_write(&bw, sc->ml_ex[i], sc->ml_eb[i]);
            bw_write(&bw, sc->ll_ex[i], sc->ll_eb[i]);
            st_of = fse_enc_step(&sc->ft_of, &bw, st_of, sc->of_code[i]);
            st_ml = fse_enc_step(&sc->ft_ml, &bw, st_ml, sc->ml_code[i]);
            st_ll = fse_enc_step(&sc->ft_ll, &bw, st_ll, sc->ll_code[i]);
        }
        bw_write(&bw, st_of, FSE_LOG);
        bw_write(&bw, st_ml, FSE_LOG);
        bw_write(&bw, st_ll, FSE_LOG);
        seq_stream_len = bw_finish(&bw);
    }

    bb_push_u32(frame, (uint32_t)num_lits);
    bb_push_u32(frame, (uint32_t)num_seqs);
    bb_push_u32(frame, (uint32_t)lit_stream_len);
    bb_push_u32(frame, (uint32_t)seq_stream_len);
    bb_push_u64(frame, raw_xxh);

    if (num_lits > 0) write_fse_norm(frame, lit_norm, LIT_SYMS);
    if (num_seqs > 0) {
        write_fse_norm(frame, ll_norm, LL_SYMS);
        write_fse_norm(frame, ml_norm, ML_SYMS);
        write_fse_norm(frame, of_norm, OF_SYMS);
    }
    for (int i = 0; i < lit_stream_len; i++) bb_push(frame, sc->tmp_lit[i]);
    for (int i = 0; i < seq_stream_len; i++) bb_push(frame, sc->tmp_seq[i]);
}

static int decompress_block(const uint8_t *in, int pos, Scratch *sc, uint8_t *dst, int *ok_out) {
    int num_lits = (int)rd_u32_le(in, pos);
    int num_seqs = (int)rd_u32_le(in, pos + 4);
    int lit_stream_len = (int)rd_u32_le(in, pos + 8);
    int seq_stream_len = (int)rd_u32_le(in, pos + 12);
    uint64_t expect_xxh = rd_u64_le(in, pos + 16);
    pos += 24;

    int lit_norm[LIT_SYMS], ll_norm[LL_SYMS], ml_norm[ML_SYMS], of_norm[OF_SYMS];
    if (num_lits > 0) {
        pos = read_fse_norm(in, pos, lit_norm, LIT_SYMS);
        fse_build_tables(&sc->ft_lit, lit_norm, LIT_SYMS);
    }
    if (num_seqs > 0) {
        pos = read_fse_norm(in, pos, ll_norm, LL_SYMS);
        pos = read_fse_norm(in, pos, ml_norm, ML_SYMS);
        pos = read_fse_norm(in, pos, of_norm, OF_SYMS);
        fse_build_tables(&sc->ft_ll, ll_norm, LL_SYMS);
        fse_build_tables(&sc->ft_ml, ml_norm, ML_SYMS);
        fse_build_tables(&sc->ft_of, of_norm, OF_SYMS);
    }

    if (num_lits > 0) {
        BitReader br;
        br_init(&br, in + pos, lit_stream_len);
        int st = br_read(&br, FSE_LOG);
        for (int i = 0; i < num_lits; i++) {
            sc->lits[i] = (uint8_t)fse_dec_step(&sc->ft_lit, &br, &st);
        }
    }
    pos += lit_stream_len;

    int out_pos = 0;
    int lit_pos = 0;
    int rep0 = 1, rep1 = 4, rep2 = 8;
    int ok = 1;

    if (num_seqs > 0) {
        BitReader br;
        br_init(&br, in + pos, seq_stream_len);
        int st_ll = br_read(&br, FSE_LOG);
        int st_ml = br_read(&br, FSE_LOG);
        int st_of = br_read(&br, FSE_LOG);
        for (int i = 0; i < num_seqs; i++) {
            int ll_c = fse_dec_step(&sc->ft_ll, &br, &st_ll);
            int ml_c = fse_dec_step(&sc->ft_ml, &br, &st_ml);
            int of_c = fse_dec_step(&sc->ft_of, &br, &st_of);
            int ll_ex = br_read(&br, code_to_len_eb(ll_c));
            int ml_ex = br_read(&br, code_to_len_eb(ml_c));
            int of_eb = of_c >= 3 ? (of_c - 3) : 0;
            int of_ex = br_read(&br, of_eb);

            int lit_len = code_to_len_base(ll_c) + ll_ex;
            int match_len = code_to_len_base(ml_c) + ml_ex + MIN_MATCH;
            int off;
            if (of_c == 0) {
                off = rep0;
            } else if (of_c == 1) {
                off = rep1; rep1 = rep0; rep0 = off;
            } else if (of_c == 2) {
                off = rep2; rep2 = rep1; rep1 = rep0; rep0 = off;
            } else {
                off = (1 << of_eb) + of_ex;
                rep2 = rep1; rep1 = rep0; rep0 = off;
            }

            if (lit_pos + lit_len > num_lits || out_pos + lit_len > BLOCK_SIZE) {
                ok = 0;
                break;
            }
            for (int k = 0; k < lit_len; k++) {
                dst[out_pos++] = sc->lits[lit_pos++];
            }
            if (off <= 0 || off > out_pos || out_pos + match_len > BLOCK_SIZE) {
                ok = 0;
                break;
            }
            for (int k = 0; k < match_len; k++) {
                dst[out_pos] = dst[out_pos - off];
                out_pos++;
            }
        }
    }
    pos += seq_stream_len;

    while (lit_pos < num_lits && out_pos < BLOCK_SIZE) {
        dst[out_pos++] = sc->lits[lit_pos++];
    }

    uint64_t dec_xxh = xxh64_buf(dst, BLOCK_SIZE, XXH_SEED);
    if (out_pos != BLOCK_SIZE || lit_pos != num_lits || dec_xxh != expect_xxh) ok = 0;
    *ok_out = ok;
    return pos;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int num_blocks = BLOCKS_PER_SCALE * scale;
    uint8_t *orig_all = (uint8_t *)malloc((size_t)num_blocks * BLOCK_SIZE);
    uint8_t *dec_blk = (uint8_t *)malloc(BLOCK_SIZE);
    Scratch *sc = (Scratch *)calloc(1, sizeof(Scratch));
    ByteBuf frame;
    bb_init(&frame, num_blocks * BLOCK_SIZE + 4096);

    bb_push_u32(&frame, FRAME_MAGIC);
    bb_push_u32(&frame, (uint32_t)num_blocks);
    bb_push_u32(&frame, (uint32_t)BLOCK_SIZE);

    int64_t tot_seq = 0, tot_lit = 0, tot_rep = 0, tot_lazy = 0;
    uint64_t corpus_xxh = 0;

    for (int blk = 0; blk < num_blocks; blk++) {
        uint8_t *src = orig_all + (size_t)blk * BLOCK_SIZE;
        generate_block(src, blk);
        uint64_t bxxh = xxh64_buf(src, BLOCK_SIZE, XXH_SEED);
        corpus_xxh ^= rotl64(bxxh, blk & 63);
        compress_block(src, bxxh, sc, &frame, &tot_seq, &tot_lit, &tot_rep, &tot_lazy);
    }

    int payload_len = frame.len;
    uint64_t frame_xxh = xxh64_buf(frame.data, payload_len, XXH_SEED);
    bb_push_u64(&frame, frame_xxh);
    uint64_t frame_fnv = fnv64_bytes(FNV_OFFSET, frame.data, frame.len);

    int hdr_ok = (rd_u32_le(frame.data, 0) == FRAME_MAGIC &&
                  (int)rd_u32_le(frame.data, 4) == num_blocks &&
                  (int)rd_u32_le(frame.data, 8) == BLOCK_SIZE) ? 1 : 0;
    int pos = 12;
    int blocks_ok = 1;
    int64_t mismatches = 0;
    uint64_t dec_fnv = FNV_OFFSET;

    for (int blk = 0; blk < num_blocks; blk++) {
        int bok = 0;
        pos = decompress_block(frame.data, pos, sc, dec_blk, &bok);
        if (!bok) blocks_ok = 0;
        dec_fnv = fnv64_bytes(dec_fnv, dec_blk, BLOCK_SIZE);
        const uint8_t *orig = orig_all + (size_t)blk * BLOCK_SIZE;
        for (int i = 0; i < BLOCK_SIZE; i++) {
            if (dec_blk[i] != orig[i]) mismatches++;
        }
    }

    uint64_t footer_xxh = rd_u64_le(frame.data, pos);
    pos += 8;
    int rt_ok = (hdr_ok && blocks_ok && pos == frame.len &&
                 mismatches == 0 && footer_xxh == frame_xxh) ? 1 : 0;

    printf("compress_lz77_fse_frame scale=%d blocks=%d block_size=%d raw_bytes=%d comp_bytes=%d\n",
           scale, num_blocks, BLOCK_SIZE, num_blocks * BLOCK_SIZE, frame.len);
    printf("stats sequences=%lld literals=%lld rep_hits=%lld lazy_skips=%lld roundtrip_ok=%d mismatches=%lld\n",
           (long long)tot_seq, (long long)tot_lit, (long long)tot_rep,
           (long long)tot_lazy, rt_ok, (long long)mismatches);
    printf("result frame_xxh64=%016llx corpus_xxh64=%016llx frame_fnv64=%016llx dec_fnv64=%016llx\n",
           (unsigned long long)frame_xxh, (unsigned long long)corpus_xxh,
           (unsigned long long)frame_fnv, (unsigned long long)dec_fnv);

    free(frame.data);
    free(sc);
    free(dec_blk);
    free(orig_all);
    return rt_ok ? 0 : 1;
}
