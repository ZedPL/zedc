/*
 * Zstandard-Style LZ77 Hash-Chain Match Finder + 4-Stream FSE/tANS Entropy Coder
 * Full Compress-and-Decompress Roundtrip Benchmark (C99 Reference).
 *
 * Deterministic workload over 4 x 32 KiB structured block regimes per round:
 *   0: Structured JSON/KV telemetry logs
 *   1: Binary sensor/frame packets with RLE runs and quantized waveforms
 *   2: Dictionary-cloned records with local byte mutations
 *   3: Mixed-entropy bimodal motif/random bursts
 *
 * Pipeline per block:
 *   1. LZ77 8192-bucket hash-chain match finder (chain_limit=24, good_match=48)
 *      with 3-slot Zstd repeat-offset history and 1-step lazy match evaluation.
 *   2. 4-stream FSE/tANS frequency normalization, Zstd spread table build,
 *      reverse-bitstream encoding (1-stream literals log=10 + 3-stream interleaved
 *      sequences LL log=6, OF log=5, ML log=6 with extra bits).
 *   3. Self-contained block header + table serialization into compressed buffer.
 *   4. Full decompression from compressed bytes alone, overlapping LZ77 copy,
 *      byte-exact verification against source, and 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK_SIZE 32768
#define NUM_BLOCKS 4
#define ROUNDS_PER_SCALE 6

#define HASH_SIZE 8192
#define HASH_MASK 8191
#define HASH_MUL 506952113ULL
#define MIN_MATCH 4
#define MAX_MATCH 258
#define MAX_DIST 32767
#define CHAIN_LIMIT 24
#define GOOD_MATCH 48

#define LIT_LOG 10
#define LIT_SIZE 1024
#define LIT_SYMS 256

#define LL_LOG 6
#define LL_SIZE 64
#define LL_SYMS 44

#define OF_LOG 5
#define OF_SIZE 32
#define OF_SYMS 16

#define ML_LOG 6
#define ML_SIZE 64
#define ML_SYMS 44

#define MAX_COMP_SIZE 98304

typedef struct {
    uint32_t state;
} Rng32;

static inline uint32_t rng_next(Rng32 *r) {
    uint32_t x = r->state;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    r->state = x;
    return x;
}

static inline uint64_t fnv64_byte(uint64_t h, int b) {
    h ^= (uint64_t)(b & 255);
    h *= 1099511628211ULL;
    return h;
}

static inline int highbit32(int v) {
    int b = 0;
    int x = v;
    while (x > 1) {
        x >>= 1;
        b++;
    }
    return b;
}

static inline int hash4(const int *src, int p) {
    uint64_t v = (uint64_t)(src[p] & 255)
               | ((uint64_t)(src[p + 1] & 255) << 8)
               | ((uint64_t)(src[p + 2] & 255) << 16)
               | ((uint64_t)(src[p + 3] & 255) << 24);
    return (int)(((v * HASH_MUL) & 0xFFFFFFFFULL) >> 19);
}

static inline int ll_code(int ll) {
    if (ll < 16) return ll;
    int v = ll - 16;
    if (v < 8) return 16 + (v >> 1);
    int hb = highbit32(v);
    int half = (v >> (hb - 1)) & 1;
    return 20 + (hb - 3) * 2 + half;
}

static inline int ll_bits(int c) {
    if (c < 16) return 0;
    if (c < 20) return 1;
    return 2 + ((c - 20) >> 1);
}

static inline int ll_base(int c) {
    if (c < 16) return c;
    if (c < 20) return 16 + ((c - 16) << 1);
    int k = c - 20;
    int eb = 2 + (k >> 1);
    return 16 + ((2 + (k & 1)) << eb);
}

static inline int ml_code(int ml) {
    int d = ml - 4;
    if (d < 32) return d;
    int hb = highbit32(d);
    int q = (d >> (hb - 2)) & 3;
    return 32 + (hb - 5) * 4 + q;
}

static inline int ml_bits(int c) {
    if (c < 32) return 0;
    return 3 + ((c - 32) >> 2);
}

static inline int ml_base(int c) {
    if (c < 32) return c + 4;
    int k = c - 32;
    int eb = 3 + (k >> 2);
    return 4 + ((4 + (k & 3)) << eb);
}

static void generate_block(int *src, int round_id, int blk_id) {
    Rng32 rng;
    rng.state = (uint32_t)(0x9E3779B9U ^ ((uint32_t)(round_id + 1) * 2246822519U)
                           ^ ((uint32_t)(blk_id + 1) * 3266489917U));
    if (rng.state == 0) rng.state = 1;

    if (blk_id == 0) {
        static const char tmpl[] = "{\"ts\":1700000000,\"node\":\"srv-00\",\"op\":\"put\",\"lat\":000,\"ok\":1}\n";
        int tlen = (int)(sizeof(tmpl) - 1);
        int pos = 0;
        int rec = 0;
        while (pos < BLOCK_SIZE) {
            uint32_t r = rng_next(&rng);
            for (int k = 0; k < tlen && pos < BLOCK_SIZE; k++) {
                int ch = (int)(unsigned char)tmpl[k];
                if (k == 12) ch = '0' + (int)((r + (uint32_t)rec) % 10U);
                else if (k == 13) ch = '0' + (int)((r >> 4) % 10U);
                else if (k == 14) ch = '0' + (int)((r >> 8) % 10U);
                else if (k == 15) ch = '0' + (int)((r >> 12) % 10U);
                else if (k == 29) ch = '0' + (int)((r >> 16) % 4U);
                else if (k == 30) ch = '0' + (int)((r >> 18) % 8U);
                else if (k == 40) ch = ((r >> 21) & 1U) ? 'g' : 'p';
                else if (k == 41) ch = ((r >> 21) & 1U) ? 'e' : 'u';
                else if (k == 52) ch = '0' + (int)((r >> 22) % 10U);
                else if (k == 53) ch = '0' + (int)((r >> 26) % 10U);
                else if (k == 54) ch = '0' + (int)((r >> 29) % 8U);
                src[pos++] = ch;
            }
            if ((rec & 7) == 7 && pos >= 128) {
                int copy_len = 64 + (int)(rng_next(&rng) & 63U);
                int dist = 64 * (1 + (int)(rng_next(&rng) & 3U));
                if (dist > pos) dist = pos;
                for (int k = 0; k < copy_len && pos < BLOCK_SIZE; k++) {
                    src[pos] = src[pos - dist];
                    pos++;
                }
            }
            rec++;
        }
    } else if (blk_id == 1) {
        int pos = 0;
        int frame = 0;
        while (pos < BLOCK_SIZE) {
            uint32_t r = rng_next(&rng);
            int hdr[8];
            hdr[0] = 0xAA;
            hdr[1] = 0x55;
            hdr[2] = (frame >> 4) & 255;
            hdr[3] = frame & 255;
            hdr[4] = (int)(r & 15U);
            hdr[5] = (int)((r >> 4) & 3U);
            hdr[6] = 0x00;
            hdr[7] = 0x40;
            for (int k = 0; k < 8 && pos < BLOCK_SIZE; k++) src[pos++] = hdr[k];
            int run_val = (int)((r >> 8) & 31U);
            int run_len = 12 + (int)((r >> 13) & 31U);
            for (int k = 0; k < run_len && pos < BLOCK_SIZE; k++) src[pos++] = run_val;
            int wave = (int)((r >> 18) & 127U);
            int step = 1 + (int)((r >> 25) & 7U);
            for (int k = 0; k < 24 && pos < BLOCK_SIZE; k++) {
                wave = (wave + step) & 255;
                src[pos++] = wave;
            }
            uint32_t crc = rng_next(&rng);
            for (int k = 0; k < 4 && pos < BLOCK_SIZE; k++) {
                src[pos++] = (int)((crc >> (k * 8)) & 255U);
            }
            frame++;
        }
    } else if (blk_id == 2) {
        int dict_len = 2048;
        for (int i = 0; i < dict_len; i++) {
            uint32_t r = rng_next(&rng);
            int v = ((i & 15) < 10) ? (int)(32U + (r % 64U)) : (int)(r & 255U);
            src[i] = v;
        }
        int pos = dict_len;
        while (pos < BLOCK_SIZE) {
            uint32_t r1 = rng_next(&rng);
            uint32_t r2 = rng_next(&rng);
            int off = (int)(r1 % (uint32_t)(dict_len - 180));
            int clen = 24 + (int)(r2 % 140U);
            int mut_pos = (int)((r1 >> 16) % (uint32_t)clen);
            int mut_val = (int)((r2 >> 16) & 255U);
            for (int k = 0; k < clen && pos < BLOCK_SIZE; k++) {
                int b = src[off + k];
                if (k == mut_pos) b ^= mut_val;
                src[pos++] = b & 255;
            }
        }
    } else {
        int pos = 0;
        int phase = 0;
        while (pos < BLOCK_SIZE) {
            uint32_t r = rng_next(&rng);
            if ((phase & 1) == 0) {
                int mlen = 16 + (int)(r & 63U);
                int period = 4 + (int)((r >> 6) & 15U);
                int base = (int)((r >> 12) & 127U);
                for (int k = 0; k < mlen && pos < BLOCK_SIZE; k++) {
                    src[pos++] = (base + (k % period) * 7) & 255;
                }
            } else {
                int rlen = 8 + (int)(r & 31U);
                for (int k = 0; k < rlen && pos < BLOCK_SIZE; k++) {
                    uint32_t rv = rng_next(&rng);
                    src[pos++] = (int)(rv & 255U);
                }
            }
            phase++;
        }
    }
}

typedef struct {
    int head[HASH_SIZE];
    int prev[BLOCK_SIZE];
    int lits[BLOCK_SIZE];
    int seq_ll[BLOCK_SIZE / 4 + 16];
    int seq_ml[BLOCK_SIZE / 4 + 16];
    int seq_of[BLOCK_SIZE / 4 + 16];
    int n_lits;
    int n_seq;
    int64_t hash_probes;
    int64_t chain_steps;
    int64_t rep_hits;
    int64_t lazy_wins;
} LzWork;

static int match_len_at(const int *src, int a, int b, int limit) {
    int ml = 0;
    while (ml < limit && src[a + ml] == src[b + ml]) {
        ml++;
    }
    return ml;
}

static void find_best_match(
    const int *src,
    const int *head,
    const int *prev,
    int pos,
    int rep0,
    int rep1,
    int rep2,
    int *out_len,
    int *out_dist,
    int *out_is_rep,
    int64_t *probes,
    int64_t *steps
) {
    int max_len = BLOCK_SIZE - pos;
    if (max_len > MAX_MATCH) max_len = MAX_MATCH;
    if (max_len < MIN_MATCH) {
        *out_len = 0;
        *out_dist = 0;
        *out_is_rep = 0;
        return;
    }

    int best_len = MIN_MATCH - 1;
    int best_dist = 0;
    int best_rep = 0;

    int reps[3] = {rep0, rep1, rep2};
    for (int ri = 0; ri < 3; ri++) {
        int d = reps[ri];
        if (d > 0 && d <= pos && d <= MAX_DIST) {
            int p = pos - d;
            if (src[p] == src[pos] && src[p + 1] == src[pos + 1]
                && src[p + 2] == src[pos + 2] && src[p + 3] == src[pos + 3]) {
                int ml = 4 + match_len_at(src, p + 4, pos + 4, max_len - 4);
                if (ml > best_len) {
                    best_len = ml;
                    best_dist = d;
                    best_rep = ri + 1;
                    if (best_len >= GOOD_MATCH) {
                        *out_len = best_len;
                        *out_dist = best_dist;
                        *out_is_rep = best_rep;
                        return;
                    }
                }
            }
        }
    }

    (*probes)++;
    int h = hash4(src, pos);
    int cur = head[h];
    int cstep = 0;
    while (cur >= 0 && cstep < CHAIN_LIMIT) {
        int dist = pos - cur;
        if (dist > MAX_DIST) break;
        (*steps)++;
        if (src[cur + best_len] == src[pos + best_len] && src[cur] == src[pos]) {
            int ml = match_len_at(src, cur, pos, max_len);
            if (ml > best_len + (best_rep > 0 ? 1 : 0)) {
                best_len = ml;
                best_dist = dist;
                best_rep = 0;
                if (best_len >= GOOD_MATCH) break;
            }
        }
        cur = prev[cur];
        cstep++;
    }

    if (best_len >= MIN_MATCH) {
        *out_len = best_len;
        *out_dist = best_dist;
        *out_is_rep = best_rep;
    } else {
        *out_len = 0;
        *out_dist = 0;
        *out_is_rep = 0;
    }
}

static void lz77_compress_block(const int *src, LzWork *w) {
    for (int i = 0; i < HASH_SIZE; i++) w->head[i] = -1;
    for (int i = 0; i < BLOCK_SIZE; i++) w->prev[i] = -1;
    w->n_lits = 0;
    w->n_seq = 0;

    int rep0 = 1, rep1 = 4, rep2 = 8;
    int pos = 0;
    int anchor = 0;

    while (pos <= BLOCK_SIZE - MIN_MATCH) {
        int mlen = 0, mdist = 0, mrep = 0;
        find_best_match(src, w->head, w->prev, pos, rep0, rep1, rep2,
                        &mlen, &mdist, &mrep, &w->hash_probes, &w->chain_steps);

        int h0 = hash4(src, pos);
        w->prev[pos] = w->head[h0];
        w->head[h0] = pos;

        if (mlen < MIN_MATCH) {
            pos++;
            continue;
        }

        if (mlen < GOOD_MATCH && pos + 1 <= BLOCK_SIZE - MIN_MATCH) {
            int mlen2 = 0, mdist2 = 0, mrep2 = 0;
            find_best_match(src, w->head, w->prev, pos + 1, rep0, rep1, rep2,
                            &mlen2, &mdist2, &mrep2, &w->hash_probes, &w->chain_steps);
            if (mlen2 > mlen + 1) {
                w->lazy_wins++;
                pos++;
                int h1 = hash4(src, pos);
                w->prev[pos] = w->head[h1];
                w->head[h1] = pos;
                mlen = mlen2;
                mdist = mdist2;
                mrep = mrep2;
            }
        }

        int lit_len = pos - anchor;
        for (int k = 0; k < lit_len; k++) {
            w->lits[w->n_lits++] = src[anchor + k];
        }

        int of_val;
        if (mdist == rep0) {
            of_val = 1;
            w->rep_hits++;
        } else if (mdist == rep1) {
            of_val = 2;
            int t = rep1;
            rep1 = rep0;
            rep0 = t;
            w->rep_hits++;
        } else if (mdist == rep2) {
            of_val = 3;
            int t = rep2;
            rep2 = rep1;
            rep1 = rep0;
            rep0 = t;
            w->rep_hits++;
        } else {
            of_val = mdist + 3;
            rep2 = rep1;
            rep1 = rep0;
            rep0 = mdist;
        }

        int si = w->n_seq++;
        w->seq_ll[si] = lit_len;
        w->seq_ml[si] = mlen;
        w->seq_of[si] = of_val;

        int next_pos = pos + mlen;
        int ins_end = next_pos;
        if (ins_end > BLOCK_SIZE - MIN_MATCH + 1) ins_end = BLOCK_SIZE - MIN_MATCH + 1;
        for (int ip = pos + 1; ip < ins_end; ip++) {
            int hi = hash4(src, ip);
            w->prev[ip] = w->head[hi];
            w->head[hi] = ip;
        }
        pos = next_pos;
        anchor = pos;
    }

    while (anchor < BLOCK_SIZE) {
        w->lits[w->n_lits++] = src[anchor++];
    }
}

/* --- FSE / tANS Normalization, Table Build, Bitstream I/O --- */

static void fse_normalize(const int *cnt, int *norm, int n_syms, int total, int table_size) {
    int sum = 0;
    int max_sym = 0;
    int max_cnt = -1;
    for (int s = 0; s < n_syms; s++) {
        if (cnt[s] > 0) {
            int v = (int)(((int64_t)cnt[s] * (int64_t)table_size + (int64_t)(total / 2)) / (int64_t)total);
            if (v < 1) v = 1;
            norm[s] = v;
            sum += v;
            if (cnt[s] > max_cnt) {
                max_cnt = cnt[s];
                max_sym = s;
            }
        } else {
            norm[s] = 0;
        }
    }
    if (sum < table_size) {
        norm[max_sym] += (table_size - sum);
    } else {
        while (sum > table_size) {
            int best_s = -1;
            int best_v = 1;
            for (int s = 0; s < n_syms; s++) {
                if (norm[s] > best_v) {
                    best_v = norm[s];
                    best_s = s;
                }
            }
            norm[best_s]--;
            sum--;
        }
    }
}

typedef struct {
    int table_log;
    int table_size;
    int n_syms;
    int cumul[257];
    int delta_nb[256];
    int delta_fs[256];
    int state_tbl[1024];
} FseEnc;

typedef struct {
    int table_log;
    int table_size;
    int sym[1024];
    int nbits[1024];
    int base[1024];
} FseDec;

static void fse_build_enc(const int *norm, int n_syms, int table_log, FseEnc *enc) {
    int tsz = 1 << table_log;
    int mask = tsz - 1;
    int step = (tsz >> 1) + (tsz >> 3) + 3;
    enc->table_log = table_log;
    enc->table_size = tsz;
    enc->n_syms = n_syms;

    int table_sym[1024];
    int pos = 0;
    for (int s = 0; s < n_syms; s++) {
        int c = norm[s];
        for (int k = 0; k < c; k++) {
            table_sym[pos] = s;
            pos = (pos + step) & mask;
        }
    }

    int total = 0;
    for (int s = 0; s < n_syms; s++) {
        enc->cumul[s] = total;
        int c = norm[s];
        if (c > 0) {
            int max_bits_out = (c == 1) ? table_log : (table_log - highbit32(c - 1));
            int min_state_plus = c << max_bits_out;
            enc->delta_nb[s] = (max_bits_out << 16) - min_state_plus;
            enc->delta_fs[s] = total - c;
        } else {
            enc->delta_nb[s] = 0;
            enc->delta_fs[s] = 0;
        }
        total += c;
    }
    enc->cumul[n_syms] = total;

    int cur[256];
    for (int s = 0; s < n_syms; s++) cur[s] = enc->cumul[s];
    for (int u = 0; u < tsz; u++) {
        int s = table_sym[u];
        enc->state_tbl[cur[s]] = tsz + u;
        cur[s]++;
    }
}

static void fse_build_dec(const int *norm, int n_syms, int table_log, FseDec *dec) {
    int tsz = 1 << table_log;
    int mask = tsz - 1;
    int step = (tsz >> 1) + (tsz >> 3) + 3;
    dec->table_log = table_log;
    dec->table_size = tsz;

    int table_sym[1024];
    int pos = 0;
    for (int s = 0; s < n_syms; s++) {
        int c = norm[s];
        for (int k = 0; k < c; k++) {
            table_sym[pos] = s;
            pos = (pos + step) & mask;
        }
    }

    int sym_next[256];
    for (int s = 0; s < n_syms; s++) sym_next[s] = norm[s];
    for (int u = 0; u < tsz; u++) {
        int s = table_sym[u];
        int ns = sym_next[s];
        sym_next[s] = ns + 1;
        int nb = table_log - highbit32(ns);
        dec->sym[u] = s;
        dec->nbits[u] = nb;
        dec->base[u] = (ns << nb) - tsz;
    }
}

typedef struct {
    int *buf;
    int byte_pos;
    int bit_buf;
    int bit_cnt;
} BitWriter;

static inline void bw_init(BitWriter *bw, int *buf) {
    bw->buf = buf;
    bw->byte_pos = 0;
    bw->bit_buf = 0;
    bw->bit_cnt = 0;
}

static inline void bw_write(BitWriter *bw, int val, int nbits) {
    if (nbits <= 0) return;
    int mask = (1 << nbits) - 1;
    bw->bit_buf |= (val & mask) << bw->bit_cnt;
    bw->bit_cnt += nbits;
    while (bw->bit_cnt >= 8) {
        bw->buf[bw->byte_pos++] = bw->bit_buf & 255;
        bw->bit_buf >>= 8;
        bw->bit_cnt -= 8;
    }
}

static inline int bw_finish(BitWriter *bw) {
    bw_write(bw, 1, 1);
    if (bw->bit_cnt > 0) {
        bw->buf[bw->byte_pos++] = bw->bit_buf & 255;
        bw->bit_buf = 0;
        bw->bit_cnt = 0;
    }
    return bw->byte_pos;
}

typedef struct {
    const int *buf;
    int start;
    int byte_pos;
    int bit_buf;
    int bit_cnt;
} BitReader;

static inline void br_init(BitReader *br, const int *buf, int start, int len) {
    br->buf = buf;
    br->start = start;
    int last = buf[start + len - 1] & 255;
    int hb = highbit32(last);
    br->byte_pos = start + len - 2;
    br->bit_buf = last & ((1 << hb) - 1);
    br->bit_cnt = hb;
}

static inline int br_read(BitReader *br, int nbits) {
    if (nbits <= 0) return 0;
    while (br->bit_cnt < nbits && br->byte_pos >= br->start) {
        br->bit_buf = (br->bit_buf << 8) | (br->buf[br->byte_pos] & 255);
        br->byte_pos--;
        br->bit_cnt += 8;
    }
    br->bit_cnt -= nbits;
    int mask = (1 << nbits) - 1;
    int val = (br->bit_buf >> br->bit_cnt) & mask;
    br->bit_buf &= (1 << br->bit_cnt) - 1;
    return val;
}

static inline void write_u32_le(int *buf, int pos, int v) {
    buf[pos] = v & 255;
    buf[pos + 1] = (v >> 8) & 255;
    buf[pos + 2] = (v >> 16) & 255;
    buf[pos + 3] = (v >> 24) & 255;
}

static inline int read_u32_le(const int *buf, int pos) {
    return (buf[pos] & 255)
         | ((buf[pos + 1] & 255) << 8)
         | ((buf[pos + 2] & 255) << 16)
         | ((buf[pos + 3] & 255) << 24);
}

typedef struct {
    int src[BLOCK_SIZE];
    int dst[BLOCK_SIZE];
    int comp[MAX_COMP_SIZE];
    int lit_stream[BLOCK_SIZE + 4096];
    int seq_stream[BLOCK_SIZE + 4096];
    int dec_lits[BLOCK_SIZE];
    int lit_cnt[LIT_SYMS];
    int lit_norm[LIT_SYMS];
    int ll_cnt[LL_SYMS];
    int ll_norm[LL_SYMS];
    int of_cnt[OF_SYMS];
    int of_norm[OF_SYMS];
    int ml_cnt[ML_SYMS];
    int ml_norm[ML_SYMS];
    LzWork lz;
    FseEnc enc_lit;
    FseEnc enc_ll;
    FseEnc enc_of;
    FseEnc enc_ml;
    FseDec dec_lit;
    FseDec dec_ll;
    FseDec dec_of;
    FseDec dec_ml;
} BenchCtx;

static int compress_block_fse(BenchCtx *ctx) {
    LzWork *w = &ctx->lz;
    int n_lits = w->n_lits;
    int n_seq = w->n_seq;

    for (int i = 0; i < LIT_SYMS; i++) { ctx->lit_cnt[i] = 0; ctx->lit_norm[i] = 0; }
    for (int i = 0; i < LL_SYMS; i++) { ctx->ll_cnt[i] = 0; ctx->ll_norm[i] = 0; }
    for (int i = 0; i < OF_SYMS; i++) { ctx->of_cnt[i] = 0; ctx->of_norm[i] = 0; }
    for (int i = 0; i < ML_SYMS; i++) { ctx->ml_cnt[i] = 0; ctx->ml_norm[i] = 0; }

    int lit_stream_len = 0;
    if (n_lits > 0) {
        for (int i = 0; i < n_lits; i++) ctx->lit_cnt[w->lits[i]]++;
        fse_normalize(ctx->lit_cnt, ctx->lit_norm, LIT_SYMS, n_lits, LIT_SIZE);
        fse_build_enc(ctx->lit_norm, LIT_SYMS, LIT_LOG, &ctx->enc_lit);

        BitWriter bw;
        bw_init(&bw, ctx->lit_stream);
        int s_last = w->lits[n_lits - 1];
        int st = ctx->enc_lit.state_tbl[ctx->enc_lit.cumul[s_last]];
        for (int i = n_lits - 2; i >= 0; i--) {
            int s = w->lits[i];
            int nb = (st + ctx->enc_lit.delta_nb[s]) >> 16;
            bw_write(&bw, st, nb);
            st = ctx->enc_lit.state_tbl[(st >> nb) + ctx->enc_lit.delta_fs[s]];
        }
        bw_write(&bw, st - LIT_SIZE, LIT_LOG);
        lit_stream_len = bw_finish(&bw);
    }

    int seq_stream_len = 0;
    if (n_seq > 0) {
        for (int i = 0; i < n_seq; i++) {
            ctx->ll_cnt[ll_code(w->seq_ll[i])]++;
            ctx->of_cnt[highbit32(w->seq_of[i])]++;
            ctx->ml_cnt[ml_code(w->seq_ml[i])]++;
        }
        fse_normalize(ctx->ll_cnt, ctx->ll_norm, LL_SYMS, n_seq, LL_SIZE);
        fse_normalize(ctx->of_cnt, ctx->of_norm, OF_SYMS, n_seq, OF_SIZE);
        fse_normalize(ctx->ml_cnt, ctx->ml_norm, ML_SYMS, n_seq, ML_SIZE);
        fse_build_enc(ctx->ll_norm, LL_SYMS, LL_LOG, &ctx->enc_ll);
        fse_build_enc(ctx->of_norm, OF_SYMS, OF_LOG, &ctx->enc_of);
        fse_build_enc(ctx->ml_norm, ML_SYMS, ML_LOG, &ctx->enc_ml);

        BitWriter bw;
        bw_init(&bw, ctx->seq_stream);
        int last_i = n_seq - 1;
        int ll_c0 = ll_code(w->seq_ll[last_i]);
        int of_c0 = highbit32(w->seq_of[last_i]);
        int ml_c0 = ml_code(w->seq_ml[last_i]);
        int st_ll = ctx->enc_ll.state_tbl[ctx->enc_ll.cumul[ll_c0]];
        int st_of = ctx->enc_of.state_tbl[ctx->enc_of.cumul[of_c0]];
        int st_ml = ctx->enc_ml.state_tbl[ctx->enc_ml.cumul[ml_c0]];

        bw_write(&bw, w->seq_of[last_i] - (1 << of_c0), of_c0);
        bw_write(&bw, w->seq_ml[last_i] - ml_base(ml_c0), ml_bits(ml_c0));
        bw_write(&bw, w->seq_ll[last_i] - ll_base(ll_c0), ll_bits(ll_c0));

        for (int i = n_seq - 2; i >= 0; i--) {
            int ll_c = ll_code(w->seq_ll[i]);
            int of_c = highbit32(w->seq_of[i]);
            int ml_c = ml_code(w->seq_ml[i]);

            int nb_of = (st_of + ctx->enc_of.delta_nb[of_c]) >> 16;
            bw_write(&bw, st_of, nb_of);
            st_of = ctx->enc_of.state_tbl[(st_of >> nb_of) + ctx->enc_of.delta_fs[of_c]];

            int nb_ml = (st_ml + ctx->enc_ml.delta_nb[ml_c]) >> 16;
            bw_write(&bw, st_ml, nb_ml);
            st_ml = ctx->enc_ml.state_tbl[(st_ml >> nb_ml) + ctx->enc_ml.delta_fs[ml_c]];

            int nb_ll = (st_ll + ctx->enc_ll.delta_nb[ll_c]) >> 16;
            bw_write(&bw, st_ll, nb_ll);
            st_ll = ctx->enc_ll.state_tbl[(st_ll >> nb_ll) + ctx->enc_ll.delta_fs[ll_c]];

            bw_write(&bw, w->seq_of[i] - (1 << of_c), of_c);
            bw_write(&bw, w->seq_ml[i] - ml_base(ml_c), ml_bits(ml_c));
            bw_write(&bw, w->seq_ll[i] - ll_base(ll_c), ll_bits(ll_c));
        }

        bw_write(&bw, st_ml - ML_SIZE, ML_LOG);
        bw_write(&bw, st_of - OF_SIZE, OF_LOG);
        bw_write(&bw, st_ll - LL_SIZE, LL_LOG);
        seq_stream_len = bw_finish(&bw);
    }

    int cp = 0;
    write_u32_le(ctx->comp, cp, BLOCK_SIZE); cp += 4;
    write_u32_le(ctx->comp, cp, n_lits); cp += 4;
    write_u32_le(ctx->comp, cp, n_seq); cp += 4;
    write_u32_le(ctx->comp, cp, lit_stream_len); cp += 4;
    write_u32_le(ctx->comp, cp, seq_stream_len); cp += 4;

    if (n_lits > 0) {
        int nz = 0;
        for (int s = 0; s < LIT_SYMS; s++) if (ctx->lit_norm[s] > 0) nz++;
        ctx->comp[cp++] = nz & 255;
        ctx->comp[cp++] = (nz >> 8) & 255;
        for (int s = 0; s < LIT_SYMS; s++) {
            int f = ctx->lit_norm[s];
            if (f > 0) {
                ctx->comp[cp++] = s;
                ctx->comp[cp++] = f & 255;
                ctx->comp[cp++] = (f >> 8) & 255;
            }
        }
    }

    if (n_seq > 0) {
        int nz_ll = 0;
        for (int s = 0; s < LL_SYMS; s++) if (ctx->ll_norm[s] > 0) nz_ll++;
        ctx->comp[cp++] = nz_ll;
        for (int s = 0; s < LL_SYMS; s++) {
            if (ctx->ll_norm[s] > 0) {
                ctx->comp[cp++] = s;
                ctx->comp[cp++] = ctx->ll_norm[s];
            }
        }

        int nz_of = 0;
        for (int s = 0; s < OF_SYMS; s++) if (ctx->of_norm[s] > 0) nz_of++;
        ctx->comp[cp++] = nz_of;
        for (int s = 0; s < OF_SYMS; s++) {
            if (ctx->of_norm[s] > 0) {
                ctx->comp[cp++] = s;
                ctx->comp[cp++] = ctx->of_norm[s];
            }
        }

        int nz_ml = 0;
        for (int s = 0; s < ML_SYMS; s++) if (ctx->ml_norm[s] > 0) nz_ml++;
        ctx->comp[cp++] = nz_ml;
        for (int s = 0; s < ML_SYMS; s++) {
            if (ctx->ml_norm[s] > 0) {
                ctx->comp[cp++] = s;
                ctx->comp[cp++] = ctx->ml_norm[s];
            }
        }
    }

    for (int i = 0; i < lit_stream_len; i++) ctx->comp[cp++] = ctx->lit_stream[i];
    for (int i = 0; i < seq_stream_len; i++) ctx->comp[cp++] = ctx->seq_stream[i];
    return cp;
}

static int decompress_block_fse(BenchCtx *ctx) {
    int cp = 0;
    int orig_len = read_u32_le(ctx->comp, cp); cp += 4;
    int n_lits = read_u32_le(ctx->comp, cp); cp += 4;
    int n_seq = read_u32_le(ctx->comp, cp); cp += 4;
    int lit_stream_len = read_u32_le(ctx->comp, cp); cp += 4;
    int seq_stream_len = read_u32_le(ctx->comp, cp); cp += 4;

    int lit_norm[LIT_SYMS];
    int ll_norm[LL_SYMS];
    int of_norm[OF_SYMS];
    int ml_norm[ML_SYMS];
    for (int i = 0; i < LIT_SYMS; i++) lit_norm[i] = 0;
    for (int i = 0; i < LL_SYMS; i++) ll_norm[i] = 0;
    for (int i = 0; i < OF_SYMS; i++) of_norm[i] = 0;
    for (int i = 0; i < ML_SYMS; i++) ml_norm[i] = 0;

    if (n_lits > 0) {
        int nz = (ctx->comp[cp] & 255) | ((ctx->comp[cp + 1] & 255) << 8);
        cp += 2;
        for (int k = 0; k < nz; k++) {
            int s = ctx->comp[cp++] & 255;
            int f = (ctx->comp[cp] & 255) | ((ctx->comp[cp + 1] & 255) << 8);
            cp += 2;
            lit_norm[s] = f;
        }
        fse_build_dec(lit_norm, LIT_SYMS, LIT_LOG, &ctx->dec_lit);
    }

    if (n_seq > 0) {
        int nz_ll = ctx->comp[cp++] & 255;
        for (int k = 0; k < nz_ll; k++) {
            int s = ctx->comp[cp++] & 255;
            ll_norm[s] = ctx->comp[cp++] & 255;
        }
        int nz_of = ctx->comp[cp++] & 255;
        for (int k = 0; k < nz_of; k++) {
            int s = ctx->comp[cp++] & 255;
            of_norm[s] = ctx->comp[cp++] & 255;
        }
        int nz_ml = ctx->comp[cp++] & 255;
        for (int k = 0; k < nz_ml; k++) {
            int s = ctx->comp[cp++] & 255;
            ml_norm[s] = ctx->comp[cp++] & 255;
        }
        fse_build_dec(ll_norm, LL_SYMS, LL_LOG, &ctx->dec_ll);
        fse_build_dec(of_norm, OF_SYMS, OF_LOG, &ctx->dec_of);
        fse_build_dec(ml_norm, ML_SYMS, ML_LOG, &ctx->dec_ml);
    }

    int lit_start = cp;
    int seq_start = cp + lit_stream_len;

    if (n_lits > 0) {
        BitReader br;
        br_init(&br, ctx->comp, lit_start, lit_stream_len);
        int st = br_read(&br, LIT_LOG);
        for (int i = 0; i < n_lits; i++) {
            ctx->dec_lits[i] = ctx->dec_lit.sym[st];
            if (i + 1 < n_lits) {
                int nb = ctx->dec_lit.nbits[st];
                st = ctx->dec_lit.base[st] + br_read(&br, nb);
            }
        }
    }

    int out_pos = 0;
    int lit_pos = 0;
    int rep0 = 1, rep1 = 4, rep2 = 8;

    if (n_seq > 0) {
        BitReader br;
        br_init(&br, ctx->comp, seq_start, seq_stream_len);
        int st_ll = br_read(&br, LL_LOG);
        int st_of = br_read(&br, OF_LOG);
        int st_ml = br_read(&br, ML_LOG);

        for (int i = 0; i < n_seq; i++) {
            int ll_c = ctx->dec_ll.sym[st_ll];
            int of_c = ctx->dec_of.sym[st_of];
            int ml_c = ctx->dec_ml.sym[st_ml];

            int ll_val = ll_base(ll_c) + br_read(&br, ll_bits(ll_c));
            int ml_val = ml_base(ml_c) + br_read(&br, ml_bits(ml_c));
            int of_val = (1 << of_c) + br_read(&br, of_c);

            if (i + 1 < n_seq) {
                st_ll = ctx->dec_ll.base[st_ll] + br_read(&br, ctx->dec_ll.nbits[st_ll]);
                st_ml = ctx->dec_ml.base[st_ml] + br_read(&br, ctx->dec_ml.nbits[st_ml]);
                st_of = ctx->dec_of.base[st_of] + br_read(&br, ctx->dec_of.nbits[st_of]);
            }

            for (int k = 0; k < ll_val; k++) {
                ctx->dst[out_pos++] = ctx->dec_lits[lit_pos++];
            }

            int dist;
            if (of_val == 1) {
                dist = rep0;
            } else if (of_val == 2) {
                dist = rep1;
                rep1 = rep0;
                rep0 = dist;
            } else if (of_val == 3) {
                dist = rep2;
                rep2 = rep1;
                rep1 = rep0;
                rep0 = dist;
            } else {
                dist = of_val - 3;
                rep2 = rep1;
                rep1 = rep0;
                rep0 = dist;
            }

            for (int k = 0; k < ml_val; k++) {
                ctx->dst[out_pos] = ctx->dst[out_pos - dist];
                out_pos++;
            }
        }
    }

    while (lit_pos < n_lits && out_pos < orig_len) {
        ctx->dst[out_pos++] = ctx->dec_lits[lit_pos++];
    }
    return out_pos;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }

    BenchCtx *ctx = (BenchCtx *)calloc(1, sizeof(BenchCtx));
    if (!ctx) return 1;

    int rounds = ROUNDS_PER_SCALE * scale;
    int64_t total_raw = 0;
    int64_t total_comp = 0;
    int64_t total_lits = 0;
    int64_t total_seqs = 0;
    int64_t mismatches = 0;
    uint64_t comp_fnv = 14695981039346656037ULL;
    uint64_t decomp_fnv = 14695981039346656037ULL;

    for (int r = 0; r < rounds; r++) {
        for (int b = 0; b < NUM_BLOCKS; b++) {
            generate_block(ctx->src, r, b);
            lz77_compress_block(ctx->src, &ctx->lz);
            int clen = compress_block_fse(ctx);
            int dlen = decompress_block_fse(ctx);

            total_raw += BLOCK_SIZE;
            total_comp += clen;
            total_lits += ctx->lz.n_lits;
            total_seqs += ctx->lz.n_seq;

            if (dlen != BLOCK_SIZE) {
                mismatches += BLOCK_SIZE;
            } else {
                for (int i = 0; i < BLOCK_SIZE; i++) {
                    if (ctx->dst[i] != ctx->src[i]) mismatches++;
                    decomp_fnv = fnv64_byte(decomp_fnv, ctx->dst[i]);
                }
            }
            for (int i = 0; i < clen; i++) {
                comp_fnv = fnv64_byte(comp_fnv, ctx->comp[i]);
            }
        }
    }

    int64_t ratio_x1000 = (total_comp * 1000LL) / total_raw;
    printf("zstd_lz77_fse_roundtrip scale=%d rounds=%d blocks=%d block_bytes=%d\n",
           scale, rounds, rounds * NUM_BLOCKS, BLOCK_SIZE);
    printf("stats raw_bytes=%lld comp_bytes=%lld ratio_x1000=%lld lits=%lld seqs=%lld\n",
           (long long)total_raw, (long long)total_comp, (long long)ratio_x1000,
           (long long)total_lits, (long long)total_seqs);
    printf("lz77 probes=%lld chain_steps=%lld rep_hits=%lld lazy_wins=%lld mismatches=%lld\n",
           (long long)ctx->lz.hash_probes, (long long)ctx->lz.chain_steps,
           (long long)ctx->lz.rep_hits, (long long)ctx->lz.lazy_wins, (long long)mismatches);
    printf("result comp_fnv64=%016llx decomp_fnv64=%016llx\n",
           (unsigned long long)comp_fnv, (unsigned long long)decomp_fnv);

    free(ctx);
    return (mismatches == 0) ? 0 : 1;
}
