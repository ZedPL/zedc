/*
 * Dictionary-Trained LZ77 Hash-Chain + Entropy Bit-Packed Block Codec Benchmark (C99).
 *
 * Trains a 4096-byte content dictionary over structured synthetic telemetry, preloads a
 * 12-bit LZ77 hash-chain index (1-step lazy matching), entropy-codes literals with
 * length-limited canonical Huffman (max 11 bits) + bit-packed LZ77 sequences, performs
 * full roundtrip decompression and byte-exact verification, and prints compressed bytes,
 * exact roundtrip match flag, and 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    DICT_SIZE = 4096,
    BLOCK_SIZE = 4096,
    BUF_SIZE = DICT_SIZE + BLOCK_SIZE,
    TRAIN_CORPUS_LEN = 8192,
    TRAIN_SEG_LEN = 32,
    TRAIN_N_SEGS = TRAIN_CORPUS_LEN / TRAIN_SEG_LEN,
    TRAIN_DICT_SEGS = DICT_SIZE / TRAIN_SEG_LEN,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MIN_MATCH = 4,
    MAX_MATCH = 130,
    MAX_CHAIN = 16,
    HUFF_MAX_BITS = 11,
    HUFF_LUT_SIZE = 1 << HUFF_MAX_BITS
};

static const uint32_t HASH_MULT = 2654435761U;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static const char *const DCS[4] = {"us-w2", "us-e1", "eu-c1", "ap-s1"};
static const char *const SVCS[4] = {"ingest", "router", "cache", "store"};
static const char *const TAGS[2] = {
    ",\"tags\":[\"prod\",\"v2\",\"net\"]",
    ",\"tags\":[\"prod\",\"v2\",\"io\"]"
};

static uint32_t next_rng(uint32_t s) {
    return s * 1664525U + 1013904223U;
}

static uint64_t fnv_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV_PRIME;
}

static int ilog2_pos(int v) {
    int b = 0;
    while (v > 1) {
        v >>= 1;
        b++;
    }
    return b;
}

static void push_ascii(int *dst, int *pos, int limit, const char *s) {
    while (*s != '\0' && *pos < limit) {
        dst[(*pos)++] = (unsigned char)(*s++);
    }
}

static void push_dec(int *dst, int *pos, int limit, int val, int digits) {
    int div = 1;
    for (int i = 1; i < digits; i++) {
        div *= 10;
    }
    for (int i = 0; i < digits && *pos < limit; i++) {
        dst[(*pos)++] = 48 + ((val / div) % 10);
        div /= 10;
    }
}

static void gen_telemetry(int *dst, int n_bytes, uint32_t seed0, int seq_base) {
    int pos = 0;
    uint32_t s = seed0;
    int seq = seq_base;
    while (pos < n_bytes) {
        s = next_rng(s);
        int r0 = (int)((s >> 16) & 0xFFFFU);
        s = next_rng(s);
        int r1 = (int)((s >> 16) & 0xFFFFU);
        int host = ((r0 & 3) == 0) ? (r0 & 15) : (r0 & 3);
        int dc = (r0 >> 4) & 3;
        int svc = (r0 >> 6) & 3;
        int cpu = 10 + ((r0 >> 8) % 90);
        int mem = 1024 + (r1 % 7976);
        int lat = 5 + ((r1 >> 3) % 495);
        int st_r = (r1 >> 12) & 15;
        const char *st = (st_r < 12) ? "OK" : ((st_r < 15) ? "WARN" : "ERR");

        push_ascii(dst, &pos, n_bytes, "{\"ts\":");
        push_dec(dst, &pos, n_bytes, 170000 + (seq % 800000), 6);
        push_ascii(dst, &pos, n_bytes, ",\"host\":\"edge-");
        push_dec(dst, &pos, n_bytes, host, 2);
        push_ascii(dst, &pos, n_bytes, "\",\"dc\":\"");
        push_ascii(dst, &pos, n_bytes, DCS[dc]);
        push_ascii(dst, &pos, n_bytes, "\",\"svc\":\"");
        push_ascii(dst, &pos, n_bytes, SVCS[svc]);
        push_ascii(dst, &pos, n_bytes, "\",\"cpu\":");
        push_dec(dst, &pos, n_bytes, cpu, 2);
        push_ascii(dst, &pos, n_bytes, ",\"mem\":");
        push_dec(dst, &pos, n_bytes, mem, 4);
        push_ascii(dst, &pos, n_bytes, ",\"lat\":");
        push_dec(dst, &pos, n_bytes, lat, 3);
        push_ascii(dst, &pos, n_bytes, ",\"st\":\"");
        push_ascii(dst, &pos, n_bytes, st);
        push_ascii(dst, &pos, n_bytes, "\",\"seq\":");
        push_dec(dst, &pos, n_bytes, seq % 100000, 5);
        if ((seq & 3) == 0) {
            push_ascii(dst, &pos, n_bytes, TAGS[(seq >> 2) & 1]);
        }
        push_ascii(dst, &pos, n_bytes, "}\n");
        seq++;
    }
}

static int hash4(const int *buf, int p) {
    uint32_t v = (uint32_t)buf[p]
               | ((uint32_t)buf[p + 1] << 8)
               | ((uint32_t)buf[p + 2] << 16)
               | ((uint32_t)buf[p + 3] << 24);
    return (int)(((v * HASH_MULT) >> 20) & (uint32_t)HASH_MASK);
}

static void train_dict(int *dict, int *dict_head, int *dict_prev) {
    int corpus[TRAIN_CORPUS_LEN];
    gen_telemetry(corpus, TRAIN_CORPUS_LEN, 133742U, 1000);

    int freq[2048];
    memset(freq, 0, sizeof(freq));
    for (int i = 0; i <= TRAIN_CORPUS_LEN - 4; i++) {
        int h = hash4(corpus, i) >> 1;
        freq[h]++;
    }

    int score[TRAIN_N_SEGS];
    int order[TRAIN_N_SEGS];
    for (int s = 0; s < TRAIN_N_SEGS; s++) {
        int sc = 0;
        int base = s * TRAIN_SEG_LEN;
        for (int j = 0; j <= TRAIN_SEG_LEN - 4; j += 4) {
            sc += freq[hash4(corpus, base + j) >> 1];
        }
        score[s] = sc;
        order[s] = s;
    }

    for (int i = 1; i < TRAIN_N_SEGS; i++) {
        int key = order[i];
        int ksc = score[key];
        int j = i - 1;
        while (j >= 0 && (score[order[j]] < ksc || (score[order[j]] == ksc && order[j] > key))) {
            order[j + 1] = order[j];
            j--;
        }
        order[j + 1] = key;
    }

    for (int rank = 0; rank < TRAIN_DICT_SEGS; rank++) {
        int src_base = order[rank] * TRAIN_SEG_LEN;
        int dst_base = (TRAIN_DICT_SEGS - 1 - rank) * TRAIN_SEG_LEN;
        for (int k = 0; k < TRAIN_SEG_LEN; k++) {
            dict[dst_base + k] = corpus[src_base + k];
        }
    }

    for (int i = 0; i < HASH_SIZE; i++) {
        dict_head[i] = -1;
    }
    for (int i = 0; i < BUF_SIZE; i++) {
        dict_prev[i] = -1;
    }
    for (int p = 0; p <= DICT_SIZE - MIN_MATCH; p++) {
        int h = hash4(dict, p);
        dict_prev[p] = dict_head[h];
        dict_head[h] = p;
    }
}

typedef struct {
    int lits[BLOCK_SIZE];
    int n_lits;
    int ll[BLOCK_SIZE];
    int ml[BLOCK_SIZE];
    int off[BLOCK_SIZE];
    int n_seqs;
    int dict_matches;
    int block_matches;
} LzOut;

static void find_match(
    const int *buf, const int *head, const int *prev, int p, int end,
    int *out_len, int *out_off
) {
    int best_len = 0;
    int best_off = 0;
    if (p + MIN_MATCH <= end) {
        int max_l = end - p;
        if (max_l > MAX_MATCH) {
            max_l = MAX_MATCH;
        }
        int cand = head[hash4(buf, p)];
        int steps = 0;
        while (cand >= 0 && steps < MAX_CHAIN && p - cand <= BUF_SIZE) {
            if (best_len < max_l && buf[cand + best_len] == buf[p + best_len]) {
                int k = 0;
                while (k < max_l && buf[cand + k] == buf[p + k]) {
                    k++;
                }
                if (k >= MIN_MATCH && k > best_len) {
                    best_len = k;
                    best_off = p - cand;
                    if (best_len == max_l) {
                        break;
                    }
                }
            }
            cand = prev[cand];
            steps++;
        }
    }
    *out_len = best_len;
    *out_off = best_off;
}

static void lz77_compress(
    const int *dict, const int *dict_head, const int *dict_prev,
    const int *src, LzOut *out
) {
    int buf[BUF_SIZE];
    int head[HASH_SIZE];
    int prev[BUF_SIZE];
    memcpy(buf, dict, (size_t)DICT_SIZE * sizeof(int));
    memcpy(buf + DICT_SIZE, src, (size_t)BLOCK_SIZE * sizeof(int));
    memcpy(head, dict_head, (size_t)HASH_SIZE * sizeof(int));
    memcpy(prev, dict_prev, (size_t)BUF_SIZE * sizeof(int));

    out->n_lits = 0;
    out->n_seqs = 0;
    out->dict_matches = 0;
    out->block_matches = 0;

    int p = DICT_SIZE;
    int anchor = DICT_SIZE;
    while (p < BUF_SIZE) {
        int ml = 0, off = 0;
        find_match(buf, head, prev, p, BUF_SIZE, &ml, &off);
        if (p + MIN_MATCH <= BUF_SIZE) {
            int h = hash4(buf, p);
            prev[p] = head[h];
            head[h] = p;
        }
        if (ml >= MIN_MATCH) {
            int lazy = 0;
            if (p + 1 + MIN_MATCH <= BUF_SIZE && ml < MAX_MATCH) {
                int ml2 = 0, off2 = 0;
                find_match(buf, head, prev, p + 1, BUF_SIZE, &ml2, &off2);
                if (ml2 > ml + 1) {
                    lazy = 1;
                }
            }
            if (lazy) {
                p++;
            } else {
                for (int i = anchor; i < p; i++) {
                    out->lits[out->n_lits++] = buf[i];
                }
                int idx = out->n_seqs++;
                out->ll[idx] = p - anchor;
                out->ml[idx] = ml;
                out->off[idx] = off;
                if (p - off < DICT_SIZE) {
                    out->dict_matches++;
                } else {
                    out->block_matches++;
                }
                for (int q = p + 1; q < p + ml; q++) {
                    if (q + MIN_MATCH <= BUF_SIZE) {
                        int hq = hash4(buf, q);
                        prev[q] = head[hq];
                        head[hq] = q;
                    }
                }
                p += ml;
                anchor = p;
            }
        } else {
            p++;
        }
    }
    for (int i = anchor; i < BUF_SIZE; i++) {
        out->lits[out->n_lits++] = buf[i];
    }
}

static int bit_rev(int code, int len) {
    int r = 0;
    for (int i = 0; i < len; i++) {
        r = (r << 1) | ((code >> i) & 1);
    }
    return r;
}

static void build_huff_lengths(const int *lits, int n_lits, int *lens) {
    int freq[256];
    memset(freq, 0, sizeof(freq));
    memset(lens, 0, 256 * sizeof(int));
    for (int i = 0; i < n_lits; i++) {
        freq[lits[i]]++;
    }
    int syms[256];
    int n_act = 0;
    for (int s = 0; s < 256; s++) {
        if (freq[s] > 0) {
            syms[n_act++] = s;
        }
    }
    if (n_act == 0) {
        return;
    }
    if (n_act == 1) {
        lens[syms[0]] = 1;
        return;
    }
    int w[512], parent[512], used[512];
    for (int i = 0; i < n_act; i++) {
        w[i] = freq[syms[i]];
        parent[i] = -1;
        used[i] = 0;
    }
    int n_nodes = n_act;
    for (int m = 0; m < n_act - 1; m++) {
        int a = -1, b = -1;
        for (int i = 0; i < n_nodes; i++) {
            if (!used[i]) {
                if (a < 0 || w[i] < w[a]) {
                    b = a;
                    a = i;
                } else if (b < 0 || w[i] < w[b]) {
                    b = i;
                }
            }
        }
        used[a] = 1;
        used[b] = 1;
        parent[a] = n_nodes;
        parent[b] = n_nodes;
        w[n_nodes] = w[a] + w[b];
        parent[n_nodes] = -1;
        used[n_nodes] = 0;
        n_nodes++;
    }
    int kraft = 0;
    for (int i = 0; i < n_act; i++) {
        int d = 0;
        int cur = i;
        while (parent[cur] >= 0) {
            cur = parent[cur];
            d++;
        }
        if (d > HUFF_MAX_BITS) {
            d = HUFF_MAX_BITS;
        }
        lens[syms[i]] = d;
        kraft += 1 << (HUFF_MAX_BITS - d);
    }
    while (kraft > HUFF_LUT_SIZE) {
        int best_s = -1;
        int best_l = 0;
        for (int i = 0; i < n_act; i++) {
            int s = syms[i];
            int l = lens[s];
            if (l < HUFF_MAX_BITS && (best_s < 0 || l >= best_l)) {
                best_l = l;
                best_s = s;
            }
        }
        lens[best_s]++;
        kraft -= 1 << (HUFF_MAX_BITS - lens[best_s]);
    }
    while (kraft < HUFF_LUT_SIZE) {
        int rem = HUFF_LUT_SIZE - kraft;
        int best_s = -1;
        int best_l = HUFF_MAX_BITS + 1;
        for (int i = 0; i < n_act; i++) {
            int s = syms[i];
            int l = lens[s];
            if (l > 1 && (1 << (HUFF_MAX_BITS - l)) <= rem && l < best_l) {
                best_l = l;
                best_s = s;
            }
        }
        if (best_s < 0) {
            break;
        }
        kraft += 1 << (HUFF_MAX_BITS - best_l);
        lens[best_s]--;
    }
}

static void build_canonical_codes(const int *lens, int *rev_codes) {
    int bl_count[HUFF_MAX_BITS + 1];
    int next_code[HUFF_MAX_BITS + 1];
    memset(bl_count, 0, sizeof(bl_count));
    memset(next_code, 0, sizeof(next_code));
    for (int s = 0; s < 256; s++) {
        if (lens[s] > 0) {
            bl_count[lens[s]]++;
        }
    }
    int code = 0;
    for (int bits = 1; bits <= HUFF_MAX_BITS; bits++) {
        code = (code + bl_count[bits - 1]) << 1;
        next_code[bits] = code;
    }
    for (int s = 0; s < 256; s++) {
        int l = lens[s];
        if (l > 0) {
            int c = next_code[l]++;
            rev_codes[s] = bit_rev(c, l);
        } else {
            rev_codes[s] = 0;
        }
    }
}

typedef struct {
    int *buf;
    int len;
    int acc;
    int cnt;
} BitWriter;

static void bw_write(BitWriter *bw, int val, int nb) {
    bw->acc |= (val << bw->cnt);
    bw->cnt += nb;
    while (bw->cnt >= 8) {
        bw->buf[bw->len++] = bw->acc & 255;
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void bw_write_var(BitWriter *bw, int val) {
    if (val < 4) {
        bw_write(bw, val, 4);
    } else {
        int nb = ilog2_pos(val);
        bw_write(bw, 2 + nb, 4);
        bw_write(bw, val - (1 << nb), nb);
    }
}

static int encode_block(const LzOut *lz, int *comp_out) {
    int lens[256];
    int rev_codes[256];
    build_huff_lengths(lz->lits, lz->n_lits, lens);
    build_canonical_codes(lens, rev_codes);

    int n_act = 0;
    for (int s = 0; s < 256; s++) {
        if (lens[s] > 0) {
            n_act++;
        }
    }

    int pos = 0;
    comp_out[pos++] = lz->n_lits & 255;
    comp_out[pos++] = (lz->n_lits >> 8) & 255;
    comp_out[pos++] = lz->n_seqs & 255;
    comp_out[pos++] = (lz->n_seqs >> 8) & 255;
    comp_out[pos++] = n_act & 255;
    comp_out[pos++] = (n_act >> 8) & 255;
    for (int s = 0; s < 256; s++) {
        if (lens[s] > 0) {
            comp_out[pos++] = s;
            comp_out[pos++] = lens[s];
        }
    }

    BitWriter bw;
    bw.buf = comp_out;
    bw.len = pos;
    bw.acc = 0;
    bw.cnt = 0;

    for (int i = 0; i < lz->n_lits; i++) {
        int b = lz->lits[i];
        bw_write(&bw, rev_codes[b], lens[b]);
    }
    for (int i = 0; i < lz->n_seqs; i++) {
        bw_write_var(&bw, lz->ll[i]);
        bw_write_var(&bw, lz->ml[i] - MIN_MATCH);
        int off = lz->off[i];
        int nb = ilog2_pos(off);
        bw_write(&bw, nb, 4);
        if (nb > 0) {
            bw_write(&bw, off - (1 << nb), nb);
        }
    }
    if (bw.cnt > 0) {
        bw.buf[bw.len++] = bw.acc & 255;
    }
    bw.buf[bw.len++] = 0;
    bw.buf[bw.len++] = 0;
    return bw.len;
}

typedef struct {
    const int *buf;
    int len;
    int pos;
    int acc;
    int cnt;
} BitReader;

static void br_fill(BitReader *br) {
    while (br->cnt <= 16 && br->pos < br->len) {
        br->acc |= (br->buf[br->pos++] << br->cnt);
        br->cnt += 8;
    }
}

static int br_read(BitReader *br, int nb) {
    br_fill(br);
    int v = br->acc & ((1 << nb) - 1);
    br->acc >>= nb;
    br->cnt -= nb;
    return v;
}

static int br_read_var(BitReader *br) {
    int code = br_read(br, 4);
    if (code < 4) {
        return code;
    }
    int nb = code - 2;
    return (1 << nb) + br_read(br, nb);
}

static int decode_block(const int *dict, const int *comp, int comp_len, int *dec_out) {
    int n_lits = comp[0] | (comp[1] << 8);
    int n_seqs = comp[2] | (comp[3] << 8);
    int n_act = comp[4] | (comp[5] << 8);

    int lens[256];
    int rev_codes[256];
    int lut[HUFF_LUT_SIZE];
    memset(lens, 0, sizeof(lens));
    memset(lut, 0, sizeof(lut));

    int pos = 6;
    for (int i = 0; i < n_act; i++) {
        int s = comp[pos++];
        int l = comp[pos++];
        lens[s] = l;
    }
    build_canonical_codes(lens, rev_codes);
    for (int s = 0; s < 256; s++) {
        int l = lens[s];
        if (l > 0) {
            int rc = rev_codes[s];
            int step = 1 << l;
            int val = (s << 4) | l;
            for (int idx = rc; idx < HUFF_LUT_SIZE; idx += step) {
                lut[idx] = val;
            }
        }
    }

    BitReader br;
    br.buf = comp;
    br.len = comp_len;
    br.pos = pos;
    br.acc = 0;
    br.cnt = 0;

    int lits[BLOCK_SIZE];
    for (int i = 0; i < n_lits; i++) {
        br_fill(&br);
        int entry = lut[br.acc & (HUFF_LUT_SIZE - 1)];
        int sym = entry >> 4;
        int l = entry & 15;
        br.acc >>= l;
        br.cnt -= l;
        lits[i] = sym;
    }

    int out_pos = 0;
    int lit_pos = 0;
    for (int i = 0; i < n_seqs; i++) {
        int ll = br_read_var(&br);
        int ml = br_read_var(&br) + MIN_MATCH;
        int nb = br_read(&br, 4);
        int off = (1 << nb) + (nb > 0 ? br_read(&br, nb) : 0);
        for (int k = 0; k < ll; k++) {
            dec_out[out_pos++] = lits[lit_pos++];
        }
        for (int k = 0; k < ml; k++) {
            int sp = out_pos - off;
            int b = (sp < 0) ? dict[DICT_SIZE + sp] : dec_out[sp];
            dec_out[out_pos++] = b;
        }
    }
    while (lit_pos < n_lits) {
        dec_out[out_pos++] = lits[lit_pos++];
    }
    return out_pos;
}

static int parse_scale(const char *s) {
    int acc = 0;
    if (s == NULL || *s == '\0') {
        return 1;
    }
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        int d = *p - '0';
        if (acc * 10 + d > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int total_blocks = scale * 4;

    int dict[DICT_SIZE];
    int dict_head[HASH_SIZE];
    int dict_prev[BUF_SIZE];
    train_dict(dict, dict_head, dict_prev);

    uint64_t h = FNV_OFFSET;
    for (int i = 0; i < DICT_SIZE; i++) {
        h = fnv_byte(h, dict[i]);
    }

    int64_t tot_comp = 0;
    int64_t tot_dm = 0;
    int64_t tot_bm = 0;
    int64_t tot_lits = 0;
    int blocks_ok = 0;

    int src[BLOCK_SIZE];
    int comp[BLOCK_SIZE * 2 + 1024];
    int dec[BLOCK_SIZE];
    LzOut lz;

    for (int blk = 0; blk < total_blocks; blk++) {
        uint32_t seed = 918273U + (uint32_t)blk * 7919U;
        gen_telemetry(src, BLOCK_SIZE, seed, 50000 + blk * 64);
        lz77_compress(dict, dict_head, dict_prev, src, &lz);
        int comp_len = encode_block(&lz, comp);
        int dec_len = decode_block(dict, comp, comp_len, dec);

        int ok = (dec_len == BLOCK_SIZE);
        for (int i = 0; i < comp_len; i++) {
            h = fnv_byte(h, comp[i]);
        }
        for (int i = 0; i < dec_len; i++) {
            if (dec[i] != src[i]) {
                ok = 0;
            }
            h = fnv_byte(h, dec[i]);
        }
        blocks_ok += ok;
        tot_comp += comp_len;
        tot_dm += lz.dict_matches;
        tot_bm += lz.block_matches;
        tot_lits += lz.n_lits;
    }

    int rt_ok = (blocks_ok == total_blocks) ? 1 : 0;
    printf("comp_zstd_dict_block scale=%d blocks=%d block_size=%d dict_size=%d\n",
           scale, total_blocks, BLOCK_SIZE, DICT_SIZE);
    printf("result raw_bytes=%lld comp_bytes=%lld dict_matches=%lld block_matches=%lld "
           "lits=%lld roundtrip_ok=%d fnv64=%016llx\n",
           (long long)total_blocks * BLOCK_SIZE, (long long)tot_comp,
           (long long)tot_dm, (long long)tot_bm, (long long)tot_lits,
           rt_ok, (unsigned long long)h);
    return 0;
}
