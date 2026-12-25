/*
 * Deterministic Zstandard Finite State Entropy (FSE / tANS, RFC 8878 §4.1)
 * Benchmark: probability normalization (with -1 less-than-1 probabilities),
 * compact NCount header serialization/deserialization, spread-step encode and
 * decode table construction, dual-state interleaved backward bitstream encoding,
 * forward lossless decoding verification, and split-32 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_LEN 16384
#define MAX_SYMS 256
#define MAX_TABLE_SIZE 2048
#define M32 0xFFFFFFFFULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int table_log;
    int table_size;
    int max_sym;
    int norm[MAX_SYMS];
    int cumul[MAX_SYMS];
    int max_bits[MAX_SYMS];
    int threshold[MAX_SYMS];
    int state_table[MAX_TABLE_SIZE];
} FseEncTable;

typedef struct {
    int table_log;
    int table_size;
    int sym[MAX_TABLE_SIZE];
    int nb[MAX_TABLE_SIZE];
    int base[MAX_TABLE_SIZE];
} FseDecTable;

static inline int highbit(int64_t v) {
    int r = 0;
    while (v > 1) {
        v >>= 1;
        r++;
    }
    return r;
}

static inline int lcg(int s) {
    return (int)(((int64_t)(s & 0x7FFFFFFF) * 1103515245LL + 12345LL) & 0x7FFFFFFF);
}

static inline U64 fnv_init(void) {
    U64 h = {3421674724ULL, 2216829733ULL};
    return h;
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        hi = (hi * 435ULL + (p >> 32) + ((x & 16777215ULL) * 256ULL)) & M32;
        lo = p & M32;
    }
    U64 out = {hi, lo};
    return out;
}

static void fnv_hex(U64 h, char out[17]) {
    static const char *HEX = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint64_t w = (i < 8) ? h.hi : h.lo;
        int d = (int)((w >> ((7 - (i & 7)) * 4)) & 15ULL);
        out[i] = HEX[d];
    }
    out[16] = '\0';
}

static int gen_symbol(int reg, int i, int rng, int prev, const int *dict) {
    int r = (rng >> 12) & 1023;
    if (reg == 0) {
        if (r < 720) {
            return dict[r & 31];
        } else if (r < 936) {
            return 97 + (r % 26);
        } else if (r < 1016) {
            return 32 + (r % 95);
        } else {
            return (rng >> 4) & 255;
        }
    } else if (reg == 1) {
        if (r < 540) {
            return prev;
        } else if (r < 920) {
            return (prev + (r & 15) - 7 + 128) & 127;
        } else {
            return (rng >> 4) & 127;
        }
    } else if (reg == 2) {
        if (r < 640) {
            return r & 15;
        } else if (r < 960) {
            return 16 + (r % 32);
        } else {
            return 48 + (r & 15);
        }
    } else {
        if (((i >> 6) & 3) == 0) {
            return dict[r & 15];
        } else {
            return (rng >> 4) & 255;
        }
    }
}

static void gen_block(int blk, const int *dict, int *src) {
    int reg = blk & 3;
    int rng = lcg(2468135 + blk * 7919);
    int prev = 32;
    for (int i = 0; i < BLOCK_LEN; i++) {
        rng = lcg(rng);
        int b = gen_symbol(reg, i, rng, prev, dict);
        src[i] = b;
        prev = b & 127;
    }
}

static int normalize_counts(const int *src, int n, int table_log, int *norm_out) {
    int count[MAX_SYMS];
    memset(count, 0, sizeof(count));
    for (int i = 0; i < n; i++) {
        count[src[i]]++;
    }

    int table_size = 1 << table_log;
    int max_sym = 0;
    int largest_sym = 0;
    int largest_cnt = -1;
    int sum_w = 0;

    for (int s = 0; s < MAX_SYMS; s++) {
        int c = count[s];
        if (c == 0) {
            norm_out[s] = 0;
        } else {
            max_sym = s;
            if (c > largest_cnt) {
                largest_cnt = c;
                largest_sym = s;
            }
            if ((int64_t)c * (int64_t)table_size < (int64_t)n) {
                norm_out[s] = -1;
                sum_w += 1;
            } else {
                int w = (int)(((int64_t)c * (int64_t)table_size + (int64_t)(n >> 1)) / (int64_t)n);
                if (w < 1) {
                    w = 1;
                }
                norm_out[s] = w;
                sum_w += w;
            }
        }
    }

    int diff = table_size - sum_w;
    if (diff > 0) {
        if (norm_out[largest_sym] == -1) {
            norm_out[largest_sym] = 1 + diff;
        } else {
            norm_out[largest_sym] += diff;
        }
    } else if (diff < 0) {
        int need = -diff;
        if (norm_out[largest_sym] > 1 + need) {
            norm_out[largest_sym] -= need;
        } else {
            while (need > 0) {
                int best = -1;
                int best_w = 1;
                for (int s = 0; s <= max_sym; s++) {
                    if (norm_out[s] > best_w) {
                        best_w = norm_out[s];
                        best = s;
                    }
                }
                norm_out[best] -= 1;
                need -= 1;
            }
        }
    }
    return max_sym;
}

static int pack_norm_header(int table_log, int max_sym, const int *norm, uint32_t *hdr_words) {
    uint64_t buf = 0;
    int cnt = 0;
    int nw = 0;

    buf |= ((uint64_t)(table_log - 5) & 15ULL) << cnt;
    cnt += 4;
    buf |= ((uint64_t)max_sym & 255ULL) << cnt;
    cnt += 8;

    int remaining = 1 << table_log;
    int s = 0;
    while (s <= max_sym && remaining > 0) {
        int nb = highbit(remaining + 1) + 1;
        int v = norm[s] + 1;
        buf |= ((uint64_t)v & ((1ULL << nb) - 1ULL)) << cnt;
        cnt += nb;
        if (cnt >= 32) {
            hdr_words[nw++] = (uint32_t)(buf & M32);
            buf >>= 32;
            cnt -= 32;
        }
        if (norm[s] == -1) {
            remaining -= 1;
            s += 1;
        } else if (norm[s] == 0) {
            int run = 0;
            while (run < 3 && s + 1 + run <= max_sym && norm[s + 1 + run] == 0) {
                run++;
            }
            buf |= ((uint64_t)run & 3ULL) << cnt;
            cnt += 2;
            if (cnt >= 32) {
                hdr_words[nw++] = (uint32_t)(buf & M32);
                buf >>= 32;
                cnt -= 32;
            }
            s += 1 + run;
        } else {
            remaining -= norm[s];
            s += 1;
        }
    }
    if (cnt > 0) {
        hdr_words[nw++] = (uint32_t)(buf & M32);
    }
    return nw;
}

static void unpack_norm_header(const uint32_t *hdr_words, int nw, int *tlog_out, int *msym_out, int *norm_out) {
    uint64_t buf = 0;
    int cnt = 0;
    int wi = 0;

    if (wi < nw) {
        buf = (uint64_t)hdr_words[wi++];
        cnt = 32;
    }
    int table_log = (int)(buf & 15ULL) + 5;
    buf >>= 4;
    cnt -= 4;
    int max_sym = (int)(buf & 255ULL);
    buf >>= 8;
    cnt -= 8;

    memset(norm_out, 0, sizeof(int) * MAX_SYMS);
    int remaining = 1 << table_log;
    int s = 0;
    while (s <= max_sym && remaining > 0) {
        int nb = highbit(remaining + 1) + 1;
        if (cnt < nb && wi < nw) {
            buf |= ((uint64_t)hdr_words[wi++]) << cnt;
            cnt += 32;
        }
        int v = (int)(buf & ((1ULL << nb) - 1ULL));
        buf >>= nb;
        cnt -= nb;
        if (v == 0) {
            norm_out[s] = -1;
            remaining -= 1;
            s += 1;
        } else if (v == 1) {
            norm_out[s] = 0;
            if (cnt < 2 && wi < nw) {
                buf |= ((uint64_t)hdr_words[wi++]) << cnt;
                cnt += 32;
            }
            int run = (int)(buf & 3ULL);
            buf >>= 2;
            cnt -= 2;
            s += 1 + run;
        } else {
            int w = v - 1;
            norm_out[s] = w;
            remaining -= w;
            s += 1;
        }
    }
    *tlog_out = table_log;
    *msym_out = max_sym;
}

static int spread_symbols(int table_size, int max_sym, const int *norm, int *table_sym) {
    int high = table_size - 1;
    for (int s = 0; s <= max_sym; s++) {
        if (norm[s] == -1) {
            table_sym[high--] = s;
        }
    }
    int step = (table_size >> 1) + (table_size >> 3) + 3;
    int mask = table_size - 1;
    int pos = 0;
    for (int s = 0; s <= max_sym; s++) {
        int n = norm[s];
        if (n > 0) {
            for (int k = 0; k < n; k++) {
                table_sym[pos] = s;
                pos = (pos + step) & mask;
                while (pos > high) {
                    pos = (pos + step) & mask;
                }
            }
        }
    }
    return pos;
}

static int build_enc_table(int table_log, int max_sym, const int *norm, FseEncTable *et) {
    int table_size = 1 << table_log;
    et->table_log = table_log;
    et->table_size = table_size;
    et->max_sym = max_sym;
    memcpy(et->norm, norm, sizeof(int) * MAX_SYMS);

    int table_sym[MAX_TABLE_SIZE];
    int pos_end = spread_symbols(table_size, max_sym, norm, table_sym);

    int occ[MAX_SYMS];
    int c = 0;
    for (int s = 0; s < MAX_SYMS; s++) {
        et->cumul[s] = c;
        occ[s] = c;
        int w = (norm[s] == -1) ? 1 : norm[s];
        c += w;
        if (w > 0) {
            int k = highbit(w);
            int mb = table_log - k;
            et->max_bits[s] = mb;
            et->threshold[s] = (w - (1 << k)) << mb;
        } else {
            et->max_bits[s] = 0;
            et->threshold[s] = 0;
        }
    }

    for (int u = 0; u < table_size; u++) {
        int s = table_sym[u];
        et->state_table[occ[s]++] = u;
    }
    return pos_end;
}

static int build_dec_table(int table_log, int max_sym, const int *norm, FseDecTable *dt) {
    int table_size = 1 << table_log;
    dt->table_log = table_log;
    dt->table_size = table_size;

    int table_sym[MAX_TABLE_SIZE];
    int pos_end = spread_symbols(table_size, max_sym, norm, table_sym);

    int sym_next[MAX_SYMS];
    for (int s = 0; s < MAX_SYMS; s++) {
        sym_next[s] = (norm[s] == -1) ? 1 : norm[s];
    }

    for (int u = 0; u < table_size; u++) {
        int s = table_sym[u];
        int ns = sym_next[s]++;
        int nb = table_log - highbit(ns);
        dt->sym[u] = s;
        dt->nb[u] = nb;
        dt->base[u] = (ns << nb) - table_size;
    }
    return pos_end;
}

static int fse_encode_dual(
    const int *src,
    int n,
    const FseEncTable *et,
    uint32_t *words,
    int64_t *bits_out
) {
    int L = et->table_size;
    int tlog = et->table_log;
    int st1 = et->state_table[et->cumul[src[n - 1]]];
    int st0 = et->state_table[et->cumul[src[n - 2]]];

    uint64_t buf = 0;
    int cnt = 0;
    int nw = 0;
    int64_t total_bits = 0;

    for (int i = n - 3; i >= 1; i -= 2) {
        int s1 = src[i];
        int w1 = (et->norm[s1] == -1) ? 1 : et->norm[s1];
        int nb1 = (st1 < et->threshold[s1]) ? (et->max_bits[s1] - 1) : et->max_bits[s1];
        buf |= ((uint64_t)st1 & ((1ULL << nb1) - 1ULL)) << cnt;
        cnt += nb1;
        total_bits += nb1;
        st1 = et->state_table[et->cumul[s1] + ((st1 + L) >> nb1) - w1];

        int s0 = src[i - 1];
        int w0 = (et->norm[s0] == -1) ? 1 : et->norm[s0];
        int nb0 = (st0 < et->threshold[s0]) ? (et->max_bits[s0] - 1) : et->max_bits[s0];
        buf |= ((uint64_t)st0 & ((1ULL << nb0) - 1ULL)) << cnt;
        cnt += nb0;
        total_bits += nb0;
        st0 = et->state_table[et->cumul[s0] + ((st0 + L) >> nb0) - w0];

        if (cnt >= 32) {
            words[nw++] = (uint32_t)(buf & M32);
            buf >>= 32;
            cnt -= 32;
        }
    }

    buf |= ((uint64_t)st1 & ((1ULL << tlog) - 1ULL)) << cnt;
    cnt += tlog;
    total_bits += tlog;
    if (cnt >= 32) {
        words[nw++] = (uint32_t)(buf & M32);
        buf >>= 32;
        cnt -= 32;
    }

    buf |= ((uint64_t)st0 & ((1ULL << tlog) - 1ULL)) << cnt;
    cnt += tlog;
    total_bits += tlog;
    buf |= 1ULL << cnt;
    cnt += 1;
    total_bits += 1;

    while (cnt >= 32) {
        words[nw++] = (uint32_t)(buf & M32);
        buf >>= 32;
        cnt -= 32;
    }
    if (cnt > 0) {
        words[nw++] = (uint32_t)(buf & M32);
    }

    *bits_out = total_bits;
    return nw;
}

static int fse_decode_dual_verify(
    const uint32_t *words,
    int nw,
    const FseDecTable *dt,
    const int *src,
    int n,
    int64_t *acc_out
) {
    int wi = nw - 1;
    uint32_t top = words[wi];
    int spos = highbit((int64_t)top);
    uint64_t cache = (uint64_t)top & ((1ULL << spos) - 1ULL);
    int cbits = spos;
    int tlog = dt->table_log;
    uint64_t tmask = (1ULL << tlog) - 1ULL;

    if (cbits < tlog && wi > 0) {
        wi--;
        cache = (cache << 32) | (uint64_t)words[wi];
        cbits += 32;
    }
    cbits -= tlog;
    int st0 = (int)((cache >> cbits) & tmask);
    cache &= (1ULL << cbits) - 1ULL;

    if (cbits < tlog && wi > 0) {
        wi--;
        cache = (cache << 32) | (uint64_t)words[wi];
        cbits += 32;
    }
    cbits -= tlog;
    int st1 = (int)((cache >> cbits) & tmask);
    cache &= (1ULL << cbits) - 1ULL;

    int err = 0;
    int64_t acc = 0;
    for (int i = 0; i < n - 2; i += 2) {
        int s0 = dt->sym[st0];
        int nb0 = dt->nb[st0];
        if (cbits < nb0 && wi > 0) {
            wi--;
            cache = (cache << 32) | (uint64_t)words[wi];
            cbits += 32;
        }
        cbits -= nb0;
        int b0 = (nb0 > 0) ? (int)((cache >> cbits) & ((1ULL << nb0) - 1ULL)) : 0;
        cache &= (1ULL << cbits) - 1ULL;
        st0 = dt->base[st0] + b0;

        int s1 = dt->sym[st1];
        int nb1 = dt->nb[st1];
        if (cbits < nb1 && wi > 0) {
            wi--;
            cache = (cache << 32) | (uint64_t)words[wi];
            cbits += 32;
        }
        cbits -= nb1;
        int b1 = (nb1 > 0) ? (int)((cache >> cbits) & ((1ULL << nb1) - 1ULL)) : 0;
        cache &= (1ULL << cbits) - 1ULL;
        st1 = dt->base[st1] + b1;

        if (s0 != src[i]) {
            err++;
        }
        if (s1 != src[i + 1]) {
            err++;
        }
        acc = (acc * 31 + s0 + 1) & 0x7FFFFFFF;
        acc = (acc * 31 + s1 + 1) & 0x7FFFFFFF;
    }

    int last0 = dt->sym[st0];
    int last1 = dt->sym[st1];
    if (last0 != src[n - 2]) {
        err++;
    }
    if (last1 != src[n - 1]) {
        err++;
    }
    if (wi != 0 || cbits != 0) {
        err++;
    }
    acc = (acc * 31 + last0 + 1) & 0x7FFFFFFF;
    acc = (acc * 31 + last1 + 1) & 0x7FFFFFFF;
    *acc_out = acc;
    return err;
}

static int64_t hash_words(int64_t cw, const uint32_t *w, int nw) {
    for (int i = 0; i < nw; i++) {
        cw = (cw * 131 + (int64_t)w[i]) & 0x7FFFFFFF;
    }
    return cw;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) {
            return 1;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_blocks = 12 * scale;
    static const char *DICT_STR = " \"{},:0123456789abcdefinorstuhl_";
    int dict[32];
    for (int i = 0; i < 32; i++) {
        dict[i] = (int)(unsigned char)DICT_STR[i];
    }

    int src[BLOCK_LEN];
    int norm[MAX_SYMS];
    int dec_norm[MAX_SYMS];
    uint32_t hdr_words[256];
    uint32_t bit_words[BLOCK_LEN];
    FseEncTable et;
    FseDecTable dt;

    int64_t raw_bits = 0;
    int64_t hdr_bits = 0;
    int64_t fse_bits = 0;
    int64_t low_prob_syms = 0;
    int64_t total_err = 0;
    U64 h = fnv_init();

    for (int blk = 0; blk < n_blocks; blk++) {
        int tlog = 9 + (blk % 3);
        gen_block(blk, dict, src);
        int max_sym = normalize_counts(src, BLOCK_LEN, tlog, norm);
        for (int s = 0; s <= max_sym; s++) {
            if (norm[s] == -1) {
                low_prob_syms++;
            }
        }
        int nhw = pack_norm_header(tlog, max_sym, norm, hdr_words);
        int dec_tlog = 0;
        int dec_msym = 0;
        unpack_norm_header(hdr_words, nhw, &dec_tlog, &dec_msym, dec_norm);

        if (dec_tlog != tlog || dec_msym != max_sym) {
            total_err++;
        }
        for (int s = 0; s < MAX_SYMS; s++) {
            if (dec_norm[s] != norm[s]) {
                total_err++;
            }
        }

        int epos = build_enc_table(tlog, max_sym, norm, &et);
        int dpos = build_dec_table(dec_tlog, dec_msym, dec_norm, &dt);
        if (epos != 0 || dpos != 0) {
            total_err++;
        }

        int64_t bbits = 0;
        int nbw = fse_encode_dual(src, BLOCK_LEN, &et, bit_words, &bbits);
        int64_t dacc = 0;
        int derr = fse_decode_dual_verify(bit_words, nbw, &dt, src, BLOCK_LEN, &dacc);
        total_err += derr;

        int64_t wh = hash_words(hash_words(0, hdr_words, nhw), bit_words, nbw);
        h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, dacc), bbits), (int64_t)nhw), wh);

        raw_bits += (int64_t)BLOCK_LEN * 8;
        hdr_bits += (int64_t)nhw * 32;
        fse_bits += bbits;
    }

    U64 hf = fnv_i64(fnv_i64(fnv_i64(h, hdr_bits), fse_bits), low_prob_syms);
    char hex[17];
    fnv_hex(hf, hex);

    printf(
        "comp_zstd_fse_ans scale=%d blocks=%d block_len=%d tlogs=9..11\n"
        "fse raw_bits=%lld hdr_bits=%lld fse_bits=%lld low_prob=%lld err=%lld fnv64=%s\n",
        scale,
        n_blocks,
        BLOCK_LEN,
        (long long)raw_bits,
        (long long)hdr_bits,
        (long long)fse_bits,
        (long long)low_prob_syms,
        (long long)total_err,
        hex
    );
    return (total_err == 0) ? 0 : 1;
}
